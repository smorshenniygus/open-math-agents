import OMAStatements.S_oeis_a363990
import Mathlib

-- Problem: A363990: a(n) = Sum_{k = 0..n} (-4)^(n-k)*binomial(n,k)*binomial(4*n+2*k,2*k)* binomial(2*k,k).
-- Upstream: formal-conjectures statements/oeis-a363990.lean:0 (declaration OMA.S_oeis_a363990.main)
-- Credit: @smorshenniygus (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A363990Proof

open Polynomial Finset

/-! ### Section 1: p-adic divisibility in ℚ -/

private def IsPDvdZ (p K : ℕ) (q : ℚ) : Prop :=
  ∃ N D : ℤ, ¬ (p : ℤ) ∣ D ∧ ((p ^ K : ℕ) : ℤ) ∣ N ∧ q = (N : ℚ) / (D : ℚ)

private lemma int_ne_zero_of_not_dvd {p : ℕ} {D : ℤ} (hD : ¬ (p : ℤ) ∣ D) : D ≠ 0 := by
  intro h0
  exact hD (h0 ▸ dvd_zero _)

private lemma rat_ne_zero_of_not_dvd {p : ℕ} {D : ℤ} (hD : ¬ (p : ℤ) ∣ D) : (D : ℚ) ≠ 0 :=
  Int.cast_ne_zero.mpr (int_ne_zero_of_not_dvd hD)

private lemma not_dvd_one_int {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ (1 : ℤ) :=
  fun h => hp.not_dvd_one (Int.ofNat_dvd.mp h)

private lemma isPDvdZ_zero {p K : ℕ} (hp : p.Prime) : IsPDvdZ p K 0 :=
  ⟨0, 1, not_dvd_one_int hp, dvd_zero _, by simp⟩

private lemma isPDvdZ_mono {p K1 K2 : ℕ} {q : ℚ} (hle : K1 ≤ K2) (h : IsPDvdZ p K2 q) :
    IsPDvdZ p K1 q := by
  rcases h with ⟨N, D, hD, hN, hq⟩
  exact ⟨N, D, hD, dvd_trans (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p hle)) hN, hq⟩

private lemma isPDvdZ_neg {p K : ℕ} {q : ℚ} (h : IsPDvdZ p K q) : IsPDvdZ p K (-q) := by
  rcases h with ⟨N, D, hD, hN, rfl⟩
  refine ⟨-N, D, hD, dvd_neg.mpr hN, ?_⟩
  push_cast
  ring

private lemma isPDvdZ_add {p K : ℕ} (hp : p.Prime) {q1 q2 : ℚ}
    (h1 : IsPDvdZ p K q1) (h2 : IsPDvdZ p K q2) : IsPDvdZ p K (q1 + q2) := by
  rcases h1 with ⟨N1, D1, hD1, hN1, rfl⟩
  rcases h2 with ⟨N2, D2, hD2, hN2, rfl⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hD12 : ¬ (p : ℤ) ∣ D1 * D2 := fun h => (hpZ.dvd_or_dvd h).elim hD1 hD2
  have h1ne : (D1 : ℚ) ≠ 0 := rat_ne_zero_of_not_dvd hD1
  have h2ne : (D2 : ℚ) ≠ 0 := rat_ne_zero_of_not_dvd hD2
  refine ⟨N1 * D2 + N2 * D1, D1 * D2, hD12,
    dvd_add (dvd_mul_of_dvd_left hN1 D2) (dvd_mul_of_dvd_left hN2 D1), ?_⟩
  push_cast
  field_simp

private lemma isPDvdZ_sub {p K : ℕ} (hp : p.Prime) {q1 q2 : ℚ}
    (h1 : IsPDvdZ p K q1) (h2 : IsPDvdZ p K q2) : IsPDvdZ p K (q1 - q2) := by
  rw [sub_eq_add_neg]
  exact isPDvdZ_add hp h1 (isPDvdZ_neg h2)

private lemma isPDvdZ_sum {ι : Type*} {p K : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPDvdZ p K (f i)) : IsPDvdZ p K (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPDvdZ_zero hp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isPDvdZ_add hp (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isPDvdZ_mul {p K1 K2 : ℕ} (hp : p.Prime) {q1 q2 : ℚ}
    (h1 : IsPDvdZ p K1 q1) (h2 : IsPDvdZ p K2 q2) : IsPDvdZ p (K1 + K2) (q1 * q2) := by
  rcases h1 with ⟨N1, D1, hD1, hN1, rfl⟩
  rcases h2 with ⟨N2, D2, hD2, hN2, rfl⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hD12 : ¬ (p : ℤ) ∣ D1 * D2 := fun h => (hpZ.dvd_or_dvd h).elim hD1 hD2
  have hN12 : ((p ^ (K1 + K2) : ℕ) : ℤ) ∣ N1 * N2 := by
    rw [pow_add, Nat.cast_mul]
    exact mul_dvd_mul hN1 hN2
  refine ⟨N1 * N2, D1 * D2, hD12, hN12, ?_⟩
  push_cast
  ring

private lemma isPDvdZ_intCast {p K : ℕ} (hp : p.Prime) (n : ℤ)
    (hn : ((p ^ K : ℕ) : ℤ) ∣ n) : IsPDvdZ p K (n : ℚ) :=
  ⟨n, 1, not_dvd_one_int hp, hn, by simp⟩

private lemma isPDvdZ_intCast_zero {p : ℕ} (hp : p.Prime) (n : ℤ) : IsPDvdZ p 0 (n : ℚ) :=
  isPDvdZ_intCast hp n (by simp)

private lemma isPDvdZ_natCast {p K : ℕ} (hp : p.Prime) (n : ℕ)
    (hn : p ^ K ∣ n) : IsPDvdZ p K (n : ℚ) :=
  ⟨(n : ℤ), 1, not_dvd_one_int hp, Int.ofNat_dvd.mpr hn, by simp⟩

private lemma isPDvdZ_natCast_zero {p : ℕ} (hp : p.Prime) (n : ℕ) : IsPDvdZ p 0 (n : ℚ) :=
  isPDvdZ_natCast hp n (by simp)

private lemma isPDvdZ_pow {p K : ℕ} (hp : p.Prime) {q : ℚ} (h : IsPDvdZ p K q) (m : ℕ) :
    IsPDvdZ p (m * K) (q ^ m) := by
  induction m with
  | zero =>
    simpa using isPDvdZ_natCast_zero hp 1
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact isPDvdZ_mul hp ih h

private lemma isPDvdZ_div_nat {p K d : ℕ} (hp : p.Prime) (hd : d ≠ 0) {q : ℚ}
    (hq : IsPDvdZ p (K + padicValNat p d) q) : IsPDvdZ p K (q / (d : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hq with ⟨N, D, hD, hN, rfl⟩
  set v := padicValNat p d
  have hdv : p ^ v ∣ d := pow_padicValNat_dvd
  rcases hdv with ⟨u, hu⟩
  have hu_ndvd : ¬ p ∣ u := by
    intro hpu
    have hdv1 : p ^ (v + 1) ∣ d := by
      rcases hpu with ⟨w, rfl⟩
      refine ⟨w, ?_⟩
      rw [hu, pow_succ]
      ring
    have hle := (padicValNat_dvd_iff_le hd).mp hdv1
    omega
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hDu : ¬ (p : ℤ) ∣ D * (u : ℤ) := by
    intro h
    rcases hpZ.dvd_or_dvd h with h1 | h2
    · exact hD h1
    · exact hu_ndvd (Int.ofNat_dvd.mp h2)
  rcases hN with ⟨M, hM⟩
  have hN' : ((p ^ K : ℕ) : ℤ) ∣ ((p ^ K : ℕ) : ℤ) * M := dvd_mul_right _ _
  refine ⟨((p ^ K : ℕ) : ℤ) * M, D * (u : ℤ), hDu, hN', ?_⟩
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpv_ne : (p : ℚ) ^ v ≠ 0 := pow_ne_zero v hp_ne
  have hD_ne : (D : ℚ) ≠ 0 := rat_ne_zero_of_not_dvd hD
  have hu_ne : (u : ℚ) ≠ 0 := by
    intro hu0
    have : u = 0 := Nat.cast_eq_zero.mp hu0
    exact hu_ndvd (this ▸ dvd_zero p)
  have hd_eq : (d : ℚ) = (p : ℚ) ^ v * (u : ℚ) := by exact_mod_cast hu
  have hN_eq : (N : ℚ) = (p : ℚ) ^ K * (p : ℚ) ^ v * (M : ℚ) := by
    have : (N : ℤ) = ((p ^ K : ℕ) : ℤ) * ((p ^ v : ℕ) : ℤ) * M := by
      rw [hM, pow_add, Nat.cast_mul, mul_assoc]
    exact_mod_cast this
  rw [hd_eq, hN_eq]
  push_cast
  field_simp

private lemma isPDvdZ_div_coprime_nat {p K d : ℕ} (hp : p.Prime) (hd : ¬ p ∣ d) {q : ℚ}
    (hq : IsPDvdZ p K q) : IsPDvdZ p K (q / (d : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hd0 : d ≠ 0 := fun h => hd (h ▸ dvd_zero p)
  have hv : padicValNat p d = 0 := padicValNat.eq_zero_of_not_dvd hd
  exact isPDvdZ_div_nat hp hd0 (by simpa [hv] using hq)

private lemma isPDvdZ_inv_sub_one {p K : ℕ} (_hp : p.Prime) (hK : 1 ≤ K) {u : ℚ}
    (hu : IsPDvdZ p K u) : IsPDvdZ p K ((1 + u)⁻¹ - 1) ∧ 1 + u ≠ 0 := by
  rcases hu with ⟨N, D, hD, hN, rfl⟩
  have hpN : (p : ℤ) ∣ N :=
    dvd_trans (Int.ofNat_dvd.mpr (dvd_pow_self p (by omega : K ≠ 0))) hN
  have hDN : ¬ (p : ℤ) ∣ (D + N) := by
    intro h
    have : (p : ℤ) ∣ D := (dvd_add_left hpN).mp h
    exact hD this
  have hD_ne : (D : ℚ) ≠ 0 := rat_ne_zero_of_not_dvd hD
  have hDN_ne : (D : ℚ) + (N : ℚ) ≠ 0 := by
    have := rat_ne_zero_of_not_dvd hDN
    push_cast at this
    exact this
  have h1u : 1 + (N : ℚ) / (D : ℚ) = ((D : ℚ) + (N : ℚ)) / (D : ℚ) := by
    field_simp
  have h1u_ne : 1 + (N : ℚ) / (D : ℚ) ≠ 0 := by
    rw [h1u]
    exact div_ne_zero hDN_ne hD_ne
  refine ⟨⟨-N, D + N, hDN, dvd_neg.mpr hN, ?_⟩, h1u_ne⟩
  rw [h1u]
  push_cast
  field_simp
  ring

private lemma isPDvdZ_dvd_int {p K : ℕ} (hp : p.Prime) {m : ℤ}
    (h : IsPDvdZ p K (m : ℚ)) : ((p ^ K : ℕ) : ℤ) ∣ m := by
  rcases h with ⟨N, D, hD, hN, hm⟩
  have hD_ne : (D : ℚ) ≠ 0 := rat_ne_zero_of_not_dvd hD
  have hq : (m : ℚ) * (D : ℚ) = (N : ℚ) := (eq_div_iff hD_ne).mp hm
  have hz : m * D = N := by exact_mod_cast hq
  have hpK_dvd : ((p ^ K : ℕ) : ℤ) ∣ m * D := hz ▸ hN
  have hcop : IsCoprime ((p ^ K : ℕ) : ℤ) D := by
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hcop1 : IsCoprime (p : ℤ) D := hpZ.coprime_iff_not_dvd.mpr hD
    simpa [Nat.cast_pow] using hcop1.pow_left (m := K)
  exact hcop.dvd_of_dvd_mul_right hpK_dvd

/-! ### Section 2: Truncated logarithm modulo p^K -/

private def truncLog (K : ℕ) (u : ℚ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 K, ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * u ^ k

private lemma truncLog_zero (K : ℕ) : truncLog K 0 = 0 := by
  unfold truncLog
  refine Finset.sum_eq_zero ?_
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [zero_pow (by omega : k ≠ 0), mul_zero]

private lemma poly_geom_sum (K : ℕ) (w : ℚ[X]) :
    (1 + w) * ∑ k ∈ Finset.Icc 1 K, C ((-1 : ℚ) ^ (k - 1)) * w ^ (k - 1) = 1 - (-w) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1), mul_add, ih]
    have h1 : C ((-1 : ℚ) ^ K) * w ^ K = (-w) ^ K := by
      rw [neg_eq_neg_one_mul, mul_pow]
      simp
      ring
    simp only [Nat.add_sub_cancel]
    rw [h1]
    ring

private lemma poly_deriv_truncLog (K : ℕ) (w : ℚ[X]) :
    derivative (∑ k ∈ Finset.Icc 1 K, C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * w ^ k) =
      (∑ k ∈ Finset.Icc 1 K, C ((-1 : ℚ) ^ (k - 1)) * w ^ (k - 1)) * derivative w := by
  rw [derivative_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow]
  have hC : C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * (k : ℚ[X]) = C ((-1 : ℚ) ^ (k - 1)) := by
    rw [← C_eq_natCast, ← map_mul, div_mul_cancel₀ _ hk_ne]
  calc C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * ((k : ℚ[X]) * w ^ (k - 1) * derivative w)
      = (C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * (k : ℚ[X])) * w ^ (k - 1) * derivative w := by ring
    _ = C ((-1 : ℚ) ^ (k - 1)) * w ^ (k - 1) * derivative w := by rw [hC]

private lemma coeff_eq_zero_of_mul_unit_coeff_zero {A B : ℚ[X]} {K : ℕ}
    (hA0 : A.coeff 0 = 1) (hAB : ∀ j < K, (A * B).coeff j = 0) :
    ∀ j < K, B.coeff j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have h0 := hAB j hj
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => A.coeff a * B.coeff b) j] at h0
    rw [Finset.sum_range_succ'] at h0
    simp only [Nat.sub_zero, hA0, one_mul] at h0
    have hrest : ∑ k ∈ Finset.range j, A.coeff (k + 1) * B.coeff (j - (k + 1)) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro k hk
      have hkj : j - (k + 1) < j := by
        have := Finset.mem_range.mp hk
        omega
      rw [ih (j - (k + 1)) hkj (by omega), mul_zero]
    rw [hrest, zero_add] at h0
    exact h0

private lemma poly_isPDvdZ_zero_mul {p : ℕ} (hp : p.Prime) {f g : ℚ[X]}
    (hf : ∀ m, IsPDvdZ p 0 (f.coeff m)) (hg : ∀ m, IsPDvdZ p 0 (g.coeff m)) :
    ∀ m, IsPDvdZ p 0 ((f * g).coeff m) := by
  intro m
  rw [coeff_mul]
  refine isPDvdZ_sum hp _ _ ?_
  intro x _
  simpa using isPDvdZ_mul hp (hf x.1) (hg x.2)

private lemma poly_isPDvdZ_zero_pow {p : ℕ} (hp : p.Prime) {f : ℚ[X]}
    (hf : ∀ m, IsPDvdZ p 0 (f.coeff m)) (k : ℕ) :
    ∀ m, IsPDvdZ p 0 ((f ^ k).coeff m) := by
  induction k with
  | zero =>
    intro m
    rw [pow_zero, coeff_one]
    split_ifs
    · exact isPDvdZ_natCast_zero hp 1
    · exact isPDvdZ_zero hp
  | succ k ih =>
    rw [pow_succ]
    exact poly_isPDvdZ_zero_mul hp ih hf

private lemma padicValNat_le_of_pos {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    padicValNat p k ≤ k := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : p ^ padicValNat p k ≤ k :=
    Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have h2 : padicValNat p k ≤ p ^ padicValNat p k :=
    le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hp.two_le _)
  exact le_trans h2 h1

private lemma isPDvdZ_neg_one_pow {p : ℕ} (hp : p.Prime) (m : ℕ) :
    IsPDvdZ p 0 ((-1 : ℚ) ^ m) := by
  have h : ((-1 : ℚ) ^ m) = (((-1 : ℤ) ^ m : ℤ) : ℚ) := by push_cast; rfl
  rw [h]
  exact isPDvdZ_intCast_zero hp ((-1 : ℤ) ^ m)

private lemma isPDvdZ_truncLog_add {p K : ℕ} (hp : p.Prime) {u v : ℚ}
    (hu : IsPDvdZ p 2 u) (hv : IsPDvdZ p 2 v) :
    IsPDvdZ p K (truncLog K (u + v + u * v) - truncLog K u - truncLog K v) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hu with ⟨Nu, Du, hDu, ⟨Mu, hNu⟩, rfl⟩
  rcases hv with ⟨Nv, Dv, hDv, ⟨Mv, hNv⟩, rfl⟩
  set u' : ℚ := (Mu : ℚ) / (Du : ℚ)
  set v' : ℚ := (Mv : ℚ) / (Dv : ℚ)
  have hu_eq : (Nu : ℚ) / (Du : ℚ) = (p ^ 2 : ℚ) * u' := by
    have : (Nu : ℚ) = (p ^ 2 : ℚ) * (Mu : ℚ) := by
      have h1 : (Nu : ℤ) = ((p ^ 2 : ℕ) : ℤ) * Mu := hNu
      exact_mod_cast h1
    rw [this]
    dsimp [u']
    ring
  have hv_eq : (Nv : ℚ) / (Dv : ℚ) = (p ^ 2 : ℚ) * v' := by
    have : (Nv : ℚ) = (p ^ 2 : ℚ) * (Mv : ℚ) := by
      have h1 : (Nv : ℤ) = ((p ^ 2 : ℕ) : ℤ) * Mv := hNv
      exact_mod_cast h1
    rw [this]
    dsimp [v']
    ring
  have hu' : IsPDvdZ p 0 u' := ⟨Mu, Du, hDu, by simp, rfl⟩
  have hv' : IsPDvdZ p 0 v' := ⟨Mv, Dv, hDv, by simp, rfl⟩
  set w1 : ℚ[X] := C u' * X
  set w2 : ℚ[X] := C v' * X
  set w12 : ℚ[X] := C u' * X + C v' * X + C (u' * v') * X ^ 2
  set G : ℚ[X] :=
    ∑ k ∈ Finset.Icc 1 K, C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * (w12 ^ k - w1 ^ k - w2 ^ k)
  have hGeval : G.eval (p ^ 2 : ℚ) =
      truncLog K ((p ^ 2 : ℚ) * u' + (p ^ 2 : ℚ) * v' + ((p ^ 2 : ℚ) * u') * ((p ^ 2 : ℚ) * v')) -
      truncLog K ((p ^ 2 : ℚ) * u') - truncLog K ((p ^ 2 : ℚ) * v') := by
    dsimp [G, truncLog]
    rw [eval_finsetSum]
    simp only [eval_mul, eval_sub, eval_pow, eval_C, eval_add, eval_X, w1, w2, w12]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    ring
  rw [hu_eq, hv_eq, ← hGeval]
  have hG_split : G =
      (∑ k ∈ Finset.Icc 1 K, C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * w12 ^ k) -
      (∑ k ∈ Finset.Icc 1 K, C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * w1 ^ k) -
      (∑ k ∈ Finset.Icc 1 K, C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * w2 ^ k) := by
    dsimp [G]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    ring
  have hw12_id : 1 + w12 = (1 + w1) * (1 + w2) := by
    dsimp [w1, w2, w12]
    rw [map_mul]
    ring
  have hdw1 : derivative w1 = C u' := by
    dsimp [w1]
    simp
  have hdw2 : derivative w2 = C v' := by
    dsimp [w2]
    simp
  have hdw12 : derivative w12 = C u' * (1 + w2) + C v' * (1 + w1) := by
    dsimp [w12, w1, w2]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X, derivative_pow,
      Nat.cast_ofNat, zero_mul, zero_add, mul_one, map_mul, map_ofNat]
    ring
  have hderiv_mul : (1 + w1) * (1 + w2) * derivative G =
      -((-w12) ^ K) * derivative w12 +
      ((-w1) ^ K) * derivative w1 * (1 + w2) +
      ((-w2) ^ K) * derivative w2 * (1 + w1) := by
    rw [hG_split, derivative_sub, derivative_sub, poly_deriv_truncLog, poly_deriv_truncLog,
      poly_deriv_truncLog]
    have hA := poly_geom_sum K w12
    have hB := poly_geom_sum K w1
    have hC := poly_geom_sum K w2
    rw [hw12_id] at hA
    calc (1 + w1) * (1 + w2) *
          ((∑ k ∈ Finset.Icc 1 K, C ((-1 : ℚ) ^ (k - 1)) * w12 ^ (k - 1)) * derivative w12 -
           (∑ k ∈ Finset.Icc 1 K, C ((-1 : ℚ) ^ (k - 1)) * w1 ^ (k - 1)) * derivative w1 -
           (∑ k ∈ Finset.Icc 1 K, C ((-1 : ℚ) ^ (k - 1)) * w2 ^ (k - 1)) * derivative w2)
        = ((1 + w1) * (1 + w2) * ∑ k ∈ Finset.Icc 1 K, C ((-1 : ℚ) ^ (k - 1)) * w12 ^ (k - 1)) *
            derivative w12 -
          ((1 + w1) * ∑ k ∈ Finset.Icc 1 K, C ((-1 : ℚ) ^ (k - 1)) * w1 ^ (k - 1)) *
            derivative w1 * (1 + w2) -
          ((1 + w2) * ∑ k ∈ Finset.Icc 1 K, C ((-1 : ℚ) ^ (k - 1)) * w2 ^ (k - 1)) *
            derivative w2 * (1 + w1) := by ring
      _ = (1 - (-w12) ^ K) * derivative w12 - (1 - (-w1) ^ K) * derivative w1 * (1 + w2) -
          (1 - (-w2) ^ K) * derivative w2 * (1 + w1) := by rw [hA, hB, hC]
      _ = (derivative w12 - derivative w1 * (1 + w2) - derivative w2 * (1 + w1)) -
          ((-w12) ^ K) * derivative w12 + ((-w1) ^ K) * derivative w1 * (1 + w2) +
          ((-w2) ^ K) * derivative w2 * (1 + w1) := by ring
      _ = -((-w12) ^ K) * derivative w12 + ((-w1) ^ K) * derivative w1 * (1 + w2) +
          ((-w2) ^ K) * derivative w2 * (1 + w1) := by
          rw [hdw12, hdw1, hdw2]
          ring
  have hX_dvd_w1 : X ∣ w1 := ⟨C u', by dsimp [w1]; ring⟩
  have hX_dvd_w2 : X ∣ w2 := ⟨C v', by dsimp [w2]; ring⟩
  have hX_dvd_w12 : X ∣ w12 := ⟨C u' + C v' + C (u' * v') * X, by dsimp [w12]; ring⟩
  have hXK_dvd : X ^ K ∣ (1 + w1) * (1 + w2) * derivative G := by
    rw [hderiv_mul]
    have h1 : X ^ K ∣ (-w12) ^ K := pow_dvd_pow_of_dvd (dvd_neg.mpr hX_dvd_w12) K
    have h2 : X ^ K ∣ (-w1) ^ K := pow_dvd_pow_of_dvd (dvd_neg.mpr hX_dvd_w1) K
    have h3 : X ^ K ∣ (-w2) ^ K := pow_dvd_pow_of_dvd (dvd_neg.mpr hX_dvd_w2) K
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_neg.mpr h1) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3 _) _)
  have hprod_coeff : ∀ j < K, ((1 + w1) * (1 + w2) * derivative G).coeff j = 0 := by
    intro j hj
    rcases hXK_dvd with ⟨Q, hQ⟩
    rw [hQ, coeff_X_pow_mul']
    exact if_neg (not_le.mpr hj)
  have hunit0 : ((1 + w1) * (1 + w2)).coeff 0 = 1 := by
    rw [← hw12_id]
    simp [w12]
  have hdG_zero : ∀ j < K, (derivative G).coeff j = 0 :=
    coeff_eq_zero_of_mul_unit_coeff_zero hunit0 hprod_coeff
  have hG_coeff_zero : ∀ m ≤ K, G.coeff m = 0 := by
    intro m hm
    cases m with
    | zero =>
      dsimp [G]
      rw [finsetSum_coeff]
      refine Finset.sum_eq_zero ?_
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [coeff_C_mul]
      have hsub0 : (w12 ^ k - w1 ^ k - w2 ^ k).coeff 0 = 0 := by
        rw [coeff_sub, coeff_sub, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero,
          coeff_zero_eq_eval_zero]
        simp [w1, w2, w12, zero_pow (by omega : k ≠ 0)]
      rw [hsub0, mul_zero]
    | succ m =>
      have hmK : m < K := Nat.lt_of_succ_le hm
      have hdm := hdG_zero m hmK
      rw [coeff_derivative] at hdm
      have hne : ((m : ℚ) + 1) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hdm).resolve_right hne
  rw [eval_eq_sum_range]
  refine isPDvdZ_sum hp _ _ ?_
  intro m _
  by_cases hm : m ≤ K
  · rw [hG_coeff_zero m hm, zero_mul]
    exact isPDvdZ_zero hp
  · have hmK : K + 1 ≤ m := by omega
    have hw1_c : ∀ j, IsPDvdZ p 0 (w1.coeff j) := by
      intro j
      dsimp [w1]
      rw [coeff_C_mul, coeff_X]
      split_ifs
      · simpa using hu'
      · simpa using isPDvdZ_zero hp
    have hw2_c : ∀ j, IsPDvdZ p 0 (w2.coeff j) := by
      intro j
      dsimp [w2]
      rw [coeff_C_mul, coeff_X]
      split_ifs
      · simpa using hv'
      · simpa using isPDvdZ_zero hp
    have hw12_c : ∀ j, IsPDvdZ p 0 (w12.coeff j) := by
      intro j
      have hEq : w12 = w1 + w2 + w1 * w2 := by
        dsimp [w1, w2, w12]
        rw [map_mul]
        ring
      rw [hEq, coeff_add, coeff_add]
      exact isPDvdZ_add hp (isPDvdZ_add hp (hw1_c j) (hw2_c j))
        (poly_isPDvdZ_zero_mul hp hw1_c hw2_c j)
    dsimp [G]
    rw [finsetSum_coeff, Finset.sum_mul]
    refine isPDvdZ_sum hp _ _ ?_
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    rw [coeff_C_mul]
    have hpoly_c : IsPDvdZ p 0 ((w12 ^ k - w1 ^ k - w2 ^ k).coeff m) := by
      rw [coeff_sub, coeff_sub]
      exact isPDvdZ_sub hp (isPDvdZ_sub hp (poly_isPDvdZ_zero_pow hp hw12_c k m)
        (poly_isPDvdZ_zero_pow hp hw1_c k m)) (poly_isPDvdZ_zero_pow hp hw2_c k m)
    have hpow_p : IsPDvdZ p (2 * m) ((p ^ 2 : ℚ) ^ m) := by
      have : ((p ^ 2 : ℚ) ^ m) = ((p ^ (2 * m) : ℕ) : ℚ) := by
        rw [pow_mul]
        push_cast
        ring
      rw [this]
      exact isPDvdZ_natCast hp (p ^ (2 * m)) dvd_rfl
    have hnum : IsPDvdZ p (2 * m)
        (((-1 : ℚ) ^ (k - 1)) * (w12 ^ k - w1 ^ k - w2 ^ k).coeff m * (p ^ 2 : ℚ) ^ m) := by
      have h1 := isPDvdZ_mul hp (isPDvdZ_neg_one_pow hp (k - 1)) hpoly_c
      have h2 := isPDvdZ_mul hp h1 hpow_p
      simpa using h2
    have hle : K + padicValNat p k ≤ 2 * m := by
      have hv := padicValNat_le_of_pos hp hk1
      omega
    have hdiv := isPDvdZ_div_nat hp (by omega : k ≠ 0) (isPDvdZ_mono hle hnum)
    have hrew : ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * (w12 ^ k - w1 ^ k - w2 ^ k).coeff m *
        (p ^ 2 : ℚ) ^ m =
        ((-1 : ℚ) ^ (k - 1) * (w12 ^ k - w1 ^ k - w2 ^ k).coeff m * (p ^ 2 : ℚ) ^ m) /
          (k : ℚ) := by ring
    rw [hrew]
    exact hdiv

private lemma isPDvdZ_truncLog_prod {ι : Type*} {p K : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, IsPDvdZ p 2 (f i)) :
    IsPDvdZ p 2 ((∏ i ∈ s, (1 + f i)) - 1) ∧
    IsPDvdZ p K (truncLog K ((∏ i ∈ s, (1 + f i)) - 1) - ∑ i ∈ s, truncLog K (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, sub_self, Finset.sum_empty, truncLog_zero]
    exact ⟨isPDvdZ_zero hp, isPDvdZ_zero hp⟩
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, IsPDvdZ p 2 (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rcases ih hfs with ⟨hprod2, hlog⟩
    set u := f a
    set v := (∏ i ∈ s, (1 + f i)) - 1
    have hprod_eq : (∏ i ∈ insert a s, (1 + f i)) - 1 = u + v + u * v := by
      rw [Finset.prod_insert ha]
      dsimp [u, v]
      ring
    have h2 : IsPDvdZ p 2 (u + v + u * v) := by
      have huv : IsPDvdZ p 2 (u * v) := isPDvdZ_mono (by omega : 2 ≤ 2 + 2) (isPDvdZ_mul hp hfa hprod2)
      exact isPDvdZ_add hp (isPDvdZ_add hp hfa hprod2) huv
    refine ⟨hprod_eq ▸ h2, ?_⟩
    rw [hprod_eq, Finset.sum_insert ha]
    have hstep := isPDvdZ_truncLog_add (K := K) hp hfa hprod2
    have hrew : truncLog K (u + v + u * v) - (truncLog K u + ∑ i ∈ s, truncLog K (f i)) =
        (truncLog K (u + v + u * v) - truncLog K u - truncLog K v) +
        (truncLog K v - ∑ i ∈ s, truncLog K (f i)) := by ring
    rw [hrew]
    exact isPDvdZ_add hp hstep hlog

private lemma isPDvdZ_truncLog_div {p K : ℕ} (hp : p.Prime) {u v : ℚ}
    (hu : IsPDvdZ p 2 u) (hv : IsPDvdZ p 2 v) :
    IsPDvdZ p 2 ((1 + u) / (1 + v) - 1) ∧
    IsPDvdZ p K (truncLog K ((1 + u) / (1 + v) - 1) - (truncLog K u - truncLog K v)) := by
  rcases isPDvdZ_inv_sub_one hp (by omega) hv with ⟨hinv2, h1v_ne⟩
  set w := (1 + v)⁻¹ - 1
  have hvw_eq : v + w + v * w = 0 := by
    dsimp [w]
    field_simp
    ring
  have hlog_inv : IsPDvdZ p K (truncLog K w + truncLog K v) := by
    have h := isPDvdZ_truncLog_add (K := K) hp hv hinv2
    rw [hvw_eq, truncLog_zero] at h
    have hrew : truncLog K w + truncLog K v = -(0 - truncLog K v - truncLog K w) := by ring
    rw [hrew]
    exact isPDvdZ_neg h
  have hdiv_eq : (1 + u) / (1 + v) - 1 = u + w + u * w := by
    dsimp [w]
    field_simp
    ring
  have h2 : IsPDvdZ p 2 (u + w + u * w) :=
    isPDvdZ_add hp (isPDvdZ_add hp hu hinv2)
      (isPDvdZ_mono (by omega : 2 ≤ 2 + 2) (isPDvdZ_mul hp hu hinv2))
  refine ⟨hdiv_eq ▸ h2, ?_⟩
  rw [hdiv_eq]
  have hadd := isPDvdZ_truncLog_add (K := K) hp hu hinv2
  have hrew : truncLog K (u + w + u * w) - (truncLog K u - truncLog K v) =
      (truncLog K (u + w + u * w) - truncLog K u - truncLog K w) +
      (truncLog K w + truncLog K v) := by ring
  rw [hrew]
  exact isPDvdZ_add hp hadd hlog_inv

private lemma three_pow_ge_add_two (t : ℕ) (ht : 1 ≤ t) : t + 2 ≤ 3 ^ t := by
  induction t with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ m =>
      have h1 : m + 1 + 2 ≤ 3 ^ (m + 1) := ih (by omega)
      have h2 : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := by ring
      omega

private lemma five_pow_ge_two_mul (t : ℕ) : 2 * t ≤ 5 ^ t := by
  induction t with
  | zero => norm_num
  | succ m ih =>
    have h1 : 5 ^ (m + 1) = 5 * 5 ^ m := by ring
    have h2 : 1 ≤ 5 ^ m := Nat.one_le_pow m 5 (by omega)
    omega

private lemma padicValNat_lt_two_mul_pred {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 2 ≤ k) :
    padicValNat p k + 1 ≤ 2 * (k - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  set t := padicValNat p k
  by_cases ht : t = 0
  · omega
  · have hpow : 3 ^ t ≤ k :=
      le_trans (Nat.pow_le_pow_left hp3 t) (Nat.le_of_dvd (by omega) pow_padicValNat_dvd)
    have h3t := three_pow_ge_add_two t (by omega)
    omega

private lemma isPDvdZ_of_truncLog {p K : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {u : ℚ}
    (hu2 : IsPDvdZ p 2 u) (hlog : IsPDvdZ p K (truncLog K u)) : IsPDvdZ p K u := by
  by_cases hK2 : K ≤ 2
  · exact isPDvdZ_mono hK2 hu2
  · have hstep : ∀ M : ℕ, 2 ≤ M → M ≤ K → IsPDvdZ p M u := by
      intro M hM2 hMK
      induction M with
      | zero => omega
      | succ M ih =>
        by_cases hM1 : M < 2
        · have : M + 1 = 2 := by omega
          rw [this]
          exact hu2
        · have hMu : IsPDvdZ p M u := ih (by omega) (by omega)
          have hlogM1 : IsPDvdZ p (M + 1) (truncLog K u) := isPDvdZ_mono hMK hlog
          have htail_eq : truncLog K u - u =
              ∑ k ∈ Finset.Icc 2 K, ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * u ^ k := by
            unfold truncLog
            have h1 : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
              ext x
              simp only [Finset.mem_Icc, Finset.mem_insert]
              omega
            rw [h1, Finset.sum_insert (by simp)]
            simp
          have htail : IsPDvdZ p (M + 1) (truncLog K u - u) := by
            rw [htail_eq]
            refine isPDvdZ_sum hp _ _ ?_
            intro k hk
            have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
            have hpow : IsPDvdZ p (k * M) (u ^ k) := isPDvdZ_pow hp hMu k
            have hnum : IsPDvdZ p (k * M) (((-1 : ℚ) ^ (k - 1)) * u ^ k) := by
              simpa using isPDvdZ_mul hp (isPDvdZ_neg_one_pow hp (k - 1)) hpow
            have hle : M + 1 + padicValNat p k ≤ k * M := by
              have hv := padicValNat_lt_two_mul_pred hp hp3 hk2
              have hmul : 2 * (k - 1) ≤ (k - 1) * M := by nlinarith
              have hkm : (k - 1) * M + M = k * M := by
                cases k with
                | zero => omega
                | succ k => simp [Nat.succ_mul]
              omega
            have hdiv := isPDvdZ_div_nat hp (by omega : k ≠ 0) (isPDvdZ_mono hle hnum)
            have hrew : ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * u ^ k =
                (((-1 : ℚ) ^ (k - 1)) * u ^ k) / (k : ℚ) := by ring
            rw [hrew]
            exact hdiv
          have hu_eq : u = truncLog K u - (truncLog K u - u) := by ring
          rw [hu_eq]
          exact isPDvdZ_sub hp hlogM1 htail
    exact hstep K (by omega) le_rfl

/-! ### Section 3: Odd polynomial antidifference for Psi_k -/

private def psi (k n : ℕ) : ℕ :=
  ∑ m ∈ Finset.range n, (m * (m + 1)) ^ k

private lemma three_mul_psi_one (n : ℕ) :
    3 * (psi 1 n : ℤ) = (n : ℤ) ^ 3 - (n : ℤ) := by
  induction n with
  | zero => simp [psi]
  | succ n ih =>
    rw [psi, Finset.sum_range_succ]
    change 3 * ((psi 1 n : ℤ) + ((n * (n + 1)) ^ 1 : ℕ)) = ((n + 1 : ℕ) : ℤ) ^ 3 - ((n + 1 : ℕ) : ℤ)
    push_cast
    linarith

private lemma psi_one_diff (b c : ℕ) :
    (psi 1 (b + c) : ℤ) - (psi 1 b : ℤ) - (psi 1 c : ℤ) =
      (((b + c) * b * c : ℕ) : ℤ) := by
  have h1 := three_mul_psi_one (b + c)
  have h2 := three_mul_psi_one b
  have h3 := three_mul_psi_one c
  push_cast at h1 ⊢
  linarith

private lemma odd_pow_add_sub_dvd (b c : ℤ) (m : ℕ) :
    (b + c) * b * c ∣ (b + c) ^ (2 * m + 1) - b ^ (2 * m + 1) - c ^ (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨3, ?_⟩
      ring
    | succ m =>
      have hodd1 : (b + c) ∣ b ^ (2 * (m + 1) + 1) + c ^ (2 * (m + 1) + 1) :=
        (odd_two_mul_add_one (m + 1)).add_dvd_pow_add_pow b c
      have hodd2 : (b + c) ∣ b ^ (2 * m + 1) + c ^ (2 * m + 1) :=
        (odd_two_mul_add_one m).add_dvd_pow_add_pow b c
      rcases ih with ⟨q0, hq0⟩
      rcases hodd1 with ⟨q1, hq1⟩
      rcases hodd2 with ⟨q2, hq2⟩
      refine ⟨(b + c) ^ 2 * q0 + 2 * q1 + b * c * q2, ?_⟩
      have hstep : (b + c) ^ (2 * (m + 2) + 1) - b ^ (2 * (m + 2) + 1) - c ^ (2 * (m + 2) + 1) =
          (b + c) ^ 2 * ((b + c) ^ (2 * (m + 1) + 1) - b ^ (2 * (m + 1) + 1) - c ^ (2 * (m + 1) + 1)) +
          2 * b * c * (b ^ (2 * (m + 1) + 1) + c ^ (2 * (m + 1) + 1)) +
          (b * c) ^ 2 * (b ^ (2 * m + 1) + c ^ (2 * m + 1)) := by ring
      rw [hstep, hq0, hq1, hq2]
      ring

private lemma descPochhammer_monic_int (d : ℕ) : (descPochhammer ℤ d).Monic := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [descPochhammer_succ_right]
    exact ih.mul (monic_X_sub_C (d : ℤ))

private lemma descPochhammer_antidiff (d : ℕ) :
    (descPochhammer ℚ (d + 1)).comp (X + 1) - descPochhammer ℚ (d + 1) =
      C ((d + 1 : ℕ) : ℚ) * descPochhammer ℚ d := by
  have h1 : (descPochhammer ℚ (d + 1)).comp (X + 1) = (X + 1) * descPochhammer ℚ d := by
    rw [descPochhammer_succ_left, mul_comp, X_comp, comp_assoc]
    have hX : (X - 1 : ℚ[X]).comp (X + 1) = X := by simp
    rw [hX, comp_X]
  rw [h1, descPochhammer_succ_right, C_eq_natCast]
  push_cast
  ring

private lemma exists_antidiff_int (D : ℕ) :
    ∀ Q : ℤ[X], Q.natDegree ≤ D →
      ∃ F : ℚ[X], ∃ G : ℤ[X],
        F.eval 0 = 0 ∧
        F.comp (X + 1) - F = Q.map (Int.castRingHom ℚ) ∧
        G.map (Int.castRingHom ℚ) = C ((D + 1).factorial : ℚ) * F := by
  induction D with
  | zero =>
    intro Q hQ
    have hQeq : Q = C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hQ)
    refine ⟨C (Q.coeff 0 : ℚ) * X, C (Q.coeff 0) * X, by simp, ?_, ?_⟩
    · rw [hQeq]
      simp [mul_add]
    · simp
  | succ D ih =>
    intro Q hQ
    set c : ℤ := Q.coeff (D + 1)
    set Q' : ℤ[X] := Q - C c * descPochhammer ℤ (D + 1)
    have hdeg_dp : (descPochhammer ℤ (D + 1)).natDegree = D + 1 := descPochhammer_natDegree ℤ (D + 1)
    have hmonic_dp : (descPochhammer ℤ (D + 1)).Monic := descPochhammer_monic_int (D + 1)
    have hdeg_Q' : Q'.natDegree ≤ D := by
      by_cases hQ0 : Q' = 0
      · simp [hQ0]
      · suffices hlt : Q'.natDegree < D + 1 by omega
        refine lt_of_le_of_ne ?_ ?_
        · refine le_trans (natDegree_sub_le _ _) (max_le hQ ?_)
          refine le_trans natDegree_mul_le ?_
          rw [natDegree_C, zero_add, hdeg_dp]
        · intro heq
          have hlc : Q'.coeff (D + 1) = 0 := by
            dsimp [Q', c]
            rw [coeff_sub, coeff_C_mul]
            have h1 : (descPochhammer ℤ (D + 1)).coeff (D + 1) = 1 := by
              simpa [leadingCoeff, hdeg_dp] using hmonic_dp.leadingCoeff
            rw [h1, mul_one, sub_self]
          have hne : Q'.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ0
          rw [leadingCoeff, heq] at hne
          exact hne hlc
    rcases ih Q' hdeg_Q' with ⟨F', G', hF'0, hF'diff, hG'⟩
    set Fd : ℚ[X] := C ((c : ℚ) / ((D + 2 : ℕ) : ℚ)) * descPochhammer ℚ (D + 2)
    set Gd : ℤ[X] := C (c * ((D + 1).factorial : ℤ)) * descPochhammer ℤ (D + 2)
    refine ⟨Fd + F', Gd + C ((D + 2 : ℕ) : ℤ) * G', ?_, ?_, ?_⟩
    · rw [eval_add, hF'0, add_zero]
      dsimp [Fd]
      rw [eval_mul, descPochhammer_eval_zero, if_neg (by omega), mul_zero]
    · rw [add_comp]
      have hFd_diff : Fd.comp (X + 1) - Fd =
          (C c * descPochhammer ℤ (D + 1)).map (Int.castRingHom ℚ) := by
        dsimp [Fd]
        rw [mul_comp, C_comp, ← mul_sub, descPochhammer_antidiff (D + 1)]
        have hne : ((D + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Polynomial.map_mul, Polynomial.map_C, descPochhammer_map]
        have hC : C ((c : ℚ) / ((D + 2 : ℕ) : ℚ)) * C ((D + 2 : ℕ) : ℚ) = C (c : ℚ) := by
          rw [← map_mul, div_mul_cancel₀ _ hne]
        calc C ((c : ℚ) / ((D + 2 : ℕ) : ℚ)) * (C ((D + 2 : ℕ) : ℚ) * descPochhammer ℚ (D + 1))
            = (C ((c : ℚ) / ((D + 2 : ℕ) : ℚ)) * C ((D + 2 : ℕ) : ℚ)) * descPochhammer ℚ (D + 1) := by ring
          _ = C (c : ℚ) * descPochhammer ℚ (D + 1) := by rw [hC]
          _ = C ((Int.castRingHom ℚ) c) * descPochhammer ℚ (D + 1) := rfl
      have hQ_eq : Q = C c * descPochhammer ℤ (D + 1) + Q' := by
        dsimp [Q']
        ring
      calc (Fd.comp (X + 1) + F'.comp (X + 1)) - (Fd + F')
          = (Fd.comp (X + 1) - Fd) + (F'.comp (X + 1) - F') := by ring
        _ = (C c * descPochhammer ℤ (D + 1)).map (Int.castRingHom ℚ) +
              Q'.map (Int.castRingHom ℚ) := by rw [hFd_diff, hF'diff]
        _ = (C c * descPochhammer ℤ (D + 1) + Q').map (Int.castRingHom ℚ) := by
              rw [Polynomial.map_add]
        _ = Q.map (Int.castRingHom ℚ) := by rw [← hQ_eq]
    · have hfac : ((D + 2).factorial : ℚ) = ((D + 2 : ℕ) : ℚ) * ((D + 1).factorial : ℚ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hGd : Gd.map (Int.castRingHom ℚ) = C ((D + 2).factorial : ℚ) * Fd := by
        dsimp [Gd, Fd]
        rw [Polynomial.map_mul, Polynomial.map_C, descPochhammer_map]
        have hne : ((D + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hC : C ((D + 2).factorial : ℚ) * C ((c : ℚ) / ((D + 2 : ℕ) : ℚ)) =
            C ((Int.castRingHom ℚ) (c * ((D + 1).factorial : ℤ))) := by
          rw [← map_mul, hfac]
          congr 1
          simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
          field_simp
        rw [← mul_assoc, hC]
      have hG2 : (C ((D + 2 : ℕ) : ℤ) * G').map (Int.castRingHom ℚ) =
          C ((D + 2).factorial : ℚ) * F' := by
        rw [Polynomial.map_mul, Polynomial.map_C, hG', ← mul_assoc, ← map_mul, hfac]
        simp
      rw [Polynomial.map_add, hGd, hG2, mul_add]

private lemma poly_eq_zero_of_periodic {H : ℚ[X]} (h0 : H.eval 0 = 0)
    (hper : H.comp (X + 1) = H) : H = 0 := by
  have hnat : ∀ n : ℕ, H.eval (n : ℚ) = 0 := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have h1 := congr_arg (fun P : ℚ[X] => P.eval (n : ℚ)) hper
      rw [eval_comp, eval_add, eval_X, eval_one] at h1
      push_cast
      rw [h1, ih]
  by_contra hne
  set N := (H.roots.toFinset).card + 1
  have hsub : (Finset.range N).image (fun n : ℕ => (n : ℚ)) ⊆ H.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
    exact hnat n
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hcard
  omega

private lemma coeff_comp_neg_X_int (G : ℤ[X]) (d : ℕ) :
    (G.comp (-X)).coeff d = (-1 : ℤ) ^ d * G.coeff d := by
  induction G using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [add_comp, coeff_add, coeff_add, ihp, ihq, mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, neg_eq_neg_one_mul, mul_pow]
    have h1 : C a * ((-1 : ℤ[X]) ^ n * X ^ n) = C (a * (-1 : ℤ) ^ n) * X ^ n := by
      rw [map_mul, map_pow, map_neg, map_one]
      ring
    rw [h1, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · ring

private lemma eval_map_int_cast (G : ℤ[X]) (z : ℤ) :
    (G.map (Int.castRingHom ℚ)).eval (z : ℚ) = ((G.eval z : ℤ) : ℚ) := by
  induction G using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp [ihp, ihq]
  | monomial n a =>
    simp

private lemma dvd_factorial_psi (k b c : ℕ) (_hk : 1 ≤ k) :
    (((b + c) * b * c : ℕ) : ℤ) ∣
      ((2 * k + 1).factorial : ℤ) * ((psi k (b + c) : ℤ) - (psi k b : ℤ) - (psi k c : ℤ)) := by
  set Q : ℤ[X] := (X * (X + 1)) ^ k
  have hdegQ : Q.natDegree ≤ 2 * k := by
    dsimp [Q]
    refine le_trans natDegree_pow_le ?_
    have h1 : (X * (X + 1) : ℤ[X]).natDegree ≤ 2 := by
      refine le_trans natDegree_mul_le ?_
      have hX1 : (X + 1 : ℤ[X]).natDegree ≤ 1 :=
        le_trans (natDegree_add_le _ _) (by simp)
      simp only [natDegree_X]
      omega
    have := Nat.mul_le_mul_left k h1
    omega
  rcases exists_antidiff_int (2 * k) Q hdegQ with ⟨F, G, hF0, hFdiff, hG⟩
  have hFeval : ∀ n : ℕ, F.eval (n : ℚ) = (psi k n : ℚ) := by
    intro n
    induction n with
    | zero => simpa [psi] using hF0
    | succ n ih =>
      have h1 := congr_arg (fun P : ℚ[X] => P.eval (n : ℚ)) hFdiff
      rw [eval_sub, eval_comp, eval_add, eval_X, eval_one, eval_map] at h1
      have hQev : Q.eval₂ (Int.castRingHom ℚ) (n : ℚ) = (((n * (n + 1)) ^ k : ℕ) : ℚ) := by
        dsimp [Q]
        simp [eval₂_pow, eval₂_mul, eval₂_add, eval₂_X, eval₂_one]
      rw [hQev, ih] at h1
      rw [psi, Finset.sum_range_succ]
      push_cast
      have : F.eval ((n : ℚ) + 1) = (psi k n : ℚ) + ((n : ℚ) * ((n : ℚ) + 1)) ^ k := by
        push_cast at h1
        linarith
      simpa [psi] using this
  have hFodd : F.comp (-X) = -F := by
    set H : ℚ[X] := F.comp (-X) + F
    have hH0 : H.eval 0 = 0 := by
      dsimp [H]
      rw [eval_add, eval_comp, eval_neg, eval_X, neg_zero, hF0, add_zero]
    have hHper : H.comp (X + 1) = H := by
      have hcomp1 : (F.comp (-X)).comp (X + 1) = F.comp (-X - 1) := by
        rw [comp_assoc]
        congr 1
        simp only [neg_comp, X_comp]
        ring
      have hcomp2 : (F.comp (X + 1)).comp (-X - 1) = F.comp (-X) := by
        rw [comp_assoc]
        congr 1
        simp only [add_comp, X_comp, one_comp]
        ring
      have hQsym : (Q.map (Int.castRingHom ℚ)).comp (-X - 1) = Q.map (Int.castRingHom ℚ) := by
        dsimp [Q]
        simp only [Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X,
          Polynomial.map_one, pow_comp, mul_comp, add_comp, X_comp, one_comp]
        congr 1
        ring
      have h2 := congr_arg (fun P : ℚ[X] => P.comp (-X - 1)) hFdiff
      rw [sub_comp, hcomp2, hQsym, ← hFdiff] at h2
      dsimp [H]
      rw [add_comp, hcomp1]
      linear_combination -h2
    have hHz : H = 0 := poly_eq_zero_of_periodic hH0 hHper
    dsimp [H] at hHz
    exact eq_neg_of_add_eq_zero_left hHz
  have hGodd : G.comp (-X) = -G := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_neg, map_comp, Polynomial.map_neg, Polynomial.map_X, hG, mul_comp, C_comp,
      hFodd, mul_neg]
  have hGeven : ∀ d : ℕ, Even d → G.coeff d = 0 := by
    intro d hd
    have h1 := congr_arg (fun P : ℤ[X] => P.coeff d) hGodd
    rw [coeff_neg, coeff_comp_neg_X_int] at h1
    rw [hd.neg_one_pow, one_mul] at h1
    omega
  have hGval : G.eval ((b + c : ℕ) : ℤ) - G.eval (b : ℤ) - G.eval (c : ℤ) =
      ((2 * k + 1).factorial : ℤ) * ((psi k (b + c) : ℤ) - (psi k b : ℤ) - (psi k c : ℤ)) := by
    have hGe : ∀ n : ℕ, ((G.eval (n : ℤ) : ℤ) : ℚ) = ((2 * k + 1).factorial : ℚ) * (psi k n : ℚ) := by
      intro n
      have h1 := congr_arg (fun P : ℚ[X] => P.eval (n : ℚ)) hG
      rw [eval_mul, eval_C, hFeval] at h1
      have h2 := eval_map_int_cast G (n : ℤ)
      simp only [Int.cast_natCast] at h2
      rw [← h2]
      exact h1
    have hq : ((G.eval ((b + c : ℕ) : ℤ) - G.eval (b : ℤ) - G.eval (c : ℤ) : ℤ) : ℚ) =
        (((2 * k + 1).factorial : ℤ) * ((psi k (b + c) : ℤ) - (psi k b : ℤ) - (psi k c : ℤ)) : ℚ) := by
      rw [Int.cast_sub, Int.cast_sub, hGe (b + c), hGe b, hGe c]
      push_cast
      ring
    exact_mod_cast hq
  rw [← hGval]
  rw [eval_eq_sum_range, eval_eq_sum_range, eval_eq_sum_range]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum ?_
  intro d _
  rcases Nat.even_or_odd d with he | ⟨m, rfl⟩
  · rw [hGeven d he]
    simp
  · have hrew : G.coeff (2 * m + 1) * ((b + c : ℕ) : ℤ) ^ (2 * m + 1) -
        G.coeff (2 * m + 1) * (b : ℤ) ^ (2 * m + 1) -
        G.coeff (2 * m + 1) * (c : ℤ) ^ (2 * m + 1) =
        G.coeff (2 * m + 1) * (((b : ℤ) + (c : ℤ)) ^ (2 * m + 1) -
          (b : ℤ) ^ (2 * m + 1) - (c : ℤ) ^ (2 * m + 1)) := by
      push_cast
      ring
    rw [hrew]
    have hdvd := odd_pow_add_sub_dvd (b : ℤ) (c : ℤ) m
    have hcast : (((b + c) * b * c : ℕ) : ℤ) = ((b : ℤ) + (c : ℤ)) * (b : ℤ) * (c : ℤ) := by
      push_cast
      ring
    rw [hcast]
    exact dvd_mul_of_dvd_right hdvd _

/-! ### Section 4: Wolstenholme's theorem for C_1 -/

private lemma zmod_sum_sq_inv_eq_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∑ x : ZMod p, (x ^ 2)⁻¹ = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    have hle : p ≤ 3 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hsq : ∑ x : ZMod p, x ^ 2 = 0 := by
    have hbij : ∑ x : ZMod p, ((2 : ZMod p) * x) ^ 2 = ∑ x : ZMod p, x ^ 2 :=
      Equiv.sum_comp (Equiv.mulLeft₀ (2 : ZMod p) h2) (fun x => x ^ 2)
    have h4 : ∑ x : ZMod p, ((2 : ZMod p) * x) ^ 2 = (4 : ZMod p) * ∑ x : ZMod p, x ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_sum]
      norm_num
    have hmul : (3 : ZMod p) * ∑ x : ZMod p, x ^ 2 = 0 := by
      have hEq : (4 : ZMod p) * ∑ x : ZMod p, x ^ 2 = ∑ x : ZMod p, x ^ 2 := h4.symm.trans hbij
      calc (3 : ZMod p) * ∑ x : ZMod p, x ^ 2
          = (4 : ZMod p) * ∑ x : ZMod p, x ^ 2 - ∑ x : ZMod p, x ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr hEq
    exact (mul_eq_zero.mp hmul).resolve_left h3
  have hinv_eq : ∑ x : ZMod p, (x ^ 2)⁻¹ = ∑ x : ZMod p, (x⁻¹) ^ 2 := by simp [inv_pow]
  have hinv_bij : ∑ x : ZMod p, (x⁻¹) ^ 2 = ∑ x : ZMod p, x ^ 2 :=
    Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x => x ^ 2)
  rw [hinv_eq, hinv_bij, hsq]

private lemma rat_inv_sum_eq_div {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (b : ι → ℕ) (hb : ∀ i ∈ s, ¬ p ∣ b i) :
    ∃ N D : ℕ, ¬ p ∣ D ∧
      (∑ i ∈ s, ((b i : ℕ) : ℚ)⁻¹) = (N : ℚ) / (D : ℚ) ∧
      (N : ZMod p) = (D : ZMod p) * ∑ i ∈ s, ((b i : ℕ) : ZMod p)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨∑ i ∈ s, ∏ j ∈ s.erase i, b j, ∏ i ∈ s, b i, ?_, ?_, ?_⟩
  · intro h
    rcases (hp.prime.dvd_finsetProd_iff _).mp h with ⟨i, hi, hbi⟩
    exact hb i hi hbi
  · have hD_ne : (∏ i ∈ s, b i : ℕ) ≠ 0 := by
      intro h0
      rcases Finset.prod_eq_zero_iff.mp h0 with ⟨i, hi, hbi⟩
      exact hb i hi (hbi ▸ dvd_zero p)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr hD_ne), Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hbi_ne : (b i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 => hb i hi (h0 ▸ dvd_zero p))
    rw [← Finset.mul_prod_erase s (fun j => (b j : ℚ)) hi, inv_mul_cancel_left₀ hbi_ne]
  · rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hbi_ne : ((b i : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      exact hb i hi ((ZMod.natCast_eq_zero_iff (b i) p).mp h0)
    rw [← Finset.mul_prod_erase s (fun j => ((b j : ℕ) : ZMod p)) hi,
      mul_comm ((b i : ℕ) : ZMod p), mul_assoc, mul_inv_cancel₀ hbi_ne, mul_one]

private lemma isPDvdZ_one_C1 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    IsPDvdZ p 1 (∑ t ∈ Finset.Icc 1 ((p - 1) / 2), ((t * (p - t) : ℕ) : ℚ)⁻¹) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  set h := (p - 1) / 2
  have hdouble : (2 : ℚ) * ∑ t ∈ Finset.Icc 1 h, ((t * (p - t) : ℕ) : ℚ)⁻¹ =
      ∑ t ∈ Finset.Ico 1 p, ((t * (p - t) : ℕ) : ℚ)⁻¹ := by
    have hsplit : Finset.Ico 1 p = Finset.Icc 1 h ∪ Finset.Icc (h + 1) (p - 1) := by
      ext t
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) (p - 1)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rcases Finset.mem_Icc.mp ht1 with ⟨_, _⟩
      rcases Finset.mem_Icc.mp ht2 with ⟨_, _⟩
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hsym : ∑ t ∈ Finset.Icc (h + 1) (p - 1), ((t * (p - t) : ℕ) : ℚ)⁻¹ =
        ∑ t ∈ Finset.Icc 1 h, ((t * (p - t) : ℕ) : ℚ)⁻¹ := by
      refine Finset.sum_nbij (fun t => p - t) ?_ ?_ ?_ ?_
      · intro t ht
        rcases Finset.mem_Icc.mp ht with ⟨_, _⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro t1 ht1 t2 ht2 heq
        dsimp only at heq
        rcases Finset.mem_Icc.mp ht1 with ⟨_, _⟩
        rcases Finset.mem_Icc.mp ht2 with ⟨_, _⟩
        omega
      · intro t ht
        rcases Finset.mem_Icc.mp ht with ⟨_, _⟩
        refine ⟨p - t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp; omega⟩
      · intro t ht
        rcases Finset.mem_Icc.mp ht with ⟨_, _⟩
        have hpt : p - (p - t) = t := by omega
        rw [hpt, Nat.mul_comm]
    rw [hsym]
    ring
  have hb : ∀ t ∈ Finset.Ico 1 p, ¬ p ∣ (t * (p - t)) := by
    intro t ht hdvd
    rcases Finset.mem_Ico.mp ht with ⟨h1, h2⟩
    rcases hp.dvd_mul.mp hdvd with ht1 | ht2
    · exact absurd (Nat.le_of_dvd (by omega) ht1) (by omega)
    · exact absurd (Nat.le_of_dvd (by omega) ht2) (by omega)
  rcases rat_inv_sum_eq_div hp (Finset.Ico 1 p) (fun t => t * (p - t)) hb with ⟨N, D, hD, hEq, hZ⟩
  have hsum_z : ∑ t ∈ Finset.Ico 1 p, ((t * (p - t) : ℕ) : ZMod p)⁻¹ = 0 := by
    have hsimp : ∑ t ∈ Finset.Ico 1 p, ((t * (p - t) : ℕ) : ZMod p)⁻¹ =
        - ∑ t ∈ Finset.Ico 1 p, (((t : ℕ) : ZMod p) ^ 2)⁻¹ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro t ht
      rcases Finset.mem_Ico.mp ht with ⟨h1, h2⟩
      have hsub : ((p - t : ℕ) : ZMod p) = -((t : ℕ) : ZMod p) := by
        rw [Nat.cast_sub (le_of_lt h2), ZMod.natCast_self, zero_sub]
      rw [Nat.cast_mul, hsub]
      have : ((t : ℕ) : ZMod p) * -((t : ℕ) : ZMod p) = -(((t : ℕ) : ZMod p) ^ 2) := by ring
      rw [this, inv_neg]
    rw [hsimp]
    have hrange : ∑ t ∈ Finset.range p, (((t : ℕ) : ZMod p) ^ 2)⁻¹ =
        ∑ x : ZMod p, (x ^ 2)⁻¹ := by
      refine Finset.sum_nbij (fun t : ℕ => (t : ZMod p)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro t1 ht1 t2 ht2 heq
        have hval := congr_arg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ht1),
          ZMod.val_natCast_of_lt (Finset.mem_range.mp ht2)] at hval
      · intro x _
        exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
      · intro _ _; rfl
    have hIco : ∑ t ∈ Finset.Ico 1 p, (((t : ℕ) : ZMod p) ^ 2)⁻¹ =
        ∑ t ∈ Finset.range p, (((t : ℕ) : ZMod p) ^ 2)⁻¹ := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
      simp
    rw [hIco, hrange, zmod_sum_sq_inv_eq_zero hp5, neg_zero]
  rw [hsum_z, mul_zero] at hZ
  have hpN : p ∣ N := (ZMod.natCast_eq_zero_iff N p).mp hZ
  have h2_ndvd : ¬ p ∣ 2 := fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hfull : IsPDvdZ p 1 (∑ t ∈ Finset.Ico 1 p, ((t * (p - t) : ℕ) : ℚ)⁻¹) :=
    ⟨(N : ℤ), (D : ℤ), fun h => hD (Int.ofNat_dvd.mp h),
      Int.ofNat_dvd.mpr (by simpa using hpN), hEq⟩
  have hdiv := isPDvdZ_div_coprime_nat hp h2_ndvd hfull
  have hrew : (∑ t ∈ Finset.Ico 1 p, ((t * (p - t) : ℕ) : ℚ)⁻¹) / ((2 : ℕ) : ℚ) =
      ∑ t ∈ Finset.Icc 1 h, ((t * (p - t) : ℕ) : ℚ)⁻¹ := by
    rw [← hdouble]
    push_cast
    ring
  rw [← hrew]
  exact hdiv

/-! ### Section 5: Kazandzidis's theorem -/

private def epsP (p : ℕ) : ℕ := if p = 3 then 2 else 3

private lemma prod_Ico_pair {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (x : ℕ) :
    (∏ t ∈ Finset.Ico 1 p, ((t + x * p : ℕ) : ℚ) / (t : ℚ)) =
      ∏ t ∈ Finset.Icc 1 ((p - 1) / 2),
        (1 + (p ^ 2 : ℚ) / ((t * (p - t) : ℕ) : ℚ) * ((x * (x + 1) : ℕ) : ℚ)) := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  set h := (p - 1) / 2
  have hsplit : Finset.Ico 1 p = Finset.Icc 1 h ∪ Finset.Icc (h + 1) (p - 1) := by
    ext t
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) (p - 1)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rcases Finset.mem_Icc.mp ht1 with ⟨_, _⟩
    rcases Finset.mem_Icc.mp ht2 with ⟨_, _⟩
    omega
  rw [hsplit, Finset.prod_union hdisj]
  have hsym : ∏ t ∈ Finset.Icc (h + 1) (p - 1), ((t + x * p : ℕ) : ℚ) / (t : ℚ) =
      ∏ t ∈ Finset.Icc 1 h, (((p - t) + x * p : ℕ) : ℚ) / ((p - t : ℕ) : ℚ) := by
    refine Finset.prod_nbij (fun t => p - t) ?_ ?_ ?_ ?_
    · intro t ht
      rcases Finset.mem_Icc.mp ht with ⟨_, _⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro t1 ht1 t2 ht2 heq
      dsimp only at heq
      rcases Finset.mem_Icc.mp ht1 with ⟨_, _⟩
      rcases Finset.mem_Icc.mp ht2 with ⟨_, _⟩
      omega
    · intro t ht
      rcases Finset.mem_Icc.mp ht with ⟨_, _⟩
      refine ⟨p - t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp; omega⟩
    · intro t ht
      rcases Finset.mem_Icc.mp ht with ⟨_, _⟩
      have : p - (p - t) = t := by omega
      rw [this]
  rw [hsym, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro t ht
  rcases Finset.mem_Icc.mp ht with ⟨ht1, hth⟩
  have ht_lt : t < p := by omega
  have ht_ne : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpt_ne : ((p - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : ((p - t : ℕ) : ℚ) = (p : ℚ) - (t : ℚ) := Nat.cast_sub (le_of_lt ht_lt)
  push_cast
  rw [hsub]
  have hpt_ne' : (p : ℚ) - (t : ℚ) ≠ 0 := by rwa [← hsub]
  field_simp
  ring

private lemma choose_mul_p_ratio_add {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (c b : ℕ) :
    (Nat.choose ((c + b) * p) (b * p) : ℚ) / (Nat.choose (c + b) b : ℚ) =
      ∏ m ∈ Finset.range b,
        (∏ t ∈ Finset.Icc 1 ((p - 1) / 2),
          (1 + (p ^ 2 : ℚ) / ((t * (p - t) : ℕ) : ℚ) * (((c + m) * (c + m + 1) : ℕ) : ℚ))) /
        (∏ t ∈ Finset.Icc 1 ((p - 1) / 2),
          (1 + (p ^ 2 : ℚ) / ((t * (p - t) : ℕ) : ℚ) * ((m * (m + 1) : ℕ) : ℚ))) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hstep_nat : (b + 1) * Nat.choose (c + (b + 1)) (b + 1) =
        (c + b + 1) * Nat.choose (c + b) b := by
      have h := Nat.add_one_mul_choose_eq (c + b) b
      simpa [Nat.add_assoc, Nat.mul_comm] using h.symm
    have hstep_p : (∏ t ∈ Finset.Ico 1 (p + 1), (b * p + t)) *
        Nat.choose ((c + (b + 1)) * p) ((b + 1) * p) =
        (∏ t ∈ Finset.Ico 1 (p + 1), ((c + b) * p + t)) *
        Nat.choose ((c + b) * p) (b * p) := by
      have hgen : ∀ k : ℕ, (∏ t ∈ Finset.Ico 1 (k + 1), (b * p + t)) *
          Nat.choose ((c + b) * p + k) (b * p + k) =
          (∏ t ∈ Finset.Ico 1 (k + 1), ((c + b) * p + t)) *
          Nat.choose ((c + b) * p) (b * p) := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ k + 1),
            Finset.prod_Ico_succ_top (by omega : 1 ≤ k + 1)]
          have hch : (b * p + k + 1) * Nat.choose ((c + b) * p + k + 1) (b * p + k + 1) =
              ((c + b) * p + k + 1) * Nat.choose ((c + b) * p + k) (b * p + k) := by
            have h := Nat.add_one_mul_choose_eq ((c + b) * p + k) (b * p + k)
            linarith
          calc (∏ t ∈ Finset.Ico 1 (k + 1), (b * p + t)) * (b * p + (k + 1)) *
                Nat.choose ((c + b) * p + (k + 1)) (b * p + (k + 1))
              = (∏ t ∈ Finset.Ico 1 (k + 1), (b * p + t)) *
                ((b * p + k + 1) * Nat.choose ((c + b) * p + k + 1) (b * p + k + 1)) := by
                  simp only [Nat.add_assoc]; ring
            _ = (∏ t ∈ Finset.Ico 1 (k + 1), (b * p + t)) *
                (((c + b) * p + k + 1) * Nat.choose ((c + b) * p + k) (b * p + k)) := by
                  rw [hch]
            _ = ((c + b) * p + (k + 1)) *
                ((∏ t ∈ Finset.Ico 1 (k + 1), (b * p + t)) *
                  Nat.choose ((c + b) * p + k) (b * p + k)) := by ring
            _ = ((c + b) * p + (k + 1)) *
                ((∏ t ∈ Finset.Ico 1 (k + 1), ((c + b) * p + t)) *
                  Nat.choose ((c + b) * p) (b * p)) := by rw [ihk]
            _ = (∏ t ∈ Finset.Ico 1 (k + 1), ((c + b) * p + t)) * ((c + b) * p + (k + 1)) *
                Nat.choose ((c + b) * p) (b * p) := by ring
      have h1 : (c + (b + 1)) * p = (c + b) * p + p := by ring
      have h2 : (b + 1) * p = b * p + p := by ring
      rw [h1, h2]
      exact hgen p
    have hch_pos1 : (Nat.choose (c + b) b : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (Nat.le_add_left b c)))
    have hch_pos2 : (Nat.choose (c + (b + 1)) (b + 1) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (Nat.le_add_left (b + 1) c)))
    have hprod_split : ∀ x : ℕ,
        (∏ t ∈ Finset.Ico 1 (p + 1), ((x * p + t : ℕ) : ℚ)) =
          ((x + 1 : ℕ) : ℚ) * (p : ℚ) * (∏ t ∈ Finset.Ico 1 p, ((t + x * p : ℕ) : ℚ)) := by
      intro x
      rw [Finset.prod_Ico_succ_top hp.pos]
      have hlast : ((x * p + p : ℕ) : ℚ) = ((x + 1 : ℕ) : ℚ) * (p : ℚ) := by push_cast; ring
      rw [hlast]
      have hcomm : ∏ t ∈ Finset.Ico 1 p, ((x * p + t : ℕ) : ℚ) =
          ∏ t ∈ Finset.Ico 1 p, ((t + x * p : ℕ) : ℚ) :=
        Finset.prod_congr rfl fun t _ => by rw [Nat.add_comm]
      rw [hcomm]
      ring
    have hIco_ne : ∀ x : ℕ, (∏ t ∈ Finset.Ico 1 p, ((t + x * p : ℕ) : ℚ)) ≠ 0 := by
      intro x
      rw [Finset.prod_ne_zero_iff]
      intro t ht
      have := (Finset.mem_Ico.mp ht).1
      exact Nat.cast_ne_zero.mpr (by omega)
    have hIco_t_ne : (∏ t ∈ Finset.Ico 1 p, (t : ℚ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro t ht
      have := (Finset.mem_Ico.mp ht).1
      exact Nat.cast_ne_zero.mpr (by omega)
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hb1_ne : ((b + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcb1_ne : ((c + b + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hstep_q : (Nat.choose ((c + (b + 1)) * p) ((b + 1) * p) : ℚ) /
        (Nat.choose (c + (b + 1)) (b + 1) : ℚ) =
        ((Nat.choose ((c + b) * p) (b * p) : ℚ) / (Nat.choose (c + b) b : ℚ)) *
        ((∏ t ∈ Finset.Ico 1 p, ((t + (c + b) * p : ℕ) : ℚ) / (t : ℚ)) /
         (∏ t ∈ Finset.Ico 1 p, ((t + b * p : ℕ) : ℚ) / (t : ℚ))) := by
      have h1 : (∏ t ∈ Finset.Ico 1 (p + 1), ((b * p + t : ℕ) : ℚ)) *
          (Nat.choose ((c + (b + 1)) * p) ((b + 1) * p) : ℚ) =
          (∏ t ∈ Finset.Ico 1 (p + 1), (((c + b) * p + t : ℕ) : ℚ)) *
          (Nat.choose ((c + b) * p) (b * p) : ℚ) := by
        exact_mod_cast hstep_p
      have h2 : ((b + 1 : ℕ) : ℚ) * (Nat.choose (c + (b + 1)) (b + 1) : ℚ) =
          ((c + b + 1 : ℕ) : ℚ) * (Nat.choose (c + b) b : ℚ) := by
        exact_mod_cast hstep_nat
      rw [hprod_split b, hprod_split (c + b)] at h1
      have hmain : (Nat.choose ((c + (b + 1)) * p) ((b + 1) * p) : ℚ) *
          (Nat.choose (c + b) b : ℚ) * (∏ t ∈ Finset.Ico 1 p, ((t + b * p : ℕ) : ℚ)) *
          (((b + 1 : ℕ) : ℚ) * (p : ℚ) * ((c + b + 1 : ℕ) : ℚ)) =
          (Nat.choose ((c + b) * p) (b * p) : ℚ) * (Nat.choose (c + (b + 1)) (b + 1) : ℚ) *
          (∏ t ∈ Finset.Ico 1 p, ((t + (c + b) * p : ℕ) : ℚ)) *
          (((b + 1 : ℕ) : ℚ) * (p : ℚ) * ((c + b + 1 : ℕ) : ℚ)) := by
        calc (Nat.choose ((c + (b + 1)) * p) ((b + 1) * p) : ℚ) *
              (Nat.choose (c + b) b : ℚ) * (∏ t ∈ Finset.Ico 1 p, ((t + b * p : ℕ) : ℚ)) *
              (((b + 1 : ℕ) : ℚ) * (p : ℚ) * ((c + b + 1 : ℕ) : ℚ))
            = (((b + 1 : ℕ) : ℚ) * (p : ℚ) * (∏ t ∈ Finset.Ico 1 p, ((t + b * p : ℕ) : ℚ)) *
                (Nat.choose ((c + (b + 1)) * p) ((b + 1) * p) : ℚ)) *
              (((c + b + 1 : ℕ) : ℚ) * (Nat.choose (c + b) b : ℚ)) := by ring
          _ = (((c + b + 1 : ℕ) : ℚ) * (p : ℚ) * (∏ t ∈ Finset.Ico 1 p, ((t + (c + b) * p : ℕ) : ℚ)) *
                (Nat.choose ((c + b) * p) (b * p) : ℚ)) *
              (((b + 1 : ℕ) : ℚ) * (Nat.choose (c + (b + 1)) (b + 1) : ℚ)) := by rw [h1, ← h2]
          _ = (Nat.choose ((c + b) * p) (b * p) : ℚ) * (Nat.choose (c + (b + 1)) (b + 1) : ℚ) *
              (∏ t ∈ Finset.Ico 1 p, ((t + (c + b) * p : ℕ) : ℚ)) *
              (((b + 1 : ℕ) : ℚ) * (p : ℚ) * ((c + b + 1 : ℕ) : ℚ)) := by ring
      have hcancel : ((b + 1 : ℕ) : ℚ) * (p : ℚ) * ((c + b + 1 : ℕ) : ℚ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hb1_ne hp_ne) hcb1_ne
      have hmain' : (Nat.choose ((c + (b + 1)) * p) ((b + 1) * p) : ℚ) *
          (Nat.choose (c + b) b : ℚ) * (∏ t ∈ Finset.Ico 1 p, ((t + b * p : ℕ) : ℚ)) =
          (Nat.choose ((c + b) * p) (b * p) : ℚ) * (Nat.choose (c + (b + 1)) (b + 1) : ℚ) *
          (∏ t ∈ Finset.Ico 1 p, ((t + (c + b) * p : ℕ) : ℚ)) :=
        mul_right_cancel₀ hcancel hmain
      simp only [Finset.prod_div_distrib]
      have hden1 := hIco_ne b
      have hden2 := hIco_ne (c + b)
      have hdiv_cancel : ((∏ t ∈ Finset.Ico 1 p, ((t + (c + b) * p : ℕ) : ℚ)) /
            ∏ t ∈ Finset.Ico 1 p, (t : ℚ)) /
          ((∏ t ∈ Finset.Ico 1 p, ((t + b * p : ℕ) : ℚ)) /
            ∏ t ∈ Finset.Ico 1 p, (t : ℚ)) =
          (∏ t ∈ Finset.Ico 1 p, ((t + (c + b) * p : ℕ) : ℚ)) /
          (∏ t ∈ Finset.Ico 1 p, ((t + b * p : ℕ) : ℚ)) :=
        div_div_div_cancel_right₀ hIco_t_ne _ _
      rw [hdiv_cancel]
      field_simp
      linarith
    rw [hstep_q, ih, Finset.prod_range_succ, prod_Ico_pair hp hp3 (c + b),
      prod_Ico_pair hp hp3 b]

private lemma legendre_sum_bound {p : ℕ} (hp : p.Prime) (n b : ℕ) :
    (p - 1) * (∑ i ∈ Finset.Ico 1 (b + 1), n / p ^ i) + n / p ^ b ≤ n := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ b + 1), Nat.mul_add]
    have hdiv : p * (n / p ^ (b + 1)) ≤ n / p ^ b := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      exact Nat.mul_div_le (n / p ^ b) p
    have hadd : (p - 1) * (n / p ^ (b + 1)) + n / p ^ (b + 1) = p * (n / p ^ (b + 1)) := by
      cases p with
      | zero => exact absurd hp.ne_zero (by simp)
      | succ p => simp [Nat.succ_mul]
    omega

private lemma legendre_bound {p n : ℕ} (hp : p.Prime) :
    (p - 1) * padicValNat p n.factorial ≤ n := by
  have : Fact p.Prime := ⟨hp⟩
  have hlt : Nat.log p n < n + 1 := Nat.lt_succ_of_le (Nat.log_le_self p n)
  rw [padicValNat_factorial hlt]
  exact le_trans (Nat.le_add_right _ _) (legendre_sum_bound hp n n)

private lemma kazandzidis_exponent_bound {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 2 ≤ k) :
    epsP p + padicValNat p k + padicValNat p (2 * k + 1).factorial ≤ 2 * k := by
  have : Fact p.Prime := ⟨hp⟩
  have hleg := legendre_bound (n := 2 * k + 1) hp
  by_cases hp3eq : p = 3
  · subst hp3eq
    simp only [epsP, ite_true]
    have hfac : padicValNat 3 (2 * k + 1).factorial ≤ k := by omega
    have hvk : padicValNat 3 k ≤ k - 2 := by
      set t := padicValNat 3 k
      by_cases ht : t = 0
      · omega
      · have hpow : 3 ^ t ≤ k := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
        have h3t := three_pow_ge_add_two t (by omega)
        omega
    omega
  · have hp5 : 5 ≤ p := by
      have hp4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
      omega
    simp only [epsP, if_neg hp3eq]
    have hleg4 : 4 * padicValNat p (2 * k + 1).factorial ≤ 2 * k + 1 :=
      le_trans (Nat.mul_le_mul_right _ (by omega : 4 ≤ p - 1)) hleg
    by_cases hk2 : k = 2
    · subst hk2
      have hvk : padicValNat p 2 = 0 :=
        padicValNat.eq_zero_of_not_dvd (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega))
      omega
    · have hk3 : 3 ≤ k := by omega
      have hvk : 2 * padicValNat p k ≤ k := by
        set t := padicValNat p k
        have hpow : 5 ^ t ≤ k :=
          le_trans (Nat.pow_le_pow_left hp5 t) (Nat.le_of_dvd (by omega) pow_padicValNat_dvd)
        have h5t := five_pow_ge_two_mul t
        omega
      omega

private lemma psi_shift_eq (k b c : ℕ) :
    (∑ m ∈ Finset.range b, ((c + m) * (c + m + 1)) ^ k) + psi k c = psi k (b + c) := by
  induction b with
  | zero => simp [psi]
  | succ b ih =>
    rw [Finset.sum_range_succ, Nat.succ_add]
    have hpsi : psi k (b + c + 1) = psi k (b + c) + ((b + c) * (b + c + 1)) ^ k := by
      unfold psi
      exact Finset.sum_range_succ _ (b + c)
    rw [hpsi, Nat.add_comm c b]
    linarith

private lemma kazandzidis {p a b : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (_hb : 0 < b) (hba : b < a) :
    padicValNat p (Nat.choose (a * p) (b * p)) = padicValNat p (Nat.choose a b) ∧
    ((p ^ (epsP p + padicValNat p a + padicValNat p b + padicValNat p (a - b) +
        padicValNat p (Nat.choose a b)) : ℕ) : ℤ) ∣
      (Nat.choose (a * p) (b * p) : ℤ) - (Nat.choose a b : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  set c := a - b
  have hc : 0 < c := by omega
  have ha : a = c + b := (Nat.sub_add_cancel (le_of_lt hba)).symm
  set h := (p - 1) / 2
  set K := epsP p + padicValNat p a + padicValNat p b + padicValNat p c
  set f : ℕ → ℕ → ℚ := fun x t => (p ^ 2 : ℚ) / ((t * (p - t) : ℕ) : ℚ) * ((x * (x + 1) : ℕ) : ℚ)
  have hf2 : ∀ x : ℕ, ∀ t ∈ Finset.Icc 1 h, IsPDvdZ p 2 (f x t) := by
    intro x t ht
    rcases Finset.mem_Icc.mp ht with ⟨ht1, hth⟩
    have ht_lt : t < p := by omega
    have hndvd : ¬ p ∣ (t * (p - t)) := by
      intro hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
      · exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)
    have hnum : IsPDvdZ p 2 ((p ^ 2 : ℚ) * ((x * (x + 1) : ℕ) : ℚ)) := by
      have h1 : IsPDvdZ p 2 ((p ^ 2 : ℕ) : ℚ) := isPDvdZ_natCast hp (p ^ 2) dvd_rfl
      have h2 := isPDvdZ_natCast_zero hp (x * (x + 1))
      simpa using isPDvdZ_mul hp h1 h2
    have hdiv := isPDvdZ_div_coprime_nat hp hndvd hnum
    have hrew : ((p ^ 2 : ℚ) * ((x * (x + 1) : ℕ) : ℚ)) / ((t * (p - t) : ℕ) : ℚ) = f x t := by
      dsimp [f]; ring
    rwa [hrew] at hdiv
  set g : ℕ → ℚ := fun m =>
    (∏ t ∈ Finset.Icc 1 h, (1 + f (c + m) t)) / (∏ t ∈ Finset.Icc 1 h, (1 + f m t)) - 1
  have hg : ∀ m ∈ Finset.range b, IsPDvdZ p 2 (g m) ∧
      IsPDvdZ p K (truncLog K (g m) -
        (∑ t ∈ Finset.Icc 1 h, truncLog K (f (c + m) t) - ∑ t ∈ Finset.Icc 1 h, truncLog K (f m t))) := by
    intro m _
    rcases isPDvdZ_truncLog_prod (K := K) hp (Finset.Icc 1 h) (f (c + m)) (hf2 (c + m)) with ⟨hu2, hlogu⟩
    rcases isPDvdZ_truncLog_prod (K := K) hp (Finset.Icc 1 h) (f m) (hf2 m) with ⟨hv2, hlogv⟩
    rcases isPDvdZ_truncLog_div (K := K) hp hu2 hv2 with ⟨hdiv2, hlogdiv⟩
    have h1u : 1 + ((∏ t ∈ Finset.Icc 1 h, (1 + f (c + m) t)) - 1) =
        ∏ t ∈ Finset.Icc 1 h, (1 + f (c + m) t) := by ring
    have h1v : 1 + ((∏ t ∈ Finset.Icc 1 h, (1 + f m t)) - 1) =
        ∏ t ∈ Finset.Icc 1 h, (1 + f m t) := by ring
    rw [h1u, h1v] at hdiv2 hlogdiv
    refine ⟨hdiv2, ?_⟩
    have hrew : truncLog K (g m) -
        (∑ t ∈ Finset.Icc 1 h, truncLog K (f (c + m) t) - ∑ t ∈ Finset.Icc 1 h, truncLog K (f m t)) =
        (truncLog K (g m) - (truncLog K ((∏ t ∈ Finset.Icc 1 h, (1 + f (c + m) t)) - 1) -
          truncLog K ((∏ t ∈ Finset.Icc 1 h, (1 + f m t)) - 1))) +
        ((truncLog K ((∏ t ∈ Finset.Icc 1 h, (1 + f (c + m) t)) - 1) -
          ∑ t ∈ Finset.Icc 1 h, truncLog K (f (c + m) t)) -
        (truncLog K ((∏ t ∈ Finset.Icc 1 h, (1 + f m t)) - 1) -
          ∑ t ∈ Finset.Icc 1 h, truncLog K (f m t))) := by
      dsimp [g]; ring
    rw [hrew]
    exact isPDvdZ_add hp hlogdiv (isPDvdZ_sub hp hlogu hlogv)
  set R : ℚ := (Nat.choose (a * p) (b * p) : ℚ) / (Nat.choose a b : ℚ)
  have hR_eq : R = ∏ m ∈ Finset.range b, (1 + g m) := by
    dsimp [R, g, f]
    rw [ha, choose_mul_p_ratio_add hp hp3 c b]
    refine Finset.prod_congr rfl ?_
    intro m _
    ring
  rcases isPDvdZ_truncLog_prod (K := K) hp (Finset.range b) g (fun m hm => (hg m hm).1) with ⟨hR2, hlogR⟩
  rw [← hR_eq] at hR2 hlogR
  -- First conclusion: padicValNat p C(ap,bp) = padicValNat p C(a,b)
  have hval_eq : padicValNat p (Nat.choose (a * p) (b * p)) = padicValNat p (Nat.choose a b) := by
    rcases hR2 with ⟨N, D, hD, hN, hRm1⟩
    have hpN : (p : ℤ) ∣ N := dvd_trans (Int.ofNat_dvd.mpr (dvd_pow_self p (by omega : 2 ≠ 0))) hN
    have hDN : ¬ (p : ℤ) ∣ (D + N) := fun h => hD ((dvd_add_left hpN).mp h)
    have hD_ne : (D : ℚ) ≠ 0 := rat_ne_zero_of_not_dvd hD
    have hch_ne : (Nat.choose a b : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (le_of_lt hba)))
    have hR1 : R = ((D + N : ℤ) : ℚ) / (D : ℚ) := by
      have : R = 1 + (R - 1) := by ring
      rw [this, hRm1]
      push_cast
      field_simp
    have hq_eq : (Nat.choose (a * p) (b * p) : ℚ) * (D : ℚ) =
        (Nat.choose a b : ℚ) * ((D + N : ℤ) : ℚ) := by
      have h1 : (Nat.choose (a * p) (b * p) : ℚ) / (Nat.choose a b : ℚ) =
          ((D + N : ℤ) : ℚ) / (D : ℚ) := hR1
      exact ((div_eq_div_iff hch_ne hD_ne).mp h1).trans (mul_comm _ _)
    have hz_eq : (Nat.choose (a * p) (b * p) : ℤ) * D = (Nat.choose a b : ℤ) * (D + N) := by
      exact_mod_cast hq_eq
    have hnat_eq : Nat.choose (a * p) (b * p) * D.natAbs =
        Nat.choose a b * (D + N).natAbs := by
      have := congr_arg Int.natAbs hz_eq
      simpa [Int.natAbs_mul] using this
    have hch1_ne : Nat.choose (a * p) (b * p) ≠ 0 :=
      Nat.ne_of_gt (Nat.choose_pos (Nat.mul_le_mul_right p (le_of_lt hba)))
    have hch2_ne : Nat.choose a b ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (le_of_lt hba))
    have hD_abs_ndvd : ¬ p ∣ D.natAbs := fun h => hD (Int.natCast_dvd.mpr h)
    have hDN_abs_ndvd : ¬ p ∣ (D + N).natAbs := fun h => hDN (Int.natCast_dvd.mpr h)
    have hD_abs_ne : D.natAbs ≠ 0 := fun h => hD_abs_ndvd (h ▸ dvd_zero p)
    have hDN_abs_ne : (D + N).natAbs ≠ 0 := fun h => hDN_abs_ndvd (h ▸ dvd_zero p)
    have hv := congr_arg (padicValNat p) hnat_eq
    rw [padicValNat.mul hch1_ne hD_abs_ne, padicValNat.mul hch2_ne hDN_abs_ne,
      padicValNat.eq_zero_of_not_dvd hD_abs_ndvd,
      padicValNat.eq_zero_of_not_dvd hDN_abs_ndvd, add_zero, add_zero] at hv
    exact hv
  -- Second conclusion: prove IsPDvdZ p K (truncLog K (R - 1))
  have hsum_diff : IsPDvdZ p K (∑ m ∈ Finset.range b,
      (∑ t ∈ Finset.Icc 1 h, truncLog K (f (c + m) t) -
       ∑ t ∈ Finset.Icc 1 h, truncLog K (f m t))) := by
    have hswap : (∑ m ∈ Finset.range b,
        (∑ t ∈ Finset.Icc 1 h, truncLog K (f (c + m) t) -
         ∑ t ∈ Finset.Icc 1 h, truncLog K (f m t))) =
        ∑ k ∈ Finset.Icc 1 K,
          ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * ((p ^ (2 * k) : ℕ) : ℚ) *
          (∑ t ∈ Finset.Icc 1 h, (((t * (p - t) : ℕ) : ℚ)⁻¹) ^ k) *
          (((psi k (b + c) : ℤ) - (psi k b : ℤ) - (psi k c : ℤ) : ℤ) : ℚ) := by
      have hterm : ∀ m : ℕ,
          (∑ t ∈ Finset.Icc 1 h, truncLog K (f (c + m) t) -
           ∑ t ∈ Finset.Icc 1 h, truncLog K (f m t)) =
          ∑ k ∈ Finset.Icc 1 K,
            ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * ((p ^ (2 * k) : ℕ) : ℚ) *
            (∑ t ∈ Finset.Icc 1 h, (((t * (p - t) : ℕ) : ℚ)⁻¹) ^ k) *
            ((((c + m) * (c + m + 1)) ^ k : ℕ) - ((m * (m + 1)) ^ k : ℕ) : ℚ) := by
        intro m
        rw [← Finset.sum_sub_distrib]
        simp only [truncLog]
        simp_rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro t _
        dsimp [f]
        have hp2k : ((p ^ (2 * k) : ℕ) : ℚ) = ((p ^ 2 : ℚ)) ^ k := by
          rw [pow_mul]; push_cast; ring
        rw [hp2k]
        push_cast
        simp only [div_eq_mul_inv, mul_pow]
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_sub_distrib]
      have hsh : (∑ m ∈ Finset.range b, ((((c + m) * (c + m + 1)) ^ k : ℕ) : ℚ)) =
          (psi k (b + c) : ℚ) - (psi k c : ℚ) := by
        have h1 : (∑ m ∈ Finset.range b, ((c + m) * (c + m + 1)) ^ k) + psi k c = psi k (b + c) :=
          psi_shift_eq k b c
        have h2 : (∑ m ∈ Finset.range b, ((((c + m) * (c + m + 1)) ^ k : ℕ) : ℚ)) + (psi k c : ℚ) =
            (psi k (b + c) : ℚ) := by exact_mod_cast h1
        linarith
      have hpsib : (∑ m ∈ Finset.range b, (((m * (m + 1)) ^ k : ℕ) : ℚ)) = (psi k b : ℚ) := by
        dsimp [psi]; push_cast; rfl
      rw [hsh, hpsib]
      push_cast
      ring
    rw [hswap]
    refine isPDvdZ_sum hp _ _ ?_
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hCk0 : IsPDvdZ p 0 (∑ t ∈ Finset.Icc 1 h, (((t * (p - t) : ℕ) : ℚ)⁻¹) ^ k) := by
      refine isPDvdZ_sum hp _ _ ?_
      intro t ht
      rcases Finset.mem_Icc.mp ht with ⟨ht1, hth⟩
      have hndvd : ¬ p ∣ (t * (p - t)) := by
        intro hdvd
        rcases hp.dvd_mul.mp hdvd with h1 | h2
        · exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
        · exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)
      have h1 : IsPDvdZ p 0 (((t * (p - t) : ℕ) : ℚ)⁻¹) := by
        have := isPDvdZ_div_coprime_nat hp hndvd (isPDvdZ_natCast_zero hp 1)
        simpa using this
      simpa using isPDvdZ_pow hp h1 k
    have habc_dvd : p ^ (padicValNat p a + padicValNat p b + padicValNat p c) ∣ a * b * c := by
      have ha1 : p ^ padicValNat p a ∣ a := pow_padicValNat_dvd
      have hb1 : p ^ padicValNat p b ∣ b := pow_padicValNat_dvd
      have hc1 : p ^ padicValNat p c ∣ c := pow_padicValNat_dvd
      rw [pow_add, pow_add]
      exact mul_dvd_mul (mul_dvd_mul ha1 hb1) hc1
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      rw [psi_one_diff b c]
      have habc_eq : (b + c) * b * c = a * b * c := by rw [ha, Nat.add_comm]
      rw [habc_eq]
      simp only [Nat.sub_self, pow_zero, Nat.cast_one, div_one, one_mul, Nat.mul_one, pow_one]
      have hp2 : IsPDvdZ p 2 ((p ^ 2 : ℕ) : ℚ) := isPDvdZ_natCast hp (p ^ 2) dvd_rfl
      have habc_p : IsPDvdZ p (padicValNat p a + padicValNat p b + padicValNat p c)
          (((a * b * c : ℕ) : ℤ) : ℚ) := by
        simpa using isPDvdZ_natCast hp (a * b * c) habc_dvd
      by_cases hp3eq : p = 3
      · have hKeq : 2 + 0 + (padicValNat p a + padicValNat p b + padicValNat p c) = K := by
          dsimp [K, epsP]; rw [if_pos hp3eq]; omega
        have hmul := isPDvdZ_mul hp (isPDvdZ_mul hp hp2 hCk0) habc_p
        simpa [hKeq] using hmul
      · have hp5 : 5 ≤ p := by
          have hp4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
          omega
        have hC1 := isPDvdZ_one_C1 hp hp5
        have hKeq : 2 + 1 + (padicValNat p a + padicValNat p b + padicValNat p c) = K := by
          dsimp [K, epsP]; rw [if_neg hp3eq]; omega
        have hmul := isPDvdZ_mul hp (isPDvdZ_mul hp hp2 hC1) habc_p
        simpa [hKeq] using hmul
    · have hk2 : 2 ≤ k := by omega
      have hpsi_dvd : (((a * b * c : ℕ) : ℤ)) ∣
          ((2 * k + 1).factorial : ℤ) * ((psi k (b + c) : ℤ) - (psi k b : ℤ) - (psi k c : ℤ)) := by
        have h1 := dvd_factorial_psi k b c hk1
        have habc_eq : (b + c) * b * c = a * b * c := by rw [ha, Nat.add_comm]
        rwa [habc_eq] at h1
      have hfac_psi : IsPDvdZ p (padicValNat p a + padicValNat p b + padicValNat p c)
          ((((2 * k + 1).factorial : ℤ) * ((psi k (b + c) : ℤ) - (psi k b : ℤ) - (psi k c : ℤ)) : ℤ) : ℚ) :=
        isPDvdZ_intCast hp _ (dvd_trans (Int.ofNat_dvd.mpr habc_dvd) hpsi_dvd)
      have hnum : IsPDvdZ p (2 * k + (padicValNat p a + padicValNat p b + padicValNat p c))
          (((-1 : ℚ) ^ (k - 1)) * ((p ^ (2 * k) : ℕ) : ℚ) *
            (∑ t ∈ Finset.Icc 1 h, (((t * (p - t) : ℕ) : ℚ)⁻¹) ^ k) *
            ((((2 * k + 1).factorial : ℤ) * ((psi k (b + c) : ℤ) - (psi k b : ℤ) - (psi k c : ℤ)) : ℤ) : ℚ)) := by
        have h1 := isPDvdZ_mul hp (isPDvdZ_neg_one_pow hp (k - 1)) (isPDvdZ_natCast hp (p ^ (2 * k)) dvd_rfl)
        have h2 := isPDvdZ_mul hp h1 hCk0
        have h3 := isPDvdZ_mul hp h2 hfac_psi
        simpa [Nat.zero_add, Nat.add_zero] using h3
      have hkd_ne : k * (2 * k + 1).factorial ≠ 0 :=
        mul_ne_zero (by omega) (Nat.factorial_ne_zero _)
      have hval_kd : padicValNat p (k * (2 * k + 1).factorial) =
          padicValNat p k + padicValNat p (2 * k + 1).factorial :=
        padicValNat.mul (by omega) (Nat.factorial_ne_zero _)
      have hle : K + padicValNat p (k * (2 * k + 1).factorial) ≤
          2 * k + (padicValNat p a + padicValNat p b + padicValNat p c) := by
        rw [hval_kd]
        have hkb := kazandzidis_exponent_bound hp hp3 hk2
        dsimp [K]
        omega
      have hdiv := isPDvdZ_div_nat hp hkd_ne (isPDvdZ_mono hle hnum)
      have hfac_ne : ((2 * k + 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hrew : ((-1 : ℚ) ^ (k - 1) * ((p ^ (2 * k) : ℕ) : ℚ) *
            (∑ t ∈ Finset.Icc 1 h, (((t * (p - t) : ℕ) : ℚ)⁻¹) ^ k) *
            ((((2 * k + 1).factorial : ℤ) *
              ((psi k (b + c) : ℤ) - (psi k b : ℤ) - (psi k c : ℤ)) : ℤ) : ℚ)) /
            ((k * (2 * k + 1).factorial : ℕ) : ℚ) =
          ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * ((p ^ (2 * k) : ℕ) : ℚ) *
            (∑ t ∈ Finset.Icc 1 h, (((t * (p - t) : ℕ) : ℚ)⁻¹) ^ k) *
            (((psi k (b + c) : ℤ) - (psi k b : ℤ) - (psi k c : ℤ) : ℤ) : ℚ) := by
        push_cast
        field_simp
      rwa [hrew] at hdiv
  have hlogR_K : IsPDvdZ p K (truncLog K (R - 1)) := by
    have hsum_g : IsPDvdZ p K (∑ m ∈ Finset.range b, truncLog K (g m) -
        ∑ m ∈ Finset.range b, (∑ t ∈ Finset.Icc 1 h, truncLog K (f (c + m) t) -
          ∑ t ∈ Finset.Icc 1 h, truncLog K (f m t))) := by
      rw [← Finset.sum_sub_distrib]
      exact isPDvdZ_sum hp _ _ fun m hm => (hg m hm).2
    have hrew : truncLog K (R - 1) =
        (truncLog K (R - 1) - ∑ m ∈ Finset.range b, truncLog K (g m)) +
        ((∑ m ∈ Finset.range b, truncLog K (g m) -
          ∑ m ∈ Finset.range b, (∑ t ∈ Finset.Icc 1 h, truncLog K (f (c + m) t) -
            ∑ t ∈ Finset.Icc 1 h, truncLog K (f m t))) +
        ∑ m ∈ Finset.range b, (∑ t ∈ Finset.Icc 1 h, truncLog K (f (c + m) t) -
          ∑ t ∈ Finset.Icc 1 h, truncLog K (f m t))) := by ring
    rw [hrew]
    exact isPDvdZ_add hp hlogR (isPDvdZ_add hp hsum_g hsum_diff)
  have hRm1_K : IsPDvdZ p K (R - 1) := isPDvdZ_of_truncLog hp hp3 hR2 hlogR_K
  have hch_p : IsPDvdZ p (padicValNat p (Nat.choose a b)) (Nat.choose a b : ℚ) :=
    isPDvdZ_natCast hp (Nat.choose a b) pow_padicValNat_dvd
  have hprod_K : IsPDvdZ p (K + padicValNat p (Nat.choose a b)) ((R - 1) * (Nat.choose a b : ℚ)) :=
    isPDvdZ_mul hp hRm1_K hch_p
  have hch_ne : (Nat.choose a b : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (le_of_lt hba)))
  have hprod_eq : (R - 1) * (Nat.choose a b : ℚ) =
      (((Nat.choose (a * p) (b * p) : ℤ) - (Nat.choose a b : ℤ)) : ℚ) := by
    dsimp [R]
    push_cast
    field_simp
  rw [hprod_eq] at hprod_K
  exact ⟨hval_eq, isPDvdZ_dvd_int hp (by push_cast; exact hprod_K)⟩


private lemma padicValNat_choose_ge_sub {p n k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    padicValNat p n - padicValNat p k ≤ padicValNat p (Nat.choose n k) := by
  have : Fact p.Prime := ⟨hp⟩
  have hn1 : 1 ≤ n := by omega
  have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  have h1 : n - 1 + 1 = n := by omega
  have h2 : k - 1 + 1 = k := by omega
  rw [h1, h2] at h
  have hch1 : Nat.choose (n - 1) (k - 1) ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hch2 : Nat.choose n k ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hkn)
  have hv := congr_arg (padicValNat p) h
  rw [padicValNat.mul (by omega) hch1, padicValNat.mul hch2 (by omega)] at hv
  omega


/-! ### Section 6: Polynomial Identity for A363990 -/

private def PolyEqMod (N : ℕ) (P Q : ℚ[X]) : Prop :=
  ∀ k ≤ N, P.coeff k = Q.coeff k

private lemma polyEqMod_refl (N : ℕ) (P : ℚ[X]) : PolyEqMod N P P :=
  fun _ _ => rfl

private lemma polyEqMod_symm {N : ℕ} {P Q : ℚ[X]} (h : PolyEqMod N P Q) : PolyEqMod N Q P :=
  fun k hk => (h k hk).symm

private lemma polyEqMod_trans {N : ℕ} {P Q R : ℚ[X]}
    (h1 : PolyEqMod N P Q) (h2 : PolyEqMod N Q R) : PolyEqMod N P R :=
  fun k hk => (h1 k hk).trans (h2 k hk)

private lemma polyEqMod_mono {N1 N2 : ℕ} {P Q : ℚ[X]} (hle : N1 ≤ N2)
    (h : PolyEqMod N2 P Q) : PolyEqMod N1 P Q :=
  fun k hk => h k (le_trans hk hle)

private lemma polyEqMod_add {N : ℕ} {P1 P2 Q1 Q2 : ℚ[X]}
    (h1 : PolyEqMod N P1 Q1) (h2 : PolyEqMod N P2 Q2) :
    PolyEqMod N (P1 + P2) (Q1 + Q2) := by
  intro k hk
  simp only [coeff_add, h1 k hk, h2 k hk]

private lemma polyEqMod_sub {N : ℕ} {P1 P2 Q1 Q2 : ℚ[X]}
    (h1 : PolyEqMod N P1 Q1) (h2 : PolyEqMod N P2 Q2) :
    PolyEqMod N (P1 - P2) (Q1 - Q2) := by
  intro k hk
  simp only [coeff_sub, h1 k hk, h2 k hk]

private lemma polyEqMod_mul {N : ℕ} {P1 P2 Q1 Q2 : ℚ[X]}
    (h1 : PolyEqMod N P1 Q1) (h2 : PolyEqMod N P2 Q2) :
    PolyEqMod N (P1 * P2) (Q1 * Q2) := by
  intro k hk
  rw [coeff_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl ?_
  intro x hx
  have hxk : x ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
  rw [h1 x (by omega), h2 (k - x) (by omega)]

private lemma polyEqMod_pow {N : ℕ} {P Q : ℚ[X]} (h : PolyEqMod N P Q) (m : ℕ) :
    PolyEqMod N (P ^ m) (Q ^ m) := by
  induction m with
  | zero => exact polyEqMod_refl N 1
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact polyEqMod_mul ih h

private lemma polyEqMod_sum {ι : Type*} {N : ℕ} (s : Finset ι) (f g : ι → ℚ[X])
    (h : ∀ i ∈ s, PolyEqMod N (f i) (g i)) :
    PolyEqMod N (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro k hk
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl ?_
  intro i hi
  exact h i hi k hk

private lemma polyEqMod_cancel_unit {N : ℕ} {U P Q : ℚ[X]} (hU : U.coeff 0 ≠ 0)
    (h : PolyEqMod N (U * P) (U * Q)) : PolyEqMod N P Q := by
  set U' : ℚ[X] := C (U.coeff 0)⁻¹ * U
  have hU' : U'.coeff 0 = 1 := by
    dsimp [U']
    rw [coeff_C_mul, inv_mul_cancel₀ hU]
  have hdiff : ∀ k < N + 1, (U' * (P - Q)).coeff k = 0 := by
    intro k hk
    dsimp [U']
    rw [mul_assoc, coeff_C_mul, mul_sub, coeff_sub, h k (Nat.lt_succ_iff.mp hk), sub_self, mul_zero]
  have hzero := coeff_eq_zero_of_mul_unit_coeff_zero hU' hdiff
  intro k hk
  have := hzero k (Nat.lt_succ_of_le hk)
  rw [coeff_sub] at this
  linarith

private lemma coeff_X_mul_nat (P : ℚ[X]) (k : ℕ) :
    (X * P).coeff k = if k = 0 then 0 else P.coeff (k - 1) := by
  cases k with
  | zero => simp
  | succ k => simp [coeff_X_mul]

private lemma coeff_pow_eq_zero_of_lt {u : ℚ[X]} (hu0 : u.coeff 0 = 0) {e k : ℕ} (hk : k < e) :
    (u ^ e).coeff k = 0 := by
  have hX : X ∣ u := Polynomial.X_dvd_iff.mpr hu0
  rcases hX with ⟨v, rfl⟩
  rw [mul_pow, coeff_X_pow_mul']
  simp [not_le.mpr hk]

private lemma coeff_comp_of_coeff_zero {P u : ℚ[X]} (hu0 : u.coeff 0 = 0) {k N : ℕ} (hk : k ≤ N) :
    (P.comp u).coeff k = ∑ e ∈ Finset.range (N + 1), P.coeff e * (u ^ e).coeff k := by
  set M := max (P.natDegree + 1) (N + 1)
  have hP : P = ∑ e ∈ Finset.range M, C (P.coeff e) * X ^ e := by
    have h1 := Polynomial.as_sum_range' P M (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
    simpa only [Polynomial.C_mul_X_pow_eq_monomial] using h1
  conv_lhs => rw [hP]
  rw [Polynomial.sum_comp]
  simp_rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [coeff_C_mul]
  symm
  refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) ?_
  intro e _ he
  have hlt : k < e := by
    have : N + 1 ≤ e := by
      rw [Finset.mem_range] at he
      omega
    omega
  rw [coeff_pow_eq_zero_of_lt hu0 hlt, mul_zero]

private lemma polyEqMod_comp {N : ℕ} {P Q u : ℚ[X]} (hu0 : u.coeff 0 = 0)
    (h : PolyEqMod N P Q) : PolyEqMod N (P.comp u) (Q.comp u) := by
  intro k hk
  rw [coeff_comp_of_coeff_zero hu0 hk, coeff_comp_of_coeff_zero hu0 hk]
  refine Finset.sum_congr rfl ?_
  intro e he
  rw [h e (Nat.lt_succ_iff.mp (Finset.mem_range.mp he))]

private lemma polyEqMod_eq_one_of_sq {N : ℕ} {P : ℚ[X]} (hP0 : P.coeff 0 = 1)
    (hsq : PolyEqMod N (P ^ 2) 1) : PolyEqMod N P 1 := by
  have hU : (P + 1).coeff 0 ≠ 0 := by
    simp [coeff_add, hP0]
  refine polyEqMod_cancel_unit hU ?_
  have hmul : (P + 1) * P = P ^ 2 + P := by ring
  have h1 : (P + 1) * 1 = P + 1 := by ring
  rw [hmul, h1]
  have hsub : PolyEqMod N (P ^ 2 + P) (1 + P) := polyEqMod_add hsq (polyEqMod_refl N P)
  have hcomm : (1 : ℚ[X]) + P = P + 1 := add_comm 1 P
  rwa [hcomm] at hsub

private lemma polyEqMod_of_deriv_eq {N : ℕ} {P Q : ℚ[X]}
    (h0 : P.coeff 0 = Q.coeff 0)
    (hd : ∀ k < N, P.derivative.coeff k = Q.derivative.coeff k) :
    PolyEqMod N P Q := by
  intro k hk
  cases k with
  | zero => exact h0
  | succ k =>
    have hdk := hd k (by omega)
    rw [coeff_derivative, coeff_derivative] at hdk
    have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
    exact mul_right_cancel₀ hne hdk

private noncomputable def invOneSubPowSucc (m N : ℕ) : ℚ[X] :=
  ∑ b ∈ Finset.range (N + 1), C (((m + b).choose b : ℕ) : ℚ) * X ^ b

private noncomputable def invOneAddPowSucc (m N : ℕ) : ℚ[X] :=
  ∑ b ∈ Finset.range (N + 1), C ((-1 : ℚ) ^ b * (((m + b).choose b : ℕ) : ℚ)) * X ^ b

private lemma coeff_invOneSubPowSucc (m N k : ℕ) (hk : k ≤ N) :
    (invOneSubPowSucc m N).coeff k = (((m + k).choose k : ℕ) : ℚ) := by
  unfold invOneSubPowSucc
  rw [Polynomial.finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range (N + 1)) k]
  simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hk)]

private lemma coeff_invOneAddPowSucc (m N k : ℕ) (hk : k ≤ N) :
    (invOneAddPowSucc m N).coeff k = (-1 : ℚ) ^ k * (((m + k).choose k : ℕ) : ℚ) := by
  unfold invOneAddPowSucc
  rw [Polynomial.finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range (N + 1)) k]
  simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hk)]

private lemma one_sub_X_mul_invOneSubPowSucc_zero (N : ℕ) :
    PolyEqMod N ((1 - X : ℚ[X]) * invOneSubPowSucc 0 N) 1 := by
  intro k hk
  rw [sub_mul, one_mul, coeff_sub, coeff_X_mul_nat]
  cases k with
  | zero =>
    simp [coeff_invOneSubPowSucc 0 N 0 (Nat.zero_le N)]
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [coeff_invOneSubPowSucc 0 N (k + 1) hk, coeff_invOneSubPowSucc 0 N k (by omega)]
    simp [Nat.choose_self, Polynomial.coeff_one]

private lemma one_sub_X_mul_invOneSubPowSucc_succ (m N : ℕ) :
    PolyEqMod N ((1 - X : ℚ[X]) * invOneSubPowSucc (m + 1) N) (invOneSubPowSucc m N) := by
  intro k hk
  rw [sub_mul, one_mul, coeff_sub, coeff_X_mul_nat]
  cases k with
  | zero =>
    simp [coeff_invOneSubPowSucc _ N 0 (Nat.zero_le N)]
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [coeff_invOneSubPowSucc (m + 1) N (k + 1) hk,
        coeff_invOneSubPowSucc (m + 1) N k (by omega),
        coeff_invOneSubPowSucc m N (k + 1) hk]
    have hp : (m + 1 + (k + 1)).choose (k + 1) = (m + 1 + k).choose k + (m + 1 + k).choose (k + 1) := by
      have heq : m + 1 + (k + 1) = (m + 1 + k) + 1 := by omega
      rw [heq, Nat.choose_succ_succ]
    have heq2 : m + 1 + k = m + (k + 1) := by omega
    rw [heq2] at hp
    have hpQ : (((m + 1 + (k + 1)).choose (k + 1) : ℕ) : ℚ) =
        (((m + (k + 1)).choose k : ℕ) : ℚ) + (((m + (k + 1)).choose (k + 1) : ℕ) : ℚ) := by
      exact_mod_cast hp
    rw [heq2]
    linarith

private lemma one_sub_X_pow_mul_invOneSubPowSucc (m N : ℕ) :
    PolyEqMod N ((1 - X : ℚ[X]) ^ (m + 1) * invOneSubPowSucc m N) 1 := by
  induction m with
  | zero => simpa using one_sub_X_mul_invOneSubPowSucc_zero N
  | succ m ih =>
    have hrew : (1 - X : ℚ[X]) ^ (m + 1 + 1) * invOneSubPowSucc (m + 1) N =
        (1 - X : ℚ[X]) ^ (m + 1) * ((1 - X : ℚ[X]) * invOneSubPowSucc (m + 1) N) := by ring
    rw [hrew]
    exact polyEqMod_trans
      (polyEqMod_mul (polyEqMod_refl N _) (one_sub_X_mul_invOneSubPowSucc_succ m N)) ih

private lemma one_add_X_mul_invOneAddPowSucc_zero (N : ℕ) :
    PolyEqMod N ((1 + X : ℚ[X]) * invOneAddPowSucc 0 N) 1 := by
  intro k hk
  rw [add_mul, one_mul, coeff_add, coeff_X_mul_nat]
  cases k with
  | zero =>
    simp [coeff_invOneAddPowSucc 0 N 0 (Nat.zero_le N)]
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [coeff_invOneAddPowSucc 0 N (k + 1) hk, coeff_invOneAddPowSucc 0 N k (by omega)]
    simp [pow_succ, Nat.choose_self, Polynomial.coeff_one]

private lemma one_add_X_mul_invOneAddPowSucc_succ (m N : ℕ) :
    PolyEqMod N ((1 + X : ℚ[X]) * invOneAddPowSucc (m + 1) N) (invOneAddPowSucc m N) := by
  intro k hk
  rw [add_mul, one_mul, coeff_add, coeff_X_mul_nat]
  cases k with
  | zero =>
    simp [coeff_invOneAddPowSucc _ N 0 (Nat.zero_le N)]
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [coeff_invOneAddPowSucc (m + 1) N (k + 1) hk,
        coeff_invOneAddPowSucc (m + 1) N k (by omega),
        coeff_invOneAddPowSucc m N (k + 1) hk]
    have hp : (m + 1 + (k + 1)).choose (k + 1) = (m + 1 + k).choose k + (m + 1 + k).choose (k + 1) := by
      have heq : m + 1 + (k + 1) = (m + 1 + k) + 1 := by omega
      rw [heq, Nat.choose_succ_succ]
    have heq2 : m + 1 + k = m + (k + 1) := by omega
    rw [heq2] at hp
    have hpQ : (((m + 1 + (k + 1)).choose (k + 1) : ℕ) : ℚ) =
        (((m + (k + 1)).choose k : ℕ) : ℚ) + (((m + (k + 1)).choose (k + 1) : ℕ) : ℚ) := by
      exact_mod_cast hp
    rw [heq2, hpQ, pow_succ]
    ring

private lemma one_add_X_pow_mul_invOneAddPowSucc (m N : ℕ) :
    PolyEqMod N ((1 + X : ℚ[X]) ^ (m + 1) * invOneAddPowSucc m N) 1 := by
  induction m with
  | zero => simpa using one_add_X_mul_invOneAddPowSucc_zero N
  | succ m ih =>
    have hrew : (1 + X : ℚ[X]) ^ (m + 1 + 1) * invOneAddPowSucc (m + 1) N =
        (1 + X : ℚ[X]) ^ (m + 1) * ((1 + X : ℚ[X]) * invOneAddPowSucc (m + 1) N) := by ring
    rw [hrew]
    exact polyEqMod_trans
      (polyEqMod_mul (polyEqMod_refl N _) (one_add_X_mul_invOneAddPowSucc_succ m N)) ih

private lemma one_sub_X_pow_coeff_zero (m : ℕ) : ((1 - X : ℚ[X]) ^ m).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp

private lemma one_add_X_pow_coeff_zero (m : ℕ) : ((1 + X : ℚ[X]) ^ m).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp

private lemma one_sub_X_pow_mul_invOneSubPowSucc_add (m d N : ℕ) :
    PolyEqMod N ((1 - X : ℚ[X]) ^ d * invOneSubPowSucc (m + d) N) (invOneSubPowSucc m N) := by
  refine polyEqMod_cancel_unit (U := (1 - X : ℚ[X]) ^ (m + 1)) (by simp [one_sub_X_pow_coeff_zero]) ?_
  have hrew : (1 - X : ℚ[X]) ^ (m + 1) * ((1 - X : ℚ[X]) ^ d * invOneSubPowSucc (m + d) N) =
      (1 - X : ℚ[X]) ^ (m + d + 1) * invOneSubPowSucc (m + d) N := by
    rw [← mul_assoc, ← pow_add]
    congr 2; omega
  rw [hrew]
  exact polyEqMod_trans (one_sub_X_pow_mul_invOneSubPowSucc (m + d) N)
    (polyEqMod_symm (one_sub_X_pow_mul_invOneSubPowSucc m N))

private lemma invOneAddPowSucc_two_mul (k N : ℕ) :
    PolyEqMod N (invOneAddPowSucc (2 * k) N)
      (invOneAddPowSucc 0 N * (invOneAddPowSucc 1 N) ^ k) := by
  refine polyEqMod_cancel_unit (U := (1 + X : ℚ[X]) ^ (2 * k + 1)) (by simp [one_add_X_pow_coeff_zero]) ?_
  have h1 := one_add_X_pow_mul_invOneAddPowSucc (2 * k) N
  have h2 : PolyEqMod N ((1 + X : ℚ[X]) ^ (2 * k + 1) * (invOneAddPowSucc 0 N * (invOneAddPowSucc 1 N) ^ k)) 1 := by
    have hrew : (1 + X : ℚ[X]) ^ (2 * k + 1) * (invOneAddPowSucc 0 N * (invOneAddPowSucc 1 N) ^ k) =
        ((1 + X : ℚ[X]) ^ 1 * invOneAddPowSucc 0 N) *
        (((1 + X : ℚ[X]) ^ 2 * invOneAddPowSucc 1 N) ^ k) := by
      rw [mul_pow, ← pow_mul]
      ring
    rw [hrew]
    have ha := one_add_X_pow_mul_invOneAddPowSucc 0 N
    have hb := polyEqMod_pow (one_add_X_pow_mul_invOneAddPowSucc 1 N) k
    simpa using polyEqMod_mul ha hb
  exact polyEqMod_trans h1 (polyEqMod_symm h2)

private lemma coeff_one_add_X_pow (m a : ℕ) :
    ((1 + X : ℚ[X]) ^ m).coeff a = (m.choose a : ℚ) := by
  rw [add_comm, Polynomial.coeff_X_add_one_pow]

private lemma coeff_one_sub_X_pow (m a : ℕ) :
    ((1 - X : ℚ[X]) ^ m).coeff a = (-1 : ℚ) ^ a * (m.choose a : ℚ) := by
  have h : (1 - X : ℚ[X]) ^ m = (C (-1 : ℚ) * X + 1) ^ m := by
    simp only [map_neg, map_one]; ring
  rw [h, add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (m + 1),
      ((C (-1 : ℚ) * X) ^ i * (1 : ℚ[X]) ^ (m - i) * (m.choose i : ℚ[X])).coeff a =
      if a = i then (-1 : ℚ) ^ i * (m.choose i : ℚ) else 0 := by
    intro i _
    have hrew : (C (-1 : ℚ) * X) ^ i * (1 : ℚ[X]) ^ (m - i) * (m.choose i : ℚ[X]) =
        C ((-1 : ℚ) ^ i * (m.choose i : ℚ)) * X ^ i := by
      rw [one_pow, mul_one, mul_pow, ← map_pow, ← Polynomial.C_eq_natCast, map_mul]
      ring
    rw [hrew, coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm]
  by_cases ha : a ≤ m
  · rw [Finset.sum_ite_eq (Finset.range (m + 1)) a]
    simp [Finset.mem_range.mpr (Nat.lt_succ_of_le ha)]
  · have hlt : m < a := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp only [Nat.cast_zero, mul_zero]
    refine Finset.sum_eq_zero ?_
    intro i hi
    have : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp [show a ≠ i by omega]

/-! #### Identity 1: `((1 - X)^(2n+1) * invOneAddPowSucc (2k) n).coeff (n - k) = (-4)^(n-k) * C(n, k)` -/

private noncomputable def FSum (k m : ℕ) : ℚ :=
  ((1 + X : ℚ[X]) ^ (2 * k + 2 * m + 1) * invOneSubPowSucc (2 * k) m).coeff m

private lemma FSum_zero_left (m : ℕ) : FSum 0 m = (4 : ℚ) ^ m := by
  unfold FSum
  rw [Nat.mul_zero, Nat.zero_add, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsum : (∑ a ∈ Finset.range (m + 1),
      ((1 + X : ℚ[X]) ^ (2 * m + 1)).coeff a * (invOneSubPowSucc 0 m).coeff (m - a)) =
      ∑ a ∈ Finset.range (m + 1), ((2 * m + 1).choose a : ℚ) := by
    refine Finset.sum_congr rfl ?_
    intro a ha
    have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [coeff_one_add_X_pow, coeff_invOneSubPowSucc 0 m (m - a) (by omega)]
    simp [Nat.choose_self]
  rw [hsum]
  have hnat : 2 * (∑ a ∈ Finset.range (m + 1), (2 * m + 1).choose a) = 2 * 4 ^ m := by
    have hsym : ∑ a ∈ Finset.range (m + 1), (2 * m + 1).choose a =
        ∑ a ∈ Finset.Ico (m + 1) (2 * m + 2), (2 * m + 1).choose a := by
      refine Finset.sum_nbij (fun a => 2 * m + 1 - a) ?_ ?_ ?_ ?_
      · intro a ha
        have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro a1 ha1 a2 ha2 heq
        have h1 : a1 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1)
        have h2 : a2 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2)
        dsimp only at heq; omega
      · intro b hb
        rcases Finset.mem_Ico.mp hb with ⟨hb1, hb2⟩
        exact ⟨2 * m + 1 - b, Finset.mem_range.mpr (by omega), by dsimp; omega⟩
      · intro a ha
        have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        exact (Nat.choose_symm (by omega : a ≤ 2 * m + 1)).symm
    have hsplit : ∑ a ∈ Finset.range (2 * m + 2), (2 * m + 1).choose a =
        (∑ a ∈ Finset.range (m + 1), (2 * m + 1).choose a) +
        (∑ a ∈ Finset.Ico (m + 1) (2 * m + 2), (2 * m + 1).choose a) := by
      exact (Finset.sum_range_add_sum_Ico (fun a => (2 * m + 1).choose a)
        (show m + 1 ≤ 2 * m + 2 by omega)).symm
    have hpow : ∑ a ∈ Finset.range (2 * m + 2), (2 * m + 1).choose a = 2 ^ (2 * m + 1) := by
      simpa [Nat.add_assoc] using Nat.sum_range_choose (2 * m + 1)
    have h4 : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
      rw [pow_succ, pow_mul]; ring
    omega
  have hnat' : ∑ a ∈ Finset.range (m + 1), (2 * m + 1).choose a = 4 ^ m := by omega
  exact_mod_cast hnat'

private lemma FSum_zero_right (k : ℕ) : FSum k 0 = 1 := by
  unfold FSum
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_mul, ← Polynomial.coeff_zero_eq_eval_zero,
      ← Polynomial.coeff_zero_eq_eval_zero, one_add_X_pow_coeff_zero,
      coeff_invOneSubPowSucc (2 * k) 0 0 le_rfl]
  simp

private lemma FSum_succ_succ (k m : ℕ) :
    FSum (k + 1) (m + 1) = FSum k (m + 1) + 4 * FSum (k + 1) m := by
  unfold FSum
  have hexp : 2 * (k + 1) + 2 * (m + 1) + 1 = (2 * k + 2 * (m + 1) + 1) + 2 := by omega
  have hsq : (1 + X : ℚ[X]) ^ 2 = (1 - X : ℚ[X]) ^ 2 + C (4 : ℚ) * X := by
    rw [map_ofNat]; ring
  have hrew : (1 + X : ℚ[X]) ^ (2 * (k + 1) + 2 * (m + 1) + 1) * invOneSubPowSucc (2 * (k + 1)) (m + 1) =
      (1 + X : ℚ[X]) ^ (2 * k + 2 * (m + 1) + 1) *
        ((1 - X : ℚ[X]) ^ 2 * invOneSubPowSucc (2 * k + 2) (m + 1)) +
      C (4 : ℚ) * (X * ((1 + X : ℚ[X]) ^ (2 * (k + 1) + 2 * m + 1) * invOneSubPowSucc (2 * (k + 1)) (m + 1))) := by
    rw [hexp, pow_add, hsq]
    have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
    have h2 : 2 * k + 2 * (m + 1) + 1 = 2 * (k + 1) + 2 * m + 1 := by omega
    rw [h1, h2]
    ring
  rw [hrew, coeff_add, coeff_C_mul, coeff_X_mul]
  have hfirst : ((1 + X : ℚ[X]) ^ (2 * k + 2 * (m + 1) + 1) *
      ((1 - X : ℚ[X]) ^ 2 * invOneSubPowSucc (2 * k + 2) (m + 1))).coeff (m + 1) =
      ((1 + X : ℚ[X]) ^ (2 * k + 2 * (m + 1) + 1) * invOneSubPowSucc (2 * k) (m + 1)).coeff (m + 1) := by
    exact polyEqMod_mul (polyEqMod_refl (m + 1) _)
      (one_sub_X_pow_mul_invOneSubPowSucc_add (2 * k) 2 (m + 1)) (m + 1) le_rfl
  have hsecond : ((1 + X : ℚ[X]) ^ (2 * (k + 1) + 2 * m + 1) *
      invOneSubPowSucc (2 * (k + 1)) (m + 1)).coeff m =
      ((1 + X : ℚ[X]) ^ (2 * (k + 1) + 2 * m + 1) *
      invOneSubPowSucc (2 * (k + 1)) m).coeff m := by
    have hinv : PolyEqMod m (invOneSubPowSucc (2 * (k + 1)) (m + 1)) (invOneSubPowSucc (2 * (k + 1)) m) := by
      intro j hj
      rw [coeff_invOneSubPowSucc _ (m + 1) j (by omega), coeff_invOneSubPowSucc _ m j hj]
    exact polyEqMod_mul (polyEqMod_refl m _) hinv m le_rfl
  rw [hfirst, hsecond]

private lemma FSum_eq (k m : ℕ) : FSum k m = (4 : ℚ) ^ m * ((k + m).choose m : ℚ) := by
  induction k generalizing m with
  | zero =>
    rw [FSum_zero_left, Nat.zero_add, Nat.choose_self]
    simp
  | succ k ihk =>
    induction m with
    | zero =>
      rw [FSum_zero_right]
      simp
    | succ m ihm =>
      rw [FSum_succ_succ, ihk (m + 1), ihm]
      have hp : (k + 1 + (m + 1)).choose (m + 1) = (k + (m + 1)).choose (m + 1) + (k + 1 + m).choose m := by
        have h1 : k + 1 + (m + 1) = (k + 1 + m) + 1 := by omega
        have h2 : k + (m + 1) = k + 1 + m := by omega
        rw [h1, h2, Nat.choose_succ_succ, add_comm]
      have hpQ : (((k + 1 + (m + 1)).choose (m + 1) : ℕ) : ℚ) =
          (((k + (m + 1)).choose (m + 1) : ℕ) : ℚ) + (((k + 1 + m).choose m : ℕ) : ℚ) := by
        exact_mod_cast hp
      rw [hpQ, pow_succ]
      ring

private lemma coeff_identity1 (n k : ℕ) (hk : k ≤ n) :
    ((1 - X : ℚ[X]) ^ (2 * n + 1) * invOneAddPowSucc (2 * k) n).coeff (n - k) =
      (-4 : ℚ) ^ (n - k) * (n.choose k : ℚ) := by
  set m := n - k
  have hn : n = k + m := by omega
  have h1 : ((1 - X : ℚ[X]) ^ (2 * n + 1) * invOneAddPowSucc (2 * k) n).coeff m =
      (-1 : ℚ) ^ m * FSum k m := by
    unfold FSum
    rw [coeff_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro a ha
    have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [coeff_one_sub_X_pow, coeff_one_add_X_pow,
        coeff_invOneAddPowSucc (2 * k) n (m - a) (by omega),
        coeff_invOneSubPowSucc (2 * k) m (m - a) (by omega)]
    have h2n : 2 * n + 1 = 2 * k + 2 * m + 1 := by omega
    rw [h2n]
    have hsign : (-1 : ℚ) ^ a * (-1 : ℚ) ^ (m - a) = (-1 : ℚ) ^ m := by
      rw [← pow_add, Nat.add_sub_of_le ham]
    calc (-1 : ℚ) ^ a * (((2 * k + 2 * m + 1).choose a : ℕ) : ℚ) *
          ((-1 : ℚ) ^ (m - a) * (((2 * k + (m - a)).choose (m - a) : ℕ) : ℚ))
        = ((-1 : ℚ) ^ a * (-1 : ℚ) ^ (m - a)) *
          ((((2 * k + 2 * m + 1).choose a : ℕ) : ℚ) * (((2 * k + (m - a)).choose (m - a) : ℕ) : ℚ)) := by ring
      _ = (-1 : ℚ) ^ m *
          ((((2 * k + 2 * m + 1).choose a : ℕ) : ℚ) * (((2 * k + (m - a)).choose (m - a) : ℕ) : ℚ)) := by rw [hsign]
  rw [h1, FSum_eq]
  have hch : (k + m).choose m = n.choose k := by
    rw [← hn, Nat.choose_symm hk]
  rw [hch]
  have h4 : (-1 : ℚ) ^ m * (4 : ℚ) ^ m = (-4 : ℚ) ^ m := by
    rw [← mul_pow]; ring
  calc (-1 : ℚ) ^ m * ((4 : ℚ) ^ m * (n.choose k : ℚ))
      = ((-1 : ℚ) ^ m * (4 : ℚ) ^ m) * (n.choose k : ℚ) := by ring
    _ = (-4 : ℚ) ^ m * (n.choose k : ℚ) := by rw [h4]

/-! #### Identity 2: `LPoly M N ≡ RPoly M N (mod X^(N+1))` -/

private noncomputable def LSeries (M N : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (N + 1), C ((((M + 2 * k).choose (2 * k) * (2 * k).choose k : ℕ) : ℚ)) * X ^ k

private noncomputable def LPoly (M N : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (N + 1),
    C ((((M + 2 * k).choose (2 * k) * (2 * k).choose k : ℕ) : ℚ)) * X ^ k * invOneAddPowSucc (2 * k) N

private noncomputable def SPoly (M : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (M + 1), C ((((M.choose k) ^ 2 : ℕ) : ℚ)) * X ^ k

private noncomputable def RPoly (M N : ℕ) : ℚ[X] :=
  (1 + X : ℚ[X]) ^ M * SPoly M * invOneSubPowSucc (2 * M) N

private noncomputable def uPoly (N : ℕ) : ℚ[X] :=
  X * invOneAddPowSucc 1 N

private lemma SPoly_zero : SPoly 0 = 1 := by
  unfold SPoly
  simp

private lemma uPoly_coeff_zero (N : ℕ) : (uPoly N).coeff 0 = 0 := by
  unfold uPoly
  simp

private lemma coeff_LSeries (M N k : ℕ) (hk : k ≤ N) :
    (LSeries M N).coeff k = (((M + 2 * k).choose (2 * k) * (2 * k).choose k : ℕ) : ℚ) := by
  unfold LSeries
  rw [Polynomial.finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range (N + 1)) k]
  simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hk)]

private lemma coeff_SPoly (M k : ℕ) :
    (SPoly M).coeff k = (((M.choose k) ^ 2 : ℕ) : ℚ) := by
  unfold SPoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hk : k ≤ M
  · rw [Finset.sum_ite_eq (Finset.range (M + 1)) k]
    simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hk)]
  · have hlt : M < k := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp only [zero_pow (by omega : 2 ≠ 0), Nat.cast_zero]
    refine Finset.sum_eq_zero ?_
    intro i hi
    have : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp [show k ≠ i by omega]

private lemma one_sub_four_uPoly (N : ℕ) :
    PolyEqMod N ((1 - C (4 : ℚ) * uPoly N) * (1 + X : ℚ[X]) ^ 2) ((1 - X : ℚ[X]) ^ 2) := by
  have h1 : PolyEqMod N (uPoly N * (1 + X : ℚ[X]) ^ 2) X := by
    unfold uPoly
    have hrew : X * invOneAddPowSucc 1 N * (1 + X : ℚ[X]) ^ 2 =
        X * ((1 + X : ℚ[X]) ^ 2 * invOneAddPowSucc 1 N) := by ring
    rw [hrew]
    simpa using polyEqMod_mul (polyEqMod_refl N X) (one_add_X_pow_mul_invOneAddPowSucc 1 N)
  have hrew : (1 - C (4 : ℚ) * uPoly N) * (1 + X : ℚ[X]) ^ 2 =
      (1 + X : ℚ[X]) ^ 2 - C (4 : ℚ) * (uPoly N * (1 + X : ℚ[X]) ^ 2) := by ring
  rw [hrew]
  have h2 := polyEqMod_sub (polyEqMod_refl N ((1 + X : ℚ[X]) ^ 2))
    (polyEqMod_mul (polyEqMod_refl N (C (4 : ℚ))) h1)
  have h3 : (1 + X : ℚ[X]) ^ 2 - C (4 : ℚ) * X = (1 - X : ℚ[X]) ^ 2 := by
    rw [map_ofNat]; ring
  rwa [h3] at h2

private lemma LPoly_eq_comp_uPoly (M N : ℕ) :
    PolyEqMod N (LPoly M N) (invOneAddPowSucc 0 N * (LSeries M N).comp (uPoly N)) := by
  unfold LPoly LSeries
  rw [Polynomial.sum_comp, Finset.mul_sum]
  refine polyEqMod_sum (Finset.range (N + 1)) _ _ ?_
  intro k _
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp]
  have hrew : invOneAddPowSucc 0 N * (C (((M + 2 * k).choose (2 * k) * (2 * k).choose k : ℕ) : ℚ) * (uPoly N) ^ k) =
      C (((M + 2 * k).choose (2 * k) * (2 * k).choose k : ℕ) : ℚ) * X ^ k *
        (invOneAddPowSucc 0 N * (invOneAddPowSucc 1 N) ^ k) := by
    unfold uPoly
    rw [mul_pow]
    ring
  rw [hrew]
  exact polyEqMod_mul (polyEqMod_refl N _) (invOneAddPowSucc_two_mul k N)

private lemma LSeries_zero_deriv (N : ℕ) :
    ∀ k < N, ((1 - C (4 : ℚ) * X) * (LSeries 0 N).derivative).coeff k =
      (C (2 : ℚ) * LSeries 0 N).coeff k := by
  intro k hk
  rw [sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_mul_nat]
  rw [coeff_derivative, coeff_LSeries 0 N (k + 1) (by omega), coeff_LSeries 0 N k (by omega)]
  have hbin : (k + 1) * (2 * (k + 1)).choose (k + 1) = (4 * k + 2) * (2 * k).choose k := by
    have h1 := Nat.add_one_mul_choose_eq (2 * k + 1) k
    have h3 : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
      rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
      congr 1; omega
    have h4 : (2 * k + 1).choose k * (k + 1) = (2 * k + 1) * (2 * k).choose k := by
      have := Nat.add_one_mul_choose_eq (2 * k) k
      rw [h3] at this
      linarith
    have h5 : (2 * (k + 1)).choose (k + 1) * (k + 1) = (2 * k + 2) * (2 * k + 1).choose k := by
      have heq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [heq]
      linarith
    nlinarith
  cases k with
  | zero =>
    simp
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [coeff_derivative, coeff_LSeries 0 N (k + 1) (by omega)]
    simp only [Nat.zero_add, Nat.choose_self, one_mul]
    have hbinQ : (((k + 1 + 1 : ℕ) : ℚ) * ((2 * (k + 1 + 1)).choose (k + 1 + 1) : ℚ)) =
        (4 * ((k + 1 : ℕ) : ℚ) + 2) * ((2 * (k + 1)).choose (k + 1) : ℚ) := by
      exact_mod_cast hbin
    push_cast at hbinQ ⊢
    linarith

private lemma LSeries_zero_sq (N : ℕ) :
    PolyEqMod N ((1 - C (4 : ℚ) * X) * (LSeries 0 N) ^ 2) 1 := by
  refine polyEqMod_of_deriv_eq ?_ ?_
  · have h1 : (1 - C (4 : ℚ) * X).eval 0 = 1 := by simp
    have h2 : (LSeries 0 N).eval 0 = 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_LSeries 0 N 0 (Nat.zero_le N)]
      simp
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero,
        eval_mul, eval_pow, h1, h2]
    simp
  · intro k hk
    rw [Polynomial.derivative_one, coeff_zero, Polynomial.derivative_mul, Polynomial.derivative_pow]
    have hd1 : (1 - C (4 : ℚ) * X).derivative = -C (4 : ℚ) := by
      simp [Polynomial.derivative_sub, Polynomial.derivative_mul]
    rw [hd1]
    have hrew : -C (4 : ℚ) * (LSeries 0 N) ^ 2 +
        (1 - C (4 : ℚ) * X) * (C (2 : ℚ) * (LSeries 0 N) ^ (2 - 1) * (LSeries 0 N).derivative) =
        C (2 : ℚ) * LSeries 0 N * ((1 - C (4 : ℚ) * X) * (LSeries 0 N).derivative - C (2 : ℚ) * LSeries 0 N) := by
      simp only [map_ofNat]
      ring
    simp only [Nat.cast_ofNat]
    rw [hrew, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_eq_zero ?_
    intro x hx
    have hxk : x ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    rw [coeff_sub, LSeries_zero_deriv N (k - x) (by omega), sub_self, mul_zero]

private lemma LPoly_zero_eq_RPoly (N : ℕ) :
    PolyEqMod N (LPoly 0 N) (RPoly 0 N) := by
  have hcomp := polyEqMod_comp (uPoly_coeff_zero N) (LSeries_zero_sq N)
  rw [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp, Polynomial.pow_comp] at hcomp
  have hmul := polyEqMod_mul (polyEqMod_refl N ((1 + X : ℚ[X]) ^ 2 * (invOneAddPowSucc 0 N) ^ 2)) hcomp
  have h1 : PolyEqMod N ((1 + X : ℚ[X]) ^ 2 * (invOneAddPowSucc 0 N) ^ 2) 1 := by
    have hrew : (1 + X : ℚ[X]) ^ 2 * (invOneAddPowSucc 0 N) ^ 2 =
        ((1 + X : ℚ[X]) ^ 1 * invOneAddPowSucc 0 N) ^ 2 := by ring
    rw [hrew]
    simpa using polyEqMod_pow (one_add_X_pow_mul_invOneAddPowSucc 0 N) 2
  have hsq : PolyEqMod N (((1 - X : ℚ[X]) * LPoly 0 N) ^ 2) 1 := by
    have hL := LPoly_eq_comp_uPoly 0 N
    have hsq1 : PolyEqMod N (((1 - X : ℚ[X]) * LPoly 0 N) ^ 2)
        ((1 - X : ℚ[X]) ^ 2 * (invOneAddPowSucc 0 N * (LSeries 0 N).comp (uPoly N)) ^ 2) := by
      rw [mul_pow]
      exact polyEqMod_mul (polyEqMod_refl N _) (polyEqMod_pow hL 2)
    have hsq2 : PolyEqMod N ((1 - X : ℚ[X]) ^ 2 * (invOneAddPowSucc 0 N * (LSeries 0 N).comp (uPoly N)) ^ 2)
        ((1 + X : ℚ[X]) ^ 2 * (invOneAddPowSucc 0 N) ^ 2 *
          ((1 - C (4 : ℚ) * uPoly N) * ((LSeries 0 N).comp (uPoly N)) ^ 2)) := by
      have hrew : (1 + X : ℚ[X]) ^ 2 * (invOneAddPowSucc 0 N) ^ 2 *
          ((1 - C (4 : ℚ) * uPoly N) * ((LSeries 0 N).comp (uPoly N)) ^ 2) =
          ((1 - C (4 : ℚ) * uPoly N) * (1 + X : ℚ[X]) ^ 2) *
          (invOneAddPowSucc 0 N * (LSeries 0 N).comp (uPoly N)) ^ 2 := by ring
      rw [hrew]
      exact polyEqMod_mul (polyEqMod_symm (one_sub_four_uPoly N)) (polyEqMod_refl N _)
    have hsq3 : PolyEqMod N ((1 + X : ℚ[X]) ^ 2 * (invOneAddPowSucc 0 N) ^ 2 *
        ((1 - C (4 : ℚ) * uPoly N) * ((LSeries 0 N).comp (uPoly N)) ^ 2)) 1 := by
      refine polyEqMod_trans hmul ?_
      simpa using h1
    exact polyEqMod_trans hsq1 (polyEqMod_trans hsq2 hsq3)
  have hcoeff0 : ((1 - X : ℚ[X]) * LPoly 0 N).coeff 0 = 1 := by
    have hL := LPoly_eq_comp_uPoly 0 N 0 (Nat.zero_le N)
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_mul, ← Polynomial.coeff_zero_eq_eval_zero,
        ← Polynomial.coeff_zero_eq_eval_zero]
    have h10 : (1 - X : ℚ[X]).coeff 0 = 1 := by simp
    rw [h10, one_mul, hL, Polynomial.coeff_zero_eq_eval_zero, eval_mul,
        ← Polynomial.coeff_zero_eq_eval_zero, coeff_invOneAddPowSucc 0 N 0 (Nat.zero_le N),
        Polynomial.eval_comp, ← Polynomial.coeff_zero_eq_eval_zero, uPoly_coeff_zero,
        ← Polynomial.coeff_zero_eq_eval_zero, coeff_LSeries 0 N 0 (Nat.zero_le N)]
    simp
  have hone := polyEqMod_eq_one_of_sq hcoeff0 hsq
  unfold RPoly
  rw [SPoly_zero]
  simp only [pow_zero, one_mul, Nat.mul_zero]
  refine polyEqMod_cancel_unit (U := (1 - X : ℚ[X])) (by simp) ?_
  exact polyEqMod_trans hone (polyEqMod_symm (one_sub_X_mul_invOneSubPowSucc_zero N))

private lemma LSeries_one_eq (N : ℕ) :
    LSeries 1 N = C (2 : ℚ) * X * (LSeries 0 N).derivative + LSeries 0 N := by
  ext k
  by_cases hk : k ≤ N
  · rw [coeff_LSeries 1 N k hk, coeff_add, coeff_LSeries 0 N k hk, mul_assoc, coeff_C_mul, coeff_X_mul_nat]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [coeff_derivative, coeff_LSeries 0 N (k + 1) hk]
      simp only [Nat.zero_add, Nat.choose_self, one_mul]
      have hch : (1 + 2 * (k + 1)).choose (2 * (k + 1)) = 2 * (k + 1) + 1 := by
        have h1 : 1 + 2 * (k + 1) = (2 * (k + 1)) + 1 := by omega
        rw [h1, Nat.choose_succ_self_right]
      rw [hch]
      push_cast
      ring
  · have hdeg1 : (LSeries 1 N).coeff k = 0 := by
      unfold LSeries
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero ?_
      intro i hi
      rw [coeff_C_mul_X_pow]
      have : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp [show k ≠ i by omega]
    have hdeg0 : (LSeries 0 N).coeff k = 0 := by
      unfold LSeries
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero ?_
      intro i hi
      rw [coeff_C_mul_X_pow]
      have : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp [show k ≠ i by omega]
    rw [hdeg1, coeff_add, hdeg0, add_zero, mul_assoc, coeff_C_mul, coeff_X_mul_nat]
    cases k with
    | zero => omega
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [coeff_derivative, hdeg0]
      simp

private lemma LPoly_one_eq_RPoly (N : ℕ) :
    PolyEqMod N (LPoly 1 N) (RPoly 1 N) := by
  have h1 : PolyEqMod N ((1 - C (4 : ℚ) * X) * LSeries 1 N) (LSeries 0 N) := by
    rw [LSeries_one_eq]
    have hrew : (1 - C (4 : ℚ) * X) * (C (2 : ℚ) * X * (LSeries 0 N).derivative + LSeries 0 N) =
        LSeries 0 N + C (2 : ℚ) * X * ((1 - C (4 : ℚ) * X) * (LSeries 0 N).derivative - C (2 : ℚ) * LSeries 0 N) := by
      simp only [map_ofNat]
      ring
    rw [hrew]
    intro k hk
    rw [coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul_nat]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [coeff_sub, LSeries_zero_deriv N k (by omega), sub_self, mul_zero, add_zero]
  have hcomp := polyEqMod_comp (uPoly_coeff_zero N) h1
  rw [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp] at hcomp
  have hstep1 : PolyEqMod N ((1 - X : ℚ[X]) ^ 2 * LPoly 1 N) ((1 + X : ℚ[X]) ^ 2 * LPoly 0 N) := by
    have ha := polyEqMod_mul (polyEqMod_refl N ((1 - X : ℚ[X]) ^ 2)) (LPoly_eq_comp_uPoly 1 N)
    have hb : PolyEqMod N ((1 - X : ℚ[X]) ^ 2 * (invOneAddPowSucc 0 N * (LSeries 1 N).comp (uPoly N)))
        ((1 + X : ℚ[X]) ^ 2 * invOneAddPowSucc 0 N *
          ((1 - C (4 : ℚ) * uPoly N) * (LSeries 1 N).comp (uPoly N))) := by
      have hrew : (1 + X : ℚ[X]) ^ 2 * invOneAddPowSucc 0 N *
          ((1 - C (4 : ℚ) * uPoly N) * (LSeries 1 N).comp (uPoly N)) =
          ((1 - C (4 : ℚ) * uPoly N) * (1 + X : ℚ[X]) ^ 2) *
            (invOneAddPowSucc 0 N * (LSeries 1 N).comp (uPoly N)) := by ring
      rw [hrew]
      exact polyEqMod_mul (polyEqMod_symm (one_sub_four_uPoly N)) (polyEqMod_refl N _)
    have hc := polyEqMod_mul (polyEqMod_refl N ((1 + X : ℚ[X]) ^ 2 * invOneAddPowSucc 0 N)) hcomp
    have hd : PolyEqMod N ((1 + X : ℚ[X]) ^ 2 * invOneAddPowSucc 0 N * (LSeries 0 N).comp (uPoly N))
        ((1 + X : ℚ[X]) ^ 2 * LPoly 0 N) := by
      rw [mul_assoc]
      exact polyEqMod_mul (polyEqMod_refl N _) (polyEqMod_symm (LPoly_eq_comp_uPoly 0 N))
    exact polyEqMod_trans ha (polyEqMod_trans hb (polyEqMod_trans hc hd))
  have hstep2 : PolyEqMod N ((1 - X : ℚ[X]) ^ 2 * LPoly 1 N) ((1 + X : ℚ[X]) ^ 2 * invOneSubPowSucc 0 N) := by
    refine polyEqMod_trans hstep1 ?_
    have h0 := LPoly_zero_eq_RPoly N
    unfold RPoly at h0
    rw [SPoly_zero] at h0
    simp only [pow_zero, one_mul, Nat.mul_zero] at h0
    exact polyEqMod_mul (polyEqMod_refl N _) h0
  refine polyEqMod_cancel_unit (U := (1 - X : ℚ[X]) ^ 2) (by simp [one_sub_X_pow_coeff_zero]) ?_
  refine polyEqMod_trans hstep2 ?_
  unfold RPoly SPoly
  have hS1 : (∑ k ∈ Finset.range 2, C ((((Nat.choose 1 k) ^ 2 : ℕ) : ℚ)) * X ^ k) = 1 + X := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  rw [hS1]
  have hrew : (1 - X : ℚ[X]) ^ 2 * ((1 + X : ℚ[X]) ^ 1 * (1 + X : ℚ[X]) * invOneSubPowSucc 2 N) =
      (1 + X : ℚ[X]) ^ 2 * ((1 - X : ℚ[X]) ^ 2 * invOneSubPowSucc (0 + 2) N) := by ring
  rw [hrew]
  exact polyEqMod_mul (polyEqMod_refl N _) (polyEqMod_symm (one_sub_X_pow_mul_invOneSubPowSucc_add 0 2 N))

private lemma LSeries_rec (M N : ℕ) :
    PolyEqMod N (C ((M + 2 : ℕ) : ℚ) * (1 - C (4 : ℚ) * X) * LSeries (M + 2) N)
      (C ((2 * M + 3 : ℕ) : ℚ) * LSeries (M + 1) N - C ((M + 1 : ℕ) : ℚ) * LSeries M N) := by
  intro k hk
  rw [mul_assoc, coeff_C_mul, sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul_nat,
      coeff_sub, coeff_C_mul, coeff_C_mul,
      coeff_LSeries (M + 2) N k hk, coeff_LSeries (M + 1) N k hk, coeff_LSeries M N k hk]
  cases k with
  | zero =>
    simp only [Nat.add_zero, Nat.choose_zero_right, mul_one, Nat.cast_one,
      ↓reduceIte, mul_zero, sub_zero]
    push_cast
    ring
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [coeff_LSeries (M + 2) N k (by omega)]
    have hfac : ∀ m j : ℕ, ((m + 2 * j).choose (2 * j) * (2 * j).choose j) * (m.factorial * j.factorial * j.factorial) =
        (m + 2 * j).factorial := by
      intro m j
      have h1 := Nat.choose_mul_factorial_mul_factorial (show 2 * j ≤ m + 2 * j by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
      have hsub1 : m + 2 * j - 2 * j = m := by omega
      have hsub2 : 2 * j - j = j := by omega
      rw [hsub1] at h1
      rw [hsub2] at h2
      calc (m + 2 * j).choose (2 * j) * (2 * j).choose j * (m.factorial * j.factorial * j.factorial)
          = (m + 2 * j).choose (2 * j) * ((2 * j).choose j * j.factorial * j.factorial) * m.factorial := by ring
        _ = (m + 2 * j).choose (2 * j) * (2 * j).factorial * m.factorial := by rw [h2]
        _ = (m + 2 * j).factorial := h1
    set D : ℚ := (((M + 2).factorial * (k + 1).factorial * (k + 1).factorial : ℕ) : ℚ)
    have hD_ne : D ≠ 0 := by
      dsimp [D]
      exact Nat.cast_ne_zero.mpr (mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _)
        (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _))
    suffices hmul : ((M + 2 : ℕ) : ℚ) *
          ((((M + 2 + 2 * (k + 1)).choose (2 * (k + 1)) * (2 * (k + 1)).choose (k + 1) : ℕ) : ℚ) -
            4 * (((M + 2 + 2 * k).choose (2 * k) * (2 * k).choose k : ℕ) : ℚ)) * D =
        (((2 * M + 3 : ℕ) : ℚ) *
            (((M + 1 + 2 * (k + 1)).choose (2 * (k + 1)) * (2 * (k + 1)).choose (k + 1) : ℕ) : ℚ) -
          ((M + 1 : ℕ) : ℚ) *
            (((M + 2 * (k + 1)).choose (2 * (k + 1)) * (2 * (k + 1)).choose (k + 1) : ℕ) : ℚ)) * D by
      exact mul_right_cancel₀ hD_ne hmul
    have hc1 : ((((M + 2 + 2 * (k + 1)).choose (2 * (k + 1)) * (2 * (k + 1)).choose (k + 1) : ℕ) : ℚ)) * D =
        (((M + 2 + 2 * (k + 1)).factorial : ℕ) : ℚ) := by
      dsimp [D]; exact_mod_cast hfac (M + 2) (k + 1)
    have hc2 : ((((M + 2 + 2 * k).choose (2 * k) * (2 * k).choose k : ℕ) : ℚ)) * D =
        (((k + 1 : ℕ) : ℚ) ^ 2) * (((M + 2 + 2 * k).factorial : ℕ) : ℚ) := by
      have h1 : (M + 2 + 2 * k).choose (2 * k) * (2 * k).choose k *
          ((M + 2).factorial * (k + 1).factorial * (k + 1).factorial) =
          (k + 1) ^ 2 * (M + 2 + 2 * k).factorial := by
        rw [Nat.factorial_succ k]
        calc (M + 2 + 2 * k).choose (2 * k) * (2 * k).choose k *
              ((M + 2).factorial * ((k + 1) * k.factorial) * ((k + 1) * k.factorial))
            = (k + 1) ^ 2 * ((M + 2 + 2 * k).choose (2 * k) * (2 * k).choose k *
                ((M + 2).factorial * k.factorial * k.factorial)) := by ring
          _ = (k + 1) ^ 2 * (M + 2 + 2 * k).factorial := by rw [hfac (M + 2) k]
      dsimp [D]; exact_mod_cast h1
    have hc3 : ((((M + 1 + 2 * (k + 1)).choose (2 * (k + 1)) * (2 * (k + 1)).choose (k + 1) : ℕ) : ℚ)) * D =
        (((M + 2 : ℕ) : ℚ)) * (((M + 1 + 2 * (k + 1)).factorial : ℕ) : ℚ) := by
      have h1 : (M + 1 + 2 * (k + 1)).choose (2 * (k + 1)) * (2 * (k + 1)).choose (k + 1) *
          ((M + 2).factorial * (k + 1).factorial * (k + 1).factorial) =
          (M + 2) * (M + 1 + 2 * (k + 1)).factorial := by
        rw [Nat.factorial_succ (M + 1)]
        calc (M + 1 + 2 * (k + 1)).choose (2 * (k + 1)) * (2 * (k + 1)).choose (k + 1) *
              (((M + 2) * (M + 1).factorial) * (k + 1).factorial * (k + 1).factorial)
            = (M + 2) * ((M + 1 + 2 * (k + 1)).choose (2 * (k + 1)) * (2 * (k + 1)).choose (k + 1) *
                ((M + 1).factorial * (k + 1).factorial * (k + 1).factorial)) := by ring
          _ = (M + 2) * (M + 1 + 2 * (k + 1)).factorial := by rw [hfac (M + 1) (k + 1)]
      dsimp [D]; exact_mod_cast h1
    have hc4 : ((((M + 2 * (k + 1)).choose (2 * (k + 1)) * (2 * (k + 1)).choose (k + 1) : ℕ) : ℚ)) * D =
        (((M + 2 : ℕ) : ℚ)) * (((M + 1 : ℕ) : ℚ)) * (((M + 2 * (k + 1)).factorial : ℕ) : ℚ) := by
      have h1 : (M + 2 * (k + 1)).choose (2 * (k + 1)) * (2 * (k + 1)).choose (k + 1) *
          ((M + 2).factorial * (k + 1).factorial * (k + 1).factorial) =
          (M + 2) * (M + 1) * (M + 2 * (k + 1)).factorial := by
        rw [Nat.factorial_succ (M + 1), Nat.factorial_succ M]
        calc (M + 2 * (k + 1)).choose (2 * (k + 1)) * (2 * (k + 1)).choose (k + 1) *
              (((M + 2) * ((M + 1) * M.factorial)) * (k + 1).factorial * (k + 1).factorial)
            = (M + 2) * (M + 1) * ((M + 2 * (k + 1)).choose (2 * (k + 1)) * (2 * (k + 1)).choose (k + 1) *
                (M.factorial * (k + 1).factorial * (k + 1).factorial)) := by ring
          _ = (M + 2) * (M + 1) * (M + 2 * (k + 1)).factorial := by rw [hfac M (k + 1)]
      dsimp [D]; exact_mod_cast h1
    have hf1 : (((M + 2 + 2 * (k + 1)).factorial : ℕ) : ℚ) =
        (((M + 2 * k + 4 : ℕ) : ℚ)) * (((M + 2 * k + 3 : ℕ) : ℚ)) * (((M + 2 + 2 * k).factorial : ℕ) : ℚ) := by
      have h1 : M + 2 + 2 * (k + 1) = (M + 2 + 2 * k) + 2 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hf2 : (((M + 1 + 2 * (k + 1)).factorial : ℕ) : ℚ) =
        (((M + 2 * k + 3 : ℕ) : ℚ)) * (((M + 2 + 2 * k).factorial : ℕ) : ℚ) := by
      have h1 : M + 1 + 2 * (k + 1) = (M + 2 + 2 * k) + 1 := by omega
      rw [h1, Nat.factorial_succ]
      push_cast; ring
    have hf3 : M + 2 * (k + 1) = M + 2 + 2 * k := by omega
    calc ((M + 2 : ℕ) : ℚ) *
            ((((M + 2 + 2 * (k + 1)).choose (2 * (k + 1)) * (2 * (k + 1)).choose (k + 1) : ℕ) : ℚ) -
              4 * (((M + 2 + 2 * k).choose (2 * k) * (2 * k).choose k : ℕ) : ℚ)) * D
        = ((M + 2 : ℕ) : ℚ) *
            ((((M + 2 + 2 * (k + 1)).choose (2 * (k + 1)) * (2 * (k + 1)).choose (k + 1) : ℕ) : ℚ) * D -
              4 * ((((M + 2 + 2 * k).choose (2 * k) * (2 * k).choose k : ℕ) : ℚ) * D)) := by ring
      _ = ((M + 2 : ℕ) : ℚ) * ((((M + 2 + 2 * (k + 1)).factorial : ℕ) : ℚ) -
            4 * (((k + 1 : ℕ) : ℚ) ^ 2 * (((M + 2 + 2 * k).factorial : ℕ) : ℚ))) := by rw [hc1, hc2]
      _ = ((2 * M + 3 : ℕ) : ℚ) * (((M + 2 : ℕ) : ℚ) * (((M + 1 + 2 * (k + 1)).factorial : ℕ) : ℚ)) -
            ((M + 1 : ℕ) : ℚ) * (((M + 2 : ℕ) : ℚ) * ((M + 1 : ℕ) : ℚ) * (((M + 2 * (k + 1)).factorial : ℕ) : ℚ)) := by
            rw [hf1, hf2, hf3]; push_cast; ring
      _ = (((2 * M + 3 : ℕ) : ℚ) *
              (((M + 1 + 2 * (k + 1)).choose (2 * (k + 1)) * (2 * (k + 1)).choose (k + 1) : ℕ) : ℚ) -
            ((M + 1 : ℕ) : ℚ) *
              (((M + 2 * (k + 1)).choose (2 * (k + 1)) * (2 * (k + 1)).choose (k + 1) : ℕ) : ℚ)) * D := by
            rw [← hc3, ← hc4]; ring

private lemma SPoly_rec (M : ℕ) :
    C ((M + 2 : ℕ) : ℚ) * SPoly (M + 2) =
      C ((2 * M + 3 : ℕ) : ℚ) * (1 + X : ℚ[X]) * SPoly (M + 1) -
      C ((M + 1 : ℕ) : ℚ) * (1 - X : ℚ[X]) ^ 2 * SPoly M := by
  ext j
  have h1 : (C ((2 * M + 3 : ℕ) : ℚ) * (1 + X : ℚ[X]) * SPoly (M + 1)).coeff j =
      ((2 * M + 3 : ℕ) : ℚ) * ((SPoly (M + 1)).coeff j + (if j = 0 then 0 else (SPoly (M + 1)).coeff (j - 1))) := by
    rw [mul_assoc, coeff_C_mul, add_mul, one_mul, coeff_add, coeff_X_mul_nat]
  have h2 : (C ((M + 1 : ℕ) : ℚ) * (1 - X : ℚ[X]) ^ 2 * SPoly M).coeff j =
      ((M + 1 : ℕ) : ℚ) * ((SPoly M).coeff j - 2 * (if j = 0 then 0 else (SPoly M).coeff (j - 1)) +
        (if j < 2 then 0 else (SPoly M).coeff (j - 2))) := by
    have hsq : (1 - X : ℚ[X]) ^ 2 * SPoly M =
        SPoly M - C (2 : ℚ) * (X * SPoly M) + X ^ 2 * SPoly M := by
      rw [map_ofNat]; ring
    rw [mul_assoc, coeff_C_mul, hsq, coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul_nat, coeff_X_pow_mul']
    rcases j with _ | _ | j
    · simp
    · simp
    · simp
  rw [coeff_C_mul, coeff_sub, h1, h2]
  simp only [coeff_SPoly]
  rcases j with _ | _ | j
  · simp; ring
  · have h01 : (0 + 1 : ℕ) = 1 := rfl
    rw [h01]
    simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.choose_zero_right, one_pow,
      Nat.cast_one, Nat.choose_one_right, show (1 : ℕ) < 2 by omega]
    push_cast; ring
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, show ¬ (j + 2 < 2) by omega]
    by_cases hj : j + 2 ≤ M + 2
    · set a := j + 2
      set b := M + 2 - a
      have hab : a + b = M + 2 := by omega
      have hfac : ∀ n k : ℕ, k ≤ n → (n.choose k : ℚ) * ((k.factorial * (n - k).factorial : ℕ) : ℚ) =
          (n.factorial : ℚ) := by
        intro n k hkn
        have h := Nat.choose_mul_factorial_mul_factorial hkn
        rw [mul_assoc] at h
        exact_mod_cast h
      set D : ℚ := (((a.factorial * b.factorial : ℕ) : ℚ)) ^ 2
      have hD_ne : D ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _)
        (Nat.factorial_ne_zero _)))
      suffices hmul : ((M + 2 : ℕ) : ℚ) * ((((M + 2).choose a ^ 2 : ℕ) : ℚ) * D) =
          ((2 * M + 3 : ℕ) : ℚ) * ((((M + 1).choose a ^ 2 : ℕ) : ℚ) * D +
            (((M + 1).choose (a - 1) ^ 2 : ℕ) : ℚ) * D) -
          ((M + 1 : ℕ) : ℚ) * (((M.choose a ^ 2 : ℕ) : ℚ) * D -
            2 * (((M.choose (a - 1) ^ 2 : ℕ) : ℚ) * D) +
            ((M.choose (a - 2) ^ 2 : ℕ) : ℚ) * D) by
        have hrew1 : ((M + 2 : ℕ) : ℚ) * ((((M + 2).choose a ^ 2 : ℕ) : ℚ)) * D =
            ((M + 2 : ℕ) : ℚ) * ((((M + 2).choose a ^ 2 : ℕ) : ℚ) * D) := by ring
        have hrew2 : (((2 * M + 3 : ℕ) : ℚ) * ((((M + 1).choose a ^ 2 : ℕ) : ℚ) +
              (((M + 1).choose (a - 1) ^ 2 : ℕ) : ℚ)) -
            ((M + 1 : ℕ) : ℚ) * (((M.choose a ^ 2 : ℕ) : ℚ) -
              2 * (((M.choose (a - 1) ^ 2 : ℕ) : ℚ)) +
              ((M.choose (a - 2) ^ 2 : ℕ) : ℚ))) * D =
            ((2 * M + 3 : ℕ) : ℚ) * ((((M + 1).choose a ^ 2 : ℕ) : ℚ) * D +
              (((M + 1).choose (a - 1) ^ 2 : ℕ) : ℚ) * D) -
            ((M + 1 : ℕ) : ℚ) * (((M.choose a ^ 2 : ℕ) : ℚ) * D -
              2 * (((M.choose (a - 1) ^ 2 : ℕ) : ℚ) * D) +
              ((M.choose (a - 2) ^ 2 : ℕ) : ℚ) * D) := by ring
        have : ((M + 2 : ℕ) : ℚ) * ((((M + 2).choose a ^ 2 : ℕ) : ℚ)) * D =
            (((2 * M + 3 : ℕ) : ℚ) * ((((M + 1).choose a ^ 2 : ℕ) : ℚ) +
              (((M + 1).choose (a - 1) ^ 2 : ℕ) : ℚ)) -
            ((M + 1 : ℕ) : ℚ) * (((M.choose a ^ 2 : ℕ) : ℚ) -
              2 * (((M.choose (a - 1) ^ 2 : ℕ) : ℚ)) +
              ((M.choose (a - 2) ^ 2 : ℕ) : ℚ))) * D := by
          rw [hrew1, hrew2]; exact hmul
        have hres := mul_right_cancel₀ hD_ne this
        simpa [a] using hres
      have hterm_gen : ∀ (n k : ℕ) (hka : k ≤ a) (hnb : n - k ≤ b) (hkn : k ≤ n),
          ((n.choose k : ℚ) * ((a.factorial * b.factorial : ℕ) : ℚ)) =
            (n.factorial : ℚ) * ((a.factorial / k.factorial : ℕ) : ℚ) * ((b.factorial / (n - k).factorial : ℕ) : ℚ) := by
        intro n k hka hnb hkn
        have hd1 : k.factorial ∣ a.factorial := Nat.factorial_dvd_factorial hka
        have hd2 : (n - k).factorial ∣ b.factorial := Nat.factorial_dvd_factorial hnb
        have h1 := Nat.choose_mul_factorial_mul_factorial hkn
        have hnat : n.choose k * (a.factorial * b.factorial) =
            n.factorial * (a.factorial / k.factorial) * (b.factorial / (n - k).factorial) := by
          have ha_eq : a.factorial = k.factorial * (a.factorial / k.factorial) :=
            (Nat.mul_div_cancel' hd1).symm
          have hb_eq : b.factorial = (n - k).factorial * (b.factorial / (n - k).factorial) :=
            (Nat.mul_div_cancel' hd2).symm
          calc n.choose k * (a.factorial * b.factorial)
              = (n.choose k * k.factorial * (n - k).factorial) *
                  (a.factorial / k.factorial) * (b.factorial / (n - k).factorial) := by
                    conv_lhs => rw [ha_eq, hb_eq]
                    ring
            _ = n.factorial * (a.factorial / k.factorial) * (b.factorial / (n - k).factorial) := by rw [h1]
        exact_mod_cast hnat
      have hfa1 : a.factorial / (a - 1).factorial = a := by
        have hfa : a.factorial = a * (a - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
        rw [hfa, Nat.mul_div_cancel _ (Nat.factorial_pos _)]
      have hfa2 : a.factorial / (a - 2).factorial = a * (a - 1) := by
        have hfa : a.factorial = (a * (a - 1)) * (a - 2).factorial := by
          conv_lhs => rw [show a = (a - 2) + 2 by omega]
          rw [Nat.factorial_succ, Nat.factorial_succ]
          have h1 : (a - 2) + 2 = a := by omega
          have h2 : (a - 2) + 1 = a - 1 := by omega
          rw [h1, h2]; ring
        rw [hfa, Nat.mul_div_cancel _ (Nat.factorial_pos _)]
      have hp0 : (((M + 2).choose a : ℚ) * ((a.factorial * b.factorial : ℕ) : ℚ)) =
          ((M + 2 : ℕ) : ℚ) * ((M + 1 : ℕ) : ℚ) * (M.factorial : ℚ) := by
        have h1 := hfac (M + 2) a hj
        have hsub : M + 2 - a = b := rfl
        rw [hsub] at h1
        rw [h1, Nat.factorial_succ (M + 1), Nat.factorial_succ M]
        push_cast; ring
      have hp1 : (((M + 1).choose a : ℚ) * ((a.factorial * b.factorial : ℕ) : ℚ)) =
          (b : ℚ) * ((M + 1 : ℕ) : ℚ) * (M.factorial : ℚ) := by
        by_cases hb0 : b = 0
        · have hlt : M + 1 < a := by omega
          rw [Nat.choose_eq_zero_of_lt hlt, hb0]; simp
        · have h1 := hterm_gen (M + 1) a le_rfl (by omega) (by omega)
          have hd1 : a.factorial / a.factorial = 1 := Nat.div_self (Nat.factorial_pos a)
          have hd2 : b.factorial / (M + 1 - a).factorial = b := by
            have hfb : b.factorial = b * (M + 1 - a).factorial := by
              conv_lhs => rw [show b = (M + 1 - a) + 1 by omega]
              rw [Nat.factorial_succ]
              congr 1; omega
            rw [hfb, Nat.mul_div_cancel _ (Nat.factorial_pos _)]
          rw [h1, hd1, hd2, Nat.factorial_succ M]
          push_cast; ring
      have hp2 : (((M + 1).choose (a - 1) : ℚ) * ((a.factorial * b.factorial : ℕ) : ℚ)) =
          (a : ℚ) * ((M + 1 : ℕ) : ℚ) * (M.factorial : ℚ) := by
        have h1 := hterm_gen (M + 1) (a - 1) (by omega) (by omega) (by omega)
        have hd2 : b.factorial / (M + 1 - (a - 1)).factorial = 1 := by
          have hsub : M + 1 - (a - 1) = b := by omega
          rw [hsub, Nat.div_self (Nat.factorial_pos b)]
        rw [h1, hfa1, hd2, Nat.factorial_succ M]
        push_cast; ring
      have hp3 : ((M.choose a : ℚ) * ((a.factorial * b.factorial : ℕ) : ℚ)) =
          (b : ℚ) * ((b : ℚ) - 1) * (M.factorial : ℚ) := by
        by_cases hb2 : b < 2
        · have hlt : M < a := by omega
          rw [Nat.choose_eq_zero_of_lt hlt]
          have : b = 0 ∨ b = 1 := by omega
          rcases this with h0 | h1
          · rw [h0]; simp
          · rw [h1]; simp
        · have h1 := hterm_gen M a le_rfl (by omega) (by omega)
          have hd1 : a.factorial / a.factorial = 1 := Nat.div_self (Nat.factorial_pos a)
          have hd2 : b.factorial / (M - a).factorial = b * (b - 1) := by
            have hfb : b.factorial = (b * (b - 1)) * (M - a).factorial := by
              conv_lhs => rw [show b = (M - a) + 2 by omega]
              rw [Nat.factorial_succ, Nat.factorial_succ]
              have h1' : (M - a) + 2 = b := by omega
              have h2' : (M - a) + 1 = b - 1 := by omega
              rw [h1', h2']; ring
            rw [hfb, Nat.mul_div_cancel _ (Nat.factorial_pos _)]
          rw [h1, hd1, hd2]
          have hb1 : ((b - 1 : ℕ) : ℚ) = (b : ℚ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ b)]; simp
          push_cast [hb1]; ring
      have hp4 : ((M.choose (a - 1) : ℚ) * ((a.factorial * b.factorial : ℕ) : ℚ)) =
          (a : ℚ) * (b : ℚ) * (M.factorial : ℚ) := by
        by_cases hb0 : b = 0
        · have hlt : M < a - 1 := by omega
          rw [Nat.choose_eq_zero_of_lt hlt, hb0]; simp
        · have h1 := hterm_gen M (a - 1) (by omega) (by omega) (by omega)
          have hd2 : b.factorial / (M - (a - 1)).factorial = b := by
            have hfb : b.factorial = b * (M - (a - 1)).factorial := by
              conv_lhs => rw [show b = (M - (a - 1)) + 1 by omega]
              rw [Nat.factorial_succ]
              congr 1; omega
            rw [hfb, Nat.mul_div_cancel _ (Nat.factorial_pos _)]
          rw [h1, hfa1, hd2]
          ring
      have hp5 : ((M.choose (a - 2) : ℚ) * ((a.factorial * b.factorial : ℕ) : ℚ)) =
          (a : ℚ) * ((a : ℚ) - 1) * (M.factorial : ℚ) := by
        have h1 := hterm_gen M (a - 2) (by omega) (by omega) (by omega)
        have hd2 : b.factorial / (M - (a - 2)).factorial = 1 := by
          have hsub : M - (a - 2) = b := by omega
          rw [hsub, Nat.div_self (Nat.factorial_pos b)]
        rw [h1, hfa2, hd2]
        have ha1 : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ a)]; simp
        push_cast [ha1]; ring
      have hsq_rew : ∀ n k : ℕ, (((n.choose k ^ 2 : ℕ) : ℚ)) * D =
          ((n.choose k : ℚ) * ((a.factorial * b.factorial : ℕ) : ℚ)) ^ 2 := by
        intro n k; dsimp [D]; push_cast; ring
      rw [hsq_rew, hsq_rew, hsq_rew, hsq_rew, hsq_rew, hsq_rew,
          hp0, hp1, hp2, hp3, hp4, hp5]
      have habQ : (a : ℚ) + (b : ℚ) = (M : ℚ) + 2 := by exact_mod_cast hab
      have hbQ : (b : ℚ) = (M : ℚ) + 2 - (a : ℚ) := by linarith
      rw [hbQ]
      push_cast
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : M + 2 < j + 2),
          Nat.choose_eq_zero_of_lt (by omega : M + 1 < j + 2),
          Nat.choose_eq_zero_of_lt (by omega : M + 1 < j + 1),
          Nat.choose_eq_zero_of_lt (by omega : M < j + 2),
          Nat.choose_eq_zero_of_lt (by omega : M < j + 1),
          Nat.choose_eq_zero_of_lt (by omega : M < j + 1 + 1 - 2)]
      simp

private lemma LPoly_eq_RPoly (M N : ℕ) :
    PolyEqMod N (LPoly M N) (RPoly M N) := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    rcases M with _ | _ | M
    · exact LPoly_zero_eq_RPoly N
    · exact LPoly_one_eq_RPoly N
    · have ih0 := ih M (by omega)
      have ih1 := ih (M + 1) (by omega)
      have hLrec : PolyEqMod N
          (C ((M + 2 : ℕ) : ℚ) * (1 - X : ℚ[X]) ^ 2 * LPoly (M + 2) N)
          ((1 + X : ℚ[X]) ^ 2 * (C ((2 * M + 3 : ℕ) : ℚ) * LPoly (M + 1) N -
            C ((M + 1 : ℕ) : ℚ) * LPoly M N)) := by
        have hcomp := polyEqMod_comp (uPoly_coeff_zero N) (LSeries_rec M N)
        simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp,
          Polynomial.C_comp, Polynomial.X_comp] at hcomp
        have h1 : PolyEqMod N (C ((M + 2 : ℕ) : ℚ) * (1 - X : ℚ[X]) ^ 2 * LPoly (M + 2) N)
            ((1 + X : ℚ[X]) ^ 2 * invOneAddPowSucc 0 N *
              (C ((M + 2 : ℕ) : ℚ) * (1 - C (4 : ℚ) * uPoly N) * (LSeries (M + 2) N).comp (uPoly N))) := by
          have ha := polyEqMod_mul (polyEqMod_refl N (C ((M + 2 : ℕ) : ℚ) * (1 - X : ℚ[X]) ^ 2))
            (LPoly_eq_comp_uPoly (M + 2) N)
          have hb : PolyEqMod N (C ((M + 2 : ℕ) : ℚ) * (1 - X : ℚ[X]) ^ 2 *
                (invOneAddPowSucc 0 N * (LSeries (M + 2) N).comp (uPoly N)))
              ((1 + X : ℚ[X]) ^ 2 * invOneAddPowSucc 0 N *
                (C ((M + 2 : ℕ) : ℚ) * (1 - C (4 : ℚ) * uPoly N) * (LSeries (M + 2) N).comp (uPoly N))) := by
            have hrew : (1 + X : ℚ[X]) ^ 2 * invOneAddPowSucc 0 N *
                (C ((M + 2 : ℕ) : ℚ) * (1 - C (4 : ℚ) * uPoly N) * (LSeries (M + 2) N).comp (uPoly N)) =
                C ((M + 2 : ℕ) : ℚ) * ((1 - C (4 : ℚ) * uPoly N) * (1 + X : ℚ[X]) ^ 2) *
                  (invOneAddPowSucc 0 N * (LSeries (M + 2) N).comp (uPoly N)) := by ring
            rw [hrew]
            exact polyEqMod_mul
              (polyEqMod_mul (polyEqMod_refl N _) (polyEqMod_symm (one_sub_four_uPoly N)))
              (polyEqMod_refl N _)
          exact polyEqMod_trans ha hb
        have h2 := polyEqMod_mul (polyEqMod_refl N ((1 + X : ℚ[X]) ^ 2 * invOneAddPowSucc 0 N)) hcomp
        have h3 : PolyEqMod N ((1 + X : ℚ[X]) ^ 2 * invOneAddPowSucc 0 N *
              (C ((2 * M + 3 : ℕ) : ℚ) * (LSeries (M + 1) N).comp (uPoly N) -
                C ((M + 1 : ℕ) : ℚ) * (LSeries M N).comp (uPoly N)))
            ((1 + X : ℚ[X]) ^ 2 * (C ((2 * M + 3 : ℕ) : ℚ) * LPoly (M + 1) N -
              C ((M + 1 : ℕ) : ℚ) * LPoly M N)) := by
          have hrew : (1 + X : ℚ[X]) ^ 2 * invOneAddPowSucc 0 N *
              (C ((2 * M + 3 : ℕ) : ℚ) * (LSeries (M + 1) N).comp (uPoly N) -
                C ((M + 1 : ℕ) : ℚ) * (LSeries M N).comp (uPoly N)) =
              (1 + X : ℚ[X]) ^ 2 *
                (C ((2 * M + 3 : ℕ) : ℚ) * (invOneAddPowSucc 0 N * (LSeries (M + 1) N).comp (uPoly N)) -
                  C ((M + 1 : ℕ) : ℚ) * (invOneAddPowSucc 0 N * (LSeries M N).comp (uPoly N))) := by ring
          rw [hrew]
          exact polyEqMod_mul (polyEqMod_refl N _)
            (polyEqMod_sub
              (polyEqMod_mul (polyEqMod_refl N _) (polyEqMod_symm (LPoly_eq_comp_uPoly (M + 1) N)))
              (polyEqMod_mul (polyEqMod_refl N _) (polyEqMod_symm (LPoly_eq_comp_uPoly M N))))
        exact polyEqMod_trans h1 (polyEqMod_trans h2 h3)
      have hRrec : PolyEqMod N
          (C ((M + 2 : ℕ) : ℚ) * (1 - X : ℚ[X]) ^ 2 * RPoly (M + 2) N)
          ((1 + X : ℚ[X]) ^ 2 * (C ((2 * M + 3 : ℕ) : ℚ) * RPoly (M + 1) N -
            C ((M + 1 : ℕ) : ℚ) * RPoly M N)) := by
        unfold RPoly
        have hrewL : C ((M + 2 : ℕ) : ℚ) * (1 - X : ℚ[X]) ^ 2 *
            ((1 + X : ℚ[X]) ^ (M + 2) * SPoly (M + 2) * invOneSubPowSucc (2 * (M + 2)) N) =
            (1 + X : ℚ[X]) ^ (M + 2) * (C ((M + 2 : ℕ) : ℚ) * SPoly (M + 2)) *
              ((1 - X : ℚ[X]) ^ 2 * invOneSubPowSucc (2 * (M + 1) + 2) N) := by
          have : 2 * (M + 2) = 2 * (M + 1) + 2 := by omega
          rw [this]; ring
        rw [hrewL, SPoly_rec M]
        have hstep1 := polyEqMod_mul
          (polyEqMod_refl N ((1 + X : ℚ[X]) ^ (M + 2) *
            (C ((2 * M + 3 : ℕ) : ℚ) * (1 + X : ℚ[X]) * SPoly (M + 1) -
              C ((M + 1 : ℕ) : ℚ) * (1 - X : ℚ[X]) ^ 2 * SPoly M)))
          (one_sub_X_pow_mul_invOneSubPowSucc_add (2 * (M + 1)) 2 N)
        refine polyEqMod_trans hstep1 ?_
        have hrew2 : (1 + X : ℚ[X]) ^ (M + 2) *
              (C ((2 * M + 3 : ℕ) : ℚ) * (1 + X : ℚ[X]) * SPoly (M + 1) -
                C ((M + 1 : ℕ) : ℚ) * (1 - X : ℚ[X]) ^ 2 * SPoly M) * invOneSubPowSucc (2 * (M + 1)) N =
            (1 + X : ℚ[X]) ^ 2 *
              (C ((2 * M + 3 : ℕ) : ℚ) * ((1 + X : ℚ[X]) ^ (M + 1) * SPoly (M + 1) * invOneSubPowSucc (2 * (M + 1)) N) -
                C ((M + 1 : ℕ) : ℚ) * ((1 + X : ℚ[X]) ^ M * SPoly M *
                  ((1 - X : ℚ[X]) ^ 2 * invOneSubPowSucc (2 * M + 2) N))) := by
          have : 2 * (M + 1) = 2 * M + 2 := by omega
          rw [this]; ring
        rw [hrew2]
        exact polyEqMod_mul (polyEqMod_refl N _)
          (polyEqMod_sub (polyEqMod_refl N _)
            (polyEqMod_mul (polyEqMod_refl N _)
              (polyEqMod_mul (polyEqMod_refl N _)
                (one_sub_X_pow_mul_invOneSubPowSucc_add (2 * M) 2 N))))
      have hU : (C ((M + 2 : ℕ) : ℚ) * (1 - X : ℚ[X]) ^ 2).coeff 0 ≠ 0 := by
        rw [coeff_C_mul, one_sub_X_pow_coeff_zero, mul_one]
        positivity
      refine polyEqMod_cancel_unit hU ?_
      refine polyEqMod_trans hLrec ?_
      refine polyEqMod_trans ?_ (polyEqMod_symm hRrec)
      exact polyEqMod_mul (polyEqMod_refl N _)
        (polyEqMod_sub
          (polyEqMod_mul (polyEqMod_refl N _) ih1)
          (polyEqMod_mul (polyEqMod_refl N _) ih0))

private def cCoeff (n j : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (j + 1), (4 * n).choose a * (6 * n - 1 + (j - a)).choose (j - a)

private noncomputable def cPoly (n N : ℕ) : ℚ[X] :=
  (1 + X : ℚ[X]) ^ (4 * n) * invOneSubPowSucc (6 * n - 1) N

private lemma coeff_cPoly {n N j : ℕ} (hj : j ≤ N) :
    (cPoly n N).coeff j = (cCoeff n j : ℚ) := by
  unfold cPoly cCoeff
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  refine Finset.sum_congr rfl ?_
  intro a ha
  have haj : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [coeff_one_add_X_pow, coeff_invOneSubPowSucc (6 * n - 1) N (j - a) (by omega)]

private lemma a_eq_conv {n : ℕ} (hn : 1 ≤ n) :
    OMA.S_oeis_a363990.a n =
      ∑ k ∈ Finset.range (n + 1), (((4 * n).choose k : ℤ) ^ 2) * (cCoeff n (n - k) : ℤ) := by
  suffices hQ : (OMA.S_oeis_a363990.a n : ℚ) =
      ∑ k ∈ Finset.range (n + 1), ((((4 * n).choose k : ℕ) ^ 2 : ℕ) : ℚ) * (cCoeff n (n - k) : ℚ) by
    have hZ : (OMA.S_oeis_a363990.a n : ℚ) =
        ((∑ k ∈ Finset.range (n + 1), (((4 * n).choose k : ℤ) ^ 2) * (cCoeff n (n - k) : ℤ) : ℤ) : ℚ) := by
      push_cast; exact hQ
    exact_mod_cast hZ
  have hLHS : (OMA.S_oeis_a363990.a n : ℚ) =
      ((1 - X : ℚ[X]) ^ (2 * n + 1) * LPoly (4 * n) n).coeff n := by
    unfold OMA.S_oeis_a363990.a LPoly
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
    push_cast
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hrew : (1 - X : ℚ[X]) ^ (2 * n + 1) *
        (C ((((4 * n + 2 * k).choose (2 * k) : ℕ) : ℚ) * (((2 * k).choose k : ℕ) : ℚ)) * X ^ k * invOneAddPowSucc (2 * k) n) =
        C ((((4 * n + 2 * k).choose (2 * k) : ℕ) : ℚ) * (((2 * k).choose k : ℕ) : ℚ)) *
        (X ^ k * ((1 - X : ℚ[X]) ^ (2 * n + 1) * invOneAddPowSucc (2 * k) n)) := by ring
    rw [hrew, coeff_C_mul, coeff_X_pow_mul', if_pos hkn, coeff_identity1 n k hkn]
    ring
  have hMid : ((1 - X : ℚ[X]) ^ (2 * n + 1) * LPoly (4 * n) n).coeff n =
      ((1 - X : ℚ[X]) ^ (2 * n + 1) * RPoly (4 * n) n).coeff n :=
    polyEqMod_mul (polyEqMod_refl n _) (LPoly_eq_RPoly (4 * n) n) n le_rfl
  have hRHS : ((1 - X : ℚ[X]) ^ (2 * n + 1) * RPoly (4 * n) n).coeff n =
      (SPoly (4 * n) * cPoly n n).coeff n := by
    unfold RPoly cPoly
    have h8 : 2 * (4 * n) = (6 * n - 1) + (2 * n + 1) := by omega
    have hrew : (1 - X : ℚ[X]) ^ (2 * n + 1) * ((1 + X : ℚ[X]) ^ (4 * n) * SPoly (4 * n) * invOneSubPowSucc (2 * (4 * n)) n) =
        SPoly (4 * n) * ((1 + X : ℚ[X]) ^ (4 * n) * ((1 - X : ℚ[X]) ^ (2 * n + 1) * invOneSubPowSucc ((6 * n - 1) + (2 * n + 1)) n)) := by
      rw [h8]; ring
    rw [hrew]
    exact polyEqMod_mul (polyEqMod_refl n _)
      (polyEqMod_mul (polyEqMod_refl n _) (one_sub_X_pow_mul_invOneSubPowSucc_add (6 * n - 1) (2 * n + 1) n)) n le_rfl
  rw [hLHS, hMid, hRHS, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_SPoly, coeff_cPoly (by omega)]

/-! ### Section 7: p-adic Exponential Congruence for `cCoeff` -/

private lemma polyEqMod_of_log_deriv_eq {M : ℕ} {P Q : ℚ[X]}
    (hP0 : P.coeff 0 = 1) (hQ0 : Q.coeff 0 = 1)
    (hd : ∀ k < M, (P.derivative * Q - P * Q.derivative).coeff k = 0) :
    PolyEqMod M P Q := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => rw [hP0, hQ0]
    | succ k =>
      have hdk := hd k (by omega)
      rw [coeff_sub, coeff_mul, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hdk
      rw [Finset.sum_range_succ] at hdk
      rw [Finset.sum_range_succ'] at hdk
      have hmid : (∑ i ∈ Finset.range k, P.derivative.coeff i * Q.coeff (k - i)) =
          ∑ i ∈ Finset.range k, P.coeff (i + 1) * Q.derivative.coeff (k - (i + 1)) := by
        refine Finset.sum_nbij (fun i => k - 1 - i) ?_ ?_ ?_ ?_
        · intro i hi
          have hik : i < k := Finset.mem_range.mp hi
          exact Finset.mem_range.mpr (by omega)
        · intro i1 hi1 i2 hi2 heq
          have h1 : i1 < k := Finset.mem_range.mp hi1
          have h2 : i2 < k := Finset.mem_range.mp hi2
          dsimp only at heq; omega
        · intro j hj
          have hjk : j < k := Finset.mem_range.mp hj
          exact ⟨k - 1 - j, Finset.mem_range.mpr (by omega), by dsimp; omega⟩
        · intro i hi
          have hik : i < k := Finset.mem_range.mp hi
          have h1 : k - 1 - i + 1 = k - i := by omega
          have h2 : k - (k - i) = i := by omega
          rw [h1, h2, coeff_derivative, coeff_derivative]
          rw [ih (i + 1) (by omega) (by omega), ih (k - i) (by omega) (by omega)]
          ring
      rw [hmid, Nat.sub_self, Nat.sub_zero, coeff_derivative, coeff_derivative, hP0, hQ0] at hdk
      have hdiff : ((k : ℚ) + 1) * (P.coeff (k + 1) - Q.coeff (k + 1)) = 0 := by linarith
      have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
      have := (mul_eq_zero.mp hdiff).resolve_left hne
      linarith

private def gVal (d : ℕ) : ℚ :=
  if d % 2 = 1 then 10 else 2

private lemma gVal_mul_odd {p : ℕ} (hp_odd : p % 2 = 1) (d : ℕ) :
    gVal (p * d) = gVal d := by
  unfold gVal
  have hmod : (p * d) % 2 = d % 2 := by
    rw [Nat.mul_mod, hp_odd, one_mul, Nat.mod_mod]
  rw [hmod]

private noncomputable def GPoly (M : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range M, C (gVal (k + 1)) * X ^ k

private noncomputable def GPolyP (p M : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (M / p), C (gVal (k + 1)) * X ^ (p * (k + 1) - 1)

private noncomputable def LExp (p M : ℕ) : ℚ[X] :=
  ∑ d ∈ (Finset.Icc 1 M).filter (fun d => ¬ p ∣ d), C (gVal d / (d : ℚ)) * X ^ d

private noncomputable def EExp (p n M : ℕ) : ℚ[X] :=
  ∑ m ∈ Finset.range (M + 1), C (((n * p : ℕ) : ℚ) ^ m / (m.factorial : ℚ)) * (LExp p M) ^ m

private lemma coeff_GPoly (M k : ℕ) :
    (GPoly M).coeff k = if k < M then gVal (k + 1) else 0 := by
  unfold GPoly
  rw [Polynomial.finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range M) k]
  simp [Finset.mem_range]

private lemma coeff_GPolyP {p M k : ℕ} (hp : 1 ≤ p) :
    (GPolyP p M).coeff k = if p ∣ (k + 1) ∧ k < M then gVal ((k + 1) / p) else 0 := by
  unfold GPolyP
  rw [Polynomial.finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hcond : p ∣ (k + 1) ∧ k < M
  · rcases hcond with ⟨hdvd, hkM⟩
    rw [if_pos ⟨hdvd, hkM⟩]
    rcases hdvd with ⟨q, hq⟩
    have hq1 : 1 ≤ q := by
      by_contra h0; push Not at h0; interval_cases q; omega
    have hq_mem : q - 1 ∈ Finset.range (M / p) := by
      rw [Finset.mem_range]
      have hle : p * q ≤ M := by omega
      have hdiv : q ≤ M / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hle)
      omega
    have hq_div : (k + 1) / p = q := by
      rw [hq, Nat.mul_div_cancel_left q (by omega)]
    rw [Finset.sum_eq_single (q - 1)]
    · have heq : p * (q - 1 + 1) - 1 = k := by
        have : q - 1 + 1 = q := by omega
        rw [this]; omega
      rw [if_pos heq.symm, show q - 1 + 1 = q by omega, hq_div]
    · intro b hb hne
      have hne' : k ≠ p * (b + 1) - 1 := by
        intro heq
        have h1 : k + 1 = p * (b + 1) := by
          have : 1 ≤ p * (b + 1) := Nat.mul_pos hp (Nat.succ_pos b)
          omega
        have : q = b + 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (hq.symm.trans h1)
        exact hne (by omega)
      rw [if_neg hne']
    · intro hnot; exact absurd hq_mem hnot
  · rw [if_neg hcond]
    refine Finset.sum_eq_zero ?_
    intro b hb
    have hb_lt : b < M / p := Finset.mem_range.mp hb
    have hne : k ≠ p * (b + 1) - 1 := by
      intro heq
      have h1 : k + 1 = p * (b + 1) := by
        have : 1 ≤ p * (b + 1) := Nat.mul_pos hp (Nat.succ_pos b)
        omega
      have hle : p * (b + 1) ≤ M := by
        have := Nat.mul_le_mul_left p (show b + 1 ≤ M / p by omega)
        exact le_trans this (Nat.mul_div_le M p)
      exact hcond ⟨⟨b + 1, h1⟩, by omega⟩
    rw [if_neg hne]

private lemma LExp_coeff_zero (p M : ℕ) : (LExp p M).coeff 0 = 0 := by
  unfold LExp
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero ?_
  intro d hd
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  rw [coeff_C_mul_X_pow, if_neg (by omega)]

private lemma LExp_deriv_eq {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (M : ℕ) :
    (LExp p M).derivative = GPoly M - GPolyP p M := by
  ext k
  have hL : (LExp p M).derivative.coeff k =
      if ¬ p ∣ (k + 1) ∧ k < M then gVal (k + 1) else 0 := by
    unfold LExp
    rw [coeff_derivative, Polynomial.finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq ((Finset.Icc 1 M).filter (fun d => ¬ p ∣ d)) (k + 1)]
    by_cases hcond : ¬ p ∣ (k + 1) ∧ k < M
    · have hmem : k + 1 ∈ (Finset.Icc 1 M).filter (fun d => ¬ p ∣ d) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcond.1⟩
      rw [if_pos hmem, if_pos hcond]
      have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
    · have hnot : k + 1 ∉ (Finset.Icc 1 M).filter (fun d => ¬ p ∣ d) := by
        intro hm
        rcases Finset.mem_filter.mp hm with ⟨hI, hnd⟩
        exact hcond ⟨hnd, by have := (Finset.mem_Icc.mp hI).2; omega⟩
      rw [if_neg hnot, if_neg hcond, zero_mul]
  rw [hL, coeff_sub, coeff_GPoly, coeff_GPolyP hp.one_le]
  by_cases hk : k < M
  · by_cases hdvd : p ∣ (k + 1)
    · rw [if_neg (by tauto), if_pos hk, if_pos ⟨hdvd, hk⟩]
      rcases hdvd with ⟨q, hq⟩
      rw [hq, Nat.mul_div_cancel_left q hp.pos, gVal_mul_odd hp_odd q, sub_self]
    · rw [if_pos ⟨hdvd, hk⟩, if_pos hk, if_neg (by tauto), sub_zero]
  · rw [if_neg (by tauto), if_neg hk, if_neg (by tauto), sub_zero]

private lemma one_sub_X_sq_mul_GPoly (M : ℕ) :
    ∀ k < M, ((1 - X ^ 2 : ℚ[X]) * GPoly M).coeff k = (C (10 : ℚ) + C (2 : ℚ) * X).coeff k := by
  intro k hk
  rw [sub_mul, one_mul, coeff_sub, coeff_X_pow_mul', coeff_add, coeff_C, coeff_C_mul, coeff_X]
  rcases k with _ | _ | k
  · simp [coeff_GPoly M 0, hk, gVal]
  · simp [coeff_GPoly M 1, hk, gVal]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      show 2 ≤ k + 2 by omega, show (1 : ℕ) ≠ k + 1 + 1 by omega, mul_zero, add_zero]
    rw [coeff_GPoly M (k + 2), coeff_GPoly M (k + 2 - 2), if_pos hk, if_pos (by omega)]
    unfold gVal
    have hmod : (k + 2 + 1) % 2 = (k + 2 - 2 + 1) % 2 := by omega
    rw [hmod, sub_self]

private lemma one_sub_X_two_p_mul_GPolyP {p : ℕ} (hp : 1 ≤ p) (M : ℕ) :
    ∀ k < M, ((1 - X ^ (2 * p) : ℚ[X]) * GPolyP p M).coeff k =
      (X ^ (p - 1) * (C (10 : ℚ) + C (2 : ℚ) * X ^ p)).coeff k := by
  intro k hk
  rw [sub_mul, one_mul, coeff_sub, coeff_X_pow_mul']
  have hRHS : (X ^ (p - 1) * (C (10 : ℚ) + C (2 : ℚ) * X ^ p)).coeff k =
      (if k = p - 1 then (10 : ℚ) else 0) + (if k = 2 * p - 1 then (2 : ℚ) else 0) := by
    have hrew : X ^ (p - 1) * (C (10 : ℚ) + C (2 : ℚ) * X ^ p) =
        C (10 : ℚ) * X ^ (p - 1) + C (2 : ℚ) * X ^ (2 * p - 1) := by
      have hexp : p - 1 + p = 2 * p - 1 := by omega
      calc X ^ (p - 1) * (C (10 : ℚ) + C (2 : ℚ) * X ^ p)
          = C (10 : ℚ) * X ^ (p - 1) + C (2 : ℚ) * (X ^ (p - 1) * X ^ p) := by ring
        _ = C (10 : ℚ) * X ^ (p - 1) + C (2 : ℚ) * X ^ (2 * p - 1) := by rw [← pow_add, hexp]
    rw [hrew, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  rw [hRHS, coeff_GPolyP hp]
  by_cases hk2p : 2 * p ≤ k
  · rw [if_pos hk2p, coeff_GPolyP hp]
    have hne1 : k ≠ p - 1 := by omega
    have hne2 : k ≠ 2 * p - 1 := by omega
    rw [if_neg hne1, if_neg hne2, add_zero]
    have hdvd_iff : p ∣ (k - 2 * p + 1) ↔ p ∣ (k + 1) := by
      have heq : k + 1 = (k - 2 * p + 1) + 2 * p := by omega
      rw [heq]
      exact (Nat.dvd_add_left (dvd_mul_left p 2)).symm
    by_cases hd : p ∣ (k + 1)
    · have hd' : p ∣ (k - 2 * p + 1) := hdvd_iff.mpr hd
      rw [if_pos ⟨hd, hk⟩, if_pos ⟨hd', by omega⟩]
      have hdiv : (k + 1) / p = (k - 2 * p + 1) / p + 2 := by
        have heq : k + 1 = (k - 2 * p + 1) + 2 * p := by omega
        rw [heq, Nat.add_mul_div_right _ _ (by omega)]
      rw [hdiv]
      unfold gVal
      have hmod : ((k - 2 * p + 1) / p + 2) % 2 = ((k - 2 * p + 1) / p) % 2 := by omega
      rw [hmod, sub_self]
    · have hd' : ¬ p ∣ (k - 2 * p + 1) := fun h => hd (hdvd_iff.mp h)
      rw [if_neg (by tauto), if_neg (by tauto), sub_self]
  · rw [if_neg hk2p, sub_zero]
    by_cases h1 : k = p - 1
    · subst h1
      have hne : p - 1 ≠ 2 * p - 1 := by omega
      rw [if_pos rfl, if_neg hne, add_zero]
      have hadd : p - 1 + 1 = p := by omega
      rw [hadd, if_pos ⟨dvd_rfl, hk⟩, Nat.div_self (by omega)]
      simp [gVal]
    · by_cases h2 : k = 2 * p - 1
      · subst h2
        rw [if_neg h1, if_pos rfl, zero_add]
        have hadd : 2 * p - 1 + 1 = 2 * p := by omega
        rw [hadd, if_pos ⟨dvd_mul_left p 2, hk⟩, Nat.mul_div_cancel _ (by omega)]
        simp [gVal]
      · rw [if_neg h1, if_neg h2, add_zero]
        have hnd : ¬ p ∣ (k + 1) := by
          intro hd
          rcases hd with ⟨q, hq⟩
          have hq2 : q ≤ 2 := by nlinarith
          interval_cases q <;> omega
        rw [if_neg (by tauto)]

private lemma EExp_deriv_eq (p n M : ℕ) :
    ∀ k < M, ((EExp p n M).derivative - C ((n * p : ℕ) : ℚ) * (LExp p M).derivative * EExp p n M).coeff k = 0 := by
  intro k hk
  have hd : (EExp p n M).derivative =
      C ((n * p : ℕ) : ℚ) * (LExp p M).derivative *
        (EExp p n M - C (((n * p : ℕ) : ℚ) ^ M / (M.factorial : ℚ)) * (LExp p M) ^ M) := by
    unfold EExp
    conv_rhs => rw [Finset.sum_range_succ, add_sub_cancel_right]
    rw [Polynomial.derivative_sum]
    have hsplit : (∑ m ∈ Finset.range (M + 1),
        (C (((n * p : ℕ) : ℚ) ^ m / (m.factorial : ℚ)) * (LExp p M) ^ m).derivative) =
        ∑ m ∈ Finset.range M,
          C ((n * p : ℕ) : ℚ) * (LExp p M).derivative *
            (C (((n * p : ℕ) : ℚ) ^ m / (m.factorial : ℚ)) * (LExp p M) ^ m) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, map_one, mul_one,
        Polynomial.derivative_one, add_zero]
      refine Finset.sum_congr rfl ?_
      intro m _
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow]
      have hfac : (((m + 1).factorial : ℕ) : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hcoef : C (((n * p : ℕ) : ℚ) ^ (m + 1) / (((m + 1).factorial : ℕ) : ℚ)) * ((m + 1 : ℕ) : ℚ[X]) =
          C ((n * p : ℕ) : ℚ) * C (((n * p : ℕ) : ℚ) ^ m / (m.factorial : ℚ)) := by
        rw [← Polynomial.C_eq_natCast, ← map_mul, ← map_mul]
        congr 1
        rw [pow_succ, hfac]
        field_simp
      calc C (((n * p : ℕ) : ℚ) ^ (m + 1) / (((m + 1).factorial : ℕ) : ℚ)) *
            (((m + 1 : ℕ) : ℚ[X]) * (LExp p M) ^ (m + 1 - 1) * (LExp p M).derivative)
          = (C (((n * p : ℕ) : ℚ) ^ (m + 1) / (((m + 1).factorial : ℕ) : ℚ)) * ((m + 1 : ℕ) : ℚ[X])) *
            (LExp p M) ^ m * (LExp p M).derivative := by
              rw [Nat.add_sub_cancel]; ring
        _ = C ((n * p : ℕ) : ℚ) * (LExp p M).derivative *
            (C (((n * p : ℕ) : ℚ) ^ m / (m.factorial : ℚ)) * (LExp p M) ^ m) := by
              rw [hcoef]; ring
    rw [hsplit, ← Finset.mul_sum]
  rw [hd]
  have hrew : C ((n * p : ℕ) : ℚ) * (LExp p M).derivative *
        (EExp p n M - C (((n * p : ℕ) : ℚ) ^ M / (M.factorial : ℚ)) * (LExp p M) ^ M) -
      C ((n * p : ℕ) : ℚ) * (LExp p M).derivative * EExp p n M =
      -(C ((n * p : ℕ) : ℚ) * (LExp p M).derivative *
        C (((n * p : ℕ) : ℚ) ^ M / (M.factorial : ℚ))) * (LExp p M) ^ M := by ring
  rw [hrew, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_eq_zero ?_
  intro x hx
  have hxk : x ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
  rw [coeff_pow_eq_zero_of_lt (LExp_coeff_zero p M) (by omega), mul_zero]

private lemma EExp_coeff_zero (p n M : ℕ) : (EExp p n M).coeff 0 = 1 := by
  unfold EExp
  rw [Polynomial.finsetSum_coeff, Finset.sum_range_succ']
  have hrest : ∑ m ∈ Finset.range M,
      (C (((n * p : ℕ) : ℚ) ^ (m + 1) / (((m + 1).factorial : ℕ) : ℚ)) * (LExp p M) ^ (m + 1)).coeff 0 = 0 := by
    refine Finset.sum_eq_zero ?_
    intro m _
    rw [coeff_C_mul, coeff_pow_eq_zero_of_lt (LExp_coeff_zero p M) (Nat.succ_pos m), mul_zero]
  rw [hrest, zero_add]
  simp

private lemma cPoly_factorization {p n M : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hn : 1 ≤ n) :
    PolyEqMod M (cPoly (n * p) M) ((cPoly n M).comp (X ^ p) * EExp p n M) := by
  set U : ℚ[X] := (1 + X : ℚ[X]) ^ (4 * n * p) * (1 - X ^ p : ℚ[X]) ^ (6 * n)
  set V : ℚ[X] := (1 + X ^ p : ℚ[X]) ^ (4 * n) * (1 - X : ℚ[X]) ^ (6 * n * p) * EExp p n M
  have hU0 : U.coeff 0 = 1 := by
    dsimp [U]
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_mul, eval_pow, eval_pow]
    simp [zero_pow hp.ne_zero]
  have hV0 : V.coeff 0 = 1 := by
    dsimp [V]
    have hE0 : (EExp p n M).eval 0 = 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, EExp_coeff_zero]
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_mul, eval_mul, eval_pow, eval_pow, hE0]
    simp [zero_pow hp.ne_zero]
  have hUV : PolyEqMod M U V := by
    refine polyEqMod_of_log_deriv_eq hU0 hV0 ?_
    set W : ℚ[X] := (1 - X ^ 2 : ℚ[X]) * (1 - X ^ (2 * p) : ℚ[X])
    have hW0 : W.coeff 0 ≠ 0 := by
      dsimp [W]
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp [zero_pow (by omega : 2 ≠ 0), zero_pow (by have := hp.pos; omega : 2 * p ≠ 0)]
    suffices hW : ∀ k < M, (W * (U.derivative * V - U * V.derivative)).coeff k = 0 by
      have hW' : ∀ k < M, ((C (W.coeff 0)⁻¹ * W) * (U.derivative * V - U * V.derivative)).coeff k = 0 := by
        intro k hk
        rw [mul_assoc, coeff_C_mul, hW k hk, mul_zero]
      have hW0' : (C (W.coeff 0)⁻¹ * W).coeff 0 = 1 := by
        rw [coeff_C_mul, inv_mul_cancel₀ hW0]
      exact coeff_eq_zero_of_mul_unit_coeff_zero hW0' hW'
    have hUderiv : W * U.derivative =
        C ((n * p : ℕ) : ℚ) *
          (C (4 : ℚ) * (1 - X : ℚ[X]) * (1 - X ^ (2 * p) : ℚ[X]) -
           C (6 : ℚ) * (1 - X ^ 2 : ℚ[X]) * X ^ (p - 1) * (1 + X ^ p : ℚ[X])) * U := by
      have hdU : U.derivative =
          ((4 * n * p : ℕ) : ℚ[X]) * (1 + X : ℚ[X]) ^ (4 * n * p - 1) * (1 - X ^ p : ℚ[X]) ^ (6 * n) -
          ((6 * n * p : ℕ) : ℚ[X]) * (1 + X : ℚ[X]) ^ (4 * n * p) * (1 - X ^ p : ℚ[X]) ^ (6 * n - 1) * X ^ (p - 1) := by
        dsimp [U]
        rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_pow]
        simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_one,
          Polynomial.derivative_X, Polynomial.derivative_X_pow, zero_add, zero_sub,
          Polynomial.C_eq_natCast]
        push_cast
        ring
      rw [hdU]
      have h4np : 1 ≤ 4 * n * p := by have := hp.pos; nlinarith
      have h6n : 1 ≤ 6 * n := by omega
      have h1 : (1 - X ^ 2 : ℚ[X]) * (1 + X : ℚ[X]) ^ (4 * n * p - 1) =
          (1 - X : ℚ[X]) * (1 + X : ℚ[X]) ^ (4 * n * p) := by
        have : (1 + X : ℚ[X]) ^ (4 * n * p) = (1 + X : ℚ[X]) * (1 + X : ℚ[X]) ^ (4 * n * p - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel h4np]
        rw [this]; ring
      have h2 : (1 - X ^ (2 * p) : ℚ[X]) * (1 - X ^ p : ℚ[X]) ^ (6 * n - 1) =
          (1 + X ^ p : ℚ[X]) * (1 - X ^ p : ℚ[X]) ^ (6 * n) := by
        have hsq : (1 - X ^ (2 * p) : ℚ[X]) = (1 + X ^ p : ℚ[X]) * (1 - X ^ p : ℚ[X]) := by
          have : (X : ℚ[X]) ^ (2 * p) = ((X : ℚ[X]) ^ p) ^ 2 := by rw [← pow_mul, mul_comm]
          rw [this]; ring
        have hpow : (1 - X ^ p : ℚ[X]) ^ (6 * n) = (1 - X ^ p : ℚ[X]) * (1 - X ^ p : ℚ[X]) ^ (6 * n - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel h6n]
        rw [hsq, hpow]; ring
      dsimp [W, U]
      rw [mul_sub]
      have t1 : (1 - X ^ 2 : ℚ[X]) * (1 - X ^ (2 * p) : ℚ[X]) *
          (((4 * n * p : ℕ) : ℚ[X]) * (1 + X : ℚ[X]) ^ (4 * n * p - 1) * (1 - X ^ p : ℚ[X]) ^ (6 * n)) =
          ((4 * n * p : ℕ) : ℚ[X]) * (1 - X ^ (2 * p) : ℚ[X]) *
            ((1 - X ^ 2 : ℚ[X]) * (1 + X : ℚ[X]) ^ (4 * n * p - 1)) * (1 - X ^ p : ℚ[X]) ^ (6 * n) := by ring
      have t2 : (1 - X ^ 2 : ℚ[X]) * (1 - X ^ (2 * p) : ℚ[X]) *
          (((6 * n * p : ℕ) : ℚ[X]) * (1 + X : ℚ[X]) ^ (4 * n * p) * (1 - X ^ p : ℚ[X]) ^ (6 * n - 1) * X ^ (p - 1)) =
          ((6 * n * p : ℕ) : ℚ[X]) * (1 - X ^ 2 : ℚ[X]) * (1 + X : ℚ[X]) ^ (4 * n * p) *
            ((1 - X ^ (2 * p) : ℚ[X]) * (1 - X ^ p : ℚ[X]) ^ (6 * n - 1)) * X ^ (p - 1) := by ring
      rw [t1, t2, h1, h2]
      simp only [map_natCast, map_ofNat]
      push_cast
      ring
    have hVderiv : ∀ k < M,
        (W * V.derivative -
          C ((n * p : ℕ) : ℚ) *
            (C (4 : ℚ) * (1 - X ^ 2 : ℚ[X]) * X ^ (p - 1) * (1 - X ^ p : ℚ[X]) -
             C (6 : ℚ) * (1 + X : ℚ[X]) * (1 - X ^ (2 * p) : ℚ[X]) +
             W * (LExp p M).derivative) * V).coeff k = 0 := by
      have hdV0 : ((1 + X ^ p : ℚ[X]) ^ (4 * n) * (1 - X : ℚ[X]) ^ (6 * n * p)).derivative =
          ((4 * n * p : ℕ) : ℚ[X]) * (1 + X ^ p : ℚ[X]) ^ (4 * n - 1) * X ^ (p - 1) * (1 - X : ℚ[X]) ^ (6 * n * p) -
          ((6 * n * p : ℕ) : ℚ[X]) * (1 + X ^ p : ℚ[X]) ^ (4 * n) * (1 - X : ℚ[X]) ^ (6 * n * p - 1) := by
        rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_pow]
        simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_one,
          Polynomial.derivative_X, Polynomial.derivative_X_pow, zero_add, zero_sub,
          Polynomial.C_eq_natCast]
        push_cast
        ring
      have h4n : 1 ≤ 4 * n := by omega
      have h6np : 1 ≤ 6 * n * p := by have := hp.pos; nlinarith
      have h1 : (1 - X ^ (2 * p) : ℚ[X]) * (1 + X ^ p : ℚ[X]) ^ (4 * n - 1) =
          (1 - X ^ p : ℚ[X]) * (1 + X ^ p : ℚ[X]) ^ (4 * n) := by
        have hsq : (1 - X ^ (2 * p) : ℚ[X]) = (1 - X ^ p : ℚ[X]) * (1 + X ^ p : ℚ[X]) := by
          have : (X : ℚ[X]) ^ (2 * p) = ((X : ℚ[X]) ^ p) ^ 2 := by rw [← pow_mul, mul_comm]
          rw [this]; ring
        have hpow : (1 + X ^ p : ℚ[X]) ^ (4 * n) = (1 + X ^ p : ℚ[X]) * (1 + X ^ p : ℚ[X]) ^ (4 * n - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel h4n]
        rw [hsq, hpow]; ring
      have h2 : (1 - X ^ 2 : ℚ[X]) * (1 - X : ℚ[X]) ^ (6 * n * p - 1) =
          (1 + X : ℚ[X]) * (1 - X : ℚ[X]) ^ (6 * n * p) := by
        have hpow : (1 - X : ℚ[X]) ^ (6 * n * p) = (1 - X : ℚ[X]) * (1 - X : ℚ[X]) ^ (6 * n * p - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel h6np]
        rw [hpow]; ring
      have hW0 : W * ((1 + X ^ p : ℚ[X]) ^ (4 * n) * (1 - X : ℚ[X]) ^ (6 * n * p)).derivative =
          C ((n * p : ℕ) : ℚ) *
            (C (4 : ℚ) * (1 - X ^ 2 : ℚ[X]) * X ^ (p - 1) * (1 - X ^ p : ℚ[X]) -
             C (6 : ℚ) * (1 + X : ℚ[X]) * (1 - X ^ (2 * p) : ℚ[X])) *
            ((1 + X ^ p : ℚ[X]) ^ (4 * n) * (1 - X : ℚ[X]) ^ (6 * n * p)) := by
        rw [hdV0]
        dsimp [W]
        rw [mul_sub]
        have t1 : (1 - X ^ 2 : ℚ[X]) * (1 - X ^ (2 * p) : ℚ[X]) *
            (((4 * n * p : ℕ) : ℚ[X]) * (1 + X ^ p : ℚ[X]) ^ (4 * n - 1) * X ^ (p - 1) * (1 - X : ℚ[X]) ^ (6 * n * p)) =
            ((4 * n * p : ℕ) : ℚ[X]) * (1 - X ^ 2 : ℚ[X]) *
              ((1 - X ^ (2 * p) : ℚ[X]) * (1 + X ^ p : ℚ[X]) ^ (4 * n - 1)) * X ^ (p - 1) * (1 - X : ℚ[X]) ^ (6 * n * p) := by ring
        have t2 : (1 - X ^ 2 : ℚ[X]) * (1 - X ^ (2 * p) : ℚ[X]) *
            (((6 * n * p : ℕ) : ℚ[X]) * (1 + X ^ p : ℚ[X]) ^ (4 * n) * (1 - X : ℚ[X]) ^ (6 * n * p - 1)) =
            ((6 * n * p : ℕ) : ℚ[X]) * (1 - X ^ (2 * p) : ℚ[X]) * (1 + X ^ p : ℚ[X]) ^ (4 * n) *
              ((1 - X ^ 2 : ℚ[X]) * (1 - X : ℚ[X]) ^ (6 * n * p - 1)) := by ring
        rw [t1, t2, h1, h2]
        simp only [map_natCast, map_ofNat]
        push_cast
        ring
      have hdiff_eq : W * V.derivative -
          C ((n * p : ℕ) : ℚ) *
            (C (4 : ℚ) * (1 - X ^ 2 : ℚ[X]) * X ^ (p - 1) * (1 - X ^ p : ℚ[X]) -
             C (6 : ℚ) * (1 + X : ℚ[X]) * (1 - X ^ (2 * p) : ℚ[X]) +
             W * (LExp p M).derivative) * V =
          W * ((1 + X ^ p : ℚ[X]) ^ (4 * n) * (1 - X : ℚ[X]) ^ (6 * n * p)) *
            ((EExp p n M).derivative - C ((n * p : ℕ) : ℚ) * (LExp p M).derivative * EExp p n M) := by
        have hVdef : V = ((1 + X ^ p : ℚ[X]) ^ (4 * n) * (1 - X : ℚ[X]) ^ (6 * n * p)) * EExp p n M := rfl
        conv_lhs => rw [hVdef, Polynomial.derivative_mul]
        calc W * (((1 + X ^ p : ℚ[X]) ^ (4 * n) * (1 - X : ℚ[X]) ^ (6 * n * p)).derivative * EExp p n M +
              (1 + X ^ p : ℚ[X]) ^ (4 * n) * (1 - X : ℚ[X]) ^ (6 * n * p) * (EExp p n M).derivative) -
            C ((n * p : ℕ) : ℚ) *
              (C (4 : ℚ) * (1 - X ^ 2 : ℚ[X]) * X ^ (p - 1) * (1 - X ^ p : ℚ[X]) -
               C (6 : ℚ) * (1 + X : ℚ[X]) * (1 - X ^ (2 * p) : ℚ[X]) +
               W * (LExp p M).derivative) *
              ((1 + X ^ p : ℚ[X]) ^ (4 * n) * (1 - X : ℚ[X]) ^ (6 * n * p) * EExp p n M)
            = (W * ((1 + X ^ p : ℚ[X]) ^ (4 * n) * (1 - X : ℚ[X]) ^ (6 * n * p)).derivative) * EExp p n M +
              W * ((1 + X ^ p : ℚ[X]) ^ (4 * n) * (1 - X : ℚ[X]) ^ (6 * n * p)) * (EExp p n M).derivative -
            C ((n * p : ℕ) : ℚ) *
              (C (4 : ℚ) * (1 - X ^ 2 : ℚ[X]) * X ^ (p - 1) * (1 - X ^ p : ℚ[X]) -
               C (6 : ℚ) * (1 + X : ℚ[X]) * (1 - X ^ (2 * p) : ℚ[X]) +
               W * (LExp p M).derivative) *
              ((1 + X ^ p : ℚ[X]) ^ (4 * n) * (1 - X : ℚ[X]) ^ (6 * n * p) * EExp p n M) := by ring
          _ = W * ((1 + X ^ p : ℚ[X]) ^ (4 * n) * (1 - X : ℚ[X]) ^ (6 * n * p)) *
              ((EExp p n M).derivative - C ((n * p : ℕ) : ℚ) * (LExp p M).derivative * EExp p n M) := by
              rw [hW0]; ring
      intro k hk
      rw [hdiff_eq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_eq_zero ?_
      intro x hx
      have hxk : x ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      rw [EExp_deriv_eq p n M (k - x) (by omega), mul_zero]
    have hLcancel : ∀ k < M,
        ((1 - X ^ (2 * p) : ℚ[X]) * (C (10 : ℚ) + C (2 : ℚ) * X) -
         (1 - X ^ 2 : ℚ[X]) * X ^ (p - 1) * (C (10 : ℚ) + C (2 : ℚ) * X ^ p) -
         W * (LExp p M).derivative).coeff k = 0 := by
      intro k hk
      rw [LExp_deriv_eq hp hp_odd M]
      have hrew : (1 - X ^ (2 * p) : ℚ[X]) * (C (10 : ℚ) + C (2 : ℚ) * X) -
          (1 - X ^ 2 : ℚ[X]) * X ^ (p - 1) * (C (10 : ℚ) + C (2 : ℚ) * X ^ p) -
          W * (GPoly M - GPolyP p M) =
          (1 - X ^ (2 * p) : ℚ[X]) * ((C (10 : ℚ) + C (2 : ℚ) * X) - (1 - X ^ 2 : ℚ[X]) * GPoly M) -
          (1 - X ^ 2 : ℚ[X]) * (X ^ (p - 1) * (C (10 : ℚ) + C (2 : ℚ) * X ^ p) -
            (1 - X ^ (2 * p) : ℚ[X]) * GPolyP p M) := by
        dsimp [W]; ring
      rw [hrew, coeff_sub, coeff_mul, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have h1 : ∑ x ∈ Finset.range (k + 1),
          (1 - X ^ (2 * p) : ℚ[X]).coeff x *
            ((C (10 : ℚ) + C (2 : ℚ) * X) - (1 - X ^ 2 : ℚ[X]) * GPoly M).coeff (k - x) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro x hx
        have hxk : x ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        have h0 : ((C (10 : ℚ) + C (2 : ℚ) * X) - (1 - X ^ 2 : ℚ[X]) * GPoly M).coeff (k - x) = 0 := by
          rw [coeff_sub, one_sub_X_sq_mul_GPoly M (k - x) (by omega), sub_self]
        rw [h0, mul_zero]
      have h2 : ∑ x ∈ Finset.range (k + 1),
          (1 - X ^ 2 : ℚ[X]).coeff x *
            (X ^ (p - 1) * (C (10 : ℚ) + C (2 : ℚ) * X ^ p) -
              (1 - X ^ (2 * p) : ℚ[X]) * GPolyP p M).coeff (k - x) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro x hx
        have hxk : x ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        have h0 : (X ^ (p - 1) * (C (10 : ℚ) + C (2 : ℚ) * X ^ p) -
              (1 - X ^ (2 * p) : ℚ[X]) * GPolyP p M).coeff (k - x) = 0 := by
          rw [coeff_sub, one_sub_X_two_p_mul_GPolyP hp.one_le M (k - x) (by omega), sub_self]
        rw [h0, mul_zero]
      rw [h1, h2, sub_self]
    intro k hk
    set RemV : ℚ[X] := W * V.derivative -
      C ((n * p : ℕ) : ℚ) *
        (C (4 : ℚ) * (1 - X ^ 2 : ℚ[X]) * X ^ (p - 1) * (1 - X ^ p : ℚ[X]) -
         C (6 : ℚ) * (1 + X : ℚ[X]) * (1 - X ^ (2 * p) : ℚ[X]) +
         W * (LExp p M).derivative) * V
    have hsplit : W * (U.derivative * V - U * V.derivative) =
        C ((n * p : ℕ) : ℚ) * U * V *
          ((1 - X ^ (2 * p) : ℚ[X]) * (C (10 : ℚ) + C (2 : ℚ) * X) -
           (1 - X ^ 2 : ℚ[X]) * X ^ (p - 1) * (C (10 : ℚ) + C (2 : ℚ) * X ^ p) -
           W * (LExp p M).derivative) -
        U * RemV := by
      have hWV : W * V.derivative =
          RemV + C ((n * p : ℕ) : ℚ) *
            (C (4 : ℚ) * (1 - X ^ 2 : ℚ[X]) * X ^ (p - 1) * (1 - X ^ p : ℚ[X]) -
             C (6 : ℚ) * (1 + X : ℚ[X]) * (1 - X ^ (2 * p) : ℚ[X]) +
             W * (LExp p M).derivative) * V := by
        dsimp [RemV]; ring
      calc W * (U.derivative * V - U * V.derivative)
          = (W * U.derivative) * V - U * (W * V.derivative) := by ring
        _ = (C ((n * p : ℕ) : ℚ) *
              (C (4 : ℚ) * (1 - X : ℚ[X]) * (1 - X ^ (2 * p) : ℚ[X]) -
               C (6 : ℚ) * (1 - X ^ 2 : ℚ[X]) * X ^ (p - 1) * (1 + X ^ p : ℚ[X])) * U) * V -
            U * (RemV + C ((n * p : ℕ) : ℚ) *
              (C (4 : ℚ) * (1 - X ^ 2 : ℚ[X]) * X ^ (p - 1) * (1 - X ^ p : ℚ[X]) -
               C (6 : ℚ) * (1 + X : ℚ[X]) * (1 - X ^ (2 * p) : ℚ[X]) +
               W * (LExp p M).derivative) * V) := by rw [hUderiv, hWV]
        _ = C ((n * p : ℕ) : ℚ) * U * V *
              ((1 - X ^ (2 * p) : ℚ[X]) * (C (10 : ℚ) + C (2 : ℚ) * X) -
               (1 - X ^ 2 : ℚ[X]) * X ^ (p - 1) * (C (10 : ℚ) + C (2 : ℚ) * X ^ p) -
               W * (LExp p M).derivative) -
            U * RemV := by
              simp only [map_ofNat]; ring
    rw [hsplit, coeff_sub, coeff_mul, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have h1 : ∑ x ∈ Finset.range (k + 1),
        (C ((n * p : ℕ) : ℚ) * U * V).coeff x *
          ((1 - X ^ (2 * p) : ℚ[X]) * (C (10 : ℚ) + C (2 : ℚ) * X) -
           (1 - X ^ 2 : ℚ[X]) * X ^ (p - 1) * (C (10 : ℚ) + C (2 : ℚ) * X ^ p) -
           W * (LExp p M).derivative).coeff (k - x) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro x hx
      have hxk : x ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      rw [hLcancel (k - x) (by omega), mul_zero]
    have h2 : ∑ x ∈ Finset.range (k + 1), U.coeff x * RemV.coeff (k - x) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro x hx
      have hxk : x ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      rw [hVderiv (k - x) (by omega), mul_zero]
    rw [h1, h2, sub_self]
  -- Now multiply U ≡ V by invOneSubPowSucc (6*n*p - 1) M * (invOneSubPowSucc (6*n - 1) M).comp (X ^ p)
  have hinv_p : PolyEqMod M ((1 - X ^ p : ℚ[X]) ^ (6 * n) * (invOneSubPowSucc (6 * n - 1) M).comp (X ^ p)) 1 := by
    have hcomp := polyEqMod_comp (u := (X ^ p : ℚ[X])) (by rw [coeff_X_pow, if_neg (Ne.symm hp.ne_zero)])
      (one_sub_X_pow_mul_invOneSubPowSucc (6 * n - 1) M)
    rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.one_comp,
        Polynomial.X_comp] at hcomp
    have h6 : 6 * n - 1 + 1 = 6 * n := by omega
    rwa [h6] at hcomp
  have hinv_np : PolyEqMod M ((1 - X : ℚ[X]) ^ (6 * n * p) * invOneSubPowSucc (6 * n * p - 1) M) 1 := by
    have h6pos : 1 ≤ 6 * n * p := by have := hp.pos; nlinarith
    have h6 : 6 * n * p - 1 + 1 = 6 * n * p := by omega
    simpa [h6] using one_sub_X_pow_mul_invOneSubPowSucc (6 * n * p - 1) M
  have hLHS : PolyEqMod M (U * (invOneSubPowSucc (6 * n * p - 1) M * (invOneSubPowSucc (6 * n - 1) M).comp (X ^ p)))
      (cPoly (n * p) M) := by
    dsimp [U, cPoly]
    have hrew : (1 + X : ℚ[X]) ^ (4 * n * p) * (1 - X ^ p : ℚ[X]) ^ (6 * n) *
        (invOneSubPowSucc (6 * n * p - 1) M * (invOneSubPowSucc (6 * n - 1) M).comp (X ^ p)) =
        ((1 + X : ℚ[X]) ^ (4 * (n * p)) * invOneSubPowSucc (6 * (n * p) - 1) M) *
        ((1 - X ^ p : ℚ[X]) ^ (6 * n) * (invOneSubPowSucc (6 * n - 1) M).comp (X ^ p)) := by
      have h1 : 4 * (n * p) = 4 * n * p := by ring
      have h2 : 6 * (n * p) = 6 * n * p := by ring
      rw [h1, h2]; ring
    rw [hrew]
    simpa using polyEqMod_mul (polyEqMod_refl M _) hinv_p
  have hRHS : PolyEqMod M (V * (invOneSubPowSucc (6 * n * p - 1) M * (invOneSubPowSucc (6 * n - 1) M).comp (X ^ p)))
      ((cPoly n M).comp (X ^ p) * EExp p n M) := by
    dsimp [V, cPoly]
    rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp]
    have hrew : (1 + X ^ p : ℚ[X]) ^ (4 * n) * (1 - X : ℚ[X]) ^ (6 * n * p) * EExp p n M *
        (invOneSubPowSucc (6 * n * p - 1) M * (invOneSubPowSucc (6 * n - 1) M).comp (X ^ p)) =
        ((1 + X ^ p : ℚ[X]) ^ (4 * n) * (invOneSubPowSucc (6 * n - 1) M).comp (X ^ p) * EExp p n M) *
        ((1 - X : ℚ[X]) ^ (6 * n * p) * invOneSubPowSucc (6 * n * p - 1) M) := by ring
    rw [hrew]
    simpa using polyEqMod_mul (polyEqMod_refl M _) hinv_np
  exact polyEqMod_trans (polyEqMod_symm hLHS)
    (polyEqMod_trans (polyEqMod_mul hUV (polyEqMod_refl M _)) hRHS)

private lemma coeff_comp_X_pow {p : ℕ} (hp : 1 ≤ p) (P : ℚ[X]) (k : ℕ) :
    (P.comp (X ^ p)).coeff k = if p ∣ k then P.coeff (k / p) else 0 := by
  have hu0 : (X ^ p : ℚ[X]).coeff 0 = 0 := by rw [coeff_X_pow, if_neg (by omega)]
  rw [coeff_comp_of_coeff_zero hu0 (N := k) le_rfl]
  have hpow : ∀ e : ℕ, ((X ^ p : ℚ[X]) ^ e).coeff k = if p * e = k then 1 else 0 := by
    intro e
    rw [← pow_mul, coeff_X_pow]
    by_cases h : p * e = k
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  simp_rw [hpow]
  by_cases hd : p ∣ k
  · rw [if_pos hd]
    rcases hd with ⟨q, rfl⟩
    have hq_le : q ≤ p * q := Nat.le_mul_of_pos_left q hp
    rw [Nat.mul_div_cancel_left q hp]
    rw [Finset.sum_eq_single q]
    · simp
    · intro e _ hne
      have : p * e ≠ p * q := fun h => hne (Nat.eq_of_mul_eq_mul_left hp h)
      simp [this]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hq_le)) hnot
  · rw [if_neg hd]
    refine Finset.sum_eq_zero ?_
    intro e _
    have hne : p * e ≠ k := fun h => hd ⟨e, h.symm⟩
    simp [hne]

private lemma cCoeff_diff_eq_sum {p n j M : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hn : 1 ≤ n) (hjM : p * j ≤ M) :
    (cCoeff (n * p) (p * j) : ℚ) - (cCoeff n j : ℚ) =
      ∑ i ∈ Finset.range j, (cCoeff n i : ℚ) * (EExp p n M).coeff (p * (j - i)) := by
  have hfac := cPoly_factorization (M := M) hp hp_odd hn (p * j) hjM
  rw [coeff_cPoly hjM, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hfac
  have hsum : (∑ a ∈ Finset.range (p * j + 1),
      ((cPoly n M).comp (X ^ p)).coeff a * (EExp p n M).coeff (p * j - a)) =
      ∑ i ∈ Finset.range (j + 1), (cCoeff n i : ℚ) * (EExp p n M).coeff (p * (j - i)) := by
    have hfilt : (∑ a ∈ Finset.range (p * j + 1),
        ((cPoly n M).comp (X ^ p)).coeff a * (EExp p n M).coeff (p * j - a)) =
        ∑ a ∈ (Finset.range (p * j + 1)).filter (fun a => p ∣ a),
          ((cPoly n M).comp (X ^ p)).coeff a * (EExp p n M).coeff (p * j - a) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro a ha hnot
      have hnd : ¬ p ∣ a := fun hd => hnot (Finset.mem_filter.mpr ⟨ha, hd⟩)
      rw [coeff_comp_X_pow hp.one_le, if_neg hnd, zero_mul]
    rw [hfilt]
    symm
    refine Finset.sum_nbij (fun i => p * i) ?_ ?_ ?_ ?_
    · intro i hi
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_right p i⟩
      have := Nat.mul_le_mul_left p hij
      omega
    · intro i1 _ i2 _ heq
      exact Nat.eq_of_mul_eq_mul_left hp.pos heq
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨har, hd⟩
      rcases hd with ⟨i, rfl⟩
      have hij : i ≤ j := by
        have hlt : p * i < p * j + 1 := Finset.mem_range.mp har
        have hle : p * i ≤ p * j := by omega
        exact Nat.le_of_mul_le_mul_left hle hp.pos
      exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hij), rfl⟩
    · intro i hi
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [coeff_comp_X_pow hp.one_le, if_pos (dvd_mul_right p i),
          Nat.mul_div_cancel_left i hp.pos,
          coeff_cPoly (le_trans (Nat.le_mul_of_pos_left i hp.pos) (le_trans (Nat.mul_le_mul_left p hij) hjM)),
          ← Nat.mul_sub_left_distrib]
  rw [hsum, Finset.sum_range_succ, Nat.sub_self, Nat.mul_zero, EExp_coeff_zero, mul_one] at hfac
  linarith

/-! #### Harmonic sum mod `p ^ K` via unit bijection `u ↦ 2 u` -/

private lemma zmod_sum_units_inv_sq_eq_zero {p K : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    have : NeZero (p ^ K) := ⟨pow_ne_zero K hp.ne_zero⟩
    (∑ u : (ZMod (p ^ K))ˣ, (((u⁻¹ : (ZMod (p ^ K))ˣ) : ZMod (p ^ K)) ^ 2)) = 0 := by
  have : NeZero (p ^ K) := ⟨pow_ne_zero K hp.ne_zero⟩
  have hcop2 : Nat.Coprime 2 (p ^ K) := (hp.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (by omega) h; omega)).symm.pow_right K
  have hcop3 : Nat.Coprime 3 (p ^ K) := (hp.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (by omega) h; omega)).symm.pow_right K
  set u2 : (ZMod (p ^ K))ˣ := ZMod.unitOfCoprime 2 hcop2
  set u3 : (ZMod (p ^ K))ˣ := ZMod.unitOfCoprime 3 hcop3
  set S : ZMod (p ^ K) := ∑ u : (ZMod (p ^ K))ˣ, (((u⁻¹ : (ZMod (p ^ K))ˣ) : ZMod (p ^ K)) ^ 2)
  have hshift : S = ∑ u : (ZMod (p ^ K))ˣ, ((((u2 * u)⁻¹ : (ZMod (p ^ K))ˣ) : ZMod (p ^ K)) ^ 2) :=
    (Equiv.sum_comp (Equiv.mulLeft u2) (fun u : (ZMod (p ^ K))ˣ => (((u⁻¹ : (ZMod (p ^ K))ˣ) : ZMod (p ^ K)) ^ 2))).symm
  have hS_eq : S = (((u2⁻¹ : (ZMod (p ^ K))ˣ) : ZMod (p ^ K)) ^ 2) * S := by
    calc S = ∑ u : (ZMod (p ^ K))ˣ, ((((u2 * u)⁻¹ : (ZMod (p ^ K))ˣ) : ZMod (p ^ K)) ^ 2) := hshift
      _ = ∑ u : (ZMod (p ^ K))ˣ, (((u2⁻¹ : (ZMod (p ^ K))ˣ) : ZMod (p ^ K)) ^ 2) *
            (((u⁻¹ : (ZMod (p ^ K))ˣ) : ZMod (p ^ K)) ^ 2) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [mul_inv_rev, Units.val_mul, mul_comm, mul_pow]
      _ = (((u2⁻¹ : (ZMod (p ^ K))ˣ) : ZMod (p ^ K)) ^ 2) * S := by rw [← Finset.mul_sum]
  have hu2_val : (u2 : ZMod (p ^ K)) = 2 := ZMod.coe_unitOfCoprime 2 hcop2
  have hu2_mul : (u2 : ZMod (p ^ K)) * ((u2⁻¹ : (ZMod (p ^ K))ˣ) : ZMod (p ^ K)) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h4S : (4 : ZMod (p ^ K)) * S = S := by
    have h4 : (4 : ZMod (p ^ K)) = (u2 : ZMod (p ^ K)) ^ 2 := by
      rw [hu2_val]; norm_num
    calc (4 : ZMod (p ^ K)) * S
        = (u2 : ZMod (p ^ K)) ^ 2 * ((((u2⁻¹ : (ZMod (p ^ K))ˣ) : ZMod (p ^ K)) ^ 2) * S) := by rw [h4, ← hS_eq]
      _ = ((u2 : ZMod (p ^ K)) * ((u2⁻¹ : (ZMod (p ^ K))ˣ) : ZMod (p ^ K))) ^ 2 * S := by rw [← mul_assoc, ← mul_pow]
      _ = S := by rw [hu2_mul, one_pow, one_mul]
  have h3S : (3 : ZMod (p ^ K)) * S = 0 := by
    have : (3 : ZMod (p ^ K)) * S = (4 : ZMod (p ^ K)) * S - S := by ring
    rw [this, h4S, sub_self]
  have hu3_val : (u3 : ZMod (p ^ K)) = 3 := ZMod.coe_unitOfCoprime 3 hcop3
  have hu3_mul : ((u3⁻¹ : (ZMod (p ^ K))ˣ) : ZMod (p ^ K)) * (3 : ZMod (p ^ K)) = 1 := by
    rw [← hu3_val, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc S = 1 * S := (one_mul S).symm
    _ = ((u3⁻¹ : (ZMod (p ^ K))ˣ) : ZMod (p ^ K)) * ((3 : ZMod (p ^ K)) * S) := by
          rw [← mul_assoc, hu3_mul]
    _ = 0 := by rw [h3S, mul_zero]

private lemma isPDvdZ_sum_inv_sq_block {p K : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hK : 1 ≤ K) :
    IsPDvdZ p K (∑ u ∈ (Finset.Ico 1 (p ^ K)).filter (fun u => ¬ p ∣ u), (1 : ℚ) / ((u : ℚ) ^ 2)) := by
  have : NeZero (p ^ K) := ⟨pow_ne_zero K hp.ne_zero⟩
  set s := (Finset.Ico 1 (p ^ K)).filter (fun u => ¬ p ∣ u)
  have hndvd : ∀ u ∈ s, ¬ p ∣ u ^ 2 := by
    intro u hu hd
    exact (Finset.mem_filter.mp hu).2 (hp.dvd_of_dvd_pow hd)
  set N : ℕ := ∑ u ∈ s, ∏ r ∈ s.erase u, r ^ 2
  set D : ℕ := ∏ u ∈ s, u ^ 2
  have hD_ndvd : ¬ p ∣ D := by
    intro hd
    rcases (hp.prime.dvd_finsetProd_iff _).mp hd with ⟨u, hu, hdu⟩
    exact hndvd u hu hdu
  have hD_ne : (D : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (fun h0 => hD_ndvd (h0 ▸ dvd_zero p))
  have hsum_eq : (∑ u ∈ s, (1 : ℚ) / ((u : ℚ) ^ 2)) = (N : ℚ) / (D : ℚ) := by
    rw [eq_div_iff hD_ne, Finset.sum_mul]
    dsimp [N]
    push_cast
    refine Finset.sum_congr rfl ?_
    intro u hu
    have hu_ne : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1).1; omega)
    have hD_split : (D : ℚ) = (u : ℚ) ^ 2 * ∏ r ∈ s.erase u, (r : ℚ) ^ 2 := by
      dsimp [D]
      rw [← Finset.mul_prod_erase s (fun r => r ^ 2) hu]
      push_cast; rfl
    rw [hD_split]
    field_simp
  have hN_dvd : p ^ K ∣ N := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hD_cast : ∀ (u : (ZMod (p ^ K))ˣ), (u : ZMod (p ^ K)).val ∈ s →
        (∏ r ∈ s.erase (u : ZMod (p ^ K)).val, (r : ZMod (p ^ K)) ^ 2) =
        (D : ZMod (p ^ K)) * (((u⁻¹ : (ZMod (p ^ K))ˣ) : ZMod (p ^ K)) ^ 2) := by
      intro u hu
      have hu_mul : (u : ZMod (p ^ K)) * ((u⁻¹ : (ZMod (p ^ K))ˣ) : ZMod (p ^ K)) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hD_eq : (D : ZMod (p ^ K)) =
          ((u : ZMod (p ^ K)).val : ZMod (p ^ K)) ^ 2 *
            ∏ r ∈ s.erase (u : ZMod (p ^ K)).val, (r : ZMod (p ^ K)) ^ 2 := by
        dsimp [D]
        rw [← Finset.mul_prod_erase s (fun r => r ^ 2) hu]
        push_cast; rfl
      rw [ZMod.natCast_zmod_val] at hD_eq
      calc (∏ r ∈ s.erase (u : ZMod (p ^ K)).val, (r : ZMod (p ^ K)) ^ 2)
          = ((u : ZMod (p ^ K)) * ((u⁻¹ : (ZMod (p ^ K))ˣ) : ZMod (p ^ K))) ^ 2 *
              ∏ r ∈ s.erase (u : ZMod (p ^ K)).val, (r : ZMod (p ^ K)) ^ 2 := by
              rw [hu_mul, one_pow, one_mul]
        _ = ((u : ZMod (p ^ K)) ^ 2 * ∏ r ∈ s.erase (u : ZMod (p ^ K)).val, (r : ZMod (p ^ K)) ^ 2) *
              (((u⁻¹ : (ZMod (p ^ K))ˣ) : ZMod (p ^ K)) ^ 2) := by ring
        _ = (D : ZMod (p ^ K)) * (((u⁻¹ : (ZMod (p ^ K))ˣ) : ZMod (p ^ K)) ^ 2) := by rw [← hD_eq]
    have hN_cast : (N : ZMod (p ^ K)) =
        (D : ZMod (p ^ K)) * ∑ u : (ZMod (p ^ K))ˣ, (((u⁻¹ : (ZMod (p ^ K))ˣ) : ZMod (p ^ K)) ^ 2) := by
      dsimp [N]
      rw [Nat.cast_sum, Finset.mul_sum]
      symm
      refine Finset.sum_nbij (fun u : (ZMod (p ^ K))ˣ => (u : ZMod (p ^ K)).val) ?_ ?_ ?_ ?_
      · intro u _
        have hlt : (u : ZMod (p ^ K)).val < p ^ K := ZMod.val_lt _
        have hcop : Nat.Coprime (u : ZMod (p ^ K)).val (p ^ K) := by
          have hunit : IsUnit ((u : ZMod (p ^ K)).val : ZMod (p ^ K)) := by
            rw [ZMod.natCast_zmod_val]; exact u.isUnit
          exact (ZMod.isUnit_iff_coprime _ _).mp hunit
        have hnd : ¬ p ∣ (u : ZMod (p ^ K)).val := by
          intro hd
          have hp_dvd_pk : p ∣ p ^ K := dvd_pow_self p (by omega)
          exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hd hp_dvd_pk)
        have hpos : 1 ≤ (u : ZMod (p ^ K)).val := by
          by_contra h0; push Not at h0
          have hv0 : (u : ZMod (p ^ K)).val = 0 := by omega
          exact hnd (hv0 ▸ dvd_zero p)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpos, hlt⟩, hnd⟩
      · intro u1 _ u2 _ heq
        ext
        exact ZMod.val_injective (p ^ K) heq
      · intro a ha
        rcases Finset.mem_filter.mp ha with ⟨hIco, hnd⟩
        rcases Finset.mem_Ico.mp hIco with ⟨_, halt⟩
        have hcop : Nat.Coprime a (p ^ K) :=
          (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right K
        refine ⟨ZMod.unitOfCoprime a hcop, Finset.mem_univ _, ?_⟩
        dsimp only
        rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt halt]
      · intro u _
        have hmem : (u : ZMod (p ^ K)).val ∈ s := by
          have hlt : (u : ZMod (p ^ K)).val < p ^ K := ZMod.val_lt _
          have hcop : Nat.Coprime (u : ZMod (p ^ K)).val (p ^ K) := by
            have hunit : IsUnit ((u : ZMod (p ^ K)).val : ZMod (p ^ K)) := by
              rw [ZMod.natCast_zmod_val]; exact u.isUnit
            exact (ZMod.isUnit_iff_coprime _ _).mp hunit
          have hnd : ¬ p ∣ (u : ZMod (p ^ K)).val := by
            intro hd
            have hp_dvd_pk : p ∣ p ^ K := dvd_pow_self p (by omega)
            exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hd hp_dvd_pk)
          have hpos : 1 ≤ (u : ZMod (p ^ K)).val := by
            by_contra h0; push Not at h0
            have hv0 : (u : ZMod (p ^ K)).val = 0 := by omega
            exact hnd (hv0 ▸ dvd_zero p)
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpos, hlt⟩, hnd⟩
        push_cast
        exact (hD_cast u hmem).symm
    rw [hN_cast, zmod_sum_units_inv_sq_eq_zero hp hp5, mul_zero]
  exact ⟨(N : ℤ), (D : ℤ), fun h => hD_ndvd (Int.ofNat_dvd.mp h), Int.ofNat_dvd.mpr hN_dvd, by push_cast; exact hsum_eq⟩

private lemma isPDvdZ_sum_inv_pair {p j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (_hj : 1 ≤ j) :
    IsPDvdZ p (1 + padicValNat p j)
      (∑ d ∈ (Finset.Ico 1 (p * j)).filter (fun d => ¬ p ∣ d),
        (1 : ℚ) / ((d : ℚ) * ((p * j - d : ℕ) : ℚ))) := by
  have : Fact p.Prime := ⟨hp⟩
  set K := 1 + padicValNat p j
  have hK1 : 1 ≤ K := by omega
  have hpK_dvd : p ^ K ∣ p * j := by
    have h1 : p ^ padicValNat p j ∣ j := pow_padicValNat_dvd
    have h2 : p ^ K = p * p ^ padicValNat p j := by
      dsimp [K]; rw [add_comm, pow_succ, mul_comm]
    rw [h2]
    exact Nat.mul_dvd_mul_left p h1
  set S := (Finset.Ico 1 (p * j)).filter (fun d => ¬ p ∣ d)
  have hdiff : IsPDvdZ p K (∑ d ∈ S, ((1 : ℚ) / ((d : ℚ) * ((p * j - d : ℕ) : ℚ)) + (1 : ℚ) / ((d : ℚ) ^ 2))) := by
    refine isPDvdZ_sum hp S _ ?_
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hIco, hnd⟩
    rcases Finset.mem_Ico.mp hIco with ⟨hd1, hdpj⟩
    have hnd_sub : ¬ p ∣ (p * j - d) := by
      intro hsub
      have hadd : (p * j - d) + d = p * j := Nat.sub_add_cancel (le_of_lt hdpj)
      exact hnd ((Nat.dvd_add_right hsub).mp (hadd.symm ▸ dvd_mul_right p j))
    have hdenom_ndvd : ¬ p ∣ (d ^ 2 * (p * j - d)) := by
      intro hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact hnd (hp.dvd_of_dvd_pow h1)
      · exact hnd_sub h2
    have hrew : (1 : ℚ) / ((d : ℚ) * ((p * j - d : ℕ) : ℚ)) + (1 : ℚ) / ((d : ℚ) ^ 2) =
        ((p * j : ℕ) : ℚ) / (((d ^ 2 * (p * j - d) : ℕ) : ℚ)) := by
      have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsub_ne : ((p * j - d : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hden : (((d ^ 2 * (p * j - d) : ℕ) : ℚ)) = (d : ℚ) ^ 2 * ((p * j - d : ℕ) : ℚ) := by
        push_cast; rfl
      have hcast : ((p * j - d : ℕ) : ℚ) = ((p * j : ℕ) : ℚ) - (d : ℚ) := by
        rw [Nat.cast_sub (le_of_lt hdpj)]
      rw [hden]
      rw [hcast] at hsub_ne ⊢
      field_simp
      ring
    rw [hrew]
    exact isPDvdZ_div_coprime_nat hp hdenom_ndvd (isPDvdZ_natCast hp (p * j) hpK_dvd)
  have hsq : IsPDvdZ p K (∑ d ∈ S, (1 : ℚ) / ((d : ℚ) ^ 2)) := by
    rcases hpK_dvd with ⟨m, hm⟩
    have hblock_shift : ∀ b : ℕ,
        IsPDvdZ p K (∑ u ∈ (Finset.Ico 1 (p ^ K)).filter (fun u => ¬ p ∣ u),
          (1 : ℚ) / (((b * p ^ K + u : ℕ) : ℚ) ^ 2)) := by
      intro b
      set U := (Finset.Ico 1 (p ^ K)).filter (fun u => ¬ p ∣ u)
      have h0 := isPDvdZ_sum_inv_sq_block hp hp5 hK1
      have hshift_diff : IsPDvdZ p K (∑ u ∈ U,
          ((1 : ℚ) / (((b * p ^ K + u : ℕ) : ℚ) ^ 2) - (1 : ℚ) / ((u : ℚ) ^ 2))) := by
        refine isPDvdZ_sum hp U _ ?_
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hIco, hnd⟩
        rcases Finset.mem_Ico.mp hIco with ⟨hu1, _⟩
        have hnd_sh : ¬ p ∣ (b * p ^ K + u) := by
          intro hsh
          have hp_pk : p ∣ b * p ^ K := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) b
          exact hnd ((Nat.dvd_add_right hp_pk).mp hsh)
        have hden_ndvd : ¬ p ∣ ((b * p ^ K + u) ^ 2 * u ^ 2) := by
          intro hdvd
          rcases hp.dvd_mul.mp hdvd with h1 | h2
          · exact hnd_sh (hp.dvd_of_dvd_pow h1)
          · exact hnd (hp.dvd_of_dvd_pow h2)
        have hnum_dvd : ((p ^ K : ℕ) : ℤ) ∣
            ((u : ℤ) ^ 2 - ((b * p ^ K + u : ℕ) : ℤ) ^ 2) := by
          refine ⟨-(b : ℤ) * ((b : ℤ) * ((p ^ K : ℕ) : ℤ) + 2 * (u : ℤ)), ?_⟩
          push_cast; ring
        have hrew : (1 : ℚ) / (((b * p ^ K + u : ℕ) : ℚ) ^ 2) - (1 : ℚ) / ((u : ℚ) ^ 2) =
            ((((u : ℤ) ^ 2 - ((b * p ^ K + u : ℕ) : ℤ) ^ 2 : ℤ) : ℚ)) /
              ((((b * p ^ K + u) ^ 2 * u ^ 2 : ℕ) : ℚ)) := by
          have hu_ne : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hsh_ne : ((b * p ^ K + u : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast
          field_simp
        rw [hrew]
        exact isPDvdZ_div_coprime_nat hp hden_ndvd (isPDvdZ_intCast hp _ hnum_dvd)
      have hcomb := isPDvdZ_add hp hshift_diff h0
      rw [← Finset.sum_add_distrib] at hcomb
      simpa using hcomb
    have hsplit_S : (∑ d ∈ S, (1 : ℚ) / ((d : ℚ) ^ 2)) =
        ∑ b ∈ Finset.range m,
          ∑ u ∈ (Finset.Ico 1 (p ^ K)).filter (fun u => ¬ p ∣ u),
            (1 : ℚ) / (((b * p ^ K + u : ℕ) : ℚ) ^ 2) := by
      have hpK_pos : 0 < p ^ K := pow_pos hp.pos K
      rw [Finset.sum_sigma']
      symm
      refine Finset.sum_nbij (fun x : Σ _ : ℕ, ℕ => x.1 * p ^ K + x.2) ?_ ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_sigma.mp hx with ⟨hb, hu⟩
        have hbm : x.1 < m := Finset.mem_range.mp hb
        rcases Finset.mem_filter.mp hu with ⟨hIco, hnd⟩
        rcases Finset.mem_Ico.mp hIco with ⟨hu1, hult⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, ?_⟩, ?_⟩
        · have hle : x.1 * p ^ K + p ^ K ≤ m * p ^ K := by
            have : (x.1 + 1) * p ^ K ≤ m * p ^ K := Nat.mul_le_mul_right (p ^ K) (by omega)
            linarith
          have : m * p ^ K = p * j := by linarith [hm, mul_comm m (p ^ K)]
          omega
        · intro hd
          have hp_pk : p ∣ x.1 * p ^ K := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) x.1
          exact hnd ((Nat.dvd_add_right hp_pk).mp hd)
      · intro x1 hx1 x2 hx2 heq
        dsimp only at heq
        rcases Finset.mem_filter.mp (Finset.mem_sigma.mp hx1).2 with ⟨hIco1, _⟩
        rcases Finset.mem_filter.mp (Finset.mem_sigma.mp hx2).2 with ⟨hIco2, _⟩
        have hu1 : x1.2 < p ^ K := (Finset.mem_Ico.mp hIco1).2
        have hu2 : x2.2 < p ^ K := (Finset.mem_Ico.mp hIco2).2
        have hq : x1.1 = x2.1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (x1.1 + 1) * p ^ K ≤ x2.1 * p ^ K := Nat.mul_le_mul_right (p ^ K) (by omega)
            nlinarith
          · have : (x2.1 + 1) * p ^ K ≤ x1.1 * p ^ K := Nat.mul_le_mul_right (p ^ K) (by omega)
            nlinarith
        have hr : x1.2 = x2.2 := by rw [hq] at heq; omega
        cases x1; cases x2; simp only at hq hr; subst hq; subst hr; rfl
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hIco, hnd⟩
        rcases Finset.mem_Ico.mp hIco with ⟨hd1, hdpj⟩
        set b := d / p ^ K
        set u := d % p ^ K
        have hbu : b * p ^ K + u = d := by
          dsimp [b, u]
          rw [mul_comm]
          exact Nat.div_add_mod d (p ^ K)
        have hult : u < p ^ K := Nat.mod_lt d hpK_pos
        have hbm : b < m := by
          dsimp [b]
          exact (Nat.div_lt_iff_lt_mul hpK_pos).mpr (by rw [mul_comm, ← hm]; exact hdpj)
        have hnd_u : ¬ p ∣ u := by
          intro hdu
          have hp_pk : p ∣ b * p ^ K := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) b
          exact hnd (hbu ▸ dvd_add hp_pk hdu)
        have hu1 : 1 ≤ u := by
          by_contra h0
          have hu0 : u = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
          exact hnd_u (hu0 ▸ dvd_zero p)
        exact ⟨⟨b, u⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hbm,
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hu1, hult⟩, hnd_u⟩⟩, hbu⟩
      · intro _ _; rfl
    rw [hsplit_S]
    exact isPDvdZ_sum hp (Finset.range m) _ fun b _ => hblock_shift b
  have hsub := isPDvdZ_sub hp hdiff hsq
  rw [← Finset.sum_sub_distrib] at hsub
  simpa using hsub

private lemma isPDvdZ_LExp_sq_coeff {p j M : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hj : 1 ≤ j) (hjM : p * j ≤ M) :
    IsPDvdZ p (1 + padicValNat p j) (((LExp p M) ^ 2).coeff (p * j)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hLcoeff : ∀ d ≤ M, (LExp p M).coeff d =
      if 1 ≤ d ∧ ¬ p ∣ d then gVal d / (d : ℚ) else 0 := by
    intro d hdM
    unfold LExp
    rw [Polynomial.finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq ((Finset.Icc 1 M).filter (fun e => ¬ p ∣ e)) d]
    by_cases hc : 1 ≤ d ∧ ¬ p ∣ d
    · rw [if_pos (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc.1, hdM⟩, hc.2⟩), if_pos hc]
    · rw [if_neg (fun hm => hc ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1, (Finset.mem_filter.mp hm).2⟩), if_neg hc]
  have hsq_eq : ((LExp p M) ^ 2).coeff (p * j) =
      ∑ d ∈ (Finset.Ico 1 (p * j)).filter (fun d => ¬ p ∣ d),
        (gVal d * gVal (p * j - d)) * ((1 : ℚ) / ((d : ℚ) * ((p * j - d : ℕ) : ℚ))) := by
    rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hfilt : (∑ d ∈ Finset.range (p * j + 1), (LExp p M).coeff d * (LExp p M).coeff (p * j - d)) =
        ∑ d ∈ (Finset.Ico 1 (p * j)).filter (fun d => ¬ p ∣ d),
          (LExp p M).coeff d * (LExp p M).coeff (p * j - d) := by
      symm
      refine Finset.sum_subset ?_ ?_
      · intro d hd
        have hlt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hd).1).2
        exact Finset.mem_range.mpr (by omega)
      · intro d hd hnot
        have hd_le : d ≤ p * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        by_cases hc : 1 ≤ d ∧ d < p * j ∧ ¬ p ∣ d
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hc.1, hc.2.1⟩, hc.2.2⟩) hnot
        · by_cases hd0 : d = 0
          · subst hd0; rw [LExp_coeff_zero, zero_mul]
          · by_cases hdpj : d = p * j
            · subst hdpj; rw [Nat.sub_self, LExp_coeff_zero, mul_zero]
            · have hpd : p ∣ d := by
                by_contra hnd; exact hc ⟨by omega, by omega, hnd⟩
              rw [hLcoeff d (by omega), if_neg (by tauto), zero_mul]
    rw [hfilt]
    refine Finset.sum_congr rfl ?_
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hIco, hnd⟩
    rcases Finset.mem_Ico.mp hIco with ⟨hd1, hdpj⟩
    have hnd_sub : ¬ p ∣ (p * j - d) := by
      intro hsub
      have hadd : (p * j - d) + d = p * j := Nat.sub_add_cancel (le_of_lt hdpj)
      exact hnd ((Nat.dvd_add_right hsub).mp (hadd.symm ▸ dvd_mul_right p j))
    rw [hLcoeff d (by omega), if_pos ⟨hd1, hnd⟩, hLcoeff (p * j - d) (by omega),
        if_pos ⟨by omega, hnd_sub⟩]
    ring
  rw [hsq_eq]
  set S := (Finset.Ico 1 (p * j)).filter (fun d => ¬ p ∣ d)
  by_cases hj_odd : j % 2 = 1
  · -- Odd j: p * j is odd, so d and p * j - d have opposite parity; gVal d * gVal (p*j - d) = 20!
    have hpj_odd : (p * j) % 2 = 1 := by rw [Nat.mul_mod, hp_odd, hj_odd]
    have hconst : (∑ d ∈ S, (gVal d * gVal (p * j - d)) * ((1 : ℚ) / ((d : ℚ) * ((p * j - d : ℕ) : ℚ)))) =
        ((20 : ℕ) : ℚ) * ∑ d ∈ S, (1 : ℚ) / ((d : ℚ) * ((p * j - d : ℕ) : ℚ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro d hd
      have hdpj : d < p * j := (Finset.mem_Ico.mp (Finset.mem_filter.mp hd).1).2
      have hprod : gVal d * gVal (p * j - d) = 20 := by
        unfold gVal
        have hpar : d % 2 = 0 ∨ d % 2 = 1 := Nat.mod_two_eq_zero_or_one d
        rcases hpar with h0 | h1
        · have hsub1 : (p * j - d) % 2 = 1 := by omega
          rw [if_neg (by omega), if_pos hsub1]; norm_num
        · have hsub0 : (p * j - d) % 2 = 0 := by omega
          rw [if_pos h1, if_neg (by omega)]; norm_num
      rw [hprod]; norm_num
    rw [hconst]
    simpa [Nat.zero_add] using isPDvdZ_mul hp (isPDvdZ_natCast_zero hp 20) (isPDvdZ_sum_inv_pair hp hp5 hj)
  · -- Even j = 2 * j0: split into even d (100 vs 4!)
    have hj_even : j % 2 = 0 := by omega
    set j0 := j / 2
    have hj_eq : j = 2 * j0 := by omega
    have hj0_pos : 1 ≤ j0 := by omega
    have hv_eq : padicValNat p j = padicValNat p j0 := by
      rw [hj_eq, padicValNat.mul (by omega) (by omega),
          padicValNat.eq_zero_of_not_dvd (fun h => by have := Nat.le_of_dvd (by omega) h; omega),
          zero_add]
    set Seven := S.filter (fun d => d % 2 = 0)
    have hsplit : (∑ d ∈ S, (gVal d * gVal (p * j - d)) * ((1 : ℚ) / ((d : ℚ) * ((p * j - d : ℕ) : ℚ)))) =
        ((100 : ℕ) : ℚ) * (∑ d ∈ S, (1 : ℚ) / ((d : ℚ) * ((p * j - d : ℕ) : ℚ))) -
        ((96 : ℕ) : ℚ) * (∑ d ∈ Seven, (1 : ℚ) / ((d : ℚ) * ((p * j - d : ℕ) : ℚ))) := by
      have hdecomp := (Finset.sum_filter_add_sum_filter_not S (fun d => d % 2 = 0)
        (fun d => (gVal d * gVal (p * j - d)) * ((1 : ℚ) / ((d : ℚ) * ((p * j - d : ℕ) : ℚ))))).symm
      have hdecomp1 := (Finset.sum_filter_add_sum_filter_not S (fun d => d % 2 = 0)
        (fun d => (1 : ℚ) / ((d : ℚ) * ((p * j - d : ℕ) : ℚ)))).symm
      have hev : (∑ d ∈ Seven, (gVal d * gVal (p * j - d)) * ((1 : ℚ) / ((d : ℚ) * ((p * j - d : ℕ) : ℚ)))) =
          (4 : ℚ) * ∑ d ∈ Seven, (1 : ℚ) / ((d : ℚ) * ((p * j - d : ℕ) : ℚ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hdS, hd0⟩
        have hdpj : d < p * j := (Finset.mem_Ico.mp (Finset.mem_filter.mp hdS).1).2
        have hpj0 : (p * j) % 2 = 0 := by rw [Nat.mul_mod, hj_even, mul_zero]; rfl
        have hsub0 : (p * j - d) % 2 = 0 := by omega
        unfold gVal
        rw [if_neg (by omega), if_neg (by omega)]; ring
      have hodd : (∑ d ∈ S.filter (fun d => ¬ d % 2 = 0),
          (gVal d * gVal (p * j - d)) * ((1 : ℚ) / ((d : ℚ) * ((p * j - d : ℕ) : ℚ)))) =
          (100 : ℚ) * ∑ d ∈ S.filter (fun d => ¬ d % 2 = 0), (1 : ℚ) / ((d : ℚ) * ((p * j - d : ℕ) : ℚ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hdS, hd1⟩
        have hdpj : d < p * j := (Finset.mem_Ico.mp (Finset.mem_filter.mp hdS).1).2
        have hpj0 : (p * j) % 2 = 0 := by rw [Nat.mul_mod, hj_even, mul_zero]; rfl
        have hsub1 : (p * j - d) % 2 = 1 := by omega
        unfold gVal
        rw [if_pos (by omega), if_pos hsub1]; ring
      rw [hdecomp, hdecomp1, hev, hodd]
      norm_num
      ring
    have hpj_eq : p * j = 2 * (p * j0) := by rw [hj_eq]; ring
    have heven_eq : (∑ d ∈ Seven, (1 : ℚ) / ((d : ℚ) * ((p * j - d : ℕ) : ℚ))) =
        (∑ e ∈ (Finset.Ico 1 (p * j0)).filter (fun e => ¬ p ∣ e),
          (1 : ℚ) / ((e : ℚ) * ((p * j0 - e : ℕ) : ℚ))) / ((4 : ℕ) : ℚ) := by
      rw [Finset.sum_div]
      symm
      refine Finset.sum_nbij (fun e => 2 * e) ?_ ?_ ?_ ?_
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨hIco, hnd⟩
        rcases Finset.mem_Ico.mp hIco with ⟨he1, he_lt⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
        intro hd
        rcases hp.dvd_mul.mp hd with h2 | he'
        · have := Nat.le_of_dvd (by omega) h2; omega
        · exact hnd he'
      · intro e1 _ e2 _ heq; dsimp only at heq; omega
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hdS, hd0⟩
        rcases Finset.mem_filter.mp hdS with ⟨hIco, hnd⟩
        rcases Finset.mem_Ico.mp hIco with ⟨hd1, hdpj⟩
        refine ⟨d / 2, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, by dsimp; omega⟩
        intro hde
        have hd_eq : d = 2 * (d / 2) := by omega
        exact hnd (hd_eq ▸ dvd_mul_of_dvd_right hde 2)
      · intro e he
        have he_lt : e < p * j0 := (Finset.mem_Ico.mp (Finset.mem_filter.mp he).1).2
        have hsub : p * j - 2 * e = 2 * (p * j0 - e) := by omega
        rw [hsub]
        push_cast
        ring
    rw [hsplit, heven_eq]
    have h1 : IsPDvdZ p (1 + padicValNat p j)
        (((100 : ℕ) : ℚ) * ∑ d ∈ S, (1 : ℚ) / ((d : ℚ) * ((p * j - d : ℕ) : ℚ))) := by
      simpa [Nat.zero_add] using isPDvdZ_mul hp (isPDvdZ_natCast_zero hp 100) (isPDvdZ_sum_inv_pair hp hp5 hj)
    have h2 : IsPDvdZ p (1 + padicValNat p j)
        (((96 : ℕ) : ℚ) * ((∑ e ∈ (Finset.Ico 1 (p * j0)).filter (fun e => ¬ p ∣ e),
          (1 : ℚ) / ((e : ℚ) * ((p * j0 - e : ℕ) : ℚ))) / ((4 : ℕ) : ℚ))) := by
      have h4ndvd : ¬ p ∣ 4 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
      have h2a := isPDvdZ_div_coprime_nat hp h4ndvd (isPDvdZ_sum_inv_pair hp hp5 hj0_pos)
      rw [← hv_eq] at h2a
      simpa [Nat.zero_add] using isPDvdZ_mul hp (isPDvdZ_natCast_zero hp 96) h2a
    exact isPDvdZ_sub hp h1 h2

private lemma isPDvdZ_EExp_coeff {p n j M : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (_hn : 1 ≤ n) (hj : 1 ≤ j) (hjM : p * j ≤ M) :
    IsPDvdZ p (3 + 2 * padicValNat p n + min (padicValNat p n) (padicValNat p j))
      ((EExp p n M).coeff (p * j)) := by
  have : Fact p.Prime := ⟨hp⟩
  set s := padicValNat p n
  set K := 3 + 2 * s + min s (padicValNat p j)
  have hL0 : ∀ d : ℕ, IsPDvdZ p 0 ((LExp p M).coeff d) := by
    intro d
    unfold LExp
    rw [Polynomial.finsetSum_coeff]
    refine isPDvdZ_sum hp _ _ ?_
    intro e he
    rw [coeff_C_mul_X_pow]
    by_cases hde : d = e
    · rw [if_pos hde]
      have hnd : ¬ p ∣ e := (Finset.mem_filter.mp he).2
      have hg0 : IsPDvdZ p 0 (gVal e) := by
        unfold gVal
        split_ifs
        · exact isPDvdZ_natCast_zero hp 10
        · exact isPDvdZ_natCast_zero hp 2
      exact isPDvdZ_div_coprime_nat hp hnd hg0
    · rw [if_neg hde]; exact isPDvdZ_zero hp
  unfold EExp
  rw [Polynomial.finsetSum_coeff]
  refine isPDvdZ_sum hp (Finset.range (M + 1)) _ ?_
  intro m _
  rw [coeff_C_mul]
  rcases m with _ | _ | _ | m
  · -- m = 0: coeff of 1 at p * j ≥ 1 is 0
    have hpj_ne : p * j ≠ 0 := mul_ne_zero hp.ne_zero (by omega)
    simp only [pow_zero, coeff_one, if_neg hpj_ne, mul_zero]
    exact isPDvdZ_zero hp
  · -- m = 1: (LExp p M).coeff (p * j) = 0 since p ∣ p * j
    have hLpj : (LExp p M).coeff (p * j) = 0 := by
      unfold LExp
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero ?_
      intro d hd
      rw [coeff_C_mul_X_pow]
      have hnd : ¬ p ∣ d := (Finset.mem_filter.mp hd).2
      have hne : p * j ≠ d := fun h => hnd (h ▸ dvd_mul_right p j)
      rw [if_neg hne]
    simp only [Nat.zero_add, pow_one, hLpj, mul_zero]
    exact isPDvdZ_zero hp
  · -- m = 2: ((n*p)^2 / 2) * ((LExp p M)^2).coeff (p * j)
    have hnp_dvd : p ^ (2 * (s + 1)) ∣ (n * p) ^ 2 := by
      have h1 : p ^ (s + 1) ∣ n * p := by
        rw [pow_succ]; exact Nat.mul_dvd_mul_right pow_padicValNat_dvd p
      have h2 := pow_dvd_pow_of_dvd h1 2
      rwa [← pow_mul, mul_comm] at h2
    have h2ndvd : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
    have hfac2 : IsPDvdZ p (2 * (s + 1)) (((n * p : ℕ) : ℚ) ^ 2 / ((Nat.factorial 2 : ℕ) : ℚ)) := by
      have h1 : IsPDvdZ p (2 * (s + 1)) ((((n * p) ^ 2 : ℕ) : ℚ)) := isPDvdZ_natCast hp _ hnp_dvd
      have h2 := isPDvdZ_div_coprime_nat hp (d := 2) h2ndvd h1
      simpa using h2
    have hLsq := isPDvdZ_LExp_sq_coeff hp hp5 hj hjM
    have hprod := isPDvdZ_mul hp hfac2 hLsq
    refine isPDvdZ_mono ?_ hprod
    dsimp [K]; omega
  · -- m + 3 ≥ 3: ((n*p)^(m+3) / (m+3)!) * ((LExp p M)^(m+3)).coeff (p * j)
    set k := m + 3
    have hLpow : IsPDvdZ p 0 (((LExp p M) ^ k).coeff (p * j)) :=
      poly_isPDvdZ_zero_pow hp hL0 k (p * j)
    have hnp_dvd : p ^ (k * (s + 1)) ∣ (n * p) ^ k := by
      have h1 : p ^ (s + 1) ∣ n * p := by
        rw [pow_succ]; exact Nat.mul_dvd_mul_right pow_padicValNat_dvd p
      have h2 := pow_dvd_pow_of_dvd h1 k
      rwa [← pow_mul, mul_comm] at h2
    have hnum : IsPDvdZ p (k * (s + 1)) (((n * p : ℕ) : ℚ) ^ k) := by
      simpa using isPDvdZ_natCast hp ((n * p) ^ k) hnp_dvd
    have hleg : (p - 1) * padicValNat p k.factorial ≤ k := legendre_bound hp
    have hval_le : 3 * s + 3 + padicValNat p k.factorial ≤ k * (s + 1) := by
      have h4 : 4 * padicValNat p k.factorial ≤ k :=
        le_trans (Nat.mul_le_mul_right _ (by omega : 4 ≤ p - 1)) hleg
      have hks : 3 * s ≤ k * s := Nat.mul_le_mul_right s (by omega : 3 ≤ k)
      have hkm : 3 + padicValNat p k.factorial ≤ k := by
        by_cases hk5 : k ≤ 4
        · have hlt : k < p := by omega
          have h0 : padicValNat p k.factorial = 0 :=
            padicValNat.eq_zero_of_not_dvd (fun hd => by
              have := hp.dvd_factorial.mp hd; omega)
          omega
        · omega
      nlinarith
    have hdiv := isPDvdZ_div_nat hp (Nat.factorial_ne_zero k) (isPDvdZ_mono hval_le hnum)
    have hprod := isPDvdZ_mul hp hdiv hLpow
    refine isPDvdZ_mono ?_ hprod
    dsimp [K]; omega

private lemma padicValNat_negChoose_ge_sub {p B b : ℕ} (hp : p.Prime) (hB : 1 ≤ B) (hb : 1 ≤ b) :
    padicValNat p B - padicValNat p b ≤ padicValNat p ((B - 1 + b).choose b) := by
  have : Fact p.Prime := ⟨hp⟩
  have hid : b * (B - 1 + b).choose b = B * (B - 1 + b).choose (b - 1) := by
    have hfac1 := Nat.choose_mul_factorial_mul_factorial (show b ≤ B - 1 + b by omega)
    have hfac2 := Nat.choose_mul_factorial_mul_factorial (show b - 1 ≤ B - 1 + b by omega)
    have hsub1 : B - 1 + b - b = B - 1 := by omega
    have hsub2 : B - 1 + b - (b - 1) = B := by omega
    rw [hsub1] at hfac1
    rw [hsub2] at hfac2
    have hfb : b.factorial = b * (b - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
    have hfB : B.factorial = B * (B - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
    have hpos : 0 < (b - 1).factorial * (B - 1).factorial :=
      mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have heq : b * (B - 1 + b).choose b * ((b - 1).factorial * (B - 1).factorial) =
        B * (B - 1 + b).choose (b - 1) * ((b - 1).factorial * (B - 1).factorial) := by
      calc b * (B - 1 + b).choose b * ((b - 1).factorial * (B - 1).factorial)
          = (B - 1 + b).choose b * (b * (b - 1).factorial) * (B - 1).factorial := by ring
        _ = (B - 1 + b).choose b * b.factorial * (B - 1).factorial := by rw [← hfb]
        _ = (B - 1 + b).factorial := hfac1
        _ = (B - 1 + b).choose (b - 1) * (b - 1).factorial * B.factorial := hfac2.symm
        _ = (B - 1 + b).choose (b - 1) * (b - 1).factorial * (B * (B - 1).factorial) := by rw [hfB]
        _ = B * (B - 1 + b).choose (b - 1) * ((b - 1).factorial * (B - 1).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right hpos heq
  have hch1 : (B - 1 + b).choose b ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hch2 : (B - 1 + b).choose (b - 1) ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hv := congr_arg (padicValNat p) hid
  rw [padicValNat.mul (by omega) hch1, padicValNat.mul (by omega) hch2] at hv
  omega

private lemma isPDvdZ_cCoeff {p n i : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    IsPDvdZ p (padicValNat p n - padicValNat p i) (cCoeff n i : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  unfold cCoeff
  push_cast
  refine isPDvdZ_sum hp (Finset.range (i + 1)) _ ?_
  intro a ha
  have hai : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  set b := i - a
  have hab : a + b = i := by omega
  by_cases hv : padicValNat p n ≤ padicValNat p i
  · rw [Nat.sub_eq_zero_of_le hv]
    exact isPDvdZ_mul hp (isPDvdZ_natCast_zero hp _) (isPDvdZ_natCast_zero hp _)
  · have hlt : padicValNat p i < padicValNat p n := by omega
    have hnotboth : ¬ (p ^ (padicValNat p i + 1) ∣ a ∧ p ^ (padicValNat p i + 1) ∣ b) := by
      intro ⟨hda, hdb⟩
      have hdi : p ^ (padicValNat p i + 1) ∣ i := by
        have := dvd_add hda hdb
        rwa [hab] at this
      have := (padicValNat_dvd_iff_le (by omega : i ≠ 0)).mp hdi
      omega
    by_cases ha_nd : ¬ p ^ (padicValNat p i + 1) ∣ a
    · have ha1 : 1 ≤ a := by
        by_contra h0; push Not at h0
        have ha0 : a = 0 := by omega
        exact ha_nd (ha0 ▸ dvd_zero _)
      have hva : padicValNat p a ≤ padicValNat p i := by
        by_contra hgt; push Not at hgt
        exact ha_nd ((padicValNat_dvd_iff_le (by omega)).mpr (by omega))
      have h4n : padicValNat p n ≤ padicValNat p (4 * n) := by
        rw [padicValNat.mul (by omega) (by omega)]; omega
      have hch := padicValNat_choose_ge_sub hp ha1 (by omega : a ≤ 4 * n)
      have hdvd : p ^ (padicValNat p n - padicValNat p i) ∣ (4 * n).choose a :=
        dvd_trans (Nat.pow_dvd_pow p (by omega)) pow_padicValNat_dvd
      simpa [Nat.add_zero] using isPDvdZ_mul hp (isPDvdZ_natCast hp _ hdvd) (isPDvdZ_natCast_zero hp _)
    · push Not at ha_nd
      have hb_nd : ¬ p ^ (padicValNat p i + 1) ∣ b := fun hdb => hnotboth ⟨ha_nd, hdb⟩
      have hb1 : 1 ≤ b := by
        by_contra h0; push Not at h0
        have hb0 : b = 0 := by omega
        exact hb_nd (hb0 ▸ dvd_zero _)
      have hvb : padicValNat p b ≤ padicValNat p i := by
        by_contra hgt; push Not at hgt
        exact hb_nd ((padicValNat_dvd_iff_le (by omega)).mpr (by omega))
      have h6n : padicValNat p n ≤ padicValNat p (6 * n) := by
        rw [padicValNat.mul (by omega) (by omega)]; omega
      have hch := padicValNat_negChoose_ge_sub hp (by omega : 1 ≤ 6 * n) hb1
      have hdvd : p ^ (padicValNat p n - padicValNat p i) ∣ (6 * n - 1 + b).choose b :=
        dvd_trans (Nat.pow_dvd_pow p (by omega)) pow_padicValNat_dvd
      simpa [Nat.zero_add] using isPDvdZ_mul hp (isPDvdZ_natCast_zero hp _) (isPDvdZ_natCast hp _ hdvd)

private lemma cCoeff_diff_dvd {p n j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : 1 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    IsPDvdZ p (3 + 2 * padicValNat p n + min (padicValNat p n) (padicValNat p j))
      ((cCoeff (n * p) (p * j) : ℚ) - (cCoeff n j : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  set s := padicValNat p n
  set K := 3 + 2 * s + min s (padicValNat p j)
  rw [cCoeff_diff_eq_sum (M := p * j) hp hp_odd hn le_rfl]
  refine isPDvdZ_sum hp (Finset.range j) _ ?_
  intro i hi
  have hij : i < j := Finset.mem_range.mp hi
  have hji1 : 1 ≤ j - i := by omega
  have hE := isPDvdZ_EExp_coeff (M := p * j) hp hp5 hn hji1 (Nat.mul_le_mul_left p (by omega))
  cases i with
  | zero =>
    rw [Nat.sub_zero] at hE
    simpa [Nat.zero_add] using isPDvdZ_mul hp (isPDvdZ_natCast_zero hp (cCoeff n 0)) hE
  | succ i' =>
    set i := i' + 1
    have hci := isPDvdZ_cCoeff hp hn (by omega : 1 ≤ i) (by omega : i ≤ n)
    have hprod := isPDvdZ_mul hp hci hE
    refine isPDvdZ_mono ?_ hprod
    -- Case split on padicValNat p (j - i) vs s and padicValNat p j!
    by_cases h1 : s ≤ padicValNat p (j - i)
    · dsimp [K]; omega
    · by_cases h2 : padicValNat p j ≤ padicValNat p (j - i)
      · dsimp [K]; omega
      · -- padicValNat p (j - i) < padicValNat p j and < s => padicValNat p i = padicValNat p (j - i)!
        have hvi_le : padicValNat p i ≤ padicValNat p (j - i) := by
          by_contra hgt; push Not at hgt
          have hdi : p ^ (padicValNat p (j - i) + 1) ∣ i :=
            (padicValNat_dvd_iff_le (by omega : i ≠ 0)).mpr (by omega)
          have hdj : p ^ (padicValNat p (j - i) + 1) ∣ j :=
            (padicValNat_dvd_iff_le (by omega : j ≠ 0)).mpr (by omega)
          have hdji : p ^ (padicValNat p (j - i) + 1) ∣ (j - i) :=
            Nat.dvd_sub hdj hdi
          have := (padicValNat_dvd_iff_le (by omega : j - i ≠ 0)).mp hdji
          omega
        dsimp [K]; omega

/-! ### Section 8: Final Assembly for OMA.S_oeis_a363990.main -/

private lemma a_step_dvd {p N : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hN : 1 ≤ N) :
    ((p ^ (3 * (padicValNat p N + 1)) : ℕ) : ℤ) ∣
      OMA.S_oeis_a363990.a (N * p) - OMA.S_oeis_a363990.a N := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by omega
  set s := padicValNat p N
  set E := 3 * (s + 1)
  have hNp1 : 1 ≤ N * p := Nat.mul_pos hN hp.pos
  have hvNp : padicValNat p (N * p) = s + 1 := by
    rw [padicValNat.mul (by omega) hp.ne_zero, padicValNat.self hp.one_lt]
  rw [a_eq_conv hNp1, a_eq_conv hN]
  refine isPDvdZ_dvd_int hp ?_
  push_cast
  -- Split the N * p sum into p ∣ k and ¬ p ∣ k
  have hsplit : (∑ k ∈ Finset.range (N * p + 1), (((4 * (N * p)).choose k : ℚ) ^ 2) * (cCoeff (N * p) (N * p - k) : ℚ)) =
      (∑ k ∈ (Finset.range (N * p + 1)).filter (fun k => p ∣ k),
        (((4 * (N * p)).choose k : ℚ) ^ 2) * (cCoeff (N * p) (N * p - k) : ℚ)) +
      (∑ k ∈ (Finset.range (N * p + 1)).filter (fun k => ¬ p ∣ k),
        (((4 * (N * p)).choose k : ℚ) ^ 2) * (cCoeff (N * p) (N * p - k) : ℚ)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hdiv_reindex : (∑ k ∈ (Finset.range (N * p + 1)).filter (fun k => p ∣ k),
        (((4 * (N * p)).choose k : ℚ) ^ 2) * (cCoeff (N * p) (N * p - k) : ℚ)) =
      ∑ k ∈ Finset.range (N + 1),
        (((4 * (N * p)).choose (k * p) : ℚ) ^ 2) * (cCoeff (N * p) (p * (N - k)) : ℚ) := by
    symm
    refine Finset.sum_nbij (fun k => k * p) ?_ ?_ ?_ ?_
    · intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_left p k⟩
      have := Nat.mul_le_mul_right p hkN
      omega
    · intro k1 _ k2 _ heq
      exact Nat.eq_of_mul_eq_mul_right hp.pos heq
    · intro a ha
      rcases Finset.mem_filter.mp ha with ⟨har, hd⟩
      rcases hd with ⟨k, rfl⟩
      have hkN : k ≤ N := by
        have hlt : p * k < N * p + 1 := Finset.mem_range.mp har
        have hle : k * p ≤ N * p := by linarith
        exact Nat.le_of_mul_le_mul_right hle hp.pos
      exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hkN), mul_comm k p⟩
    · intro k hk
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : N * p - k * p = p * (N - k) := by
        rw [← Nat.sub_mul, mul_comm]
      rw [hsub]
  rw [hsplit, hdiv_reindex]
  have hrew : (∑ k ∈ Finset.range (N + 1),
        (((4 * (N * p)).choose (k * p) : ℚ) ^ 2) * (cCoeff (N * p) (p * (N - k)) : ℚ)) +
      (∑ k ∈ (Finset.range (N * p + 1)).filter (fun k => ¬ p ∣ k),
        (((4 * (N * p)).choose k : ℚ) ^ 2) * (cCoeff (N * p) (N * p - k) : ℚ)) -
      (∑ k ∈ Finset.range (N + 1), (((4 * N).choose k : ℚ) ^ 2) * (cCoeff N (N - k) : ℚ)) =
      (∑ k ∈ Finset.range (N + 1),
        ((((4 * (N * p)).choose (k * p) : ℚ) ^ 2) * (cCoeff (N * p) (p * (N - k)) : ℚ) -
         (((4 * N).choose k : ℚ) ^ 2) * (cCoeff N (N - k) : ℚ))) +
      (∑ k ∈ (Finset.range (N * p + 1)).filter (fun k => ¬ p ∣ k),
        (((4 * (N * p)).choose k : ℚ) ^ 2) * (cCoeff (N * p) (N * p - k) : ℚ)) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hrew]
  refine isPDvdZ_add hp ?_ ?_
  · -- Divisible terms: k ∈ range (N + 1)
    refine isPDvdZ_sum hp (Finset.range (N + 1)) _ ?_
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hdecomp : (((4 * (N * p)).choose (k * p) : ℚ) ^ 2) * (cCoeff (N * p) (p * (N - k)) : ℚ) -
        (((4 * N).choose k : ℚ) ^ 2) * (cCoeff N (N - k) : ℚ) =
        ((((4 * (N * p)).choose (k * p) : ℚ) ^ 2 - ((4 * N).choose k : ℚ) ^ 2) *
          (cCoeff (N * p) (p * (N - k)) : ℚ)) +
        (((4 * N).choose k : ℚ) ^ 2 *
          ((cCoeff (N * p) (p * (N - k)) : ℚ) - (cCoeff N (N - k) : ℚ))) := by ring
    rw [hdecomp]
    refine isPDvdZ_add hp ?_ ?_
    · -- Part A: (C(4Np, kp)^2 - C(4N, k)^2) * cCoeff(Np, p(N - k))
      by_cases hk0 : k = 0
      · subst hk0; simp [isPDvdZ_zero hp]
      · have hk1 : 1 ≤ k := by omega
        have hklt : k < 4 * N := by omega
        have hkaz := kazandzidis hp hp3 (by omega : 0 < k) hklt
        have h4Np : 4 * (N * p) = (4 * N) * p := by ring
        rw [h4Np]
        have heps : epsP p = 3 := by dsimp [epsP]; rw [if_neg (by omega)]
        rw [heps] at hkaz
        have hv4N : s ≤ padicValNat p (4 * N) := by
          rw [padicValNat.mul (by omega) (by omega)]; omega
        have hvsub : min s (padicValNat p k) ≤ padicValNat p (4 * N - k) := by
          have hd1 : p ^ min s (padicValNat p k) ∣ 4 * N :=
            dvd_trans (Nat.pow_dvd_pow p (le_trans (min_le_left _ _) hv4N)) pow_padicValNat_dvd
          have hd2 : p ^ min s (padicValNat p k) ∣ k :=
            dvd_trans (Nat.pow_dvd_pow p (min_le_right _ _)) pow_padicValNat_dvd
          exact (padicValNat_dvd_iff_le (by omega : 4 * N - k ≠ 0)).mp (Nat.dvd_sub hd1 hd2)
        have hvch : s - padicValNat p k ≤ padicValNat p ((4 * N).choose k) :=
          le_trans (Nat.sub_le_sub_right hv4N _) (padicValNat_choose_ge_sub hp hk1 (by omega))
        have hdiff_p : IsPDvdZ p (3 + padicValNat p (4 * N) + padicValNat p k +
            padicValNat p (4 * N - k) + padicValNat p ((4 * N).choose k))
            (((4 * N * p).choose (k * p) : ℚ) - ((4 * N).choose k : ℚ)) := by
          simpa using isPDvdZ_intCast hp _ hkaz.2
        have hsum_p : IsPDvdZ p (padicValNat p ((4 * N).choose k))
            (((4 * N * p).choose (k * p) : ℚ) + ((4 * N).choose k : ℚ)) := by
          have h1 : IsPDvdZ p (padicValNat p ((4 * N).choose k)) (((4 * N * p).choose (k * p) : ℚ)) := by
            rw [← hkaz.1]
            exact isPDvdZ_natCast hp _ pow_padicValNat_dvd
          have h2 : IsPDvdZ p (padicValNat p ((4 * N).choose k)) (((4 * N).choose k : ℚ)) :=
            isPDvdZ_natCast hp _ pow_padicValNat_dvd
          exact isPDvdZ_add hp h1 h2
        have hsq_diff : IsPDvdZ p E
            (((4 * N * p).choose (k * p) : ℚ) ^ 2 - ((4 * N).choose k : ℚ) ^ 2) := by
          have hfact : (((4 * N * p).choose (k * p) : ℚ) ^ 2 - ((4 * N).choose k : ℚ) ^ 2) =
              (((4 * N * p).choose (k * p) : ℚ) - ((4 * N).choose k : ℚ)) *
              (((4 * N * p).choose (k * p) : ℚ) + ((4 * N).choose k : ℚ)) := by ring
          rw [hfact]
          refine isPDvdZ_mono ?_ (isPDvdZ_mul hp hdiff_p hsum_p)
          dsimp [E]; omega
        simpa [Nat.add_zero] using isPDvdZ_mul hp hsq_diff (isPDvdZ_natCast_zero hp _)
    · -- Part B: C(4N, k)^2 * (cCoeff(Np, p(N - k)) - cCoeff(N, N - k))
      by_cases hkN_eq : k = N
      · subst hkN_eq
        have hc0 : ∀ m : ℕ, cCoeff m 0 = 1 := fun m => by unfold cCoeff; simp
        rw [Nat.sub_self, Nat.mul_zero, hc0, hc0, sub_self, mul_zero]
        exact isPDvdZ_zero hp
      · set j := N - k
        have hj1 : 1 ≤ j := by omega
        have hjn : j ≤ N := by omega
        have hcdiff := cCoeff_diff_dvd hp hp5 hN hj1 hjn
        by_cases hk0 : k = 0
        · subst hk0
          have hjN : j = N := by omega
          rw [hjN] at hcdiff
          have hcdiff' : IsPDvdZ p E ((cCoeff (N * p) (p * N) : ℚ) - (cCoeff N N : ℚ)) := by
            refine isPDvdZ_mono ?_ hcdiff
            dsimp [E, s]; omega
          simpa [Nat.choose_zero_right, hjN] using hcdiff'
        · have hk1 : 1 ≤ k := by omega
          have hv4N : s ≤ padicValNat p (4 * N) := by
            rw [padicValNat.mul (by omega) (by omega)]; omega
          have hvch : s - padicValNat p k ≤ padicValNat p ((4 * N).choose k) :=
            le_trans (Nat.sub_le_sub_right hv4N _) (padicValNat_choose_ge_sub hp hk1 (by omega))
          have hch_sq : IsPDvdZ p (2 * (s - padicValNat p k)) (((4 * N).choose k : ℚ) ^ 2) := by
            have h1 : IsPDvdZ p (s - padicValNat p k) (((4 * N).choose k : ℚ)) :=
              isPDvdZ_natCast hp _ (dvd_trans (Nat.pow_dvd_pow p hvch) pow_padicValNat_dvd)
            have h2 := isPDvdZ_pow hp h1 2
            simpa [mul_comm] using h2
          have hprod := isPDvdZ_mul hp hch_sq hcdiff
          refine isPDvdZ_mono ?_ hprod
          by_cases hks : s ≤ padicValNat p k
          · have hdj : p ^ s ∣ j := by
              have hdN : p ^ s ∣ N := pow_padicValNat_dvd
              have hdk : p ^ s ∣ k := dvd_trans (Nat.pow_dvd_pow p hks) pow_padicValNat_dvd
              exact Nat.dvd_sub hdN hdk
            have hvj : s ≤ padicValNat p j := (padicValNat_dvd_iff_le (by omega : j ≠ 0)).mp hdj
            dsimp [E, s]; omega
          · have hvk_le_j : padicValNat p k ≤ padicValNat p j := by
              have hdN : p ^ padicValNat p k ∣ N :=
                dvd_trans (Nat.pow_dvd_pow p (by omega)) pow_padicValNat_dvd
              have hdk : p ^ padicValNat p k ∣ k := pow_padicValNat_dvd
              exact (padicValNat_dvd_iff_le (by omega : j ≠ 0)).mp (Nat.dvd_sub hdN hdk)
            dsimp [E, s]; omega
  · -- Non-divisible terms: ¬ p ∣ k
    refine isPDvdZ_sum hp _ _ ?_
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkr, hnd⟩
    have hk_le : k ≤ N * p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
    have hk1 : 1 ≤ k := by
      by_contra h0; push Not at h0
      have hk0 : k = 0 := by omega
      exact hnd (hk0 ▸ dvd_zero p)
    have hvk0 : padicValNat p k = 0 := padicValNat.eq_zero_of_not_dvd hnd
    have h4Np : s + 1 ≤ padicValNat p (4 * (N * p)) := by
      rw [padicValNat.mul (by omega) (by omega), hvNp]; omega
    have hvch : s + 1 ≤ padicValNat p ((4 * (N * p)).choose k) := by
      have := padicValNat_choose_ge_sub hp hk1 (by omega : k ≤ 4 * (N * p))
      omega
    have hch_sq : IsPDvdZ p (2 * (s + 1)) (((4 * (N * p)).choose k : ℚ) ^ 2) := by
      have h1 : IsPDvdZ p (s + 1) (((4 * (N * p)).choose k : ℚ)) :=
        isPDvdZ_natCast hp _ (dvd_trans (Nat.pow_dvd_pow p hvch) pow_padicValNat_dvd)
      simpa [mul_comm] using isPDvdZ_pow hp h1 2
    have hsub_nd : ¬ p ∣ (N * p - k) := by
      intro hsub
      have hadd : (N * p - k) + k = N * p := Nat.sub_add_cancel hk_le
      exact hnd ((Nat.dvd_add_right hsub).mp (hadd.symm ▸ dvd_mul_left p N))
    have hsub1 : 1 ≤ N * p - k := by
      by_contra h0; push Not at h0
      have hsub0 : N * p - k = 0 := by omega
      exact hsub_nd (hsub0 ▸ dvd_zero p)
    have hvc : IsPDvdZ p (s + 1) (cCoeff (N * p) (N * p - k) : ℚ) := by
      have hc := isPDvdZ_cCoeff hp hNp1 hsub1 (by omega)
      rw [hvNp, padicValNat.eq_zero_of_not_dvd hsub_nd, Nat.sub_zero] at hc
      exact hc
    have hprod := isPDvdZ_mul hp hch_sq hvc
    refine isPDvdZ_mono ?_ hprod
    dsimp [E]; omega

private lemma main_proof :
    ∀ p n r : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ r →
      OMA.S_oeis_a363990.a (n * p ^ r) ≡ OMA.S_oeis_a363990.a (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r)] := by
  intro p n r hp hp5 hn hr
  have : Fact p.Prime := ⟨hp⟩
  set N := n * p ^ (r - 1)
  have hN1 : 1 ≤ N := Nat.mul_pos hn (pow_pos hp.pos (r - 1))
  have hNp_eq : n * p ^ r = N * p := by
    dsimp [N]
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hr]
  have hstep := a_step_dvd hp hp5 hN1
  have hvN : r - 1 ≤ padicValNat p N :=
    (padicValNat_dvd_iff_le (by omega : N ≠ 0)).mp (dvd_mul_left (p ^ (r - 1)) n)
  have hle : 3 * r ≤ 3 * (padicValNat p N + 1) := by omega
  have hdvd : ((p : ℤ) ^ (3 * r)) ∣ (OMA.S_oeis_a363990.a (n * p ^ r) - OMA.S_oeis_a363990.a (n * p ^ (r - 1))) := by
    rw [hNp_eq]
    have hpow : ((p : ℤ) ^ (3 * r)) = ((p ^ (3 * r) : ℕ) : ℤ) := by push_cast; rfl
    rw [hpow]
    exact dvd_trans (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p hle)) hstep
  exact Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using dvd_neg.mpr hdvd)

end A363990Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a363990.main :=
  A363990Proof.main_proof
