-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Defs

/-!
# The polynomials of the outer table
-/

public section

open Matrix Finset Polynomial

namespace J1J2NeelLRO

/-- Every rate in `fiveRates` is strictly positive. -/
private lemma fiveRates_pos (a : Fin 5) : 0 < fiveRates a := by
  fin_cases a
  · change 0 < (1 / 4 : ℝ); norm_num
  · change 0 < (1 / 2 : ℝ); norm_num
  · change 0 < (1 : ℝ); norm_num
  · change 0 < (2 : ℝ); norm_num
  · change 0 < (4 : ℝ); norm_num

private lemma fiveRates_ne_zero (a : Fin 5) : fiveRates a ≠ 0 :=
  (fiveRates_pos a).ne'

/-- Factoring out the linear factor `X + C (fiveRates a)` from `ratePoly`. -/
private lemma erase_ratePoly_mul (a : Fin 5) :
    (∏ c ∈ univ.erase a, (X + C (fiveRates c))) * (X + C (fiveRates a)) = ratePoly := by
  rw [ratePoly]
  conv_rhs => rw [← Finset.insert_erase (mem_univ a)]
  rw [Finset.prod_insert (by simp), mul_comm]

private lemma eval_erase_ratePoly (a : Fin 5) (ω : ℝ) :
    (∏ c ∈ univ.erase a, (X + C (fiveRates c))).eval ω * (ω + fiveRates a) = ratePoly.eval ω := by
  have h := congr_arg (eval ω) (erase_ratePoly_mul a)
  rw [eval_mul, eval_add, eval_X, eval_C] at h
  exact h

private lemma eval_ratePoly_mul_div (a : Fin 5) {ω : ℝ} (hω : 0 < ω) :
    ratePoly.eval ω * (ω / (ω + fiveRates a)) =
      ω * (∏ c ∈ univ.erase a, (X + C (fiveRates c))).eval ω := by
  have hden : ω + fiveRates a ≠ 0 := by linarith [fiveRates_pos a]
  rw [← eval_erase_ratePoly a ω, div_eq_mul_inv]
  calc (∏ c ∈ univ.erase a, (X + C (fiveRates c))).eval ω * (ω + fiveRates a) *
        (ω * (ω + fiveRates a)⁻¹)
      = ω * (∏ c ∈ univ.erase a, (X + C (fiveRates c))).eval ω *
          ((ω + fiveRates a) * (ω + fiveRates a)⁻¹) := by ring
    _ = ω * (∏ c ∈ univ.erase a, (X + C (fiveRates c))).eval ω := by
        rw [mul_inv_cancel₀ hden, mul_one]

/-- Explicit monomial expansion of `ratePoly`. -/
private lemma ratePoly_eq :
    ratePoly = X ^ 5 + C (31 / 4) * X ^ 4 + C (155 / 8) * X ^ 3 + C (155 / 8) * X ^ 2 +
      C (31 / 4) * X + C 1 := by
  apply Polynomial.funext
  intro x
  have h0 : fiveRates 0 = 1 / 4 := rfl
  have h1 : fiveRates 1 = 1 / 2 := rfl
  have h2 : fiveRates 2 = 1 := rfl
  have h3 : fiveRates 3 = 2 := rfl
  have h4 : fiveRates 4 = 4 := rfl
  rw [ratePoly, Fin.prod_univ_five, h0, h1, h2, h3, h4]
  simp only [eval_mul, eval_add, eval_pow, eval_X, eval_C]
  ring

/-- Every positive-degree coefficient of the constant polynomial `1` is zero. -/
private lemma coeff_one_of_ne_zero {n : ℕ} (hn : n ≠ 0) : (1 : ℝ[X]).coeff n = 0 := by
  have h : (1 : ℝ[X]) = C (1 : ℝ) := by simp
  rw [h, coeff_C]
  split_ifs with h0
  · omega
  · rfl

private lemma natDegree_add_le_of_le {p q : ℝ[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) : (p + q).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero] at hp hq ⊢
  intro k hk
  rw [coeff_add, hp k hk, hq k hk, add_zero]

private lemma natDegree_sub_le_of_le {p q : ℝ[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) : (p - q).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero] at hp hq ⊢
  intro k hk
  rw [coeff_sub, hp k hk, hq k hk, sub_zero]

private lemma natDegree_sum_le_of_le {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) {n : ℕ}
    (hf : ∀ i ∈ s, (f i).natDegree ≤ n) : (∑ i ∈ s, f i).natDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact natDegree_add_le_of_le (hf a (mem_insert_self a s))
      (ih fun i hi => hf i (mem_insert_of_mem hi))

private lemma natDegree_C_mul_le' (c : ℝ) (p : ℝ[X]) : (C c * p).natDegree ≤ p.natDegree := by
  calc (C c * p).natDegree ≤ (C c).natDegree + p.natDegree := natDegree_mul_le
    _ = p.natDegree := by simp

private lemma natDegree_X_mul_le' (p : ℝ[X]) : (X * p).natDegree ≤ p.natDegree + 1 := by
  calc (X * p).natDegree ≤ X.natDegree + p.natDegree := natDegree_mul_le
    _ = p.natDegree + 1 := by rw [natDegree_X, add_comm]

private lemma natDegree_C_mul_X_pow_le' (c : ℝ) (k : ℕ) : (C c * X ^ k).natDegree ≤ k := by
  calc (C c * X ^ k).natDegree ≤ (X ^ k).natDegree := natDegree_C_mul_le' c (X ^ k)
    _ = k := natDegree_X_pow k

/-- Evaluation of a polynomial of degree at most `n` as the sum over `range (n + 1)`. -/
private lemma sum_coeff_eq_eval_of_le {p : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n) (ω : ℝ) :
    ∑ d ∈ range (n + 1), p.coeff d * ω ^ d = p.eval ω := by
  rw [Polynomial.eval_eq_sum_range]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun d _ hd => ?_
  rw [Finset.mem_range, not_lt] at hd
  rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

/-- The kernel (3.3), cleared of its denominators. -/
theorem kernelPoly_eval (a b : Option (Fin 5)) {ω : ℝ} (hω : 0 < ω) :
    (kernelPoly a b).eval ω = ratePoly.eval ω * laplaceKernel (a.elim 0 fiveRates) (b.elim 0 fiveRates) ω := by
  cases a with
  | none =>
    cases b with
    | none =>
      dsimp only [Option.elim]
      rw [kernelPoly, laplaceKernel, if_pos rfl, if_pos rfl, mul_one]
    | some b =>
      dsimp only [Option.elim]
      rw [kernelPoly, laplaceKernel, if_pos rfl, if_neg (fiveRates_ne_zero b), eval_mul, eval_X]
      exact (eval_ratePoly_mul_div b hω).symm
  | some a =>
    cases b with
    | none =>
      dsimp only [Option.elim]
      rw [kernelPoly, laplaceKernel, if_neg (fiveRates_ne_zero a), if_pos rfl, eval_mul, eval_X]
      exact (eval_ratePoly_mul_div a hω).symm
    | some b =>
      dsimp only [Option.elim]
      rw [kernelPoly, laplaceKernel, if_neg (fiveRates_ne_zero a), if_neg (fiveRates_ne_zero b)]
      simp only [eval_mul, eval_X, eval_add, eval_C]
      have ha := eval_ratePoly_mul_div a hω
      have hb := eval_ratePoly_mul_div b hω
      calc ω * (fiveRates a / (fiveRates a + fiveRates b) *
              (∏ c ∈ univ.erase a, (X + C (fiveRates c))).eval ω +
            fiveRates b / (fiveRates a + fiveRates b) *
              (∏ c ∈ univ.erase b, (X + C (fiveRates c))).eval ω)
          = (fiveRates a * (ω * (∏ c ∈ univ.erase a, (X + C (fiveRates c))).eval ω) +
              fiveRates b * (ω * (∏ c ∈ univ.erase b, (X + C (fiveRates c))).eval ω)) /
              (fiveRates a + fiveRates b) := by ring
        _ = (fiveRates a * (ratePoly.eval ω * (ω / (ω + fiveRates a))) +
              fiveRates b * (ratePoly.eval ω * (ω / (ω + fiveRates b)))) /
              (fiveRates a + fiveRates b) := by rw [← ha, ← hb]
        _ = ratePoly.eval ω *
              ((fiveRates a * (ω / (ω + fiveRates a)) +
                fiveRates b * (ω / (ω + fiveRates b))) / (fiveRates a + fiveRates b)) := by ring

theorem ratePoly_eval_pos {ω : ℝ} (hω : 0 ≤ ω) : 0 < ratePoly.eval ω := by
  rw [ratePoly_eq]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  positivity

theorem ratePoly_natDegree : ratePoly.natDegree = 5 := by
  refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [ratePoly_eq]
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    have h4 : n ≠ 4 := by omega
    have h5 : n ≠ 5 := by omega
    simp [coeff_X_pow, coeff_X, coeff_C, coeff_one_of_ne_zero h0, h0, h1, h2, h3, h4, h5, h1.symm]
  · rw [ratePoly_eq]
    simp [coeff_X_pow, coeff_X, coeff_C, coeff_one_of_ne_zero (by omega : (5 : ℕ) ≠ 0)]

theorem ratePoly_coeff_pos {m : ℕ} (hm : m ≤ 5) : 0 < ratePoly.coeff m := by
  rw [ratePoly_eq]
  match m, hm with
  | 0, _ => simp [coeff_X_pow, coeff_X, coeff_C] <;> norm_num
  | 1, _ => simp [coeff_X_pow, coeff_X, coeff_C, coeff_one_of_ne_zero (by omega : (1 : ℕ) ≠ 0)] <;> norm_num
  | 2, _ => simp [coeff_X_pow, coeff_X, coeff_C, coeff_one_of_ne_zero (by omega : (2 : ℕ) ≠ 0)] <;> norm_num
  | 3, _ => simp [coeff_X_pow, coeff_X, coeff_C, coeff_one_of_ne_zero (by omega : (3 : ℕ) ≠ 0)] <;> norm_num
  | 4, _ => simp [coeff_X_pow, coeff_X, coeff_C, coeff_one_of_ne_zero (by omega : (4 : ℕ) ≠ 0)] <;> norm_num
  | 5, _ => simp [coeff_X_pow, coeff_X, coeff_C, coeff_one_of_ne_zero (by omega : (5 : ℕ) ≠ 0)] <;> norm_num
  | _ + 6, hm => omega

/-- The product of four factors of `ratePoly` has degree `4`. -/
private lemma erase_ratePoly_natDegree (a : Fin 5) :
    (∏ c ∈ univ.erase a, (X + C (fiveRates c))).natDegree = 4 := by
  have hmul := erase_ratePoly_mul a
  have hne : ratePoly ≠ 0 := by
    intro h
    have hpos := ratePoly_eval_pos (le_refl (0 : ℝ))
    rw [h, eval_zero] at hpos
    exact lt_irrefl 0 hpos
  have hp : ∏ c ∈ univ.erase a, (X + C (fiveRates c)) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hmul
    exact hne hmul.symm
  have hq : X + C (fiveRates a) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul
    exact hne hmul.symm
  have hdeg : ((∏ c ∈ univ.erase a, (X + C (fiveRates c))) * (X + C (fiveRates a))).natDegree = 5 := by
    rw [hmul, ratePoly_natDegree]
  rw [natDegree_mul hp hq, natDegree_X_add_C] at hdeg
  omega

theorem kernelPoly_natDegree_le (a b : Option (Fin 5)) : (kernelPoly a b).natDegree ≤ 5 := by
  cases a with
  | none =>
    cases b with
    | none =>
      rw [kernelPoly]
      exact ratePoly_natDegree.le
    | some b =>
      rw [kernelPoly]
      exact (natDegree_X_mul_le' _).trans (by rw [erase_ratePoly_natDegree b])
  | some a =>
    cases b with
    | none =>
      rw [kernelPoly]
      exact (natDegree_X_mul_le' _).trans (by rw [erase_ratePoly_natDegree a])
    | some b =>
      rw [kernelPoly]
      refine (natDegree_X_mul_le' _).trans ?_
      have h : (C (fiveRates a / (fiveRates a + fiveRates b)) *
          ∏ c ∈ univ.erase a, (X + C (fiveRates c)) +
          C (fiveRates b / (fiveRates a + fiveRates b)) *
          ∏ c ∈ univ.erase b, (X + C (fiveRates c))).natDegree ≤ 4 :=
        natDegree_add_le_of_le
          ((natDegree_C_mul_le' _ _).trans (erase_ratePoly_natDegree a).le)
          ((natDegree_C_mul_le' _ _).trans (erase_ratePoly_natDegree b).le)
      omega

namespace OuterTable
variable {K r M : ℕ} (T : OuterTable K r M)

theorem wave_eval (P : Matrix (Option (Fin 5) × Fin r) (Option (Fin 5) × Fin r) ℝ) (l : ℕ) {ω : ℝ} (hω : 0 < ω) :
    (wave P l).eval ω = ω * ratePoly.eval ω * ∑ u, ∑ v, if (u.2 : ℕ) + v.2 + 1 = l then
      P u v * laplaceKernel (u.1.elim 0 fiveRates) (v.1.elim 0 fiveRates) ω else 0 := by
  rw [wave, eval_mul, eval_X, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  change evalRingHom ω _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · change (C (P u v) * kernelPoly u.1 v.1).eval ω = _
    rw [eval_mul, eval_C, kernelPoly_eval _ _ hω]
    ring
  · simp

theorem wave_natDegree_le (P : Matrix (Option (Fin 5) × Fin r) (Option (Fin 5) × Fin r) ℝ) (l : ℕ) :
    (wave P l).natDegree ≤ 6 := by
  rw [wave]
  refine (natDegree_X_mul_le' _).trans ?_
  suffices h : (∑ u : Option (Fin 5) × Fin r, ∑ v : Option (Fin 5) × Fin r,
      if (u.2 : ℕ) + v.2 + 1 = l then C (P u v) * kernelPoly u.1 v.1 else 0).natDegree ≤ 5 by
    omega
  refine natDegree_sum_le_of_le _ _ fun u _ => natDegree_sum_le_of_le _ _ fun v _ => ?_
  split_ifs
  · exact (natDegree_C_mul_le' _ _).trans (kernelPoly_natDegree_le u.1 v.1)
  · simp

/-- Summing `cos(ℓ θ) * (wave P ℓ).eval ω` over harmonics `ℓ < 2r` recovers the double sum. -/
private lemma sum_wave_eval (P : Matrix (Option (Fin 5) × Fin r) (Option (Fin 5) × Fin r) ℝ)
    (θ : ℝ) {ω : ℝ} (hω : 0 < ω) :
    ∑ l ∈ range (2 * r), Real.cos ((l : ℝ) * θ) * (wave P l).eval ω =
      ω * ratePoly.eval ω * ∑ u, ∑ v,
        P u v * Real.cos ((u.2 + v.2 + 1 : ℝ) * θ) *
          laplaceKernel (u.1.elim 0 fiveRates) (v.1.elim 0 fiveRates) ω := by
  have hstep : ∑ l ∈ range (2 * r), Real.cos ((l : ℝ) * θ) * (wave P l).eval ω =
      ω * ratePoly.eval ω * ∑ l ∈ range (2 * r), ∑ u, ∑ v,
        if (u.2 : ℕ) + v.2 + 1 = l then
          P u v * Real.cos ((l : ℝ) * θ) *
            laplaceKernel (u.1.elim 0 fiveRates) (v.1.elim 0 fiveRates) ω
        else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [wave_eval P l hω]
    rw [show Real.cos ((l : ℝ) * θ) * (ω * ratePoly.eval ω * ∑ u, ∑ v,
        if (u.2 : ℕ) + v.2 + 1 = l then
          P u v * laplaceKernel (u.1.elim 0 fiveRates) (v.1.elim 0 fiveRates) ω
        else 0) =
        ω * ratePoly.eval ω * (Real.cos ((l : ℝ) * θ) * ∑ u, ∑ v,
          if (u.2 : ℕ) + v.2 + 1 = l then
            P u v * laplaceKernel (u.1.elim 0 fiveRates) (v.1.elim 0 fiveRates) ω
          else 0) by ring]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  rw [hstep]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hlt : (u.2 : ℕ) + v.2 + 1 < 2 * r := by
    have hu := u.2.isLt
    have hv := v.2.isLt
    omega
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hlt)]
  push_cast
  rfl

/-- `Ψ` as a sum over the harmonics. -/
theorem toData_Psi_eq (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) {ω : ℝ} (hω : 0 < ω) :
    ω * ratePoly.eval ω * T.toData.Psi (Real.pi * x, Real.pi * y) ω = 1 / 2 * ∑ l ∈ range (2 * r),
      (Real.cos (l * (Real.pi * x)) * (wave (T.profile y) l).eval ω + Real.cos (l * (Real.pi * y)) * (wave (T.profile x) l).eval ω) := by
  have hax : |Real.pi * x| / Real.pi = x := by
    rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le hx), div_eq_iff Real.pi_ne_zero, mul_comm]
  have hay : |Real.pi * y| / Real.pi = y := by
    rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le hy), div_eq_iff Real.pi_ne_zero, mul_comm]
  rw [Finset.sum_add_distrib, sum_wave_eval (T.profile y) (Real.pi * x) hω,
    sum_wave_eval (T.profile x) (Real.pi * y) hω]
  rw [OuterData.Psi]
  dsimp only [OuterTable.toData]
  rw [hax, hay, ← mul_add, ← Finset.sum_add_distrib]
  rw [show ω * ratePoly.eval ω * (1 / 2 * ∑ u, ∑ v,
      (T.profile y u v * Real.cos ((u.2 + v.2 + 1 : ℝ) * (Real.pi * x)) +
        T.profile x u v * Real.cos ((u.2 + v.2 + 1 : ℝ) * (Real.pi * y))) *
      laplaceKernel (u.1.elim 0 fiveRates) (v.1.elim 0 fiveRates) ω) =
      1 / 2 * (ω * ratePoly.eval ω * ∑ u, ∑ v,
        (T.profile y u v * Real.cos ((u.2 + v.2 + 1 : ℝ) * (Real.pi * x)) +
          T.profile x u v * Real.cos ((u.2 + v.2 + 1 : ℝ) * (Real.pi * y))) *
        laplaceKernel (u.1.elim 0 fiveRates) (v.1.elim 0 fiveRates) ω) by ring]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

theorem cleared_natDegree_le (i j : ℕ) (x y : ℝ) : (T.cleared i j x y).natDegree ≤ 10 := by
  rw [cleared]
  dsimp only
  refine natDegree_sub_le_of_le ?_ ?_
  · refine natDegree_mul_le.trans ?_
    have h1 : (X * ratePoly).natDegree ≤ 6 := by
      calc (X * ratePoly).natDegree ≤ X.natDegree + ratePoly.natDegree := natDegree_mul_le
        _ = 6 := by rw [natDegree_X, ratePoly_natDegree]
    have h2 : (C (trigPoly T.w (Real.pi * x, Real.pi * y)) +
        C (trigPoly T.b₂ (Real.pi * x, Real.pi * y)) * X ^ 2 +
        C (trigPoly T.b₄ (Real.pi * x, Real.pi * y)) * X ^ 4).natDegree ≤ 4 := by
      refine natDegree_add_le_of_le (natDegree_add_le_of_le ?_ ?_) ?_
      · simp
      · exact (natDegree_C_mul_X_pow_le' _ 2).trans (by norm_num)
      · exact natDegree_C_mul_X_pow_le' _ 4
    omega
  · refine (natDegree_C_mul_le' _ _).trans ?_
    refine (natDegree_sum_le_of_le _ _ fun l _ => ?_).trans (by norm_num : 6 ≤ 10)
    exact natDegree_add_le_of_le
      ((natDegree_C_mul_le' _ _).trans (wave_natDegree_le _ _))
      ((natDegree_C_mul_le' _ _).trans (wave_natDegree_le _ _))

theorem cost_natDegree_le (i j : ℕ) (a b : Fin 4) : (T.cost i j a b).natDegree ≤ 11 := by
  rw [cost]
  refine natDegree_mul_le.trans ?_
  rw [ratePoly_natDegree]
  have h : (C (T.price 0 i j a b) + C (T.price 1 i j a b) * X ^ 2 +
      C (T.price 3 i j a b) * X ^ 4 + C (T.price 5 i j a b) * X ^ 6).natDegree ≤ 6 := by
    refine natDegree_add_le_of_le (natDegree_add_le_of_le (natDegree_add_le_of_le ?_ ?_) ?_) ?_
    · simp
    · exact (natDegree_C_mul_X_pow_le' _ 2).trans (by norm_num)
    · exact (natDegree_C_mul_X_pow_le' _ 4).trans (by norm_num)
    · exact natDegree_C_mul_X_pow_le' _ 6
  omega

/-- A polynomial of degree at most `11` is the sum of its first `12` coefficients. -/
theorem sum_coeff_eq_eval {p : ℝ[X]} (hp : p.natDegree ≤ 11) (ω : ℝ) : ∑ d ∈ range 12, p.coeff d * ω ^ d = p.eval ω :=
  sum_coeff_eq_eval_of_le hp ω

/-- The amplitudes at the rates: `∑_a ψ_a(ℓ) ∏_(b ≠ a) (ω + b)` has the coefficients that enter the field `charge`, and
`(wave P ℓ).coeff 1 / ratePoly.coeff 0` is the equal-time amplitude. -/
theorem wave_eval_sub (P : Matrix (Option (Fin 5) × Fin r) (Option (Fin 5) × Fin r) ℝ) (l : ℕ) (ω : ℝ) :
    (wave P l).eval ω = ω * ratePoly.eval ω * ((wave P l).coeff 1 / ratePoly.coeff 0) +
      ω ^ 2 * ∑ m ∈ range 5, ((wave P l).coeff (m + 2) - (wave P l).coeff 1 / ratePoly.coeff 0 * ratePoly.coeff (m + 1)) * ω ^ m := by
  have hp0 : (wave P l).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, wave, eval_mul, eval_X, zero_mul]
  have hq0 : ratePoly.coeff 0 = 1 := by
    rw [ratePoly_eq]
    simp [coeff_X_pow, coeff_X, coeff_C]
  have hp : (wave P l).eval ω =
      (∑ m ∈ range 5, (wave P l).coeff (m + 2) * ω ^ (m + 2)) + (wave P l).coeff 1 * ω := by
    rw [← sum_coeff_eq_eval_of_le (wave_natDegree_le P l) ω]
    rw [Finset.sum_range_succ', hp0, zero_mul, add_zero]
    rw [Finset.sum_range_succ']
    simp only [zero_add, pow_one]
  have hq : ratePoly.eval ω =
      (∑ m ∈ range 5, ratePoly.coeff (m + 1) * ω ^ (m + 1)) + 1 := by
    rw [← sum_coeff_eq_eval_of_le ratePoly_natDegree.le ω, Finset.sum_range_succ', hq0, pow_zero, mul_one]
  rw [hp, hq, hq0, div_one]
  have h1 : ω * ((∑ m ∈ range 5, ratePoly.coeff (m + 1) * ω ^ (m + 1)) + 1) * (wave P l).coeff 1 =
      (∑ m ∈ range 5, ω * (ratePoly.coeff (m + 1) * ω ^ (m + 1)) * (wave P l).coeff 1) +
        (wave P l).coeff 1 * ω := by
    rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    ring
  rw [h1, add_right_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pow_add, pow_add]
  ring

end OuterTable

end J1J2NeelLRO
