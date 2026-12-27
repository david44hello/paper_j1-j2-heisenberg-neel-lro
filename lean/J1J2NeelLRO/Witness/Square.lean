-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import J1J2NeelLRO.Witness.Kernel
public import J1J2NeelLRO.Witness.Grid

/-!
# The bounds of the table on the central square
-/

public section

open Matrix Finset Polynomial

namespace J1J2NeelLRO

namespace OuterTable
variable {K r M : ℕ} {T : OuterTable K r M} {h B : ℝ} {j₀ : Fin K}

/-- Every `squareBound` is nonnegative. -/
private theorem squareBound_nonneg {ι : Type} (h : ℝ) (s : Finset ι) (deg a : ι → ℝ) :
    0 ≤ squareBound h s deg a := le_max_left 0 _

/-- For every real `x`, `1 - x^2 / 2 ≤ cos x`. -/
private theorem one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hsub : Monotone fun t : ℝ => t - Real.sin t := by
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t - Real.sin t) (1 - Real.cos t) t :=
      fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
    exact monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => by
      rw [(hd t).deriv]
      linarith [Real.cos_le_one t]
  have hadd : Monotone fun t : ℝ => t + Real.sin t := by
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t + Real.sin t) (1 + Real.cos t) t :=
      fun t => (hasDerivAt_id t).add (Real.hasDerivAt_sin t)
    exact monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => by
      rw [(hd t).deriv]
      linarith [Real.neg_one_le_cos t]
  set u := |x| / 2 with hu_def
  have hu : 0 ≤ u := div_nonneg (abs_nonneg x) (by norm_num)
  have h1 : Real.sin u ≤ u := by
    have := hsub hu
    simp only [Real.sin_zero, sub_zero] at this
    linarith
  have h2 : -u ≤ Real.sin u := by
    have := hadd hu
    simp only [Real.sin_zero, add_zero] at this
    linarith
  have hsin : Real.sin u ^ 2 ≤ u ^ 2 := by nlinarith
  have hcos_abs : Real.cos |x| = Real.cos x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, Real.cos_neg]
  have h2u : |x| = u + u := by rw [hu_def]; ring
  have hcos : Real.cos x = 1 - 2 * Real.sin u ^ 2 := by
    rw [← hcos_abs, h2u, Real.cos_add]
    linarith [Real.sin_sq_add_cos_sq u, sq (Real.cos u), sq (Real.sin u)]
  have husq : u ^ 2 = x ^ 2 / 4 := by
    rw [hu_def, div_pow, sq_abs]
    ring
  linarith

/-- Cosine is even, so multiplying by `|t|` gives the same cosine as multiplying by `t`. -/
private theorem cos_mul_abs (c t : ℝ) : Real.cos (c * |t|) = Real.cos (c * t) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, mul_neg, Real.cos_neg]

/-- For `|k_i| ≤ π h` with `a^2 + b^2 = deg` the product `cos(a k_1) cos(b k_2)` lies between `1 - 5 h^2 deg` and `1`, since `π^2 / 2 < 5`. So a sum
of such products with the amplitudes `a_i` is at most `squareBound`. -/
theorem sum_le_squareBound {ι : Type} {h : ℝ} (s : Finset ι) (deg a c : ι → ℝ) (hc : ∀ i ∈ s, 1 - 5 * h ^ 2 * deg i ≤ c i ∧ c i ≤ 1)
    (hdeg : ∀ i ∈ s, 0 ≤ deg i) : ∑ i ∈ s, a i * c i ≤ squareBound h s deg a := by
  unfold squareBound
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) (le_max_right _ _)
  rcases hc i hi with ⟨hlo, hhi⟩
  have hM : 0 ≤ 5 * h ^ 2 * deg i :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg h)) (hdeg i hi)
  rcases le_total 0 (a i) with ha | ha
  · have h1 : a i * c i ≤ a i * 1 := mul_le_mul_of_nonneg_left hhi ha
    have h2 : 0 ≤ 5 * h ^ 2 * deg i * max (-a i) 0 := mul_nonneg hM (le_max_right _ _)
    linarith
  · have h1 : a i * c i ≤ a i * (1 - 5 * h ^ 2 * deg i) := mul_le_mul_of_nonpos_left hlo ha
    have h2 : 5 * h ^ 2 * deg i * (-a i) ≤ 5 * h ^ 2 * deg i * max (-a i) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hM
    have h3 : a i * (1 - 5 * h ^ 2 * deg i) = a i + 5 * h ^ 2 * deg i * (-a i) := by ring
    linarith

theorem cos_mul_cos_bounds {h : ℝ} (hh : 0 ≤ h) {k : ℝ × ℝ} (hk : k ∈ centralSquare h) (a b : ℕ) :
    1 - 5 * h ^ 2 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) ≤ Real.cos (a * k.1) * Real.cos (b * k.2) ∧
      Real.cos (a * k.1) * Real.cos (b * k.2) ≤ 1 := by
  have h1 : 1 - ((a : ℝ) * k.1 + (b : ℝ) * k.2) ^ 2 / 2 ≤ Real.cos ((a : ℝ) * k.1 + (b : ℝ) * k.2) :=
    one_sub_sq_div_two_le_cos _
  have h2 : 1 - ((a : ℝ) * k.1 - (b : ℝ) * k.2) ^ 2 / 2 ≤ Real.cos ((a : ℝ) * k.1 - (b : ℝ) * k.2) :=
    one_sub_sq_div_two_le_cos _
  have hprod : Real.cos ((a : ℝ) * k.1) * Real.cos ((b : ℝ) * k.2) =
      (Real.cos ((a : ℝ) * k.1 + (b : ℝ) * k.2) + Real.cos ((a : ℝ) * k.1 - (b : ℝ) * k.2)) / 2 := by
    linarith [Real.cos_add ((a : ℝ) * k.1) ((b : ℝ) * k.2), Real.cos_sub ((a : ℝ) * k.1) ((b : ℝ) * k.2)]
  refine ⟨?_, ?_⟩
  · have hpi_h : 0 ≤ Real.pi * h := mul_nonneg Real.pi_pos.le hh
    have hpi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
    have hk1 : k.1 ^ 2 ≤ 10 * h ^ 2 := by
      have : k.1 ^ 2 ≤ (Real.pi * h) ^ 2 := by nlinarith [abs_le.mp hk.1, hpi_h]
      nlinarith [sq_nonneg h]
    have hk2 : k.2 ^ 2 ≤ 10 * h ^ 2 := by
      have : k.2 ^ 2 ≤ (Real.pi * h) ^ 2 := by nlinarith [abs_le.mp hk.2, hpi_h]
      nlinarith [sq_nonneg h]
    have ha : (a : ℝ) ^ 2 * k.1 ^ 2 ≤ (a : ℝ) ^ 2 * (10 * h ^ 2) :=
      mul_le_mul_of_nonneg_left hk1 (sq_nonneg _)
    have hb : (b : ℝ) ^ 2 * k.2 ^ 2 ≤ (b : ℝ) ^ 2 * (10 * h ^ 2) :=
      mul_le_mul_of_nonneg_left hk2 (sq_nonneg _)
    have hsq : ((a : ℝ) * k.1 + (b : ℝ) * k.2) ^ 2 + ((a : ℝ) * k.1 - (b : ℝ) * k.2) ^ 2 =
        2 * ((a : ℝ) ^ 2 * k.1 ^ 2 + (b : ℝ) ^ 2 * k.2 ^ 2) := by ring
    have hrhs : 5 * h ^ 2 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) =
        ((a : ℝ) ^ 2 * (10 * h ^ 2) + (b : ℝ) ^ 2 * (10 * h ^ 2)) / 2 := by ring
    linarith
  · linarith [Real.cos_le_one ((a : ℝ) * k.1 + (b : ℝ) * k.2), Real.cos_le_one ((a : ℝ) * k.1 - (b : ℝ) * k.2)]

theorem neg_trigPoly_le_polyBound {h : ℝ} (hh : 0 ≤ h) (c : ℕ × ℕ →₀ ℝ) {k : ℝ × ℝ} (hk : k ∈ centralSquare h) :
    -trigPoly c k ≤ polyBound h c := by
  have heq : -trigPoly c k = ∑ l ∈ c.support, (-c l) * (Real.cos (l.1 * k.1) * Real.cos (l.2 * k.2)) := by
    rw [trigPoly, Finsupp.sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [heq]
  exact sum_le_squareBound c.support (fun l => (l.1 : ℝ) ^ 2 + (l.2 : ℝ) ^ 2) (fun l => -c l)
    (fun l => Real.cos (l.1 * k.1) * Real.cos (l.2 * k.2))
    (fun l _ => cos_mul_cos_bounds hh hk l.1 l.2)
    (fun l _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- On the central square, `(cos (l k_1) + cos (l k_2)) / 2` lies between `1 - 5 h^2 l^2` and `1`. -/
private theorem avg_cos_bounds {h : ℝ} (hh : 0 ≤ h) {k : ℝ × ℝ} (hk : k ∈ centralSquare h) (l : ℕ) :
    1 - 5 * h ^ 2 * (l : ℝ) ^ 2 ≤ (Real.cos (l * k.1) + Real.cos (l * k.2)) / 2 ∧
      (Real.cos (l * k.1) + Real.cos (l * k.2)) / 2 ≤ 1 := by
  have h1 := cos_mul_cos_bounds hh hk l 0
  have h2 := cos_mul_cos_bounds hh hk 0 l
  have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, one_mul, h0, add_zero, zero_add] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- The constant term of `kernelPoly a b` is `ratePoly.coeff 0` times the equal-time kernel `G_ab(0)`. -/
private theorem kernelPoly_coeff_zero (a b : Option (Fin 5)) :
    (kernelPoly a b).coeff 0 = ratePoly.coeff 0 * laplaceKernel (a.elim 0 fiveRates) (b.elim 0 fiveRates) 0 := by
  have hpos : ∀ i : Fin 5, fiveRates i ≠ 0 := by
    intro i; fin_cases i <;> simp [fiveRates] <;> norm_num
  cases a with
  | none =>
    cases b with
    | none => simp [kernelPoly, laplaceKernel]
    | some b => simp [kernelPoly, laplaceKernel, hpos b]
  | some a =>
    cases b with
    | none => simp [kernelPoly, laplaceKernel, hpos a]
    | some b => simp [kernelPoly, laplaceKernel, hpos a, hpos b]

/-- The linear coefficient of `wave P l` is `ratePoly.coeff 0` times the equal-time harmonic amplitude. -/
private theorem wave_coeff_one (P : Matrix (Option (Fin 5) × Fin r) (Option (Fin 5) × Fin r) ℝ) (l : ℕ) :
    (wave P l).coeff 1 = ratePoly.coeff 0 * ∑ u, ∑ v, if (u.2 : ℕ) + v.2 + 1 = l then
      P u v * laplaceKernel (u.1.elim 0 fiveRates) (v.1.elim 0 fiveRates) 0 else 0 := by
  rw [wave, show (1 : ℕ) = 0 + 1 from rfl, Polynomial.coeff_X_mul]
  simp only [Polynomial.finset_sum_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · rw [Polynomial.coeff_C_mul, kernelPoly_coeff_zero]
    ring
  · simp

/-- On the central square, `Ψ(k, 0)` is the sum of the equal-time wave amplitudes times `(cos(l k_1) + cos(l k_2)) / 2`. -/
private theorem IsValid.toData_Psi_zero_eq (hT : T.IsValid h B j₀) {k : ℝ × ℝ} (hk : k ∈ centralSquare h) :
    T.toData.Psi k 0 = ∑ l ∈ range (2 * r),
      ((wave (T.R j₀) l).coeff 1 / ratePoly.coeff 0) * ((Real.cos (l * k.1) + Real.cos (l * k.2)) / 2) := by
  have hx : |k.1| / Real.pi ≤ T.knot j₀ :=
    le_trans ((div_le_iff₀ Real.pi_pos).mpr (by rw [mul_comm]; exact hk.1)) hT.knots.2.2.1.le
  have hy : |k.2| / Real.pi ≤ T.knot j₀ :=
    le_trans ((div_le_iff₀ Real.pi_pos).mpr (by rw [mul_comm]; exact hk.2)) hT.knots.2.2.1.le
  have hpx : T.profile (|k.1| / Real.pi) = T.R j₀ := hT.profile_eq_first hx
  have hpy : T.profile (|k.2| / Real.pi) = T.R j₀ := hT.profile_eq_first hy
  have hd0 : ratePoly.coeff 0 ≠ 0 := (ratePoly_coeff_pos (by omega)).ne'
  have hrhs : ∑ l ∈ range (2 * r),
      ((wave (T.R j₀) l).coeff 1 / ratePoly.coeff 0) * ((Real.cos (l * k.1) + Real.cos (l * k.2)) / 2) =
      ∑ l ∈ range (2 * r), ∑ u, ∑ v, if (u.2 : ℕ) + v.2 + 1 = l then
        T.R j₀ u v * laplaceKernel (u.1.elim 0 fiveRates) (v.1.elim 0 fiveRates) 0 *
          ((Real.cos (l * k.1) + Real.cos (l * k.2)) / 2) else 0 := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [wave_coeff_one, mul_div_cancel_left₀ _ hd0, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  rw [hrhs, Finset.sum_comm]
  have hswap : ∑ u, ∑ l ∈ range (2 * r), ∑ v, (if (u.2 : ℕ) + v.2 + 1 = l then
        T.R j₀ u v * laplaceKernel (u.1.elim 0 fiveRates) (v.1.elim 0 fiveRates) 0 *
          ((Real.cos (l * k.1) + Real.cos (l * k.2)) / 2) else 0) =
      ∑ u, ∑ v, T.R j₀ u v * laplaceKernel (u.1.elim 0 fiveRates) (v.1.elim 0 fiveRates) 0 *
        ((Real.cos ((((u.2 : ℕ) + v.2 + 1 : ℕ) : ℝ) * k.1) +
          Real.cos ((((u.2 : ℕ) + v.2 + 1 : ℕ) : ℝ) * k.2)) / 2) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_ite_eq]
    have hlt : (u.2 : ℕ) + v.2 + 1 ∈ range (2 * r) := by
      rw [Finset.mem_range]
      have := u.2.isLt
      have := v.2.isLt
      omega
    rw [if_pos hlt]
  rw [hswap]
  simp only [OuterData.Psi, toData, hpx, hpy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  push_cast
  ring

/-- On the central square, `ω ∏ (ω + a) (Ψ(k, ω) - Ψ(k, 0))` expands into the five `ω^(m+2)` terms of `wave_eval_sub`. -/
private theorem IsValid.toData_Psi_sub_eq (hT : T.IsValid h B j₀) {k : ℝ × ℝ} (hk : k ∈ centralSquare h)
    {ω : ℝ} (hω : 0 < ω) :
    ω * ratePoly.eval ω * (T.toData.Psi k ω - T.toData.Psi k 0) =
      ω ^ 2 * ∑ m ∈ range 5,
        (∑ l ∈ range (2 * r),
          ((wave (T.R j₀) l).coeff (m + 2) - (wave (T.R j₀) l).coeff 1 / ratePoly.coeff 0 * ratePoly.coeff (m + 1)) *
            ((Real.cos (l * k.1) + Real.cos (l * k.2)) / 2)) * ω ^ m := by
  set x := |k.1| / Real.pi
  set y := |k.2| / Real.pi
  have hx0 : 0 ≤ x := div_nonneg (abs_nonneg _) Real.pi_pos.le
  have hy0 : 0 ≤ y := div_nonneg (abs_nonneg _) Real.pi_pos.le
  have hpi_x : Real.pi * x = |k.1| := mul_div_cancel₀ _ Real.pi_ne_zero
  have hpi_y : Real.pi * y = |k.2| := mul_div_cancel₀ _ Real.pi_ne_zero
  have hx : x ≤ T.knot j₀ :=
    le_trans ((div_le_iff₀ Real.pi_pos).mpr (by rw [mul_comm]; exact hk.1)) hT.knots.2.2.1.le
  have hy : y ≤ T.knot j₀ :=
    le_trans ((div_le_iff₀ Real.pi_pos).mpr (by rw [mul_comm]; exact hk.2)) hT.knots.2.2.1.le
  have hpx : T.profile x = T.R j₀ := hT.profile_eq_first hx
  have hpy : T.profile y = T.R j₀ := hT.profile_eq_first hy
  have hPsi_abs : T.toData.Psi k ω = T.toData.Psi (Real.pi * x, Real.pi * y) ω := by
    simp only [OuterData.Psi, hpi_x, hpi_y, abs_abs, cos_mul_abs]
  have hPsi : ω * ratePoly.eval ω * T.toData.Psi k ω =
      ∑ l ∈ range (2 * r),
        ((Real.cos (l * k.1) + Real.cos (l * k.2)) / 2) * (wave (T.R j₀) l).eval ω := by
    rw [hPsi_abs, T.toData_Psi_eq x y hx0 hy0 hω, hpx, hpy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hpi_x, hpi_y, cos_mul_abs, cos_mul_abs]
    ring
  have hPsi_split : ω * ratePoly.eval ω * T.toData.Psi k ω =
      ω * ratePoly.eval ω * T.toData.Psi k 0 +
        ω ^ 2 * ∑ m ∈ range 5,
          (∑ l ∈ range (2 * r),
            ((wave (T.R j₀) l).coeff (m + 2) - (wave (T.R j₀) l).coeff 1 / ratePoly.coeff 0 * ratePoly.coeff (m + 1)) *
              ((Real.cos (l * k.1) + Real.cos (l * k.2)) / 2)) * ω ^ m := by
    rw [hPsi, hT.toData_Psi_zero_eq hk]
    calc ∑ l ∈ range (2 * r), ((Real.cos (l * k.1) + Real.cos (l * k.2)) / 2) * (wave (T.R j₀) l).eval ω
        = ∑ l ∈ range (2 * r),
            (ω * ratePoly.eval ω * (((wave (T.R j₀) l).coeff 1 / ratePoly.coeff 0) * ((Real.cos (l * k.1) + Real.cos (l * k.2)) / 2)) +
              ω ^ 2 * ∑ m ∈ range 5,
                (((wave (T.R j₀) l).coeff (m + 2) - (wave (T.R j₀) l).coeff 1 / ratePoly.coeff 0 * ratePoly.coeff (m + 1)) *
                  ((Real.cos (l * k.1) + Real.cos (l * k.2)) / 2)) * ω ^ m) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [wave_eval_sub, mul_add, mul_left_comm ((Real.cos (l * k.1) + Real.cos (l * k.2)) / 2) (ω ^ 2),
            Finset.mul_sum]
          congr 1
          · ring
          · congr 1
            refine Finset.sum_congr rfl fun m _ => ?_
            ring
      _ = ω * ratePoly.eval ω * ∑ l ∈ range (2 * r),
            ((wave (T.R j₀) l).coeff 1 / ratePoly.coeff 0) * ((Real.cos (l * k.1) + Real.cos (l * k.2)) / 2) +
          ω ^ 2 * ∑ l ∈ range (2 * r), ∑ m ∈ range 5,
            (((wave (T.R j₀) l).coeff (m + 2) - (wave (T.R j₀) l).coeff 1 / ratePoly.coeff 0 * ratePoly.coeff (m + 1)) *
              ((Real.cos (l * k.1) + Real.cos (l * k.2)) / 2)) * ω ^ m := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = ω * ratePoly.eval ω * ∑ l ∈ range (2 * r),
            ((wave (T.R j₀) l).coeff 1 / ratePoly.coeff 0) * ((Real.cos (l * k.1) + Real.cos (l * k.2)) / 2) +
          ω ^ 2 * ∑ m ∈ range 5,
            (∑ l ∈ range (2 * r),
              ((wave (T.R j₀) l).coeff (m + 2) - (wave (T.R j₀) l).coeff 1 / ratePoly.coeff 0 * ratePoly.coeff (m + 1)) *
                ((Real.cos (l * k.1) + Real.cos (l * k.2)) / 2)) * ω ^ m := by
          congr 2
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_mul]
  rw [mul_sub]
  linarith

theorem realTrigPoly_add (c₁ c₂ : ℤ × ℤ →₀ ℝ × ℝ) (k : ℝ × ℝ) :
    realTrigPoly (c₁ + c₂) k = realTrigPoly c₁ k + realTrigPoly c₂ k := by
  unfold realTrigPoly
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro _ a b; simp [Prod.fst_add, Prod.snd_add]; ring

theorem realTrigPoly_zero (k : ℝ × ℝ) : realTrigPoly 0 k = 0 := by
  simp [realTrigPoly]

theorem realTrigPoly_single (l : ℤ × ℤ) (a : ℝ × ℝ) (k : ℝ × ℝ) :
    realTrigPoly (Finsupp.single l a) k =
      a.1 * Real.cos (l.1 * k.1 + l.2 * k.2) + a.2 * Real.sin (l.1 * k.1 + l.2 * k.2) := by
  unfold realTrigPoly
  rw [Finsupp.sum_single_index]
  simp

theorem cosPolyToReal_add (c₁ c₂ : ℕ × ℕ →₀ ℝ) :
    cosPolyToReal (c₁ + c₂) = cosPolyToReal c₁ + cosPolyToReal c₂ := by
  unfold cosPolyToReal
  rw [Finsupp.sum_add_index']
  · intro _
    simp [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl]
  · intro l a b
    have h1 : ((a + b) / 2, (0 : ℝ)) = (a / 2, (0 : ℝ)) + (b / 2, (0 : ℝ)) := by
      ext <;> simp [add_div]
    rw [h1, Finsupp.single_add, Finsupp.single_add]
    abel

theorem realTrigPoly_cosPolyToReal (c : ℕ × ℕ →₀ ℝ) (k : ℝ × ℝ) :
    realTrigPoly (cosPolyToReal c) k = trigPoly c k := by
  induction c using Finsupp.induction_linear with
  | zero => simp [cosPolyToReal, trigPoly, realTrigPoly_zero]
  | add f g hf hg =>
    have htrig : trigPoly (f + g) k = trigPoly f k + trigPoly g k := by
      unfold trigPoly
      rw [Finsupp.sum_add_index']
      · intro _; simp
      · intro _ _ _; ring
    rw [cosPolyToReal_add, realTrigPoly_add, hf, hg, htrig]
  | single l a =>
    have hcos : cosPolyToReal (Finsupp.single l a) =
        Finsupp.single ((l.1 : ℤ), (l.2 : ℤ)) (a / 2, 0) +
        Finsupp.single ((l.1 : ℤ), -(l.2 : ℤ)) (a / 2, 0) := by
      unfold cosPolyToReal
      rw [Finsupp.sum_single_index]
      simp [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl]
    rw [hcos, realTrigPoly_add, realTrigPoly_single, realTrigPoly_single]
    unfold trigPoly
    rw [Finsupp.sum_single_index (by simp)]
    simp only [Int.cast_natCast, Int.cast_neg, zero_mul, add_zero, neg_mul]
    rw [← sub_eq_add_neg, Real.cos_add, Real.cos_sub]
    ring

theorem cosPolyToReal_sum_natAbs (c : ℕ × ℕ →₀ ℝ) (f : ℕ × ℕ → ℝ) :
    ((cosPolyToReal c).sum fun l a => a.1 * f (l.1.natAbs, l.2.natAbs)) =
      c.sum fun l a => a * f l := by
  induction c using Finsupp.induction_linear with
  | zero => simp [cosPolyToReal]
  | add c₁ c₂ h₁ h₂ =>
    rw [cosPolyToReal_add,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Prod.fst_add]; ring),
      h₁, h₂, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)]
  | single l a =>
    have hcos : cosPolyToReal (Finsupp.single l a) =
        Finsupp.single ((l.1 : ℤ), (l.2 : ℤ)) (a / 2, 0) +
        Finsupp.single ((l.1 : ℤ), -(l.2 : ℤ)) (a / 2, 0) := by
      unfold cosPolyToReal
      rw [Finsupp.sum_single_index]
      simp [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl]
    rw [hcos, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Prod.fst_add]; ring),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp)]
    simp only [Int.natAbs_natCast, Int.natAbs_neg]
    ring

/-- **The bounds on the central square**, with the constants of the field `charge`. On the square the profile is `R j₀`, because `h` lies below
the first knot. -/
theorem IsValid.square_bounds (hT : T.IsValid h B j₀) (hh : 0 ≤ h) :
    ∃ W V₂ V₄ V : ℝ, 0 ≤ W ∧ 0 ≤ V₂ ∧ 0 ≤ V₄ ∧ 0 ≤ V ∧ chargeBound (1 / 5000) h W V₂ V₄ V ≤ 3.028 / 10 ^ 6 ∧
      ∀ k ∈ centralSquare h, T.toData.Psi k 0 - realTrigPoly T.toData.w k ≤ W ∧ -realTrigPoly T.toData.b₂ k ≤ V₂ ∧
        -realTrigPoly T.toData.b₄ k ≤ V₄ ∧ ∀ ω : ℝ, 0 < ω → T.toData.Psi k ω - T.toData.Psi k 0 ≤ V * ω := by
  rcases hT.charge with ⟨V, hV, hcharge⟩
  refine ⟨polyBound h T.w + squareBound h (range (2 * r)) (fun l => (l : ℝ) ^ 2)
      (fun l => (wave (T.R j₀) l).coeff 1 / ratePoly.coeff 0),
    polyBound h T.b₂, polyBound h T.b₄, V, ?_, ?_, ?_, ?_, hcharge, ?_⟩
  · exact add_nonneg (squareBound_nonneg ..) (squareBound_nonneg ..)
  · exact squareBound_nonneg ..
  · exact squareBound_nonneg ..
  · exact le_trans (squareBound_nonneg ..) (hV 0 (by omega))
  · intro k hk
    simp only [toData, realTrigPoly_cosPolyToReal]
    refine ⟨?_, neg_trigPoly_le_polyBound hh T.b₂ hk, neg_trigPoly_le_polyBound hh T.b₄ hk, ?_⟩
    · have hw := neg_trigPoly_le_polyBound hh T.w hk
      have hPsi0 : T.toData.Psi k 0 ≤ squareBound h (range (2 * r)) (fun l => (l : ℝ) ^ 2)
          (fun l => (wave (T.R j₀) l).coeff 1 / ratePoly.coeff 0) := by
        rw [hT.toData_Psi_zero_eq hk]
        exact sum_le_squareBound (range (2 * r)) (fun l => (l : ℝ) ^ 2)
          (fun l => (wave (T.R j₀) l).coeff 1 / ratePoly.coeff 0)
          (fun l => (Real.cos (l * k.1) + Real.cos (l * k.2)) / 2)
          (fun l _ => avg_cos_bounds hh hk l)
          (fun l _ => sq_nonneg _)
      show T.toData.Psi k 0 - trigPoly T.w k ≤ _
      linarith
    · intro ω hω
      have hV0 : 0 ≤ V := le_trans (squareBound_nonneg ..) (hV 0 (by omega))
      have hterm : ∀ m ∈ range 5,
          (∑ l ∈ range (2 * r),
            ((wave (T.R j₀) l).coeff (m + 2) - (wave (T.R j₀) l).coeff 1 / ratePoly.coeff 0 * ratePoly.coeff (m + 1)) *
              ((Real.cos (l * k.1) + Real.cos (l * k.2)) / 2)) ≤ V * ratePoly.coeff m := by
        intro m hm
        have hm5 : m < 5 := Finset.mem_range.mp hm
        have hdm : 0 < ratePoly.coeff m := ratePoly_coeff_pos (by omega)
        have hsb : ∑ l ∈ range (2 * r),
            (((wave (T.R j₀) l).coeff (m + 2) - (wave (T.R j₀) l).coeff 1 / ratePoly.coeff 0 * ratePoly.coeff (m + 1)) /
              ratePoly.coeff m) * ((Real.cos (l * k.1) + Real.cos (l * k.2)) / 2) ≤ V :=
          le_trans (sum_le_squareBound (range (2 * r)) (fun l => (l : ℝ) ^ 2)
            (fun l => ((wave (T.R j₀) l).coeff (m + 2) - (wave (T.R j₀) l).coeff 1 / ratePoly.coeff 0 * ratePoly.coeff (m + 1)) /
              ratePoly.coeff m)
            (fun l => (Real.cos (l * k.1) + Real.cos (l * k.2)) / 2)
            (fun l _ => avg_cos_bounds hh hk l)
            (fun l _ => sq_nonneg _)) (hV m hm5)
        have hmul := mul_le_mul_of_nonneg_right hsb hdm.le
        refine le_trans (le_of_eq ?_) hmul
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [mul_right_comm, div_mul_cancel₀ _ hdm.ne']
      have hsum_le : ∑ m ∈ range 5,
          (∑ l ∈ range (2 * r),
            ((wave (T.R j₀) l).coeff (m + 2) - (wave (T.R j₀) l).coeff 1 / ratePoly.coeff 0 * ratePoly.coeff (m + 1)) *
              ((Real.cos (l * k.1) + Real.cos (l * k.2)) / 2)) * ω ^ m ≤
          V * ∑ m ∈ range 5, ratePoly.coeff m * ω ^ m := by
        calc ∑ m ∈ range 5,
              (∑ l ∈ range (2 * r),
                ((wave (T.R j₀) l).coeff (m + 2) - (wave (T.R j₀) l).coeff 1 / ratePoly.coeff 0 * ratePoly.coeff (m + 1)) *
                  ((Real.cos (l * k.1) + Real.cos (l * k.2)) / 2)) * ω ^ m
            ≤ ∑ m ∈ range 5, (V * ratePoly.coeff m) * ω ^ m :=
              Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_right (hterm m hm) (pow_nonneg hω.le m)
          _ = V * ∑ m ∈ range 5, ratePoly.coeff m * ω ^ m := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => by ring
      have hrate : ∑ m ∈ range 5, ratePoly.coeff m * ω ^ m ≤ ratePoly.eval ω := by
        rw [← sum_coeff_eq_eval (by rw [ratePoly_natDegree]; omega) ω]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun m _ _ => ?_
        refine mul_nonneg ?_ (pow_nonneg hω.le m)
        by_cases hm : m ≤ 5
        · exact (ratePoly_coeff_pos hm).le
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [ratePoly_natDegree]; omega)]
      have hbound : ω * ratePoly.eval ω * (T.toData.Psi k ω - T.toData.Psi k 0) ≤
          ω * ratePoly.eval ω * (V * ω) := by
        rw [hT.toData_Psi_sub_eq hk hω]
        have h1 : ∑ m ∈ range 5,
            (∑ l ∈ range (2 * r),
              ((wave (T.R j₀) l).coeff (m + 2) - (wave (T.R j₀) l).coeff 1 / ratePoly.coeff 0 * ratePoly.coeff (m + 1)) *
                ((Real.cos (l * k.1) + Real.cos (l * k.2)) / 2)) * ω ^ m ≤ V * ratePoly.eval ω :=
          le_trans hsum_le (mul_le_mul_of_nonneg_left hrate hV0)
        have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ω)
        have h3 : ω ^ 2 * (V * ratePoly.eval ω) = ω * ratePoly.eval ω * (V * ω) := by ring
        linarith
      exact le_of_mul_le_mul_left hbound (mul_pos hω (ratePoly_eval_pos hω.le))

end OuterTable

end J1J2NeelLRO
