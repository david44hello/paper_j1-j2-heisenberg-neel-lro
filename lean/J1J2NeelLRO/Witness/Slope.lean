-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Witness.Kernel
public import J1J2NeelLRO.Witness.Grid

/-!
# The fourth derivatives of the cleared polynomials
-/

public section

open Matrix Finset Polynomial

namespace J1J2NeelLRO

namespace OuterTable
variable {K r M : ℕ} {T : OuterTable K r M} {h B : ℝ} {j₀ : Fin K}

/-- A polynomial family has smooth coefficients if each coefficient is four times continuously differentiable. -/
private def SmoothCoeffs (p : ℝ → ℝ[X]) : Prop :=
  ∀ d, ContDiff ℝ 4 (fun x => (p x).coeff d)

private theorem smoothCoeffs_const (p : ℝ[X]) :
    SmoothCoeffs (fun _ : ℝ => p) := by
  intro d
  exact contDiff_const

private theorem smoothCoeffs_C {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) :
    SmoothCoeffs (fun x => C (f x)) := by
  classical
  intro d
  by_cases hd : d = 0
  · subst d
    simpa using hf
  · simpa [Polynomial.coeff_C, hd] using
      (contDiff_const : ContDiff ℝ 4 (fun _ : ℝ => (0 : ℝ)))

private theorem smoothCoeffs_add {p q : ℝ → ℝ[X]}
    (hp : SmoothCoeffs p) (hq : SmoothCoeffs q) :
    SmoothCoeffs (fun x => p x + q x) := by
  intro d
  simpa only [Polynomial.coeff_add] using (hp d).add (hq d)

private theorem smoothCoeffs_sub {p q : ℝ → ℝ[X]}
    (hp : SmoothCoeffs p) (hq : SmoothCoeffs q) :
    SmoothCoeffs (fun x => p x - q x) := by
  intro d
  simpa only [Polynomial.coeff_sub] using (hp d).sub (hq d)

private theorem smoothCoeffs_mul {p q : ℝ → ℝ[X]}
    (hp : SmoothCoeffs p) (hq : SmoothCoeffs q) :
    SmoothCoeffs (fun x => p x * q x) := by
  intro d
  simp only [Polynomial.coeff_mul]
  apply ContDiff.sum
  intro a ha
  exact (hp a.1).mul (hq a.2)

private theorem smoothCoeffs_sum {ι : Type*} (s : Finset ι)
    (p : ι → ℝ → ℝ[X]) (hp : ∀ a ∈ s, SmoothCoeffs (p a)) :
    SmoothCoeffs (fun x => ∑ a ∈ s, p a x) := by
  classical
  intro d
  simp only [Polynomial.finset_sum_coeff]
  apply ContDiff.sum
  intro a ha
  exact hp a ha d

/-- Trigonometric polynomials remain smooth along smooth coordinate functions. -/
private theorem trigPoly_contDiff_path (c : ℕ × ℕ →₀ ℝ)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g) :
    ContDiff ℝ 4 (fun x => trigPoly c (Real.pi * f x, Real.pi * g x)) := by
  classical
  unfold trigPoly Finsupp.sum
  apply ContDiff.sum
  intro l hl
  dsimp only
  fun_prop

/-- Every entry of a chord is smooth along a smooth scalar function. -/
private theorem chord_entry_contDiff (T : OuterTable K r M) (i : ℕ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f)
    (u v : Option (Fin 5) × Fin r) :
    ContDiff ℝ 4 (fun x => T.chord i (f x) u v) := by
  change ContDiff ℝ 4 (fun x =>
    ((T.grid (i + 1) - f x) / T.len i) * T.profile (T.grid i) u v +
      ((f x - T.grid i) / T.len i) * T.profile (T.grid (i + 1)) u v)
  fun_prop

/-- Smooth matrix entries give smooth coefficients of every wave polynomial. -/
private theorem wave_smoothCoeffs
    (P : ℝ → Matrix (Option (Fin 5) × Fin r) (Option (Fin 5) × Fin r) ℝ)
    (hP : ∀ u v, ContDiff ℝ 4 (fun x => P x u v)) (l : ℕ) :
    SmoothCoeffs (fun x => wave (P x) l) := by
  classical
  unfold wave
  apply smoothCoeffs_mul
  · exact smoothCoeffs_const X
  · apply smoothCoeffs_sum
    intro u hu
    apply smoothCoeffs_sum
    intro v hv
    by_cases huv : (u.2 : ℕ) + v.2 + 1 = l
    · simp only [if_pos huv]
      exact smoothCoeffs_mul (smoothCoeffs_C (hP u v))
        (smoothCoeffs_const (kernelPoly u.1 v.1))
    · simp only [if_neg huv]
      exact smoothCoeffs_const 0

/-- The cleared polynomial has smooth coefficients along smooth coordinate functions. -/
private theorem cleared_smoothCoeffs_path (T : OuterTable K r M) (i j : ℕ)
    (f g : ℝ → ℝ) (hf : ContDiff ℝ 4 f) (hg : ContDiff ℝ 4 g) :
    SmoothCoeffs (fun x => T.cleared i j (f x) (g x)) := by
  classical
  unfold cleared
  apply smoothCoeffs_sub
  · apply smoothCoeffs_mul
    · exact smoothCoeffs_const (X * ratePoly)
    · apply smoothCoeffs_add
      · apply smoothCoeffs_add
        · exact smoothCoeffs_C (trigPoly_contDiff_path T.w hf hg)
        · exact smoothCoeffs_mul
            (smoothCoeffs_C (trigPoly_contDiff_path T.b₂ hf hg))
            (smoothCoeffs_const (X ^ 2))
      · exact smoothCoeffs_mul
          (smoothCoeffs_C (trigPoly_contDiff_path T.b₄ hf hg))
          (smoothCoeffs_const (X ^ 4))
  · apply smoothCoeffs_mul
    · exact smoothCoeffs_const (C (1 / 2))
    · apply smoothCoeffs_sum
      intro l hl
      apply smoothCoeffs_add
      · apply smoothCoeffs_mul
        · apply smoothCoeffs_C
          fun_prop
        · apply wave_smoothCoeffs
          intro u v
          exact chord_entry_contDiff T j hg u v
      · apply smoothCoeffs_mul
        · apply smoothCoeffs_C
          fun_prop
        · apply wave_smoothCoeffs
          intro u v
          exact chord_entry_contDiff T i hf u v

/-- The coefficients of `cleared` are smooth in each angle, because `chord` is linear. -/
theorem cleared_coeff_contDiff (T : OuterTable K r M) (i j d : ℕ) :
    (∀ y, ContDiff ℝ 4 fun x => (T.cleared i j x y).coeff d) ∧ ∀ x, ContDiff ℝ 4 fun y => (T.cleared i j x y).coeff d := by
  constructor
  · intro y
    exact cleared_smoothCoeffs_path T i j (fun x => x) (fun _ => y)
      contDiff_id contDiff_const d
  · intro x
    exact cleared_smoothCoeffs_path T i j (fun _ => x) (fun y => y)
      contDiff_const contDiff_id d

/-- The wave polynomial preserves linear combinations of its matrix argument. -/
theorem wave_affine (a b : ℝ)
    (P Q : Matrix (Option (Fin 5) × Fin r) (Option (Fin 5) × Fin r) ℝ)
    (l : ℕ) :
    wave (a • P + b • Q) l = C a * wave P l + C b * wave Q l := by
  classical
  have hs :
      (∑ u, ∑ v, if (u.2 : ℕ) + v.2 + 1 = l then
        C ((a • P + b • Q) u v) * kernelPoly u.1 v.1 else 0) =
      C a * (∑ u, ∑ v, if (u.2 : ℕ) + v.2 + 1 = l then
        C (P u v) * kernelPoly u.1 v.1 else 0) +
      C b * (∑ u, ∑ v, if (u.2 : ℕ) + v.2 + 1 = l then
        C (Q u v) * kernelPoly u.1 v.1 else 0) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    by_cases huv : (u.2 : ℕ) + v.2 + 1 = l
    · simp only [if_pos huv]
      change C (a * P u v + b * Q u v) * kernelPoly u.1 v.1 =
        C a * (C (P u v) * kernelPoly u.1 v.1) +
          C b * (C (Q u v) * kernelPoly u.1 v.1)
      simp only [map_add, map_mul]
      ring
    · simp only [if_neg huv, mul_zero, add_zero]
  unfold wave
  rw [hs]
  ring

/-- Every wave coefficient preserves linear combinations of matrices. -/
theorem wave_affine_coeff (a b : ℝ)
    (P Q : Matrix (Option (Fin 5) × Fin r) (Option (Fin 5) × Fin r) ℝ)
    (l d : ℕ) :
    (wave (a • P + b • Q) l).coeff d =
      a * (wave P l).coeff d + b * (wave Q l).coeff d := by
  rw [wave_affine]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul]

/-- Every wave coefficient of a chord is an affine scalar function. -/
private theorem wave_chord_coeff (T : OuterTable K r M)
    (i l d : ℕ) (x : ℝ) :
    (wave (T.chord i x) l).coeff d =
      ((T.grid (i + 1) - x) / T.len i) *
          (wave (T.profile (T.grid i)) l).coeff d +
        ((x - T.grid i) / T.len i) *
          (wave (T.profile (T.grid (i + 1))) l).coeff d := by
  exact wave_affine_coeff
    ((T.grid (i + 1) - x) / T.len i)
    ((x - T.grid i) / T.len i)
    (T.profile (T.grid i)) (T.profile (T.grid (i + 1))) l d

/-- A cleared coefficient is a finite combination of trigonometric polynomials and wave coefficients. -/
private theorem cleared_coeff_eq (T : OuterTable K r M)
    (i j d : ℕ) (x y : ℝ) :
    (T.cleared i j x y).coeff d =
      trigPoly T.w (Real.pi * x, Real.pi * y) * (X * ratePoly).coeff d +
        trigPoly T.b₂ (Real.pi * x, Real.pi * y) *
          (X * ratePoly * X ^ 2).coeff d +
        trigPoly T.b₄ (Real.pi * x, Real.pi * y) *
          (X * ratePoly * X ^ 4).coeff d -
        1 / 2 * ∑ l ∈ range (2 * r),
          (Real.cos (l * (Real.pi * x)) * (wave (T.chord j y) l).coeff d +
            Real.cos (l * (Real.pi * y)) * (wave (T.chord i x) l).coeff d) := by
  classical
  have hpoly :
      X * ratePoly *
          (C (trigPoly T.w (Real.pi * x, Real.pi * y)) +
            C (trigPoly T.b₂ (Real.pi * x, Real.pi * y)) * X ^ 2 +
            C (trigPoly T.b₄ (Real.pi * x, Real.pi * y)) * X ^ 4) =
        C (trigPoly T.w (Real.pi * x, Real.pi * y)) * (X * ratePoly) +
          C (trigPoly T.b₂ (Real.pi * x, Real.pi * y)) *
            (X * ratePoly * X ^ 2) +
          C (trigPoly T.b₄ (Real.pi * x, Real.pi * y)) *
            (X * ratePoly * X ^ 4) := by
    ring
  dsimp only [cleared]
  rw [hpoly]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.finset_sum_coeff]

/-- The contribution of the trigonometric polynomials to a slope coefficient. -/
private noncomputable def slopeCore (T : OuterTable K r M) (d : ℕ) : ℝ :=
  let size := fun c : ℕ × ℕ →₀ ℝ => c.sum fun l a => |a| * (l.1 : ℝ) ^ 4
  (X * ratePoly *
    (C (size T.w) + C (size T.b₂) * X ^ 2 + C (size T.b₄) * X ^ 4)).coeff d

/-- The slope expression with an arbitrary matrix in place of the profile. -/
private noncomputable def slopeAtMatrix (T : OuterTable K r M)
    (P : Matrix (Option (Fin 5) × Fin r) (Option (Fin 5) × Fin r) ℝ)
    (d : ℕ) : ℝ :=
  slopeCore T d +
    1 / 2 * ∑ l ∈ range (2 * r), (l : ℝ) ^ 4 * |(wave P l).coeff d|

/-- The slope expression is convex in its matrix argument. -/
private theorem slopeAtMatrix_affine_le (T : OuterTable K r M)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (P Q : Matrix (Option (Fin 5) × Fin r) (Option (Fin 5) × Fin r) ℝ)
    (d : ℕ) :
    slopeAtMatrix T (a • P + b • Q) d ≤
      a * slopeAtMatrix T P d + b * slopeAtMatrix T Q d := by
  classical
  let S := fun (P : Matrix (Option (Fin 5) × Fin r) (Option (Fin 5) × Fin r) ℝ) =>
    ∑ l ∈ range (2 * r), (l : ℝ) ^ 4 * |(wave P l).coeff d|
  have hsum : S (a • P + b • Q) ≤ a * S P + b * S Q := by
    dsimp only [S]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro l hl
    rw [wave_affine_coeff]
    calc
      (l : ℝ) ^ 4 *
          |a * (wave P l).coeff d + b * (wave Q l).coeff d| ≤
          (l : ℝ) ^ 4 *
            (|a * (wave P l).coeff d| + |b * (wave Q l).coeff d|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
      _ = a * ((l : ℝ) ^ 4 * |(wave P l).coeff d|) +
          b * ((l : ℝ) ^ 4 * |(wave Q l).coeff d|) := by
        simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        ring
  change slopeCore T d + 1 / 2 * S (a • P + b • Q) ≤
    a * (slopeCore T d + 1 / 2 * S P) +
      b * (slopeCore T d + 1 / 2 * S Q)
  have hbase : (a + b) * slopeCore T d = slopeCore T d := by
    rw [hab, one_mul]
  nlinarith only [hsum, hbase]

/-- On an interval, the slope of the chord is bounded by the larger endpoint slope. -/
private theorem chord_slope_le_max (T : OuterTable K r M) (j d : ℕ)
    {y : ℝ} (hj : 0 < T.len j)
    (hy : y ∈ Set.Icc (T.grid j) (T.grid (j + 1))) :
    slopeAtMatrix T (T.chord j y) d ≤
      max (T.slope (T.grid j) d) (T.slope (T.grid (j + 1)) d) := by
  let a : ℝ := (T.grid (j + 1) - y) / T.len j
  let b : ℝ := (y - T.grid j) / T.len j
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hy.2) hj.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hy.1) hj.le
  have hab : a + b = 1 := by
    dsimp only [a, b]
    rw [← add_div]
    have hn : T.grid (j + 1) - y + (y - T.grid j) = T.len j := by
      unfold len
      ring
    rw [hn, div_self (ne_of_gt hj)]
  have hconv :
      slopeAtMatrix T (T.chord j y) d ≤
        a * T.slope (T.grid j) d + b * T.slope (T.grid (j + 1)) d := by
    exact slopeAtMatrix_affine_le T a b ha hb hab
      (T.profile (T.grid j)) (T.profile (T.grid (j + 1))) d
  calc
    slopeAtMatrix T (T.chord j y) d ≤
        a * T.slope (T.grid j) d + b * T.slope (T.grid (j + 1)) d := hconv
    _ ≤ a * max (T.slope (T.grid j) d) (T.slope (T.grid (j + 1)) d) +
        b * max (T.slope (T.grid j) d) (T.slope (T.grid (j + 1)) d) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    _ = max (T.slope (T.grid j) d) (T.slope (T.grid (j + 1)) d) := by
      rw [← add_mul, hab, one_mul]

/-- Symmetric harmonic coefficients give a trigonometric polynomial invariant under exchanging coordinates. -/
private theorem trigPoly_swap_of_symmetric (c : ℕ × ℕ →₀ ℝ)
    (hc : ∀ l, c l.swap = c l) (x y : ℝ) :
    trigPoly c (x, y) = trigPoly c (y, x) := by
  classical
  unfold trigPoly Finsupp.sum
  refine Finset.sum_bij (fun l _ => l.swap) ?_ ?_ ?_ ?_
  · intro l hl
    simpa only [Finsupp.mem_support_iff, hc l] using hl
  · intro a ha b hb hab
    have hab' := congrArg (fun p : ℕ × ℕ => p.swap) hab
    simpa only [Prod.swap_swap] using hab'
  · intro l hl
    refine ⟨l.swap, ?_, ?_⟩
    · simpa only [Finsupp.mem_support_iff, hc l] using hl
    · exact Prod.swap_swap l
  · intro l hl
    change
      c l * Real.cos ((l.1 : ℝ) * x) * Real.cos ((l.2 : ℝ) * y) =
        c l.swap * Real.cos ((l.2 : ℝ) * y) * Real.cos ((l.1 : ℝ) * x)
    rw [hc l]
    ring

/-- Exchanging both coordinates and interval indices preserves the cleared polynomial. -/
private theorem cleared_swap_of_valid (hT : T.IsValid h B j₀)
    (i j : ℕ) (x y : ℝ) :
    T.cleared i j x y = T.cleared j i y x := by
  classical
  have hw := trigPoly_swap_of_symmetric T.w
    (fun l => (hT.symmetric l).1) (Real.pi * x) (Real.pi * y)
  have h₂ := trigPoly_swap_of_symmetric T.b₂
    (fun l => (hT.symmetric l).2.1) (Real.pi * x) (Real.pi * y)
  have h₄ := trigPoly_swap_of_symmetric T.b₄
    (fun l => (hT.symmetric l).2.2) (Real.pi * x) (Real.pi * y)
  have hs :
      (∑ l ∈ range (2 * r),
        (C (Real.cos (l * (Real.pi * x))) * wave (T.chord j y) l +
          C (Real.cos (l * (Real.pi * y))) * wave (T.chord i x) l)) =
      (∑ l ∈ range (2 * r),
        (C (Real.cos (l * (Real.pi * y))) * wave (T.chord i x) l +
          C (Real.cos (l * (Real.pi * x))) * wave (T.chord j y) l)) := by
    apply Finset.sum_congr rfl
    intro l hl
    exact add_comm _ _
  dsimp only [cleared]
  rw [hw, h₂, h₄, hs]

/-- The absolute harmonic amplitudes after four differentiations in the first angle. -/
private noncomputable def fourthSize (c : ℕ × ℕ →₀ ℝ) : ℝ :=
  c.sum fun l a => |a| * (l.1 : ℝ) ^ 4

/-- The fourth derivative of a trigonometric polynomial with the common factor `π⁴` removed. -/
private noncomputable def fourthTrig (c : ℕ × ℕ →₀ ℝ) (x y : ℝ) : ℝ :=
  c.sum fun l a =>
    a * (l.1 : ℝ) ^ 4 *
      Real.cos (l.1 * (Real.pi * x)) *
      Real.cos (l.2 * (Real.pi * y))

/-- The absolute value of a finite real sum is bounded by the sum of absolute values. -/
private theorem abs_sum_le_sum_abs_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    |∑ a ∈ s, f a| ≤ ∑ a ∈ s, |f a| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (abs_add_le _ _).trans (add_le_add (le_refl _) ih)

/-- Multiplying two cosines cannot increase the absolute value of an amplitude. -/
private theorem abs_mul_cos_cos_le (a u v : ℝ) :
    |a * Real.cos u * Real.cos v| ≤ |a| := by
  calc
    |a * Real.cos u * Real.cos v| =
        |a| * |Real.cos u| * |Real.cos v| := by
      rw [abs_mul, abs_mul]
    _ ≤ |a| * 1 * |Real.cos v| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one u) (abs_nonneg a))
        (abs_nonneg _)
    _ ≤ |a| * 1 * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one v) (by positivity)
    _ = |a| := by ring

/-- The differentiated trigonometric sum is bounded by its absolute amplitudes. -/
private theorem abs_fourthTrig_le (c : ℕ × ℕ →₀ ℝ) (x y : ℝ) :
    |fourthTrig c x y| ≤ fourthSize c := by
  classical
  change
    |∑ l ∈ c.support,
      c l * (l.1 : ℝ) ^ 4 *
        Real.cos (l.1 * (Real.pi * x)) *
        Real.cos (l.2 * (Real.pi * y))| ≤
      ∑ l ∈ c.support, |c l| * (l.1 : ℝ) ^ 4
  refine (abs_sum_le_sum_abs_aux _ _).trans (Finset.sum_le_sum ?_)
  intro l hl
  calc
    |c l * (l.1 : ℝ) ^ 4 *
        Real.cos (l.1 * (Real.pi * x)) *
        Real.cos (l.2 * (Real.pi * y))| ≤
        |c l * (l.1 : ℝ) ^ 4| :=
      abs_mul_cos_cos_le _ _ _
    _ = |c l| * (l.1 : ℝ) ^ 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (l.1 : ℝ) ^ 4)]

/-- The differentiated wave sum is bounded by its absolute amplitudes. -/
private theorem abs_fourthWave_le
    (P : Matrix (Option (Fin 5) × Fin r) (Option (Fin 5) × Fin r) ℝ)
    (d : ℕ) (x : ℝ) :
    |∑ l ∈ range (2 * r),
      (l : ℝ) ^ 4 * Real.cos (l * (Real.pi * x)) * (wave P l).coeff d| ≤
      ∑ l ∈ range (2 * r), (l : ℝ) ^ 4 * |(wave P l).coeff d| := by
  classical
  refine (abs_sum_le_sum_abs_aux _ _).trans (Finset.sum_le_sum ?_)
  intro l hl
  calc
    |(l : ℝ) ^ 4 * Real.cos (l * (Real.pi * x)) * (wave P l).coeff d| =
        (l : ℝ) ^ 4 * |Real.cos (l * (Real.pi * x))| *
          |(wave P l).coeff d| := by
      rw [abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (l : ℝ) ^ 4)]
    _ ≤ (l : ℝ) ^ 4 * 1 * |(wave P l).coeff d| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.abs_cos_le_one (l * (Real.pi * x))) (by positivity))
        (abs_nonneg _)
    _ = (l : ℝ) ^ 4 * |(wave P l).coeff d| := by ring

/-- Products preserve coefficientwise nonnegativity. -/
private theorem polynomial_mul_coeff_nonneg {p q : ℝ[X]}
    (hp : ∀ d, 0 ≤ p.coeff d) (hq : ∀ d, 0 ≤ q.coeff d) :
    ∀ d, 0 ≤ (p * q).coeff d := by
  intro d
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg (fun a ha => mul_nonneg (hp a.1) (hq a.2))

/-- Every coefficient of a power of `X` is nonnegative. -/
private theorem X_pow_coeff_nonneg (m : ℕ) :
    ∀ d, 0 ≤ (X ^ m : ℝ[X]).coeff d := by
  classical
  intro d
  simp only [Polynomial.coeff_X_pow]
  split_ifs <;> norm_num

/-- Every coefficient of the rate polynomial is nonnegative. -/
private theorem ratePoly_coeff_nonneg :
    ∀ d, 0 ≤ ratePoly.coeff d := by
  intro d
  by_cases hd : d ≤ 5
  · exact (ratePoly_coeff_pos hd).le
  · have hdeg : ratePoly.natDegree < d := by
      rw [ratePoly_natDegree]
      omega
    simpa only [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg] using
      (le_refl (0 : ℝ))

/-- The polynomial multipliers of the trigonometric terms have nonnegative coefficients. -/
private theorem cleared_multiplier_coeff_nonneg (m d : ℕ) :
    0 ≤ (X * ratePoly * X ^ m).coeff d := by
  have hX : ∀ n, 0 ≤ (X : ℝ[X]).coeff n := by
    simpa only [pow_one] using X_pow_coeff_nonneg 1
  exact polynomial_mul_coeff_nonneg
    (polynomial_mul_coeff_nonneg hX ratePoly_coeff_nonneg)
    (X_pow_coeff_nonneg m) d

/-- The trigonometric contribution to the slope separates into three nonnegative multipliers. -/
private theorem slopeCore_eq (T : OuterTable K r M) (d : ℕ) :
    slopeCore T d =
      fourthSize T.w * (X * ratePoly).coeff d +
        fourthSize T.b₂ * (X * ratePoly * X ^ 2).coeff d +
        fourthSize T.b₄ * (X * ratePoly * X ^ 4).coeff d := by
  change
    (X * ratePoly *
      (C (fourthSize T.w) + C (fourthSize T.b₂) * X ^ 2 +
        C (fourthSize T.b₄) * X ^ 4)).coeff d = _
  have hp :
      X * ratePoly *
        (C (fourthSize T.w) + C (fourthSize T.b₂) * X ^ 2 +
          C (fourthSize T.b₄) * X ^ 4) =
      C (fourthSize T.w) * (X * ratePoly) +
        C (fourthSize T.b₂) * (X * ratePoly * X ^ 2) +
        C (fourthSize T.b₄) * (X * ratePoly * X ^ 4) := by
    ring
  rw [hp]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul]

/-- Four differentiations restore a cosine and multiply it by the fourth power of its frequency. -/
private theorem iteratedDeriv_four_cos_mul (a x : ℝ) :
    iteratedDeriv 4 (fun z : ℝ => Real.cos (a * z)) x =
      a ^ 4 * Real.cos (a * x) := by
  have hc : iteratedDeriv 4 Real.cos = Real.cos := by
    simpa using Real.iteratedDeriv_even_cos 2
  have hd := congrFun
    (iteratedDeriv_comp_const_mul (n := 4)
      (Real.contDiff_cos : ContDiff ℝ 4 Real.cos) a) x
  simpa only [hc] using hd

/-- The fourth derivative of an affine scalar function vanishes. -/
private theorem iteratedDeriv_four_affine (a b x : ℝ) :
    iteratedDeriv 4 (fun z : ℝ => a * z + b) x = 0 := by
  have hd : deriv (fun z : ℝ => a * z + b) = fun _ => a := by
    funext z
    simpa using (((hasDerivAt_id z).const_mul a).add_const b).deriv
  rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ,
    show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
    show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
    iteratedDeriv_one, hd]
  simp

/-- Every wave coefficient of a chord has zero fourth derivative. -/
private theorem wave_chord_coeff_iteratedDeriv_four (T : OuterTable K r M)
    (i l d : ℕ) (x : ℝ) :
    iteratedDeriv 4 (fun z => (wave (T.chord i z) l).coeff d) x = 0 := by
  let u : ℝ := (wave (T.profile (T.grid i)) l).coeff d
  let v : ℝ := (wave (T.profile (T.grid (i + 1))) l).coeff d
  have hf :
      (fun z => (wave (T.chord i z) l).coeff d) =
        (fun z => ((v - u) / T.len i) * z +
          (T.grid (i + 1) * u - T.grid i * v) / T.len i) := by
    funext z
    rw [wave_chord_coeff]
    dsimp only [u, v]
    ring
  rw [hf]
  exact iteratedDeriv_four_affine _ _ x

/-- Constant factors commute with taking four derivatives. -/
private theorem iteratedDeriv_four_const_mul {f : ℝ → ℝ}
    (hf : ContDiff ℝ 4 f) (c x : ℝ) :
    iteratedDeriv 4 (fun z => c * f z) x =
      c * iteratedDeriv 4 f x := by
  exact iteratedDeriv_const_smul
    (hf.contDiffAt : ContDiffAt ℝ 4 f x) c

/-- A constant right factor commutes with taking four derivatives. -/
private theorem iteratedDeriv_four_mul_const {f : ℝ → ℝ}
    (hf : ContDiff ℝ 4 f) (c x : ℝ) :
    iteratedDeriv 4 (fun z => f z * c) x =
      iteratedDeriv 4 f x * c := by
  simpa only [mul_comm] using iteratedDeriv_four_const_mul hf c x

/-- Four derivatives commute with finite sums of four times continuously differentiable functions. -/
private theorem iteratedDeriv_four_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ a, ContDiff ℝ 4 (f a)) (x : ℝ) :
    iteratedDeriv 4 (fun z => ∑ a ∈ s, f a z) x =
      ∑ a ∈ s, iteratedDeriv 4 (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, zero_mul, zero_add] using
      iteratedDeriv_four_affine 0 0 x
  | @insert a s ha ih =>
    have hs : ContDiff ℝ 4 (fun z => ∑ b ∈ s, f b z) := by
      apply ContDiff.sum
      intro b hb
      exact hf b
    simp only [Finset.sum_insert ha]
    rw [iteratedDeriv_fun_add (hf a).contDiffAt hs.contDiffAt, ih]

/-- The factor `π⁴` in the fourth derivative of a cosine can be separated from its harmonic degree. -/
private theorem iteratedDeriv_four_cos_pi (a x : ℝ) :
    iteratedDeriv 4 (fun z : ℝ => Real.cos (a * (Real.pi * z))) x =
      Real.pi ^ 4 * a ^ 4 * Real.cos (a * (Real.pi * x)) := by
  have hf :
      (fun z : ℝ => Real.cos (a * (Real.pi * z))) =
        (fun z : ℝ => Real.cos ((a * Real.pi) * z)) := by
    funext z
    rw [mul_assoc]
  rw [hf, iteratedDeriv_four_cos_mul]
  simp only [mul_assoc]
  ring

/-- The fourth derivative of a trigonometric polynomial is the sum of its differentiated harmonics. -/
private theorem trigPoly_iteratedDeriv_four (c : ℕ × ℕ →₀ ℝ) (x y : ℝ) :
    iteratedDeriv 4 (fun z => trigPoly c (Real.pi * z, Real.pi * y)) x =
      Real.pi ^ 4 * fourthTrig c x y := by
  classical
  let F : (ℕ × ℕ) → ℝ → ℝ := fun l z =>
    c l * Real.cos (l.1 * (Real.pi * z)) *
      Real.cos (l.2 * (Real.pi * y))
  have hF : ∀ l, ContDiff ℝ 4 (F l) := by
    intro l
    dsimp only [F]
    fun_prop
  have hterm (l : ℕ × ℕ) :
      iteratedDeriv 4 (F l) x =
        Real.pi ^ 4 *
          (c l * (l.1 : ℝ) ^ 4 *
            Real.cos (l.1 * (Real.pi * x)) *
            Real.cos (l.2 * (Real.pi * y))) := by
    have heq :
        F l = fun z =>
          (c l * Real.cos (l.2 * (Real.pi * y))) *
            Real.cos (l.1 * (Real.pi * z)) := by
      funext z
      dsimp only [F]
      ring
    have hcos : ContDiff ℝ 4
        (fun z : ℝ => Real.cos (l.1 * (Real.pi * z))) := by
      fun_prop
    rw [heq, iteratedDeriv_four_const_mul hcos,
      iteratedDeriv_four_cos_pi]
    ring
  change
    iteratedDeriv 4 (fun z => ∑ l ∈ c.support, F l z) x =
      Real.pi ^ 4 *
        ∑ l ∈ c.support,
          c l * (l.1 : ℝ) ^ 4 *
            Real.cos (l.1 * (Real.pi * x)) *
            Real.cos (l.2 * (Real.pi * y))
  rw [iteratedDeriv_four_sum c.support F hF x, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun l _ => hterm l)

/-- The fourth derivative in the first angle, with its common factor `π⁴` separated. -/
private theorem cleared_coeff_fourth_deriv_eq (T : OuterTable K r M)
    (i j d : ℕ) (x y : ℝ) :
    iteratedDeriv 4 (fun z => (T.cleared i j z y).coeff d) x =
      Real.pi ^ 4 *
        (fourthTrig T.w x y * (X * ratePoly).coeff d +
          fourthTrig T.b₂ x y * (X * ratePoly * X ^ 2).coeff d +
          fourthTrig T.b₄ x y * (X * ratePoly * X ^ 4).coeff d -
          1 / 2 * ∑ l ∈ range (2 * r),
            (l : ℝ) ^ 4 * Real.cos (l * (Real.pi * x)) *
              (wave (T.chord j y) l).coeff d) := by
  classical
  let f : (ℕ × ℕ →₀ ℝ) → ℝ[X] → ℝ → ℝ := fun c p z =>
    trigPoly c (Real.pi * z, Real.pi * y) * p.coeff d
  have hc (c : ℕ × ℕ →₀ ℝ) :
      ContDiff ℝ 4 (fun z => trigPoly c (Real.pi * z, Real.pi * y)) :=
    trigPoly_contDiff_path c contDiff_id contDiff_const
  have hf (c : ℕ × ℕ →₀ ℝ) (p : ℝ[X]) :
      ContDiff ℝ 4 (f c p) :=
    (hc c).mul contDiff_const
  have hfd (c : ℕ × ℕ →₀ ℝ) (p : ℝ[X]) :
      iteratedDeriv 4 (f c p) x =
        Real.pi ^ 4 * (fourthTrig c x y * p.coeff d) := by
    change
      iteratedDeriv 4
        (fun z => trigPoly c (Real.pi * z, Real.pi * y) * p.coeff d) x = _
    rw [iteratedDeriv_four_mul_const (hc c),
      trigPoly_iteratedDeriv_four]
    ring
  let A : ℝ → ℝ := fun z =>
    f T.w (X * ratePoly) z +
      f T.b₂ (X * ratePoly * X ^ 2) z +
      f T.b₄ (X * ratePoly * X ^ 4) z
  have hA : ContDiff ℝ 4 A :=
    ((hf T.w (X * ratePoly)).add
      (hf T.b₂ (X * ratePoly * X ^ 2))).add
      (hf T.b₄ (X * ratePoly * X ^ 4))
  have hAD :
      iteratedDeriv 4 A x =
        Real.pi ^ 4 *
          (fourthTrig T.w x y * (X * ratePoly).coeff d +
            fourthTrig T.b₂ x y * (X * ratePoly * X ^ 2).coeff d +
            fourthTrig T.b₄ x y * (X * ratePoly * X ^ 4).coeff d) := by
    dsimp only [A]
    rw [iteratedDeriv_fun_add
      ((hf T.w (X * ratePoly)).add
        (hf T.b₂ (X * ratePoly * X ^ 2))).contDiffAt
      (hf T.b₄ (X * ratePoly * X ^ 4)).contDiffAt]
    rw [iteratedDeriv_fun_add
      (hf T.w (X * ratePoly)).contDiffAt
      (hf T.b₂ (X * ratePoly * X ^ 2)).contDiffAt]
    rw [hfd, hfd, hfd]
    ring
  have hch (l : ℕ) :
      ContDiff ℝ 4 (fun z => (wave (T.chord i z) l).coeff d) := by
    exact wave_smoothCoeffs (fun z => T.chord i z)
      (fun u v => chord_entry_contDiff T i contDiff_id u v) l d
  have hcos (l : ℕ) :
      ContDiff ℝ 4 (fun z : ℝ => Real.cos (l * (Real.pi * z))) := by
    fun_prop
  let H : ℕ → ℝ → ℝ := fun l z =>
    Real.cos (l * (Real.pi * z)) * (wave (T.chord j y) l).coeff d +
      Real.cos (l * (Real.pi * y)) * (wave (T.chord i z) l).coeff d
  have hH₁ (l : ℕ) :
      ContDiff ℝ 4 (fun z =>
        Real.cos (l * (Real.pi * z)) *
          (wave (T.chord j y) l).coeff d) :=
    (hcos l).mul contDiff_const
  have hH₂ (l : ℕ) :
      ContDiff ℝ 4 (fun z =>
        Real.cos (l * (Real.pi * y)) *
          (wave (T.chord i z) l).coeff d) :=
    contDiff_const.mul (hch l)
  have hH : ∀ l, ContDiff ℝ 4 (H l) :=
    fun l => (hH₁ l).add (hH₂ l)
  have hHD (l : ℕ) :
      iteratedDeriv 4 (H l) x =
        Real.pi ^ 4 *
          ((l : ℝ) ^ 4 * Real.cos (l * (Real.pi * x)) *
            (wave (T.chord j y) l).coeff d) := by
    change
      iteratedDeriv 4 (fun z =>
        Real.cos (l * (Real.pi * z)) * (wave (T.chord j y) l).coeff d +
          Real.cos (l * (Real.pi * y)) * (wave (T.chord i z) l).coeff d) x = _
    rw [iteratedDeriv_fun_add (hH₁ l).contDiffAt (hH₂ l).contDiffAt,
      iteratedDeriv_four_mul_const (hcos l),
      iteratedDeriv_four_const_mul (hch l),
      wave_chord_coeff_iteratedDeriv_four,
      iteratedDeriv_four_cos_pi]
    ring
  have hsum : ContDiff ℝ 4 (fun z => ∑ l ∈ range (2 * r), H l z) := by
    apply ContDiff.sum
    intro l hl
    exact hH l
  have hright :
      ContDiff ℝ 4 (fun z => (1 / 2 : ℝ) * ∑ l ∈ range (2 * r), H l z) :=
    contDiff_const.mul hsum
  have heq :
      (fun z => (T.cleared i j z y).coeff d) =
        (fun z => A z - (1 / 2 : ℝ) * ∑ l ∈ range (2 * r), H l z) := by
    funext z
    exact cleared_coeff_eq T i j d z y
  rw [heq]
  change
    iteratedDeriv 4
      (A - (fun z => (1 / 2 : ℝ) * ∑ l ∈ range (2 * r), H l z)) x = _
  rw [iteratedDeriv_sub hA.contDiffAt hright.contDiffAt,
    hAD, iteratedDeriv_four_const_mul hsum,
    iteratedDeriv_four_sum (range (2 * r)) H hH x]
  simp_rw [hHD]
  rw [← Finset.mul_sum]
  ring

/-- The global fourth derivative is bounded by the absolute harmonic amplitudes. -/
private theorem abs_iteratedDeriv_first_le_matrixSlope (T : OuterTable K r M)
    (i j d : ℕ) (x y : ℝ) :
    |iteratedDeriv 4 (fun x => (T.cleared i j x y).coeff d) x| ≤
      Real.pi ^ 4 * slopeAtMatrix T (T.chord j y) d := by
  let q₀ : ℝ := (X * ratePoly).coeff d
  let q₂ : ℝ := (X * ratePoly * X ^ 2).coeff d
  let q₄ : ℝ := (X * ratePoly * X ^ 4).coeff d
  let W : ℝ := ∑ l ∈ range (2 * r),
    (l : ℝ) ^ 4 * Real.cos (l * (Real.pi * x)) *
      (wave (T.chord j y) l).coeff d
  let S : ℝ := ∑ l ∈ range (2 * r),
    (l : ℝ) ^ 4 * |(wave (T.chord j y) l).coeff d|
  have hq₀ : 0 ≤ q₀ := by
    simpa only [q₀, pow_zero, mul_one] using
      cleared_multiplier_coeff_nonneg 0 d
  have hq₂ : 0 ≤ q₂ := cleared_multiplier_coeff_nonneg 2 d
  have hq₄ : 0 ≤ q₄ := cleared_multiplier_coeff_nonneg 4 d
  have hw :
      |fourthTrig T.w x y * q₀| ≤ fourthSize T.w * q₀ := by
    rw [abs_mul, abs_of_nonneg hq₀]
    exact mul_le_mul_of_nonneg_right (abs_fourthTrig_le T.w x y) hq₀
  have h₂ :
      |fourthTrig T.b₂ x y * q₂| ≤ fourthSize T.b₂ * q₂ := by
    rw [abs_mul, abs_of_nonneg hq₂]
    exact mul_le_mul_of_nonneg_right (abs_fourthTrig_le T.b₂ x y) hq₂
  have h₄ :
      |fourthTrig T.b₄ x y * q₄| ≤ fourthSize T.b₄ * q₄ := by
    rw [abs_mul, abs_of_nonneg hq₄]
    exact mul_le_mul_of_nonneg_right (abs_fourthTrig_le T.b₄ x y) hq₄
  have hW : |W| ≤ S := abs_fourthWave_le (T.chord j y) d x
  rw [cleared_coeff_fourth_deriv_eq, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ Real.pi ^ 4)]
  change
    Real.pi ^ 4 *
        |fourthTrig T.w x y * q₀ +
          fourthTrig T.b₂ x y * q₂ +
          fourthTrig T.b₄ x y * q₄ - 1 / 2 * W| ≤
      Real.pi ^ 4 * (slopeCore T d + 1 / 2 * S)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    |fourthTrig T.w x y * q₀ +
        fourthTrig T.b₂ x y * q₂ +
        fourthTrig T.b₄ x y * q₄ - 1 / 2 * W| ≤
        |fourthTrig T.w x y * q₀ +
          fourthTrig T.b₂ x y * q₂ +
          fourthTrig T.b₄ x y * q₄| + |1 / 2 * W| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        (abs_add_le
          (fourthTrig T.w x y * q₀ +
            fourthTrig T.b₂ x y * q₂ +
            fourthTrig T.b₄ x y * q₄)
          (-(1 / 2 * W)))
    _ ≤
        (|fourthTrig T.w x y * q₀| +
          |fourthTrig T.b₂ x y * q₂| +
          |fourthTrig T.b₄ x y * q₄|) + 1 / 2 * |W| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have htri :
          |fourthTrig T.w x y * q₀ +
            fourthTrig T.b₂ x y * q₂ +
            fourthTrig T.b₄ x y * q₄| ≤
          |fourthTrig T.w x y * q₀| +
            |fourthTrig T.b₂ x y * q₂| +
            |fourthTrig T.b₄ x y * q₄| := by
        exact (abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) (le_refl _))
      exact add_le_add htri (le_refl _)
    _ ≤
        (fourthSize T.w * q₀ +
          fourthSize T.b₂ * q₂ +
          fourthSize T.b₄ * q₄) + 1 / 2 * S :=
      add_le_add (add_le_add (add_le_add hw h₂) h₄)
        (mul_le_mul_of_nonneg_left hW (by norm_num))
    _ = slopeCore T d + 1 / 2 * S :=
      congrArg (fun z : ℝ => z + 1 / 2 * S) (slopeCore_eq T d).symm

/-- The fourth derivative is bounded by the sum of the absolute harmonic amplitudes. -/
private theorem abs_deriv_first_le_matrixSlope (T : OuterTable K r M)
    (i j d : ℕ) {x y : ℝ} (hi : 0 < T.len i)
    (hx : x ∈ Set.Icc (T.grid i) (T.grid (i + 1))) :
    |iteratedDerivWithin 4 (fun x => (T.cleared i j x y).coeff d)
      (Set.Icc (T.grid i) (T.grid (i + 1))) x| ≤
      Real.pi ^ 4 * slopeAtMatrix T (T.chord j y) d := by
  have hi' : T.grid i < T.grid (i + 1) := by
    have hlen : 0 < T.grid (i + 1) - T.grid i := hi
    exact sub_pos.mp hlen
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hi')
    (((cleared_coeff_contDiff T i j d).1 y).contDiffAt) hx]
  exact abs_iteratedDeriv_first_le_matrixSlope T i j d x y

/-- **The fourth derivative in the first angle.** The term with `chord i x` is linear in `x`, so only the cosines count. The absolute
value of a coefficient of `wave (chord j y) ℓ` is convex in `y`, so it is at most the larger of the values at the two ends. -/
theorem IsValid.abs_deriv_first_le (hT : T.IsValid h B j₀) {i j : ℕ} (hi : i < M) (hj : j < M) (d : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (T.grid i) (T.grid (i + 1))) (hy : y ∈ Set.Icc (T.grid j) (T.grid (j + 1))) :
    |iteratedDerivWithin 4 (fun x => (T.cleared i j x y).coeff d) (Set.Icc (T.grid i) (T.grid (i + 1))) x| ≤
      Real.pi ^ 4 * max (T.slope (T.grid j) d) (T.slope (T.grid (j + 1)) d) := by
  have hd := abs_deriv_first_le_matrixSlope T i j d
    (x := x) (y := y) (hT.len_pos hi) hx
  exact hd.trans (mul_le_mul_of_nonneg_left
    (chord_slope_le_max T j d (hT.len_pos hj) hy) (by positivity))

/-- The fourth derivative in the second angle, in the same way; here the symmetry of the polynomials enters. -/
theorem IsValid.abs_deriv_second_le (hT : T.IsValid h B j₀) {i j : ℕ} (hi : i < M) (hj : j < M) (d : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (T.grid i) (T.grid (i + 1))) (hy : y ∈ Set.Icc (T.grid j) (T.grid (j + 1))) :
    |iteratedDerivWithin 4 (fun y => (T.cleared i j x y).coeff d) (Set.Icc (T.grid j) (T.grid (j + 1))) y| ≤
      Real.pi ^ 4 * max (T.slope (T.grid i) d) (T.slope (T.grid (i + 1)) d) := by
  have hf :
      (fun y => (T.cleared i j x y).coeff d) =
        (fun y => (T.cleared j i y x).coeff d) := by
    funext y
    rw [cleared_swap_of_valid hT i j x y]
  rw [hf]
  exact hT.abs_deriv_first_le (i := j) (j := i) hj hi d hy hx

end OuterTable

end J1J2NeelLRO
