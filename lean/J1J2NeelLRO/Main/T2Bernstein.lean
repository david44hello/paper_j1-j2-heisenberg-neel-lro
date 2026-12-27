-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Defs

/-!
# Theorem 1.2 (3): cubic interpolation and the certificate on a box
-/

public section

open Matrix Finset Filter
open scoped ComplexOrder

namespace J1J2NeelLRO

variable {L : ℕ} [NeZero L] {g : ℝ}

private theorem cubicLagrange_zero_formula (x : ℝ) :
    cubicLagrange 0 x =
      (16 / 3 : ℝ) * (1 / 4 - x) * (3 / 4 - x) * (1 - x) := by
  have h : (univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  norm_num [cubicLagrange, h, cubicNode] <;> ring

private theorem cubicLagrange_one_formula (x : ℝ) :
    cubicLagrange 1 x =
      (32 / 3 : ℝ) * x * (3 / 4 - x) * (1 - x) := by
  have h : (univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
  norm_num [cubicLagrange, h, cubicNode] <;> ring

private theorem cubicLagrange_two_formula (x : ℝ) :
    cubicLagrange 2 x =
      (32 / 3 : ℝ) * x * (x - 1 / 4) * (1 - x) := by
  have h : (univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
  norm_num [cubicLagrange, h, cubicNode] <;> ring

private theorem cubicLagrange_three_formula (x : ℝ) :
    cubicLagrange 3 x =
      (16 / 3 : ℝ) * x * (x - 1 / 4) * (x - 3 / 4) := by
  have h : (univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
  norm_num [cubicLagrange, h, cubicNode] <;> ring

/-- The nodal and Bernstein representations of a cubic agree. -/
private theorem cubic_change_of_basis (y : Fin 4 → ℝ) (x : ℝ) :
    ∑ i, y i * cubicLagrange i x =
      ∑ i, (bernsteinMatrix *ᵥ y) i * cubicBernstein i x := by
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    bernsteinMatrix, cubicBernstein, cubicLagrange_zero_formula,
    cubicLagrange_one_formula, cubicLagrange_two_formula,
    cubicLagrange_three_formula] <;> ring

/-- The cubic Bernstein functions form a partition of unity. -/
private theorem cubicBernstein_sum_one (x : ℝ) :
    ∑ i, cubicBernstein i x = 1 := by
  norm_num [Fin.sum_univ_succ, cubicBernstein] <;> ring

/-- Each cubic Bernstein function is nonnegative on the unit interval. -/
private theorem cubicBernstein_nonneg (i : Fin 4) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ cubicBernstein i x := by
  have hx0 : 0 ≤ x := hx.1
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  unfold cubicBernstein
  positivity

/-- The product of the four nodal factors has absolute value at most `1/64`. -/
private theorem cubic_node_product_bound (x : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |x * (x - 1 / 4) * (x - 3 / 4) * (x - 1)| / 24 ≤ 1 / 1536 := by
  let u : ℝ := x * (1 - x)
  have hu0 : 0 ≤ u := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have hu1 : u ≤ 1 / 4 := by
    dsimp only [u]
    nlinarith [sq_nonneg (x - 1 / 2)]
  have hupper : u * (u - 3 / 16) ≤ 1 / 64 := by
    nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu1)]
  have hlower : -(1 / 64 : ℝ) ≤ u * (u - 3 / 16) := by
    nlinarith [sq_nonneg (u - 3 / 32)]
  have hpoly :
      x * (x - 1 / 4) * (x - 3 / 4) * (x - 1) =
        u * (u - 3 / 16) := by
    dsimp only [u]
    ring
  rw [hpoly]
  have habs : |u * (u - 3 / 16)| ≤ (1 / 64 : ℝ) :=
    abs_le.mpr ⟨hlower, hupper⟩
  linarith

/-- The Lebesgue function of the four interpolation nodes is bounded by `5/3`. -/
private theorem cubic_lebesgue_bound (x : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i, |cubicLagrange i x| ≤ 5 / 3 := by
  have hx0 : 0 ≤ x := hx.1
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  rcases le_total x (1 / 4) with hleft | hleft
  · have hq : 0 ≤ 1 / 4 - x := by linarith
    have ht : 0 ≤ 3 / 4 - x := by linarith
    have hq' : x - 1 / 4 ≤ 0 := by linarith
    have ht' : x - 3 / 4 ≤ 0 := by linarith
    have hprod : x * (1 / 4 - x) * (1 - x) ≤ 1 / 64 := by
      have hnon : 0 ≤ x * (1 / 4 - x) := mul_nonneg hx0 hq
      have hmul :
          x * (1 / 4 - x) * (1 - x) ≤ x * (1 / 4 - x) := by
        calc
          _ ≤ x * (1 / 4 - x) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) hnon
          _ = _ := mul_one _
      nlinarith [sq_nonneg (x - 1 / 8)]
    norm_num [Fin.sum_univ_succ, cubicLagrange_zero_formula,
      cubicLagrange_one_formula, cubicLagrange_two_formula,
      cubicLagrange_three_formula, abs_mul, abs_of_nonneg hx0,
      abs_of_nonneg hx1, abs_of_nonneg hq, abs_of_nonneg ht,
      abs_of_nonpos hq', abs_of_nonpos ht'] <;>
      nlinarith [hprod]
  · rcases le_total x (3 / 4) with hmiddle | hright
    · have hq : 1 / 4 - x ≤ 0 := by linarith
      have ht : 0 ≤ 3 / 4 - x := by linarith
      have hq' : 0 ≤ x - 1 / 4 := by linarith
      have ht' : x - 3 / 4 ≤ 0 := by linarith
      norm_num [Fin.sum_univ_succ, cubicLagrange_zero_formula,
        cubicLagrange_one_formula, cubicLagrange_two_formula,
        cubicLagrange_three_formula, abs_mul, abs_of_nonneg hx0,
        abs_of_nonneg hx1, abs_of_nonpos hq, abs_of_nonneg ht,
        abs_of_nonneg hq', abs_of_nonpos ht'] <;>
        nlinarith [sq_nonneg (x - 1 / 2)]
    · have hq : 1 / 4 - x ≤ 0 := by linarith
      have ht : 3 / 4 - x ≤ 0 := by linarith
      have hq' : 0 ≤ x - 1 / 4 := by linarith
      have ht' : 0 ≤ x - 3 / 4 := by linarith
      have hprod : x * (x - 3 / 4) * (1 - x) ≤ 1 / 64 := by
        have hnon : 0 ≤ (1 - x) * (x - 3 / 4) :=
          mul_nonneg hx1 ht'
        have hmul :
            (1 - x) * (x - 3 / 4) * x ≤
              (1 - x) * (x - 3 / 4) := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hx.2 hnon
        nlinarith [sq_nonneg (x - 7 / 8)]
      norm_num [Fin.sum_univ_succ, cubicLagrange_zero_formula,
        cubicLagrange_one_formula, cubicLagrange_two_formula,
        cubicLagrange_three_formula, abs_mul, abs_of_nonneg hx0,
        abs_of_nonneg hx1, abs_of_nonpos hq, abs_of_nonpos ht,
        abs_of_nonneg hq', abs_of_nonneg ht'] <;>
        nlinarith [hprod]

/-- The proof of `theorem_1_2_interpolation_constants`, see `MainTheorems.lean`. -/
theorem theorem_1_2_interpolation_constants_proof :
    (∀ (y : Fin 4 → ℝ) (x : ℝ), ∑ i, y i * cubicLagrange i x = ∑ i, (bernsteinMatrix *ᵥ y) i * cubicBernstein i x) ∧
    IsGreatest ((fun x : ℝ => |x * (x - 1 / 4) * (x - 3 / 4) * (x - 1)| / 24) '' Set.Icc 0 1) (1 / 1536) ∧
    IsGreatest ((fun x : ℝ => ∑ i, |cubicLagrange i x|) '' Set.Icc 0 1) (5 / 3) := by
  refine ⟨cubic_change_of_basis, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · refine ⟨(1 / 2 : ℝ), by norm_num, ?_⟩
      norm_num
    · rintro z ⟨x, hx, rfl⟩
      exact cubic_node_product_bound x hx
  · refine ⟨?_, ?_⟩
    · refine ⟨(1 / 2 : ℝ), by norm_num, ?_⟩
      norm_num [Fin.sum_univ_succ, cubicLagrange_zero_formula,
        cubicLagrange_one_formula, cubicLagrange_two_formula,
        cubicLagrange_three_formula]
    · rintro z ⟨x, hx, rfl⟩
      exact cubic_lebesgue_bound x hx

/-- A column of the change-of-basis matrix represents one Lagrange function. -/
private theorem cubicLagrange_eq_bernstein_sum (k : Fin 4) (x : ℝ) :
    cubicLagrange k x =
      ∑ i, bernsteinMatrix i k * cubicBernstein i x := by
  simpa [Matrix.mulVec, dotProduct, mul_ite, ite_mul] using
    (cubic_change_of_basis (fun j : Fin 4 => if j = k then 1 else 0) x)

/-- The tensor product of the univariate changes of basis gives the bicubic change of basis. -/
private theorem cubic_tensor_change_of_basis
    (z : Fin 4 → Fin 4 → ℝ) (x y : ℝ) :
    (∑ i, ∑ j,
      (∑ k, ∑ l, bernsteinMatrix i k * bernsteinMatrix j l * z k l) *
        cubicBernstein i x * cubicBernstein j y) =
      ∑ k, ∑ l, z k l * cubicLagrange k x * cubicLagrange l y := by
  let G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun i j k l =>
      (bernsteinMatrix i k * bernsteinMatrix j l * z k l) *
        cubicBernstein i x * cubicBernstein j y
  symm
  calc
    _ = ∑ k, ∑ l, ∑ i, ∑ j, G i j k l := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro l hl
      calc
        z k l * cubicLagrange k x * cubicLagrange l y =
            (∑ i, z k l *
              (bernsteinMatrix i k * cubicBernstein i x)) *
                cubicLagrange l y := by
          rw [← Finset.mul_sum, ← cubicLagrange_eq_bernstein_sum k x]
        _ = ∑ i, ∑ j,
            z k l * (bernsteinMatrix i k * cubicBernstein i x) *
              (bernsteinMatrix j l * cubicBernstein j y) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hi
          rw [cubicLagrange_eq_bernstein_sum l y, Finset.mul_sum]
        _ = ∑ i, ∑ j, G i j k l := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          dsimp only [G]
          ring
    _ = ∑ k, ∑ i, ∑ l, ∑ j, G i j k l := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ k, ∑ l, ∑ j, G i j k l := by
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ k, ∑ j, ∑ l, G i j k l := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ j, ∑ k, ∑ l, G i j k l := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = _ := by
      dsimp only [G]
      simp only [Finset.sum_mul]

/-- Each Lagrange basis function has its prescribed values at the four nodes. -/
private theorem cubicLagrange_at_cubicNode (i j : Fin 4) :
    cubicLagrange i (cubicNode j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [cubicLagrange_zero_formula, cubicLagrange_one_formula,
      cubicLagrange_two_formula, cubicLagrange_three_formula, cubicNode]

/-- Cubic nodal interpolation reproduces the specified value at every node. -/
private theorem cubic_interpolation_at_node (y : Fin 4 → ℝ) (j : Fin 4) :
    (∑ i, y i * cubicLagrange i (cubicNode j)) = y j := by
  simp [cubicLagrange_at_cubicNode, mul_ite]

/-- The nodal product vanishes at each interpolation node. -/
private theorem cubic_node_product_at_node (i : Fin 4) :
    cubicNode i * (cubicNode i - 1 / 4) *
      (cubicNode i - 3 / 4) * (cubicNode i - 1) = 0 := by
  fin_cases i <;> norm_num [cubicNode]

/-- Rolle's theorem, `n` times: if `G (k + 1)` is the derivative of `G k` for `k < n`, and `G 0` has `n + 1` zeros in an interval, then `G n`
has a zero there. -/
private theorem rolle_iterate (n : ℕ) : ∀ (G : ℕ → ℝ → ℝ) (A B : ℝ), (∀ k < n, ContinuousOn (G k) (Set.Icc A B)) →
    (∀ k < n, ∀ x ∈ Set.Ioo A B, HasDerivAt (G k) (G (k + 1) x) x) →
    ∀ z : Fin (n + 1) → ℝ, StrictMono z → (∀ i, z i ∈ Set.Icc A B ∧ G 0 (z i) = 0) → ∃ ξ ∈ Set.Icc A B, G n ξ = 0 := by
  induction n with
  | zero => intro G A B _ _ z _ hz; exact ⟨z 0, (hz 0).1, (hz 0).2⟩
  | succ n ih =>
    intro G A B hc hd z hm hz
    have step : ∀ i : Fin (n + 1), ∃ y ∈ Set.Ioo (z i.castSucc) (z i.succ), G 1 y = 0 := by
      intro i
      have hlt : z i.castSucc < z i.succ := hm i.castSucc_lt_succ
      have hsub : Set.Icc (z i.castSucc) (z i.succ) ⊆ Set.Icc A B :=
        Set.Icc_subset_Icc (hz _).1.1 (hz _).1.2
      refine exists_hasDerivAt_eq_zero hlt ((hc 0 (by omega)).mono hsub) ((hz _).2.trans (hz _).2.symm) ?_
      intro x hx
      exact hd 0 (by omega) x ⟨(hz _).1.1.trans_lt hx.1, hx.2.trans_le (hz _).1.2⟩
    choose y hy hy0 using step
    refine ih (fun k => G (k + 1)) A B (fun k hk => hc (k + 1) (by omega)) (fun k hk => hd (k + 1) (by omega)) y ?_ ?_
    · refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
      have h1 := (hy i.castSucc).2
      have h2 := (hy i.succ).1
      have h3 : z (i.castSucc).succ = z (i.succ).castSucc := by rw [Fin.succ_castSucc]
      exact (h1.trans_eq h3).trans h2
    · intro i
      exact ⟨⟨(hz _).1.1.trans (hy i).1.le, (hy i).2.le.trans (hz _).1.2⟩, hy0 i⟩

/-- The interpolation polynomial in powers of `x`. -/
private theorem cubic_interpolation_coefficients (y : Fin 4 → ℝ) : ∃ c₀ c₁ c₂ c₃ : ℝ, ∀ x : ℝ,
    ∑ i, y i * cubicLagrange i x = c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 := by
  refine ⟨y 0, -(19 / 3) * y 0 + 8 * y 1 - 8 / 3 * y 2 + y 3, 32 / 3 * y 0 - 56 / 3 * y 1 + 40 / 3 * y 2 - 16 / 3 * y 3,
    -(16 / 3) * y 0 + 32 / 3 * y 1 - 32 / 3 * y 2 + 16 / 3 * y 3, fun x => ?_⟩
  rw [Fin.sum_univ_four, cubicLagrange_zero_formula, cubicLagrange_one_formula, cubicLagrange_two_formula,
    cubicLagrange_three_formula]
  ring

/-- The four-node Lagrange remainder on an affine image of the unit interval. -/
private theorem cubic_interpolation_remainder
    (f : ℝ → ℝ) (t : ℝ) {a : ℝ} (ha : 0 < a)
    (hf : ContDiffOn ℝ 4 f (Set.Icc t (t + a)))
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ξ ∈ Set.Icc t (t + a),
      f (t + a * x) -
          ∑ i, f (t + a * cubicNode i) * cubicLagrange i x =
        a ^ 4 * iteratedDerivWithin 4 f (Set.Icc t (t + a)) ξ *
          (x * (x - 1 / 4) * (x - 3 / 4) * (x - 1)) / 24 := by
  by_cases hnode : ∃ i : Fin 4, x = cubicNode i
  · obtain ⟨i, rfl⟩ := hnode
    refine ⟨t, ⟨le_rfl, by linarith⟩, ?_⟩
    rw [cubic_interpolation_at_node, cubic_node_product_at_node]
    ring
  push Not at hnode
  have hx0 := hnode 0
  have hx1 := hnode 1
  have hx2 := hnode 2
  have hx3 := hnode 3
  simp only [cubicNode, Matrix.cons_val] at hx0 hx1 hx2 hx3
  have hlt : t < t + a := by linarith
  set S := Set.Icc t (t + a) with hS
  have hu : UniqueDiffOn ℝ S := uniqueDiffOn_Icc hlt
  obtain ⟨c₀, c₁, c₂, c₃, hc⟩ := cubic_interpolation_coefficients fun i => f (t + a * cubicNode i)
  set N : ℝ := x * (x - 1 / 4) * (x - 3 / 4) * (x - 1) with hN
  have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hx0 (sub_ne_zero.mpr hx1)) (sub_ne_zero.mpr hx2)) (sub_ne_zero.mpr hx3)
  set c : ℝ := (f (t + a * x) - ∑ i, f (t + a * cubicNode i) * cubicLagrange i x) / N with hcdef
  let D : ℕ → ℝ → ℝ := fun k y => a ^ k * iteratedDerivWithin k f S (t + a * y)
  let q : ℕ → ℝ → ℝ := fun k y => match k with
    | 0 => c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3 + c * (y ^ 4 - 2 * y ^ 3 + 19 / 16 * y ^ 2 - 3 / 16 * y)
    | 1 => c₁ + 2 * c₂ * y + 3 * c₃ * y ^ 2 + c * (4 * y ^ 3 - 6 * y ^ 2 + 19 / 8 * y - 3 / 16)
    | 2 => 2 * c₂ + 6 * c₃ * y + c * (12 * y ^ 2 - 12 * y + 19 / 8)
    | 3 => 6 * c₃ + c * (24 * y - 12)
    | _ => c * 24
  have hmaps : Set.MapsTo (fun y : ℝ => t + a * y) (Set.Icc 0 1) S := fun y hy =>
    ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
  have hDc : ∀ k < 4, ContinuousOn (D k) (Set.Icc 0 1) := by
    intro k hk
    have h1 : ContinuousOn (iteratedDerivWithin k f S) S :=
      hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hk.le) hu
    exact continuousOn_const.mul (h1.comp (by fun_prop) hmaps)
  have hDd : ∀ k < 4, ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (D k) (D (k + 1) y) y := by
    intro k hk y hy
    have hin : t + a * y ∈ Set.Ioo t (t + a) := ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
    have hnhds : S ∈ nhds (t + a * y) := Icc_mem_nhds hin.1 hin.2
    have h1 : DifferentiableOn ℝ (iteratedDerivWithin k f S) S :=
      hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk) hu
    have h2 : HasDerivAt (iteratedDerivWithin k f S) (iteratedDerivWithin (k + 1) f S (t + a * y)) (t + a * y) := by
      rw [iteratedDerivWithin_succ]
      exact (h1 _ (Set.Ioo_subset_Icc_self hin)).hasDerivWithinAt.hasDerivAt hnhds
    have h3 : HasDerivAt (fun y : ℝ => t + a * y) a y := by
      simpa using ((hasDerivAt_id y).const_mul a).const_add t
    have h4 := (h2.comp y h3).const_mul (a ^ k)
    refine h4.congr_deriv ?_
    show _ = a ^ (k + 1) * iteratedDerivWithin (k + 1) f S (t + a * y)
    ring
  have hqd : ∀ k < 4, ∀ y : ℝ, HasDerivAt (q k) (q (k + 1) y) y := by
    intro k hk y
    have p1 := hasDerivAt_id' y
    have p2 := hasDerivAt_pow 2 y
    have p3 := hasDerivAt_pow 3 y
    have p4 := hasDerivAt_pow 4 y
    interval_cases k
    · refine (((((hasDerivAt_const y c₀).add (p1.const_mul c₁)).add (p2.const_mul c₂)).add (p3.const_mul c₃)).add
        ((((p4.sub (p3.const_mul 2)).add (p2.const_mul (19 / 16))).sub (p1.const_mul (3 / 16))).const_mul c)).congr_deriv ?_
      simp only [q]; push_cast; ring
    · refine ((((hasDerivAt_const y c₁).add (p1.const_mul (2 * c₂))).add (p2.const_mul (3 * c₃))).add
        ((((p3.const_mul 4).sub (p2.const_mul 6)).add (p1.const_mul (19 / 8))).sub_const (3 / 16) |>.const_mul c)).congr_deriv ?_
      simp only [q]; push_cast; ring
    · refine (((hasDerivAt_const y (2 * c₂)).add (p1.const_mul (6 * c₃))).add
        (((p2.const_mul 12).sub (p1.const_mul 12)).add_const (19 / 8) |>.const_mul c)).congr_deriv ?_
      simp only [q]; push_cast; ring
    · refine ((hasDerivAt_const y (6 * c₃)).add (((p1.const_mul 24).sub_const 12).const_mul c)).congr_deriv ?_
      simp only [q]; ring
  have hzero_nodes : ∀ i : Fin 4, D 0 (cubicNode i) - q 0 (cubicNode i) = 0 := by
    intro i
    have h1 := cubic_interpolation_at_node (fun i => f (t + a * cubicNode i)) i
    rw [hc] at h1
    have h2 := cubic_node_product_at_node i
    simp only [D, q, pow_zero, one_mul, iteratedDerivWithin_zero]
    linear_combination -h1 - c * h2
  have hzero_x : D 0 x - q 0 x = 0 := by
    have h1 := hc x
    have h2 : c * N = f (t + a * x) - ∑ i, f (t + a * cubicNode i) * cubicLagrange i x := div_mul_cancel₀ _ hN0
    simp only [D, q, pow_zero, one_mul, iteratedDerivWithin_zero]
    rw [hN] at h2
    linear_combination h1 - h2
  let Z : Finset ℝ := {x, 0, 1 / 4, 3 / 4, 1}
  have hcard : Z.card = 5 := by
    have e1 : x ∉ ({0, 1 / 4, 3 / 4, 1} : Finset ℝ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hx0, hx1, hx2, hx3⟩
    have e2 : ({0, 1 / 4, 3 / 4, 1} : Finset ℝ).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> norm_num
    rw [Finset.card_insert_of_notMem e1, e2]
  have hZ : ∀ z ∈ Z, z ∈ Set.Icc (0 : ℝ) 1 ∧ D 0 z - q 0 z = 0 := by
    intro z hz
    simp only [Z, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hx, hzero_x⟩
    · exact ⟨by norm_num, by simpa [cubicNode] using hzero_nodes 0⟩
    · exact ⟨by norm_num, by simpa [cubicNode] using hzero_nodes 1⟩
    · exact ⟨by norm_num, by simpa [cubicNode] using hzero_nodes 2⟩
    · exact ⟨by norm_num, by simpa [cubicNode] using hzero_nodes 3⟩
  obtain ⟨ξ, hξ, h0⟩ := rolle_iterate 4 (fun k y => D k y - q k y) 0 1
    (fun k hk => (hDc k hk).sub fun y _ => (hqd k hk y).continuousAt.continuousWithinAt)
    (fun k hk y hy => (hDd k hk y hy).sub (hqd k hk y)) (Z.orderEmbOfFin hcard) (Z.orderEmbOfFin hcard).strictMono
    (fun i => hZ _ (Finset.orderEmbOfFin_mem Z hcard i))
  refine ⟨t + a * ξ, hmaps hξ, ?_⟩
  have h1 : a ^ 4 * iteratedDerivWithin 4 f S (t + a * ξ) = c * 24 := sub_eq_zero.mp h0
  have h2 : c * N = f (t + a * x) - ∑ i, f (t + a * cubicNode i) * cubicLagrange i x := div_mul_cancel₀ _ hN0
  rw [h1, ← h2]
  ring

/-- A fourth-derivative bound controls the error of cubic interpolation on an interval. -/
private theorem cubic_interpolation_error_bound
    (f : ℝ → ℝ) (t : ℝ) {a : ℝ} (ha : 0 < a) (M : ℝ)
    (hf : ContDiffOn ℝ 4 f (Set.Icc t (t + a)))
    (hM : ∀ s ∈ Set.Icc t (t + a), |iteratedDerivWithin 4 f (Set.Icc t (t + a)) s| ≤ M)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |∑ i, f (t + a * cubicNode i) * cubicLagrange i x -
      f (t + a * x)| ≤ a ^ 4 * M / 1536 := by
  obtain ⟨ξ, hξ, hrem⟩ := cubic_interpolation_remainder f t ha hf x hx
  have hd := hM ξ hξ
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hd
  have h4 : 0 ≤ a ^ 4 := pow_nonneg ha.le _
  calc
    |∑ i, f (t + a * cubicNode i) * cubicLagrange i x -
        f (t + a * x)| =
        (a ^ 4 * |iteratedDerivWithin 4 f (Set.Icc t (t + a)) ξ|) *
          (|x * (x - 1 / 4) * (x - 3 / 4) * (x - 1)| / 24) := by
      rw [abs_sub_comm, hrem]
      simp only [abs_div, abs_mul, abs_of_nonneg h4]
      norm_num <;> ring
    _ ≤ (a ^ 4 * M) * (1 / 1536) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hd h4)
        (cubic_node_product_bound x hx)
        (by positivity)
        (mul_nonneg h4 hM0)
    _ = a ^ 4 * M / 1536 := by ring

/-- An increasing affine map carries the unit interval into the interval between its endpoints. -/
private theorem affine_unit_mem_Icc (t : ℝ) {a x : ℝ}
    (ha : 0 < a) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    t + a * x ∈ Set.Icc t (t + a) := by
  constructor <;>
    nlinarith [mul_nonneg ha.le hx.1,
      mul_nonneg ha.le (sub_nonneg.mpr hx.2)]

/-- Interpolating bounded row errors costs at most the univariate Lebesgue constant. -/
private theorem cubic_tensor_error_bound
    (z : Fin 4 → Fin 4 → ℝ) (u : Fin 4 → ℝ)
    (v x y eu ev : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hrow : ∀ i, |∑ j, z i j * cubicLagrange j y - u i| ≤ ev)
    (houter : |∑ i, u i * cubicLagrange i x - v| ≤ eu) :
    |∑ i, ∑ j, z i j * cubicLagrange i x * cubicLagrange j y - v| ≤
      eu + 5 / 3 * ev := by
  let δ : Fin 4 → ℝ := fun i => ∑ j, z i j * cubicLagrange j y - u i
  let R : ℝ := ∑ i, δ i * cubicLagrange i x
  let S : ℝ := ∑ i, u i * cubicLagrange i x
  have hev : 0 ≤ ev := (abs_nonneg _).trans (hrow 0)
  have hR : |R| ≤ 5 / 3 * ev := by
    calc
      |R| ≤ ∑ i, |δ i * cubicLagrange i x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |δ i| * |cubicLagrange i x| := by
        simp only [abs_mul]
      _ ≤ ∑ i, ev * |cubicLagrange i x| := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_right (hrow i) (abs_nonneg _)
      _ = ev * ∑ i, |cubicLagrange i x| := by
        rw [Finset.mul_sum]
      _ ≤ ev * (5 / 3) :=
        mul_le_mul_of_nonneg_left (cubic_lebesgue_bound x hx) hev
      _ = 5 / 3 * ev := by ring
  have hid :
      (∑ i, ∑ j, z i j * cubicLagrange i x * cubicLagrange j y) =
        R + S := by
    calc
      _ = ∑ i, (∑ j, z i j * cubicLagrange j y) * cubicLagrange i x := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = R + S := by
        dsimp only [R, S, δ]
        simp only [sub_mul, Finset.sum_sub_distrib]
        ring
  calc
    |∑ i, ∑ j, z i j * cubicLagrange i x * cubicLagrange j y - v| =
        |R + (S - v)| := by
      rw [hid]
      congr 1 <;> ring
    _ ≤ |R| + |S - v| := abs_add_le _ _
    _ ≤ 5 / 3 * ev + eu := add_le_add hR houter
    _ = eu + 5 / 3 * ev := by ring

/-- Separate fourth-derivative bounds give the tensor-product interpolation enclosure. -/
private theorem bicubic_interpolation_enclosure
    (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (Mu Mv : ℝ)
    (hFu : ∀ y ∈ Set.Icc p.2 (p.2 + b), ContDiffOn ℝ 4 (fun x => F (x, y)) (Set.Icc p.1 (p.1 + a)))
    (hFv : ∀ x ∈ Set.Icc p.1 (p.1 + a), ContDiffOn ℝ 4 (fun y => F (x, y)) (Set.Icc p.2 (p.2 + b)))
    (hMu : ∀ x ∈ Set.Icc p.1 (p.1 + a),
      ∀ y ∈ Set.Icc p.2 (p.2 + b),
        |iteratedDerivWithin 4 (fun x => F (x, y)) (Set.Icc p.1 (p.1 + a)) x| ≤ Mu)
    (hMv : ∀ x ∈ Set.Icc p.1 (p.1 + a),
      ∀ y ∈ Set.Icc p.2 (p.2 + b),
        |iteratedDerivWithin 4 (fun y => F (x, y)) (Set.Icc p.2 (p.2 + b)) y| ≤ Mv)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |∑ i, ∑ j, bernsteinCoeff F p a b i j *
        cubicBernstein i x * cubicBernstein j y - F (boxPoint p a b x y)| ≤
      min (a ^ 4 * Mu / 1536 + 5 / 3 * (b ^ 4 * Mv / 1536))
        (5 / 3 * (a ^ 4 * Mu / 1536) + b ^ 4 * Mv / 1536) := by
  let eu : ℝ := a ^ 4 * Mu / 1536
  let ev : ℝ := b ^ 4 * Mv / 1536
  let Q : ℝ :=
    ∑ i, ∑ j, F (boxPoint p a b (cubicNode i) (cubicNode j)) *
      cubicLagrange i x * cubicLagrange j y
  have hnode (i : Fin 4) : cubicNode i ∈ Set.Icc (0 : ℝ) 1 := by
    fin_cases i <;> norm_num [cubicNode]
  have hxu : p.1 + a * x ∈ Set.Icc p.1 (p.1 + a) :=
    affine_unit_mem_Icc p.1 ha hx
  have hyv : p.2 + b * y ∈ Set.Icc p.2 (p.2 + b) :=
    affine_unit_mem_Icc p.2 hb hy
  have hunode (i : Fin 4) :
      p.1 + a * cubicNode i ∈ Set.Icc p.1 (p.1 + a) :=
    affine_unit_mem_Icc p.1 ha (hnode i)
  have hvnode (i : Fin 4) :
      p.2 + b * cubicNode i ∈ Set.Icc p.2 (p.2 + b) :=
    affine_unit_mem_Icc p.2 hb (hnode i)
  have hrepr :
      (∑ i, ∑ j, bernsteinCoeff F p a b i j *
        cubicBernstein i x * cubicBernstein j y) = Q := by
    exact cubic_tensor_change_of_basis
      (fun k l => F (boxPoint p a b (cubicNode k) (cubicNode l))) x y
  have hfirst :
      |Q - F (boxPoint p a b x y)| ≤ eu + 5 / 3 * ev := by
    refine cubic_tensor_error_bound
      (fun i j => F (boxPoint p a b (cubicNode i) (cubicNode j)))
      (fun i => F (boxPoint p a b (cubicNode i) y))
      (F (boxPoint p a b x y)) x y eu ev hx ?_ ?_
    · intro i
      exact cubic_interpolation_error_bound
        (fun v => F (p.1 + a * cubicNode i, v)) p.2 hb Mv
        (hFv (p.1 + a * cubicNode i) (hunode i))
        (fun v hv => hMv _ (hunode i) v hv) y hy
    · exact cubic_interpolation_error_bound
        (fun u => F (u, p.2 + b * y)) p.1 ha Mu
        (hFu (p.2 + b * y) hyv)
        (fun u hu => hMu u hu _ hyv) x hx
  have hsecond :
      |(∑ i, ∑ j,
          F (boxPoint p a b (cubicNode j) (cubicNode i)) *
            cubicLagrange i y * cubicLagrange j x) -
        F (boxPoint p a b x y)| ≤ ev + 5 / 3 * eu := by
    refine cubic_tensor_error_bound
      (fun i j => F (boxPoint p a b (cubicNode j) (cubicNode i)))
      (fun i => F (boxPoint p a b x (cubicNode i)))
      (F (boxPoint p a b x y)) y x ev eu hy ?_ ?_
    · intro i
      exact cubic_interpolation_error_bound
        (fun u => F (u, p.2 + b * cubicNode i)) p.1 ha Mu
        (hFu (p.2 + b * cubicNode i) (hvnode i))
        (fun u hu => hMu u hu _ (hvnode i)) x hx
    · exact cubic_interpolation_error_bound
        (fun v => F (p.1 + a * x, v)) p.2 hb Mv
        (hFv (p.1 + a * x) hxu)
        (fun v hv => hMv _ hxu v hv) y hy
  have hswap :
      (∑ i, ∑ j,
        F (boxPoint p a b (cubicNode j) (cubicNode i)) *
          cubicLagrange i y * cubicLagrange j x) = Q := by
    rw [Finset.sum_comm]
    dsimp only [Q]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hswap] at hsecond
  rw [hrepr]
  apply le_min
  · exact hfirst
  · change |Q - F (boxPoint p a b x y)| ≤ 5 / 3 * eu + ev
    linarith

/-- The proof of `theorem_1_2_bernstein_certificate`, see `MainTheorems.lean`. -/
theorem theorem_1_2_bernstein_certificate_proof {N : ℕ} (F : ℕ → ℝ × ℝ → ℝ) (p : ℝ × ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (Mu Mv : ℕ → ℝ) (hFu : ∀ d ≤ N, ∀ y ∈ Set.Icc p.2 (p.2 + b), ContDiffOn ℝ 4 (fun x => F d (x, y)) (Set.Icc p.1 (p.1 + a)))
    (hFv : ∀ d ≤ N, ∀ x ∈ Set.Icc p.1 (p.1 + a), ContDiffOn ℝ 4 (fun y => F d (x, y)) (Set.Icc p.2 (p.2 + b)))
    (hMu : ∀ d ≤ N, ∀ x ∈ Set.Icc p.1 (p.1 + a), ∀ y ∈ Set.Icc p.2 (p.2 + b),
      |iteratedDerivWithin 4 (fun x => F d (x, y)) (Set.Icc p.1 (p.1 + a)) x| ≤ Mu d)
    (hMv : ∀ d ≤ N, ∀ x ∈ Set.Icc p.1 (p.1 + a), ∀ y ∈ Set.Icc p.2 (p.2 + b),
      |iteratedDerivWithin 4 (fun y => F d (x, y)) (Set.Icc p.2 (p.2 + b)) y| ≤ Mv d) :
    let E : ℕ → ℝ := fun d => min (a ^ 4 * Mu d / 1536 + 5 / 3 * (b ^ 4 * Mv d / 1536))
      (5 / 3 * (a ^ 4 * Mu d / 1536) + b ^ 4 * Mv d / 1536)
    (∀ d ≤ N, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |∑ i, ∑ j, bernsteinCoeff (F d) p a b i j * cubicBernstein i x * cubicBernstein j y - F d (boxPoint p a b x y)| ≤ E d) ∧
    ∀ c : ℕ → Fin 4 → Fin 4 → ℝ,
      (∀ i j, ∀ ω : ℝ, 0 ≤ ω → 0 ≤ ∑ d ∈ range (N + 1), (bernsteinCoeff (F d) p a b i j + c d i j - E d) * ω ^ d) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ ω : ℝ, 0 ≤ ω →
        0 ≤ ∑ d ∈ range (N + 1), (F d (boxPoint p a b x y) +
          ∑ i, ∑ j, c d i j * cubicBernstein i x * cubicBernstein j y) * ω ^ d := by
  dsimp only
  let E : ℕ → ℝ := fun d =>
    min (a ^ 4 * Mu d / 1536 + 5 / 3 * (b ^ 4 * Mv d / 1536))
      (5 / 3 * (a ^ 4 * Mu d / 1536) + b ^ 4 * Mv d / 1536)
  have herr :
      ∀ d ≤ N, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |∑ i, ∑ j, bernsteinCoeff (F d) p a b i j *
            cubicBernstein i x * cubicBernstein j y -
            F d (boxPoint p a b x y)| ≤ E d := by
    intro d hd x hx y hy
    exact bicubic_interpolation_enclosure (F d) p ha hb (Mu d) (Mv d)
      (hFu d hd) (hFv d hd) (hMu d hd) (hMv d hd) x hx y hy
  refine ⟨herr, ?_⟩
  intro c hcontrol x hx y hy ω hω
  let A : ℕ → Fin 4 → Fin 4 → ℝ :=
    fun d i j => bernsteinCoeff (F d) p a b i j
  let P : ℕ → ℝ := fun d =>
    ∑ i, ∑ j, A d i j * cubicBernstein i x * cubicBernstein j y
  let C : ℕ → ℝ := fun d =>
    ∑ i, ∑ j, c d i j * cubicBernstein i x * cubicBernstein j y
  change 0 ≤ ∑ d ∈ range (N + 1),
    (F d (boxPoint p a b x y) + C d) * ω ^ d
  have hpoint (d : ℕ) (hd : d ≤ N) :
      P d - E d ≤ F d (boxPoint p a b x y) := by
    have he := (abs_le.mp (herr d hd x hx y hy)).2
    change P d - F d (boxPoint p a b x y) ≤ E d at he
    linarith
  have hpartition :
      (∑ i : Fin 4, ∑ j : Fin 4,
        cubicBernstein i x * cubicBernstein j y) = 1 := by
    calc
      _ = (∑ i, cubicBernstein i x) * (∑ j, cubicBernstein j y) := by
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum]
      _ = 1 := by
        rw [cubicBernstein_sum_one, cubicBernstein_sum_one]
        norm_num
  have hcoeff (d : ℕ) :
      (∑ i, ∑ j, (A d i j + c d i j - E d) *
        cubicBernstein i x * cubicBernstein j y) =
        P d + C d - E d := by
    calc
      _ = P d + C d - E d *
          (∑ i : Fin 4, ∑ j : Fin 4,
            cubicBernstein i x * cubicBernstein j y) := by
        dsimp only [P, C]
        simp only [add_mul, sub_mul, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc] <;> ring
      _ = P d + C d - E d := by
        rw [hpartition]
        ring
  have hid :
      (∑ d ∈ range (N + 1), (P d + C d - E d) * ω ^ d) =
        ∑ i, ∑ j,
          (∑ d ∈ range (N + 1),
            (A d i j + c d i j - E d) * ω ^ d) *
              cubicBernstein i x * cubicBernstein j y := by
    calc
      _ = ∑ d ∈ range (N + 1), ∑ i, ∑ j,
          (A d i j + c d i j - E d) *
            cubicBernstein i x * cubicBernstein j y * ω ^ d := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [← hcoeff d]
        simp only [Finset.sum_mul]
      _ = ∑ i, ∑ j, ∑ d ∈ range (N + 1),
          (A d i j + c d i j - E d) *
            cubicBernstein i x * cubicBernstein j y * ω ^ d := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro d hd
        ring
  have hbase :
      0 ≤ ∑ d ∈ range (N + 1), (P d + C d - E d) * ω ^ d := by
    rw [hid]
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg
      (mul_nonneg (hcontrol i j ω hω) (cubicBernstein_nonneg i hx))
      (cubicBernstein_nonneg j hy)
  refine le_trans hbase (Finset.sum_le_sum ?_)
  intro d hd
  apply mul_le_mul_of_nonneg_right ?_ (pow_nonneg hω d)
  have hdN : d ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
  have hp := hpoint d hdN
  linarith

/-- Multiplying a finite geometric sum by `1-r` gives its telescoping form. -/
private theorem finite_geometric_identity (r : ℝ) (n : ℕ) :
    (1 - r) * (∑ k ∈ range n, r ^ k) = 1 - r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring

/-- The proof of `theorem_1_2_geometric_remainder`, see `MainTheorems.lean`. -/
theorem theorem_1_2_geometric_remainder_proof {a b E : ℝ} (ha : 0 < a) (haE : a ≤ E) (hEb : E ≤ b) (hb : b < 2 * a) :
    let c := (a + b) / 2
    1 / (2 * E) = ∑ n ∈ range 12, (c - E) ^ n / (2 * c ^ (n + 1)) + (c - E) ^ 12 / (2 * c ^ 12 * E) ∧
    0 ≤ (c - E) ^ 12 / (2 * c ^ 12 * E) ∧ (c - E) ^ 12 / (2 * c ^ 12 * E) ≤ (1 / 3) ^ 12 / (2 * a) := by
  dsimp only
  let c : ℝ := (a + b) / 2
  change
    1 / (2 * E) =
        (∑ n ∈ range 12, (c - E) ^ n / (2 * c ^ (n + 1))) +
          (c - E) ^ 12 / (2 * c ^ 12 * E) ∧
      0 ≤ (c - E) ^ 12 / (2 * c ^ 12 * E) ∧
      (c - E) ^ 12 / (2 * c ^ 12 * E) ≤ (1 / 3) ^ 12 / (2 * a)
  have hcdef : c = (a + b) / 2 := rfl
  clear_value c
  have hab : a ≤ b := le_trans haE hEb
  have hc : 0 < c := by
    rw [hcdef]
    linarith
  have hE : 0 < E := lt_of_lt_of_le ha haE
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hE0 : E ≠ 0 := ne_of_gt hE
  let r : ℝ := (c - E) / c
  have hrdef : r = (c - E) / c := rfl
  clear_value r
  let S : ℝ := ∑ n ∈ range 12, r ^ n
  have hSdef : S = ∑ n ∈ range 12, r ^ n := rfl
  clear_value S
  have hterm (n : ℕ) :
      (c - E) ^ n / (2 * c ^ (n + 1)) =
        (1 / (2 * c)) * r ^ n := by
    rw [hrdef, div_pow, pow_succ]
    field_simp [hc0] <;> ring
  have hsum :
      (∑ n ∈ range 12, (c - E) ^ n / (2 * c ^ (n + 1))) =
        (1 / (2 * c)) * S := by
    rw [hSdef, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    exact hterm n
  have hrem :
      (c - E) ^ 12 / (2 * c ^ 12 * E) = r ^ 12 / (2 * E) := by
    rw [hrdef, div_pow]
    field_simp [hc0, hE0] <;> ring
  have hr : c * (1 - r) = E := by
    rw [hrdef]
    field_simp [hc0] <;> ring
  have hg : (1 - r) * S = 1 - r ^ 12 := by
    rw [hSdef]
    exact finite_geometric_identity r 12
  have hS : E * S = c * (1 - r ^ 12) := by
    calc
      E * S = (c * (1 - r)) * S := by rw [hr]
      _ = c * ((1 - r) * S) := by ring
      _ = c * (1 - r ^ 12) := by rw [hg]
  have hrabs : |r| ≤ (1 / 3 : ℝ) := by
    rw [hrdef, abs_div, abs_of_pos hc, div_le_iff₀ hc, abs_le]
    rw [hcdef]
    constructor <;> linarith
  have hrpow : r ^ 12 ≤ (1 / 3 : ℝ) ^ 12 := by
    calc
      r ^ 12 = |r| ^ 12 := by
        rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ r ^ 12)]
      _ ≤ (1 / 3 : ℝ) ^ 12 :=
        pow_le_pow_left₀ (abs_nonneg r) hrabs 12
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum, hrem]
    field_simp [hc0, hE0] <;> nlinarith only [hS]
  · rw [hrem]
    positivity
  · rw [hrem]
    calc
      r ^ 12 / (2 * E) ≤ (1 / 3 : ℝ) ^ 12 / (2 * E) :=
        div_le_div_of_nonneg_right hrpow (by positivity)
      _ ≤ (1 / 3 : ℝ) ^ 12 / (2 * a) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- The proof of `theorem_1_2_inverse_energy_integral`, see `MainTheorems.lean`. -/
theorem theorem_1_2_inverse_energy_integral_proof {a b : ℝ} (ha : 0 < a) (hb : b < 2 * a) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) (E lam : ℝ × ℝ → ℝ) (hE : Measurable E) (hEab : ∀ k ∈ S, a ≤ E k ∧ E k ≤ b)
    (hlam : ∀ k ∈ S, 0 ≤ lam k) (hint : MeasureTheory.IntegrableOn lam S) :
    let c := (a + b) / 2
    MeasureTheory.IntegrableOn (fun k => lam k / (2 * E k)) S ∧
    MeasureTheory.IntegrableOn (fun k => lam k * ∑ n ∈ range 12, (c - E k) ^ n / (2 * c ^ (n + 1))) S ∧
    ∫ k in S, lam k * ∑ n ∈ range 12, (c - E k) ^ n / (2 * c ^ (n + 1)) ≤ ∫ k in S, lam k / (2 * E k) ∧
    ∫ k in S, lam k / (2 * E k) ≤ (∫ k in S, lam k * ∑ n ∈ range 12, (c - E k) ^ n / (2 * c ^ (n + 1))) +
      (1 / 3) ^ 12 / (2 * a) * ∫ k in S, lam k := by
  intro c
  have hEpos : ∀ k ∈ S, 0 < E k := fun k hk => ha.trans_le (hEab k hk).1
  let P : ℝ × ℝ → ℝ := fun k => ∑ n ∈ range 12, (c - E k) ^ n / (2 * c ^ (n + 1))
  have key : ∀ k ∈ S, 1 / (2 * E k) = P k + (c - E k) ^ 12 / (2 * c ^ 12 * E k) ∧
      0 ≤ (c - E k) ^ 12 / (2 * c ^ 12 * E k) ∧ (c - E k) ^ 12 / (2 * c ^ 12 * E k) ≤ (1 / 3) ^ 12 / (2 * a) := fun k hk =>
    theorem_1_2_geometric_remainder_proof ha (hEab k hk).1 (hEab k hk).2 hb
  have hPm : Measurable P := by
    refine Finset.measurable_sum _ fun n _ => ?_
    exact ((measurable_const.sub hE).pow_const n).div_const _
  have i1 : MeasureTheory.IntegrableOn (fun k => lam k / (2 * E k)) S := by
    refine MeasureTheory.Integrable.mono' (hint.div_const (2 * a)) ?_ ?_
    · exact hint.aestronglyMeasurable.aemeasurable.div (hE.const_mul 2).aemeasurable |>.aestronglyMeasurable
    · refine (MeasureTheory.ae_restrict_iff' hS).mpr (Filter.Eventually.of_forall fun k hk => ?_)
      have h1 := hEpos k hk
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hlam k hk) (by linarith))]
      exact div_le_div_of_nonneg_left (hlam k hk) (by linarith) (by linarith [(hEab k hk).1])
  have hPb : ∀ k ∈ S, 0 ≤ P k + (1 / 3) ^ 12 / (2 * a) ∧ P k ≤ 1 / (2 * E k) := by
    intro k hk
    obtain ⟨h1, h2, h3⟩ := key k hk
    have h4 : 0 < 1 / (2 * E k) := by have := hEpos k hk; positivity
    exact ⟨by linarith, by linarith⟩
  have i2 : MeasureTheory.IntegrableOn (fun k => lam k * P k) S := by
    refine MeasureTheory.Integrable.mono' (hint.mul_const (1 / (2 * a) + (1 / 3) ^ 12 / (2 * a))) ?_ ?_
    · exact (hint.aestronglyMeasurable.aemeasurable.mul hPm.aemeasurable).aestronglyMeasurable
    · refine (MeasureTheory.ae_restrict_iff' hS).mpr (Filter.Eventually.of_forall fun k hk => ?_)
      obtain ⟨h1, h2⟩ := hPb k hk
      have h3 : 1 / (2 * E k) ≤ 1 / (2 * a) :=
        one_div_le_one_div_of_le (by linarith) (by linarith [(hEab k hk).1])
      have h4 : 0 ≤ (1 / 3 : ℝ) ^ 12 / (2 * a) := by positivity
      have h5 : 0 < 1 / (2 * a) := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hlam k hk)]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (hlam k hk)
  refine ⟨i1, i2, ?_, ?_⟩
  · refine MeasureTheory.setIntegral_mono_on i2 i1 hS fun k hk => ?_
    have := mul_le_mul_of_nonneg_left (hPb k hk).2 (hlam k hk)
    rwa [mul_one_div] at this
  · have i3 : MeasureTheory.IntegrableOn (fun k => (1 / 3) ^ 12 / (2 * a) * lam k) S := hint.const_mul _
    change ∫ k in S, lam k / (2 * E k) ≤ (∫ k in S, lam k * P k) + (1 / 3) ^ 12 / (2 * a) * ∫ k in S, lam k
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add i2 i3]
    refine MeasureTheory.setIntegral_mono_on i1 (i2.add i3) hS fun k hk => ?_
    obtain ⟨h1, h2, h3⟩ := key k hk
    have h4 := mul_le_mul_of_nonneg_left h3 (hlam k hk)
    show lam k / (2 * E k) ≤ lam k * P k + (1 / 3) ^ 12 / (2 * a) * lam k
    have h5 : lam k / (2 * E k) = lam k * (P k + (c - E k) ^ 12 / (2 * c ^ 12 * E k)) := by rw [← h1, mul_one_div]
    rw [h5, mul_add]
    linarith [mul_comm (lam k) ((1 / 3 : ℝ) ^ 12 / (2 * a))]

end J1J2NeelLRO
