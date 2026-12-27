-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import J1J2NeelLRO.Witness.Slope
public import J1J2NeelLRO.Witness.Square
public import J1J2NeelLRO.Main.T2Bernstein

/-!
# The outer table gives an outer certificate
-/

public section

open Matrix Finset Polynomial

namespace J1J2NeelLRO

/-- Cosine is even, so multiplying by `|t|` gives the same value as multiplying by `t`. -/
private lemma cos_mul_abs (n t : ℝ) : Real.cos (n * |t|) = Real.cos (n * t) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, mul_neg, Real.cos_neg]

/-- A cosine polynomial depends only on the absolute values of the two angles. -/
private lemma trigPoly_abs (c : ℕ × ℕ →₀ ℝ) (k : ℝ × ℝ) :
    trigPoly c (|k.1|, |k.2|) = trigPoly c k := by
  simp only [trigPoly, cos_mul_abs]

/-- A cosine polynomial with symmetric coefficients is invariant under exchanging the two angles. -/
private lemma trigPoly_swap {c : ℕ × ℕ →₀ ℝ} (hc : ∀ l : ℕ × ℕ, c l.swap = c l) (x y : ℝ) :
    trigPoly c (y, x) = trigPoly c (x, y) := by
  unfold trigPoly Finsupp.sum
  refine Finset.sum_equiv (Equiv.prodComm ℕ ℕ) ?_ ?_
  · intro l
    simp only [Finsupp.mem_support_iff, Equiv.prodComm_apply, hc]
  · intro l _
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hc]
    ring

/-- `Ψ(k, ω)` depends only on the absolute values of the two angles. -/
private lemma psi_abs {κ : Type} [Fintype κ] {r : ℕ} (D : OuterData κ r) (k : ℝ × ℝ) (ω : ℝ) :
    D.Psi (|k.1|, |k.2|) ω = D.Psi k ω := by
  simp only [OuterData.Psi, abs_abs, cos_mul_abs]

/-- `Ψ(k, ω)` is symmetric under exchanging the two angles. -/
private lemma psi_swap {κ : Type} [Fintype κ] {r : ℕ} (D : OuterData κ r) (x y ω : ℝ) :
    D.Psi (y, x) ω = D.Psi (x, y) ω := by
  unfold OuterData.Psi
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  dsimp only
  ring

namespace OuterTable
variable {K r M : ℕ} {T : OuterTable K r M} {h B : ℝ} {j₀ : Fin K}

/-- **From the control polynomials to (3.6).** On the box `(i, j)`, `i ≤ j`, outside of the central square, `ω ∏ (ω + a)` times (3.6) is
nonnegative at every point and for every `ω ≥ 0`, by the Bernstein certificate with `N = 11`. -/
theorem IsValid.cleared_add_price_nonneg (hT : T.IsValid h B j₀) {i j : ℕ} (hij : i ≤ j) (hj : j < M) (hh : h ≤ T.grid j) {x y : ℝ}
    (hx : x ∈ Set.Icc (T.grid i) (T.grid (i + 1))) (hy : y ∈ Set.Icc (T.grid j) (T.grid (j + 1))) {ω : ℝ} (hω : 0 ≤ ω) :
    0 ≤ (T.cleared i j x y).eval ω +
      ratePoly.eval ω * (T.tile 0 i j x y + T.tile 1 i j x y * ω ^ 2 + T.tile 3 i j x y * ω ^ 4 + T.tile 5 i j x y * ω ^ 6) := by
  have hi : i < M := lt_of_le_of_lt hij hj
  have ha : 0 < T.len i := hT.len_pos hi
  have hb : 0 < T.len j := hT.len_pos hj
  have hai : T.grid i + T.len i = T.grid (i + 1) := by unfold len; ring
  have hbj : T.grid j + T.len j = T.grid (j + 1) := by unfold len; ring
  have hcert := (theorem_1_2_bernstein_certificate_proof (N := 11)
    (fun d q => (T.cleared i j q.1 q.2).coeff d) (T.grid i, T.grid j) ha hb
    (fun d => Real.pi ^ 4 * max (T.slope (T.grid j) d) (T.slope (T.grid (j + 1)) d))
    (fun d => Real.pi ^ 4 * max (T.slope (T.grid i) d) (T.slope (T.grid (i + 1)) d))
    (fun d _ y _ => ((T.cleared_coeff_contDiff i j d).1 y).contDiffOn)
    (fun d _ x _ => ((T.cleared_coeff_contDiff i j d).2 x).contDiffOn)
    (fun d _ x' hx' y' hy' => by
      dsimp only at hx' hy' ⊢
      rw [hai] at hx' ⊢
      rw [hbj] at hy'
      exact hT.abs_deriv_first_le hi hj d hx' hy')
    (fun d _ x' hx' y' hy' => by
      dsimp only at hx' hy' ⊢
      rw [hai] at hx'
      rw [hbj] at hy' ⊢
      exact hT.abs_deriv_second_le hi hj d hx' hy')).2
  have hE : ∀ d, min (T.len i ^ 4 * (Real.pi ^ 4 * max (T.slope (T.grid j) d) (T.slope (T.grid (j + 1)) d)) / 1536 +
      5 / 3 * (T.len j ^ 4 * (Real.pi ^ 4 * max (T.slope (T.grid i) d) (T.slope (T.grid (i + 1)) d)) / 1536))
      (5 / 3 * (T.len i ^ 4 * (Real.pi ^ 4 * max (T.slope (T.grid j) d) (T.slope (T.grid (j + 1)) d)) / 1536) +
      T.len j ^ 4 * (Real.pi ^ 4 * max (T.slope (T.grid i) d) (T.slope (T.grid (i + 1)) d)) / 1536) = T.error i j d := by
    intro d
    have h1 : T.len i ^ 4 * (Real.pi ^ 4 * max (T.slope (T.grid j) d) (T.slope (T.grid (j + 1)) d)) / 1536 = T.tick i j d := by
      unfold tick; ring
    have h2 : T.len j ^ 4 * (Real.pi ^ 4 * max (T.slope (T.grid i) d) (T.slope (T.grid (i + 1)) d)) / 1536 = T.tick j i d := by
      unfold tick; ring
    rw [h1, h2]
    rfl
  let u : ℝ := (x - T.grid i) / T.len i
  let v : ℝ := (y - T.grid j) / T.len j
  have hu : u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx.1) ha.le, (div_le_one ha).mpr (sub_le_sub_right hx.2 (T.grid i))⟩
  have hv : v ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hy.1) hb.le, (div_le_one hb).mpr (sub_le_sub_right hy.2 (T.grid j))⟩
  have hnonneg := hcert (fun d a b => (T.cost i j a b).coeff d) (fun a b ω' hω' => by
    refine ((hT.positive i j hij hj hh a b).2 ω' hω').trans_eq ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    dsimp only
    rw [hE d]) u hu v hv ω hω
  have hbp : boxPoint (T.grid i, T.grid j) (T.len i) (T.len j) u v = (x, y) := by
    apply Prod.ext <;> dsimp only [boxPoint, u, v]
    · rw [mul_comm (T.len i), div_mul_cancel₀ _ ha.ne']; ring
    · rw [mul_comm (T.len j), div_mul_cancel₀ _ hb.ne']; ring
  rw [hbp] at hnonneg
  have hsum : ∑ d ∈ range 12, ((T.cleared i j x y).coeff d +
      ∑ a, ∑ b, (T.cost i j a b).coeff d * cubicBernstein a u * cubicBernstein b v) * ω ^ d =
      (T.cleared i j x y).eval ω +
        ratePoly.eval ω * (T.tile 0 i j x y + T.tile 1 i j x y * ω ^ 2 + T.tile 3 i j x y * ω ^ 4 + T.tile 5 i j x y * ω ^ 6) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · exact sum_coeff_eq_eval (le_trans (T.cleared_natDegree_le i j x y) (Nat.le_succ 10)) ω
    · calc ∑ d ∈ range 12, (∑ a, ∑ b, (T.cost i j a b).coeff d * cubicBernstein a u * cubicBernstein b v) * ω ^ d
          = ∑ d ∈ range 12, ∑ a, ∑ b, (T.cost i j a b).coeff d * ω ^ d * (cubicBernstein a u * cubicBernstein b v) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            simp only [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            ring
        _ = ∑ a, ∑ d ∈ range 12, ∑ b, (T.cost i j a b).coeff d * ω ^ d * (cubicBernstein a u * cubicBernstein b v) :=
            Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ d ∈ range 12, (T.cost i j a b).coeff d * ω ^ d * (cubicBernstein a u * cubicBernstein b v) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a, ∑ b, (T.cost i j a b).eval ω * (cubicBernstein a u * cubicBernstein b v) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [← Finset.sum_mul, sum_coeff_eq_eval (T.cost_natDegree_le i j a b) ω]
        _ = ratePoly.eval ω * (T.tile 0 i j x y + T.tile 1 i j x y * ω ^ 2 + T.tile 3 i j x y * ω ^ 4 + T.tile 5 i j x y * ω ^ 6) := by
            simp only [cost, tile, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow,
              Polynomial.eval_X, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            dsimp only [u, v]
            ring
  exact hnonneg.trans_eq hsum

/-- The inequality (3.6) at `(π x, π y)` when `cell x ≤ cell y` and one of `x, y` exceeds `h`. -/
private lemma IsValid.ordered_ineq (hT : T.IsValid h B j₀) {x y ω : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hxy : h < x ∨ h < y)
    (hcell : T.cell x ≤ T.cell y) (hω : 0 < ω) :
    0 ≤ T.tile 0 (T.cell x) (T.cell y) x y / ω + T.tile 1 (T.cell x) (T.cell y) x y * ω +
      T.tile 3 (T.cell x) (T.cell y) x y * ω ^ 3 + T.tile 5 (T.cell x) (T.cell y) x y * ω ^ 5 +
      trigPoly T.w (Real.pi * x, Real.pi * y) + trigPoly T.b₂ (Real.pi * x, Real.pi * y) * ω ^ 2 +
      trigPoly T.b₄ (Real.pi * x, Real.pi * y) * ω ^ 4 - T.toData.Psi (Real.pi * x, Real.pi * y) ω := by
  have ⟨hi, hix1, hix2⟩ := hT.cell_spec hx
  have ⟨hj, hjy1, hjy2⟩ := hT.cell_spec hy
  have hx_box : x ∈ Set.Icc (T.grid (T.cell x)) (T.grid (T.cell x + 1)) := ⟨hix1, hix2⟩
  have hy_box : y ∈ Set.Icc (T.grid (T.cell y)) (T.grid (T.cell y + 1)) := ⟨hjy1, hjy2⟩
  have hhj : h ≤ T.grid (T.cell y) := by
    rcases hxy with hlt | hlt
    · exact (hT.le_grid_cell hx hlt.le).trans
        (hT.grid_strictMonoOn.monotoneOn (le_of_lt hi) (le_of_lt hj) hcell)
    · exact hT.le_grid_cell hy hlt.le
  have h1 := hT.cleared_add_price_nonneg hcell hj hhj hx_box hy_box hω.le
  have hcleared : (T.cleared (T.cell x) (T.cell y) x y).eval ω =
      ω * ratePoly.eval ω * (trigPoly T.w (Real.pi * x, Real.pi * y) +
        trigPoly T.b₂ (Real.pi * x, Real.pi * y) * ω ^ 2 +
        trigPoly T.b₄ (Real.pi * x, Real.pi * y) * ω ^ 4 -
        T.toData.Psi (Real.pi * x, Real.pi * y) ω) := by
    simp only [cleared, hT.chord_eq_profile hi hx_box, hT.chord_eq_profile hj hy_box,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_finset_sum]
    rw [← T.toData_Psi_eq x y hx.1 hy.1 hω]
    ring
  rw [hcleared] at h1
  have hfac : ω * ratePoly.eval ω * (T.tile 0 (T.cell x) (T.cell y) x y / ω +
      T.tile 1 (T.cell x) (T.cell y) x y * ω + T.tile 3 (T.cell x) (T.cell y) x y * ω ^ 3 +
      T.tile 5 (T.cell x) (T.cell y) x y * ω ^ 5 + trigPoly T.w (Real.pi * x, Real.pi * y) +
      trigPoly T.b₂ (Real.pi * x, Real.pi * y) * ω ^ 2 +
      trigPoly T.b₄ (Real.pi * x, Real.pi * y) * ω ^ 4 -
      T.toData.Psi (Real.pi * x, Real.pi * y) ω) =
      ω * ratePoly.eval ω * (trigPoly T.w (Real.pi * x, Real.pi * y) +
        trigPoly T.b₂ (Real.pi * x, Real.pi * y) * ω ^ 2 +
        trigPoly T.b₄ (Real.pi * x, Real.pi * y) * ω ^ 4 -
        T.toData.Psi (Real.pi * x, Real.pi * y) ω) +
      ratePoly.eval ω * (T.tile 0 (T.cell x) (T.cell y) x y +
        T.tile 1 (T.cell x) (T.cell y) x y * ω ^ 2 + T.tile 3 (T.cell x) (T.cell y) x y * ω ^ 4 +
        T.tile 5 (T.cell x) (T.cell y) x y * ω ^ 6) := by
    have hdiv : ω * (T.tile 0 (T.cell x) (T.cell y) x y / ω) = T.tile 0 (T.cell x) (T.cell y) x y := by
      rw [mul_comm, div_mul_cancel₀ _ hω.ne']
    calc ω * ratePoly.eval ω * (T.tile 0 (T.cell x) (T.cell y) x y / ω +
          T.tile 1 (T.cell x) (T.cell y) x y * ω + T.tile 3 (T.cell x) (T.cell y) x y * ω ^ 3 +
          T.tile 5 (T.cell x) (T.cell y) x y * ω ^ 5 + trigPoly T.w (Real.pi * x, Real.pi * y) +
          trigPoly T.b₂ (Real.pi * x, Real.pi * y) * ω ^ 2 +
          trigPoly T.b₄ (Real.pi * x, Real.pi * y) * ω ^ 4 -
          T.toData.Psi (Real.pi * x, Real.pi * y) ω)
        = ratePoly.eval ω * (ω * (T.tile 0 (T.cell x) (T.cell y) x y / ω)) +
          ratePoly.eval ω * (T.tile 1 (T.cell x) (T.cell y) x y * ω ^ 2 +
            T.tile 3 (T.cell x) (T.cell y) x y * ω ^ 4 +
            T.tile 5 (T.cell x) (T.cell y) x y * ω ^ 6) +
          ω * ratePoly.eval ω * (trigPoly T.w (Real.pi * x, Real.pi * y) +
            trigPoly T.b₂ (Real.pi * x, Real.pi * y) * ω ^ 2 +
            trigPoly T.b₄ (Real.pi * x, Real.pi * y) * ω ^ 4 -
            T.toData.Psi (Real.pi * x, Real.pi * y) ω) := by ring
      _ = _ := by rw [hdiv]; ring
  rw [← hfac] at h1
  exact nonneg_of_mul_nonneg_right h1 (mul_pos hω (ratePoly_eval_pos hω.le))

/-- Take absolute values of the angles. When the first cell index is larger than the second, exchange the coordinates to use the ordered tile. On a diagonal tile keep the original coordinate order. -/
theorem IsValid.isCertificate (hT : T.IsValid h B j₀) (hh : 0 ≤ h) : T.toData.IsCertificate h := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a
    fin_cases a <;> simp [toData, fiveRates] <;> norm_num
  · exact (T.continuous_profile.comp (continuous_id.div_const Real.pi)).continuousOn
  · intro θ _
    exact hT.profile_posSemidef (θ / Real.pi)
  · intro k hk
    exact hT.priceAt_zero_nonneg hh hk
  · intro k hk ω hω
    let x : ℝ := |k.1| / Real.pi
    let y : ℝ := |k.2| / Real.pi
    have hpi : 0 < Real.pi := Real.pi_pos
    have hx : x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (abs_nonneg k.1) hpi.le, (div_le_one hpi).mpr (abs_le.mpr hk.1.1)⟩
    have hy : y ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (abs_nonneg k.2) hpi.le, (div_le_one hpi).mpr (abs_le.mpr hk.1.2)⟩
    have hxy : h < x ∨ h < y := by
      have hout : ¬ (|k.1| ≤ Real.pi * h ∧ |k.2| ≤ Real.pi * h) := hk.2
      rw [not_and_or, not_le, not_le] at hout
      rcases hout with h1 | h2
      · left; exact (lt_div_iff₀ hpi).mpr (by rwa [mul_comm])
      · right; exact (lt_div_iff₀ hpi).mpr (by rwa [mul_comm])
    have hpx : Real.pi * x = |k.1| := by
      dsimp only [x]
      rw [mul_comm, div_mul_cancel₀ _ Real.pi_ne_zero]
    have hpy : Real.pi * y = |k.2| := by
      dsimp only [y]
      rw [mul_comm, div_mul_cancel₀ _ Real.pi_ne_zero]
    by_cases hcell : T.cell x ≤ T.cell y
    · have hineq := hT.ordered_ineq hx hy hxy hcell hω
      rw [hpx, hpy, trigPoly_abs T.w k, trigPoly_abs T.b₂ k, trigPoly_abs T.b₄ k, psi_abs T.toData k ω] at hineq
      have hprice : ∀ n, T.toData.price n k = T.tile n (T.cell x) (T.cell y) x y := fun n => if_pos hcell
      rw [hprice 0, hprice 1, hprice 3, hprice 5]
      simpa only [toData, realTrigPoly_cosPolyToReal] using hineq
    · have hcell' : T.cell y ≤ T.cell x := le_of_not_ge hcell
      have hineq := hT.ordered_ineq hy hx hxy.symm hcell' hω
      rw [hpx, hpy,
        trigPoly_swap (fun l => (hT.symmetric l).1) |k.1| |k.2|, trigPoly_abs T.w k,
        trigPoly_swap (fun l => (hT.symmetric l).2.1) |k.1| |k.2|, trigPoly_abs T.b₂ k,
        trigPoly_swap (fun l => (hT.symmetric l).2.2) |k.1| |k.2|, trigPoly_abs T.b₄ k,
        psi_swap T.toData |k.1| |k.2| ω, psi_abs T.toData k ω] at hineq
      have hprice : ∀ n, T.toData.price n k = T.tile n (T.cell y) (T.cell x) y x := fun n => if_neg hcell
      rw [hprice 0, hprice 1, hprice 3, hprice 5]
      simpa only [toData, realTrigPoly_cosPolyToReal] using hineq

end OuterTable

end J1J2NeelLRO
