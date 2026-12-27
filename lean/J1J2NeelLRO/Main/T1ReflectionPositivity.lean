-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Spin.Crossing
public import J1J2NeelLRO.Spin.Ground

/-!
# Theorem 1.1 (1): reflection positivity
-/

public section

open Matrix Finset Complex
open scoped ComplexOrder

namespace J1J2NeelLRO

variable {L : ℕ} [NeZero L] {g : ℝ}

/-- Division by a strictly positive scalar preserves positive semidefiniteness. -/
private theorem posSemidef_div_pos {κ : Type*} [Fintype κ]
    {M : Matrix κ κ ℂ} (hM : M.PosSemidef) {z : ℂ} (hz : 0 < z) :
    (Matrix.of fun i j => M i j / z).PosSemidef := by
  classical
  have hzre : 0 ≤ z.re := (Complex.nonneg_iff.mp (le_of_lt hz)).1
  have hzim : z.im = 0 := (Complex.nonneg_iff.mp (le_of_lt hz)).2.symm
  have hinvim : (z⁻¹).im = 0 := by
    rw [Complex.inv_im, hzim]
    simp
  have hinv : 0 ≤ z⁻¹ := by
    apply Complex.nonneg_iff.mpr
    constructor
    · rw [Complex.inv_re]
      exact div_nonneg hzre (Complex.normSq_nonneg z)
    · exact hinvim.symm
  have hstar : star (z⁻¹) = z⁻¹ := by
    apply Complex.ext
    · change (z⁻¹).re = (z⁻¹).re
      rfl
    · change -(z⁻¹).im = (z⁻¹).im
      rw [hinvim]
      simp
  have hscale : (Matrix.of fun i j => M i j / z) = z⁻¹ • M := by
    ext i j
    change M i j / z = z⁻¹ * M i j
    rw [div_eq_mul_inv, mul_comm]
  rw [hscale]
  first
  | exact hM.smul hinv
  | exact hM.smul z⁻¹ hinv
  | exact Matrix.PosSemidef.smul hinv hM
  | exact Matrix.PosSemidef.smul z⁻¹ hinv hM
  | constructor
    · change (z⁻¹ • M)ᴴ = z⁻¹ • M
      rw [Matrix.conjTranspose_smul, hstar, hM.1]
    · intro v
      have hq :
          star v ⬝ᵥ (z⁻¹ • M) *ᵥ v =
            z⁻¹ * (star v ⬝ᵥ M *ᵥ v) := by
        change
          (∑ i, star (v i) * ∑ j, (z⁻¹ * M i j) * v j) =
            z⁻¹ * ∑ i, star (v i) * ∑ j, M i j * v j
        calc
          _ = ∑ i, z⁻¹ * (star (v i) * ∑ j, M i j * v j) := by
            apply Finset.sum_congr rfl
            intro i _
            have hi :
                (∑ j, (z⁻¹ * M i j) * v j) =
                  z⁻¹ * ∑ j, M i j * v j := by
              simp only [Finset.mul_sum, mul_assoc]
            rw [hi]
            ring
          _ = _ := (Finset.mul_sum _ _ _).symm
      rw [hq]
      exact mul_nonneg hinv (hM.2 v)

/-- The proof of `theorem_1_1_reflection_positivity`, see `MainTheorems.lean`. -/
theorem theorem_1_1_reflection_positivity_proof (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (ax : Bool) (n : ZMod L) {β : ℝ} (hβ : 0 < β) {ι : Type} [Fintype ι] (B : ι → Op (Site L))
    (hB : ∀ α, SupportedOn (halfTorus ax n) (B α)) :
    (Matrix.of fun α γ => gibbsMean β (hamiltonian L g) (B α * timeReflection ax n (B γ))).PosSemidef := by
  have hE :
      (fun _ _ : ι => NormedSpace.exp (-(β : ℂ) • hamiltonian L g)) ∈
        reflCone ax n ι :=
    exp_hamiltonian_mem_reflCone (ax := ax) (n := n)
      hL h4 hg hg' (le_of_lt hβ)
  have hBB :
      (fun α γ => B α * timeReflection ax n (B γ)) ∈ reflCone ax n ι :=
    reflCone_single hB
  have hT := reflCone_trace_posSemidef hL (reflCone_mul hL hE hBB)
  have hZ : 0 < (NormedSpace.exp (-(β : ℂ) • hamiltonian L g)).trace :=
    trace_exp_pos (hamiltonian_isHermitian (L := L) g) β
  simpa only [gibbsMean, Matrix.of_apply] using (posSemidef_div_pos hT hZ)

end J1J2NeelLRO
