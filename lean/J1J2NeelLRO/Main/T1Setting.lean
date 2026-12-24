-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Spin.Crossing

/-!
# The setting of Theorem 1.1
-/

public section

open Matrix Finset Complex
open scoped ComplexOrder

namespace J1J2NeelLRO

variable {L : ℕ} [NeZero L] {g : ℝ}

/-- The proof of `theorem_1_1_setting`, see `MainTheorems.lean`. -/
theorem theorem_1_1_setting_proof (hL : Even L) (h4 : 4 ≤ L) (g : ℝ) (ax : Bool) (n : ZMod L) :
    (hamiltonian L g).IsHermitian ∧
    (∀ B C : Op (Site L), timeReflection ax n (B * C) = timeReflection ax n B * timeReflection ax n C) ∧
    (∀ (z : ℂ) (B C : Op (Site L)), timeReflection ax n (z • B + C) = star z • timeReflection ax n B + timeReflection ax n C) ∧
    (∀ B : Op (Site L), timeReflection ax n Bᴴ = (timeReflection ax n B)ᴴ) ∧
    (∀ B : Op (Site L), (timeReflection ax n B).trace = star B.trace) ∧
    (∀ (a : Fin 3) (i : Site L), timeReflection ax n (spin a i) = -spin a (mirror ax n i)) ∧
    (∀ i : Site L, mirror ax n i ∈ halfTorus ax n ↔ i ∉ halfTorus ax n) ∧
    (∀ a : Fin 3, shiftedHamiltonian g a (0 : Site L → ℝ) = hamiltonian L g) := by
  refine ⟨hamiltonian_isHermitian g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B C
    exact timeReflection_mul (ax := ax) (n := n) B C
  · intro z B C
    rw [timeReflection_add, timeReflection_smul]
  · intro B
    exact timeReflection_conjTranspose (ax := ax) (n := n) B
  · intro B
    exact trace_timeReflection (ax := ax) (n := n) B
  · intro a i
    exact timeReflection_spin (ax := ax) (n := n) a i
  · intro i
    exact mirror_mem_iff (ax := ax) (n := n) hL i
  · intro a
    exact shiftedHamiltonian_zero hL h4 g a

end J1J2NeelLRO
