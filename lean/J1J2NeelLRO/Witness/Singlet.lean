-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Main.T2Moments

/-!
# The three components of the order parameter
-/

public section

open Matrix Finset Complex
open scoped ComplexOrder

namespace J1J2NeelLRO

/-- `m_Néel^2 = 3 m_x^2`: a rotation of the spin axes exchanges the components, and the unique ground state is invariant. -/
theorem neelSq_eq {L : ℕ} [NeZero L] {g : ℝ} : neelSq L g = 3 * magnetizationSq L g := by
  have h : ∀ i j : Site L, (groundMean (hamiltonian L g) (exchange i j)).re = 3 * (groundMean (hamiltonian L g) (spin 0 i * spin 0 j)).re := by
    intro i j
    have ha : ∀ a : Fin 3, groundMean (hamiltonian L g) (spin a i * spin a j) = groundMean (hamiltonian L g) (spin 0 i * spin 0 j) :=
      fun a => Moments.groundMean_axis g a 0 i j
    simp only [exchange, Moments.groundMean_sum, ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show ((3 : ℕ) : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  simp only [neelSq, magnetizationSq, h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end J1J2NeelLRO
