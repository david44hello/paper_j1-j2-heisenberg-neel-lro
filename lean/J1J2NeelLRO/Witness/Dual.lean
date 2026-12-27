-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Witness.Positive

/-!
# The dual inequality on a finite torus
-/

public section

open Matrix Finset Complex
open scoped ComplexOrder

namespace J1J2NeelLRO

variable {L : ℕ} [NeZero L] {g : ℝ}

/-- The real part of the box expectation is an additive homomorphism. -/
private noncomputable def boxMeanRe (L : ℕ) [NeZero L] (g : ℝ) :
    Op Box →+ ℝ where
  toFun A := (boxMean L g A).re
  map_zero' := by
    have hz := boxMean_smul (L := L) (g := g) (0 : ℂ) (0 : Op Box)
    simpa using congrArg Complex.re hz
  map_add' A B := by
    change (boxMean L g (A + B)).re =
      (boxMean L g A).re + (boxMean L g B).re
    rw [boxMean_add, Complex.add_re]

private theorem boxMeanRe_smul (c : ℝ) (A : Op Box) :
    boxMeanRe L g ((c : ℂ) • A) = c * boxMeanRe L g A := by
  change (boxMean L g ((c : ℂ) • A)).re = c * (boxMean L g A).re
  simp only [boxMean_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

private theorem boxMeanRe_nonneg {A : Op Box}
    (hA : 0 ≤ boxMean L g A) : 0 ≤ boxMeanRe L g A := by
  exact hA.1

/-- **The dual inequality.** Take the expectation of `identity` at the given `g`. All squares, energy terms, reflection terms and patch
operators are nonnegative, the commutators vanish, the residuals are bounded by their charges, and the energy term is the difference
between the ceiling and the energy per site. -/
theorem dual_inequality (hL : Even L) (h42 : 42 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) {m K r M : ℕ} {W : DualWitness m}
    {T : OuterTable K r M} {h B : ℝ} (hW : W.IsValid T h B) :
    0.0001242716 + B - (2.196078 * g + 28.792174 * g ^ 2 + 5.447308 * g ^ 3 + 1.384304 * g ^ 4 + 0.134373 * g ^ 5) +
        (W.μ 0 + g * W.μ 1) * (-0.6679209412 + 0.4061558609 * g - groundEnergy (hamiltonian L g) / (L : ℝ) ^ 2) ≤
      (boxMean L g (T.target h g)).re := by
  let f := boxMeanRe L g
  let e : ℝ :=
    -0.6679209412 + 0.4061558609 * g -
      groundEnergy (hamiltonian L g) / (L : ℝ) ^ 2
  let p : ℝ :=
    2.196078 * g + 28.792174 * g ^ 2 + 5.447308 * g ^ 3 +
      1.384304 * g ^ 4 + 0.134373 * g ^ 5
  have hsmul (c : ℝ) (A : Op Box) :
      f ((c : ℂ) • A) = c * f A :=
    boxMeanRe_smul c A
  have hpow (d : ℕ) (A : Op Box) :
      f ((g ^ d : ℂ) • A) = g ^ d * f A := by
    simpa using hsmul (g ^ d) A
  have hone : f 1 = 1 := by
    exact congrArg Complex.re (boxMean_one (L := L) (g := g))
  have hconstant :
      (-0.6679209412 + 0.4061558609 * g : ℂ) =
        ((-0.6679209412 + 0.4061558609 * g : ℝ) : ℂ) := by
    push_cast <;> rfl
  have hceiling :
      f ((-0.6679209412 + 0.4061558609 * g : ℂ) • 1 - siteEnergy g) = e := by
    rw [map_sub, hconstant, hsmul, hone, mul_one]
    change
      (-0.6679209412 + 0.4061558609 * g) -
        (boxMean L g (siteEnergy g)).re = e
    rw [boxMean_siteEnergy h42] <;> rfl
  have hstationary (s : Fin 2) :
      f (boxAd g (W.S s)) = 0 := by
    exact congrArg Complex.re (boxMean_boxAd h42 (hW.inner s).1)
  have hterm (s : Fin 2) (k : Fin m) :
      0 ≤ f ((W.Q s k)ᴴ * W.Q s k +
        (W.O s k)ᴴ * boxAd g (W.O s k) +
        W.B s k * boxReflection (W.B s k)) := by
    rw [map_add, map_add]
    apply add_nonneg
    · apply add_nonneg
      · exact boxMeanRe_nonneg
          (boxMean_nonneg h42
            (Matrix.posSemidef_conjTranspose_mul_self (W.Q s k)))
      · exact boxMeanRe_nonneg
          (boxMean_energy_nonneg h42 ((hW.inner s).2 k))
    · exact boxMeanRe_nonneg
        (boxMean_reflection_nonneg hL h42 hg hg' (hW.left s k))
  have hpatch (j : Fin 4) :
      0 ≤ f (patchOp j (W.A j)) := by
    exact boxMeanRe_nonneg
      (boxMean_patchOp_nonneg h42 j (hW.patches j).1
        (hW.patches j).2.1 (hW.patches j).2.2)
  let D : Fin 2 → Op Box := fun s =>
    (∑ k, ((W.Q s k)ᴴ * W.Q s k +
      (W.O s k)ᴴ * boxAd g (W.O s k) +
      W.B s k * boxReflection (W.B s k))) +
      boxAd g (W.S s) +
      (W.μ s : ℂ) •
        ((-0.6679209412 + 0.4061558609 * g : ℂ) • 1 - siteEnergy g)
  have hs (s : Fin 2) :
      g ^ (s : ℕ) * (W.μ s * e) ≤
        f ((g ^ (s : ℕ) : ℂ) • D s) := by
    rw [hpow]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hg _)
    dsimp only [D]
    rw [map_add, map_add, map_sum, hstationary, add_zero,
      hsmul, hceiling]
    exact le_add_of_nonneg_left (Finset.sum_nonneg (fun k _ => hterm s k))
  have hsum :
      (∑ s : Fin 2, g ^ (s : ℕ) * (W.μ s * e)) ≤
        ∑ s : Fin 2, f ((g ^ (s : ℕ) : ℂ) • D s) :=
    Finset.sum_le_sum (fun s _ => hs s)
  have hdual :
      (W.μ 0 + g * W.μ 1) * e ≤ f (W.dual g) := by
    calc
      (W.μ 0 + g * W.μ 1) * e =
          ∑ s : Fin 2, g ^ (s : ℕ) * (W.μ s * e) := by
            simp [Fin.sum_univ_two, add_mul, mul_assoc]
      _ ≤ ∑ s : Fin 2, f ((g ^ (s : ℕ) : ℂ) • D s) := hsum
      _ ≤ (∑ s : Fin 2, f ((g ^ (s : ℕ) : ℂ) • D s)) +
          ∑ j : Fin 4, f (patchOp j (W.A j)) :=
        le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => hpatch j))
      _ = f (W.dual g) := by
        change
          (∑ s : Fin 2, f ((g ^ (s : ℕ) : ℂ) • D s)) +
              (∑ j : Fin 4, f (patchOp j (W.A j))) =
            f ((∑ s : Fin 2, (g ^ (s : ℕ) : ℂ) • D s) +
              ∑ j : Fin 4, patchOp j (W.A j))
        rw [map_add, map_sum, map_sum]
  let R : Fin 6 → Op Box := fun d =>
    (W.ρ d).sum (fun V a => ((g ^ (d : ℕ) * a : ℝ) : ℂ) • word V)
  let c : Fin 6 → ℝ :=
    ![-(0.0001242716 + B), 2.196078, 28.792174,
      5.447308, 1.384304, 0.134373]
  have hc (d : Fin 6) : charge (W.ρ d) ≤ c d := by
    rcases hW.residual with ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩
    fin_cases d
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
    · exact hc5
  have hres :
      f (∑ d : Fin 6, R d) ≤ -(0.0001242716 + B) + p := by
    rw [map_sum]
    calc
      (∑ d : Fin 6, f (R d)) ≤
          ∑ d : Fin 6, g ^ (d : ℕ) * charge (W.ρ d) := by
            apply Finset.sum_le_sum
            intro d _
            exact boxMean_residual_le h42 (W.ρ d)
              (g ^ (d : ℕ)) (pow_nonneg hg _)
      _ ≤ ∑ d : Fin 6, g ^ (d : ℕ) * c d :=
        Finset.sum_le_sum (fun d _ =>
          mul_le_mul_of_nonneg_left (hc d) (pow_nonneg hg _))
      _ = -(0.0001242716 + B) + p := by
        norm_num [Fin.sum_univ_succ, c, p] <;> ring
  have hid :
      f (T.target h g) - f (W.dual g) +
        f (∑ d : Fin 6, R d) = 0 := by
    have hz :
        f (T.target h g - W.dual g + ∑ d : Fin 6, R d) = 0 := by
      exact congrArg Complex.re
        (boxMean_nullOps hL h42 hg hg' (hW.identity g))
    simpa only [map_add, map_sub] using hz
  change
    0.0001242716 + B - p + (W.μ 0 + g * W.μ 1) * e ≤
      f (T.target h g)
  linarith only [hdual, hres, hid]

end J1J2NeelLRO
