-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Spin.CylinderGround
public import J1J2NeelLRO.Spin.Algebra

/-!
# The unique ground state of a reflected spin system, on the configurations
-/

public section

open Matrix Finset Complex
open scoped ComplexOrder

namespace J1J2NeelLRO

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The energy of a coupling `J` inside of one half. -/
noncomputable def halfEnergy (J : V → V → ℝ) : Op V := ∑ x, ∑ y, ((J x y / 2 : ℝ) : ℂ) • exchange x y

/-- The Hamiltonian as an operator on coefficient matrices, (2.7): `C ↦ H C + C H - ∑ K(x, y) S_x^a C S_y^a`. -/
noncomputable def coefficientOp (J K : V → V → ℝ) (C : Op V) : Op V :=
  halfEnergy J * C + C * halfEnergy J - ∑ x, ∑ y, (K x y : ℂ) • ∑ a, spin a x * C * spin a y

/-- Numbering configurations preserves multiplication, adjoints, trace and positive definiteness. -/
private theorem configuration_matrix_model :
    ∃ Φ : Op V ≃ₐ[ℂ] PauliGround.Mat (2 ^ Fintype.card V),
      (∀ C : Op V, Φ Cᴴ = (Φ C)ᴴ) ∧
      (∀ C : Op V, (Φ C).trace = C.trace) ∧
      (∀ C : Op V, (Φ C).PosDef ↔ C.PosDef) := by
  classical
  let e : Conf V ≃ Fin (2 ^ Fintype.card V) :=
    Fintype.equivFinOfCardEq (by simp [Conf])
  refine ⟨Matrix.reindexAlgEquiv ℂ ℂ e, ?_, ?_, ?_⟩
  · intro C
    ext i j
    rfl
  · intro C
    change
      (∑ i : Fin (2 ^ Fintype.card V), C (e.symm i) (e.symm i)) =
        ∑ x : Conf V, C x x
    exact e.symm.sum_comp (fun x : Conf V => C x x)
  · intro C
    change (C.submatrix e.symm e.symm).PosDef ↔ C.PosDef
    constructor
    · intro h
      have hsub :
          ((C.submatrix e.symm e.symm).submatrix e e).PosDef :=
        h.submatrix e.injective
      have heq :
          (C.submatrix e.symm e.symm).submatrix e e = C := by
        ext i j
        change C (e.symm (e i)) (e.symm (e j)) = C i j
        simp only [Equiv.symm_apply_apply]
      rw [heq] at hsub
      exact hsub
    · intro h
      exact h.submatrix e.symm.injective

/-- Twice the spin matrices satisfy the Pauli relations in any adjoint-preserving model. -/
private theorem normalized_pauli {n : ℕ}
    (Φ : Op V ≃ₐ[ℂ] PauliGround.Mat n)
    (hstar : ∀ C : Op V, Φ Cᴴ = (Φ C)ᴴ) :
    PauliGround.pauli (fun x a => Φ ((2 : ℂ) • spin a x)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x a
    change (Φ ((2 : ℂ) • spin a x))ᴴ = Φ ((2 : ℂ) • spin a x)
    rw [← hstar]
    congr 1
    have hs : (spin a x)ᴴ = spin a x := spin_isHermitian a x
    simp [Matrix.conjTranspose_smul, hs]
  · intro x a
    rw [← map_mul, Matrix.smul_mul, Matrix.mul_smul, spin_sq]
    norm_num [smul_smul]
  · intro x a b hab
    have hnative :
        ((2 : ℂ) • spin a x) * ((2 : ℂ) • spin b x) =
          -(((2 : ℂ) • spin b x) * ((2 : ℂ) • spin a x)) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul,
        spin_anticommute hab x, smul_neg]
    simpa only [map_mul, map_neg] using congrArg Φ hnative
  · intro x a
    have h₁ : (a + 1) + 1 = a + 2 := by
      fin_cases a <;> decide
    have h₂ : (a + 1) + 2 = a := by
      fin_cases a <;> decide
    have hcycle :
        spin (a + 1) x * spin (a + 2) x = (I / 2) • spin a x := by
      simpa only [h₁, h₂] using spin_mul_cyclic (a + 1) x
    have hnative :
        ((2 : ℂ) • spin (a + 1) x) * ((2 : ℂ) • spin (a + 2) x) =
          I • ((2 : ℂ) • spin a x) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, hcycle, smul_smul]
      congr 1 <;> ring
    simpa only [map_mul, map_smul] using congrArg Φ hnative
  · intro x y hxy a b
    have hnative :
        ((2 : ℂ) • spin a x) * ((2 : ℂ) • spin b y) =
          ((2 : ℂ) • spin b y) * ((2 : ℂ) • spin a x) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, spin_commute hxy a b]
    simpa only [map_mul] using congrArg Φ hnative

/-- Pauli normalization multiplies the half-system energy by four. -/
private theorem normalized_half {n : ℕ}
    (Φ : Op V ≃ₐ[ℂ] PauliGround.Mat n) (J : V → V → ℝ) :
    PauliGround.half (fun x a => Φ ((2 : ℂ) • spin a x)) J =
      (4 : ℂ) • Φ (halfEnergy J) := by
  simp only [PauliGround.half, halfEnergy, exchange, map_sum, map_smul,
    map_mul, Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro a _
  congr 1 <;> push_cast <;> ring

/-- Expanding the channel squares gives the Gram crossing kernel. -/
private theorem normalized_channels {n m : ℕ}
    (Φ : Op V ≃ₐ[ℂ] PauliGround.Mat n)
    (b : Fin m → V → ℝ) (C : Op V) :
    (∑ i : Fin (m * 3),
      PauliGround.channels (fun x a => Φ ((2 : ℂ) • spin a x)) b i *
        Φ C *
        PauliGround.channels (fun x a => Φ ((2 : ℂ) • spin a x)) b i) =
      (4 : ℂ) • Φ
        (∑ x, ∑ y, (PauliGround.crossing b x y : ℂ) •
          ∑ a, spin a x * C * spin a y) := by
  classical
  have hindex :
      (∑ i : Fin (m * 3),
        PauliGround.channels (fun x a => Φ ((2 : ℂ) • spin a x)) b i *
          Φ C *
          PauliGround.channels (fun x a => Φ ((2 : ℂ) • spin a x)) b i) =
        ∑ i : Fin m, ∑ a : Fin 3,
          PauliGround.fieldAt (fun x a => Φ ((2 : ℂ) • spin a x)) (b i) a *
            Φ C *
            PauliGround.fieldAt (fun x a => Φ ((2 : ℂ) • spin a x)) (b i) a := by
    simpa only [PauliGround.channels, Fintype.sum_prod_type] using
      (finProdFinEquiv.symm.sum_comp
        (fun p : Fin m × Fin 3 =>
          PauliGround.fieldAt (fun x a => Φ ((2 : ℂ) • spin a x)) (b p.1) p.2 *
            Φ C *
            PauliGround.fieldAt (fun x a => Φ ((2 : ℂ) • spin a x)) (b p.1) p.2))
  rw [hindex]
  calc
    _ = ∑ i : Fin m, ∑ a : Fin 3, ∑ x : V, ∑ y : V,
        (4 * ((b i x : ℂ) * (b i y : ℂ))) •
          (Φ (spin a x) * Φ C * Φ (spin a y)) := by
      simp only [PauliGround.fieldAt, map_smul]
      simp only [Matrix.sum_mul]
      simp only [Matrix.mul_sum]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      congr 1 <;> ring
    _ = ∑ i : Fin m, ∑ x : V, ∑ y : V, ∑ a : Fin 3,
        (4 * ((b i x : ℂ) * (b i y : ℂ))) •
          (Φ (spin a x) * Φ C * Φ (spin a y)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = ∑ x : V, ∑ y : V, ∑ i : Fin m, ∑ a : Fin 3,
        (4 * ((b i x : ℂ) * (b i y : ℂ))) •
          (Φ (spin a x) * Φ C * Φ (spin a y)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [PauliGround.crossing, map_sum, map_smul, map_mul,
        Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul]
      simp only [Finset.smul_sum, smul_smul]

/-- The numbered Pauli action is four times the coefficient-matrix operator. -/
private theorem normalized_action {n m : ℕ}
    (Φ : Op V ≃ₐ[ℂ] PauliGround.Mat n)
    (J : V → V → ℝ) (b : Fin m → V → ℝ) (C : Op V) :
    PauliGround.action
        (PauliGround.half (fun x a => Φ ((2 : ℂ) • spin a x)) J)
        (PauliGround.channels (fun x a => Φ ((2 : ℂ) • spin a x)) b)
        (Φ C) =
      (4 : ℂ) • Φ (coefficientOp J (PauliGround.crossing b) C) := by
  simp only [PauliGround.action, normalized_half Φ J, normalized_channels Φ b C,
    coefficientOp, map_sub, map_add, map_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_add, smul_sub]

/-- A complex number with positive real part and zero imaginary part is positive. -/
private theorem complex_positive_of_parts {z : ℂ}
    (hre : 0 < z.re) (him : z.im = 0) : 0 < z := by
  have hz : z = (z.re : ℂ) := by
    apply Complex.ext <;> simp [him]
  rw [hz]
  exact_mod_cast hre

/-- **Simplicity in matrix form.** This is `PauliGround.layered_ground_simplicity` for the matrices `2 S_x^a` on the configurations, after numbering the
configurations by `Fin (2^|V|)`. With `S = 2 spin` the operator `PauliGround.action` is `4` times `coefficientOp`. -/
theorem coefficientOp_ground_simplicity {m : ℕ} {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) (J : V → V → ℝ) (hdiag : ∀ x, J x x = 0)
    (hsym : ∀ x y, J x y = J y x) (b : Fin m → V → ℝ) (level : V → ℕ) (hl : PauliGround.layered g level J b) :
    ∃ (e : ℝ) (P : Op V), P.PosDef ∧ coefficientOp J (PauliGround.crossing b) P = (e : ℂ) • P ∧
      (∀ C : Op V, e * (Cᴴ * C).trace.re ≤ (Cᴴ * coefficientOp J (PauliGround.crossing b) C).trace.re) ∧
      (∀ C : Op V, coefficientOp J (PauliGround.crossing b) C = (e : ℂ) • C → ∃ z : ℂ, C = z • P) ∧
      ∀ X : Op V, X ≠ 0 → 0 < (P * X * P * Xᴴ).trace := by
  let d : ℕ := 2 ^ Fintype.card V
  obtain ⟨Φ, hstar, htrace, hpos⟩ := configuration_matrix_model (V := V)
  let S : PauliGround.Spins V d :=
    fun x a => Φ ((2 : ℂ) • spin a x)
  have hp : PauliGround.pauli S := normalized_pauli Φ hstar
  have hact (C : Op V) :
      PauliGround.action (PauliGround.half S J) (PauliGround.channels S b) (Φ C) =
        (4 : ℂ) • Φ (coefficientOp J (PauliGround.crossing b) C) :=
    normalized_action Φ J b C
  have hpair (C D : Op V) :
      ((Φ C)ᴴ * Φ D).trace = (Cᴴ * D).trace := by
    simpa only [map_mul, hstar] using htrace (Cᴴ * D)
  rcases PauliGround.layered_ground_simplicity
      V d m rfl S hp g hg hg' J hdiag hsym b level hl with
    ⟨_, E, Q, hQpos, hQeig, hQmin, _hQeq, hQsimple, hQstrict⟩
  let P : Op V := Φ.symm Q
  have hΦP : Φ P = Q := by
    simp [P]
  have hPpos : P.PosDef := by
    apply (hpos P).mp
    rw [hΦP]
    exact hQpos
  have hscale (Y : PauliGround.Mat d) :
      (4 : ℂ) • (((E / 4 : ℝ) : ℂ) • Y) = (E : ℂ) • Y := by
    rw [smul_smul]
    congr 1 <;> push_cast <;> ring
  have hPeig :
      coefficientOp J (PauliGround.crossing b) P =
        ((E / 4 : ℝ) : ℂ) • P := by
    apply Φ.injective
    have hfour :
        (4 : ℂ) • Φ (coefficientOp J (PauliGround.crossing b) P) =
          (4 : ℂ) • Φ (((E / 4 : ℝ) : ℂ) • P) := by
      rw [← hact P, map_smul, hscale, hΦP]
      exact hQeig
    have hcancel :=
      congrArg (fun M : PauliGround.Mat d => (4 : ℂ)⁻¹ • M) hfour
    have hfour_inv : (4 : ℂ)⁻¹ * 4 = 1 := by
      norm_num
    simpa only [smul_smul, hfour_inv, one_smul] using hcancel
  have hreal (C : Op V) :
      ((Φ C)ᴴ *
        PauliGround.action (PauliGround.half S J) (PauliGround.channels S b)
          (Φ C)).trace.re =
        4 * (Cᴴ * coefficientOp J (PauliGround.crossing b) C).trace.re := by
    rw [hact C, Matrix.mul_smul, Matrix.trace_smul,
      hpair C (coefficientOp J (PauliGround.crossing b) C)]
    simp [smul_eq_mul, Complex.mul_re]
  refine ⟨E / 4, P, hPpos, hPeig, ?_, ?_, ?_⟩
  · intro C
    have hmin := hQmin (Φ C)
    rw [hpair C C, hreal C] at hmin
    nlinarith
  · intro C hC
    have hC' :
        PauliGround.action (PauliGround.half S J) (PauliGround.channels S b)
            (Φ C) =
          (E : ℂ) • Φ C := by
      rw [hact C, hC, map_smul, hscale]
    obtain ⟨z, hz⟩ := hQsimple (Φ C) hC'
    refine ⟨z, Φ.injective ?_⟩
    rw [map_smul, hΦP]
    exact hz
  · intro X hX
    have hX' : Φ X ≠ 0 := by
      intro h
      apply hX
      apply Φ.injective
      simpa only [map_zero] using h
    obtain ⟨hRe, hIm⟩ := hQstrict (Φ X) hX'
    have ht :
        (Q * Φ X * Q * (Φ X)ᴴ).trace = (P * X * P * Xᴴ).trace := by
      rw [← hΦP]
      simpa only [map_mul, hstar] using htrace (P * X * P * Xᴴ)
    rw [ht] at hRe hIm
    exact complex_positive_of_parts hRe hIm

end J1J2NeelLRO
