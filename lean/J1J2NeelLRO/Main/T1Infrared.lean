-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Main.T1Domination

/-!
# Theorem 1.1 (2): the infrared bound at zero temperature
-/

public section

open Matrix Finset Complex
open scoped ComplexOrder

namespace J1J2NeelLRO

variable {L : ℕ} [NeZero L] {g : ℝ}

private lemma hermitian_smul_of_star_eq_aux {n : Type*}
    {A : Matrix n n ℂ} {z : ℂ}
    (hA : A.IsHermitian) (hz : star z = z) :
    (z • A).IsHermitian := by
  change (z • A)ᴴ = z • A
  rw [Matrix.conjTranspose_smul, hz, show Aᴴ = A from hA]

private lemma hermitian_fintype_sum_aux {n ι : Type*} [Fintype ι]
    {A : ι → Matrix n n ℂ} (hA : ∀ i, (A i).IsHermitian) :
    (∑ i, A i).IsHermitian := by
  classical
  change (∑ i, A i)ᴴ = ∑ i, A i
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact hA i

private lemma hermitian_square_aux {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (A ^ 2).IsHermitian := by
  change (A ^ 2)ᴴ = A ^ 2
  simp only [pow_two, Matrix.conjTranspose_mul, show Aᴴ = A from hA]

/-- Real shifts preserve Hermiticity of the staggered spin operators. -/
private lemma shiftedSpin_isHermitian_aux (a : Fin 3) (h : Site L → ℝ)
    (b : Fin 3) (i : Site L) :
    (shiftedSpin a h b i).IsHermitian := by
  classical
  unfold shiftedSpin
  apply Matrix.IsHermitian.sub
  · apply hermitian_smul_of_star_eq_aux
    · exact spin_isHermitian b i
    · simp
  · apply hermitian_smul_of_star_eq_aux
    · change (1 : Op (Site L))ᴴ = 1
      simp
    · split_ifs <;> simp

/-- The shifted Hamiltonian is Hermitian for every real field. -/
private lemma shiftedHamiltonian_isHermitian_aux (g : ℝ) (a : Fin 3)
    (h : Site L → ℝ) :
    (shiftedHamiltonian g a h).IsHermitian := by
  classical
  have hsquare (b : Fin 3) (i j : Site L) :
      ((shiftedSpin a h b i - shiftedSpin a h b j) ^ 2).IsHermitian := by
    exact hermitian_square_aux
      ((shiftedSpin_isHermitian_aux a h b i).sub
        (shiftedSpin_isHermitian_aux a h b j))
  have hsum (d e : Site L) :
      (∑ i : Site L, ∑ b : Fin 3,
        ((shiftedSpin a h b i - shiftedSpin a h b (i + d)) ^ 2 +
          (shiftedSpin a h b i - shiftedSpin a h b (i + e)) ^ 2)).IsHermitian := by
    apply hermitian_fintype_sum_aux
    intro i
    apply hermitian_fintype_sum_aux
    intro b
    exact (hsquare b i (i + d)).add (hsquare b i (i + e))
  unfold shiftedHamiltonian
  apply Matrix.IsHermitian.sub
  · apply Matrix.IsHermitian.sub
    · apply hermitian_smul_of_star_eq_aux
      · exact hsum (1, 0) (0, 1)
      · simp
    · apply hermitian_smul_of_star_eq_aux
      · exact hsum (1, 1) (1, -1)
      · simp
  · apply hermitian_smul_of_star_eq_aux
    · change (1 : Op (Site L))ᴴ = 1
      simp
    · simp

/-- A uniform exponential bound with a fixed positive prefactor orders the energies. -/
private lemma energy_le_of_exp_bounds_aux {E F D : ℝ} (hD : 0 < D)
    (hbound : ∀ β : ℝ, 0 < β →
      Real.exp (-β * F) ≤ D * Real.exp (-β * E)) :
    E ≤ F := by
  by_contra hEF
  have hd : 0 < E - F := sub_pos.mpr (lt_of_not_ge hEF)
  let β : ℝ := (D + 1) / (E - F)
  have hβ : 0 < β := div_pos (by linarith) hd
  have harg : β * (E - F) = D + 1 := by
    dsimp [β]
    exact div_mul_cancel₀ _ (ne_of_gt hd)
  have heq : -β * F = β * (E - F) + (-β * E) := by
    ring
  have hexp := hbound β hβ
  rw [heq, Real.exp_add, harg] at hexp
  have hlarge : Real.exp (D + 1) ≤ D := by
    by_contra hlarge
    have hlt :
        D * Real.exp (-β * E) <
          Real.exp (D + 1) * Real.exp (-β * E) :=
      mul_lt_mul_of_pos_right (lt_of_not_ge hlarge) (Real.exp_pos (-β * E))
    exact (not_lt_of_ge hexp) hlt
  have hlower : D + 1 + 1 ≤ Real.exp (D + 1) :=
    Real.add_one_le_exp (D + 1)
  linarith

/-- Domination of all positive-temperature partition functions orders ground energies. -/
private lemma groundEnergy_le_of_trace_exp_le_aux
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H K : Matrix n n ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (hZ : ∀ β : ℝ, 0 < β →
      (NormedSpace.exp (-(β : ℂ) • K)).trace ≤
        (NormedSpace.exp (-(β : ℂ) • H)).trace) :
    groundEnergy H ≤ groundEnergy K := by
  refine energy_le_of_exp_bounds_aux (D := (Fintype.card n : ℝ)) ?_ ?_
  · exact_mod_cast (Fintype.card_pos : 0 < Fintype.card n)
  · intro β hβ
    have hZre :
        (NormedSpace.exp (-(β : ℂ) • K)).trace.re ≤
          (NormedSpace.exp (-(β : ℂ) • H)).trace.re := by
      rcases Complex.le_def.mp (hZ β hβ) with ⟨hreal, himag⟩
      assumption
    exact (exp_groundEnergy_le_trace_exp hK hβ.le).1.trans
      (hZre.trans (exp_groundEnergy_le_trace_exp hH hβ.le).2)

/-- Gaussian domination makes the zero field a minimum of the ground energy. -/
private lemma shifted_groundEnergy_ge_aux
    (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (a : Fin 3) (h : Site L → ℝ) :
    groundEnergy (hamiltonian L g) ≤
      groundEnergy (shiftedHamiltonian g a h) := by
  apply groundEnergy_le_of_trace_exp_le_aux (hamiltonian_isHermitian g)
    (shiftedHamiltonian_isHermitian_aux g a h)
  intro β hβ
  exact ((theorem_1_1_gaussian_domination_proof hL h4 hg hg').1 a h β hβ).2

/-- The coupling form restricted to real fields. -/
private noncomputable def realCoupling_aux (g : ℝ) (h : Site L → ℝ)
    (i : Site L) : ℝ :=
  (4 * h i - h (i + (1, 0)) - h (i - (1, 0)) -
      h (i + (0, 1)) - h (i - (0, 1))) -
    g * (4 * h i - h (i + (1, 1)) - h (i - (1, 1)) -
      h (i + (1, -1)) - h (i - (1, -1)))

private lemma realCoupling_cast_aux (g : ℝ) (h : Site L → ℝ)
    (i : Site L) :
    (realCoupling_aux g h i : ℂ) =
      couplingForm g (fun j => (h j : ℂ)) i := by
  simp [realCoupling_aux, couplingForm]

private lemma realCoupling_scale_aux (g t : ℝ) (h : Site L → ℝ)
    (i : Site L) :
    realCoupling_aux g (fun j => t * h j) i =
      t * realCoupling_aux g h i := by
  dsimp [realCoupling_aux]
  ring

/-- The linear perturbation associated with a real field. -/
private noncomputable def realFieldOperator_aux (g : ℝ) (a : Fin 3)
    (h : Site L → ℝ) : Op (Site L) :=
  ∑ i : Site L, ((realCoupling_aux g h i * stag i : ℝ) : ℂ) • spin a i

/-- Half of the quadratic field energy. -/
private noncomputable def realFieldCost_aux (g : ℝ) (h : Site L → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Site L, h i * realCoupling_aux g h i

private lemma realFieldOperator_isHermitian_aux (g : ℝ) (a : Fin 3)
    (h : Site L → ℝ) :
    (realFieldOperator_aux g a h).IsHermitian := by
  classical
  unfold realFieldOperator_aux
  apply hermitian_fintype_sum_aux
  intro i
  apply hermitian_smul_of_star_eq_aux (spin_isHermitian a i)
  simp

private lemma realFieldOperator_scale_aux (g t : ℝ) (a : Fin 3)
    (h : Site L → ℝ) :
    realFieldOperator_aux g a (fun i => t * h i) =
      (t : ℂ) • realFieldOperator_aux g a h := by
  classical
  unfold realFieldOperator_aux
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [realCoupling_scale_aux]
  simp only [Complex.ofReal_mul, smul_smul, mul_assoc]

private lemma realFieldCost_scale_aux (g t : ℝ) (h : Site L → ℝ) :
    realFieldCost_aux g (fun i => t * h i) =
      t ^ 2 * realFieldCost_aux g h := by
  classical
  have hs :
      (∑ i : Site L, (t * h i) * realCoupling_aux g (fun j => t * h j) i) =
        t ^ 2 * ∑ i : Site L, h i * realCoupling_aux g h i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [realCoupling_scale_aux]
    ring
  unfold realFieldCost_aux
  rw [hs]
  ring

/-- The shifted Hamiltonian has a real linear perturbation and a real quadratic cost. -/
private lemma shiftedHamiltonian_real_form_aux (a : Fin 3)
    (hshift : ∀ h : Site L → ℝ,
      shiftedHamiltonian g a h = hamiltonian L g -
        ∑ i, (couplingForm g (fun j => (h j : ℂ)) i * (stag i : ℂ)) • spin a i +
        (1 / 2 * ∑ i, (h i : ℂ) * couplingForm g (fun j => (h j : ℂ)) i) • 1)
    (h : Site L → ℝ) :
    shiftedHamiltonian g a h =
      hamiltonian L g - realFieldOperator_aux g a h +
        (realFieldCost_aux g h : ℂ) • 1 := by
  classical
  have hV :
      realFieldOperator_aux g a h =
        ∑ i, (couplingForm g (fun j => (h j : ℂ)) i * (stag i : ℂ)) • spin a i := by
    simp only [realFieldOperator_aux, Complex.ofReal_mul, realCoupling_cast_aux]
  have hc :
      (realFieldCost_aux g h : ℂ) =
        1 / 2 * ∑ i, (h i : ℂ) * couplingForm g (fun j => (h j : ℂ)) i := by
    unfold realFieldCost_aux
    push_cast <;> simp only [realCoupling_cast_aux]
  rw [hshift h, ← hV, ← hc]

/-- Energy minimality gives the second-order estimate for every real field. -/
private lemma real_field_second_order_aux (a : Fin 3)
    (hmin : ∀ h : Site L → ℝ,
      groundEnergy (hamiltonian L g) ≤
        groundEnergy (shiftedHamiltonian g a h))
    (hshift : ∀ h : Site L → ℝ,
      shiftedHamiltonian g a h = hamiltonian L g -
        ∑ i, (couplingForm g (fun j => (h j : ℂ)) i * (stag i : ℂ)) • spin a i +
        (1 / 2 * ∑ i, (h i : ℂ) * couplingForm g (fun j => (h j : ℂ)) i) • 1)
    (h : Site L → ℝ) :
    groundProj (hamiltonian L g) * realFieldOperator_aux g a h *
        groundProj (hamiltonian L g) = 0 ∧
      (groundMean (hamiltonian L g)
        (realFieldOperator_aux g a h * reducedResolvent (hamiltonian L g) *
          realFieldOperator_aux g a h)).re ≤ realFieldCost_aux g h := by
  apply second_order_bound (hamiltonian_isHermitian g)
    (realFieldOperator_isHermitian_aux g a h)
  intro t
  have ht := hmin (fun i => t * h i)
  rw [shiftedHamiltonian_real_form_aux a hshift,
    realFieldOperator_scale_aux, realFieldCost_scale_aux] at ht
  exact ht

/-- The third spin component is symmetric under transpose. -/
private lemma spin_two_transpose_aux (i : Site L) :
    (spin (2 : Fin 3) i)ᵀ = spin 2 i := by
  classical
  have hr (x y : Conf (Site L)) :
      star (spin (2 : Fin 3) i x y) = spin 2 i x y := by
    change star ((1 / 2 : ℂ) * siteOp i (pauli 2) x y) =
      (1 / 2 : ℂ) * siteOp i (pauli 2) x y
    unfold siteOp
    split_ifs with hxy
    · cases hx : x i <;> cases hy : y i <;> simp [pauli, hx, hy]
    · simp
  ext x y
  have hh := congrArg (fun M : Op (Site L) => M x y)
    (show (spin (2 : Fin 3) i)ᴴ = spin 2 i from spin_isHermitian 2 i)
  change star (spin (2 : Fin 3) i y x) = spin 2 i x y at hh
  change spin (2 : Fin 3) i y x = spin 2 i x y
  simpa only [hr] using hh

private lemma realFieldOperator_two_transpose_aux (g : ℝ)
    (h : Site L → ℝ) :
    (realFieldOperator_aux g 2 h)ᵀ = realFieldOperator_aux g 2 h := by
  classical
  unfold realFieldOperator_aux
  rw [Matrix.transpose_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.transpose_smul, spin_two_transpose_aux]

/-- Transpose symmetry and cyclicity of trace identify the two mixed terms. -/
private lemma groundMean_mixed_transpose_symmetry_aux
    {n : Type*} [Fintype n] [DecidableEq n]
    {H S A B : Matrix n n ℂ}
    (hP : (groundProj H)ᵀ = groundProj H)
    (hS : Sᵀ = S) (hA : Aᵀ = A) (hB : Bᵀ = B) :
    groundMean H (A * S * B) = groundMean H (B * S * A) := by
  unfold groundMean
  apply congrArg (fun z : ℂ => z / (groundProj H).trace)
  calc
    (groundProj H * (A * S * B)).trace =
        ((groundProj H * (A * S * B))ᵀ).trace :=
      (Matrix.trace_transpose _).symm
    _ = ((B * (S * A)) * groundProj H).trace := by
      simp only [Matrix.transpose_mul, hP, hS, hA, hB]
    _ = (groundProj H * (B * (S * A))).trace :=
      Matrix.trace_mul_comm _ _
    _ = (groundProj H * (B * S * A)).trace := by
      simp only [Matrix.mul_assoc]

private lemma groundMean_add_aux
    {n : Type*} [Fintype n] [DecidableEq n]
    (H A B : Matrix n n ℂ) :
    groundMean H (A + B) = groundMean H A + groundMean H B := by
  simp only [groundMean, mul_add, Matrix.trace_add, add_div]

private lemma groundMean_smul_aux
    {n : Type*} [Fintype n] [DecidableEq n]
    (H A : Matrix n n ℂ) (z : ℂ) :
    groundMean H (z • A) = z * groundMean H A := by
  simp only [groundMean, mul_smul_comm, Matrix.trace_smul, smul_eq_mul,
    mul_div_assoc]

/-- The mixed terms of a complex combination cancel in the ground mean. -/
private lemma groundMean_complex_pair_aux
    {n : Type*} [Fintype n] [DecidableEq n]
    {H S A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hP : (groundProj H)ᵀ = groundProj H)
    (hS : Sᵀ = S) (hAt : Aᵀ = A) (hBt : Bᵀ = B) :
    groundMean H ((A + I • B)ᴴ * S * (A + I • B)) =
      groundMean H (A * S * A) + groundMean H (B * S * B) := by
  have hadj : (A + I • B)ᴴ = A + (-I) • B := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      show Aᴴ = A from hA, show Bᴴ = B from hB]
    simp
  have hmixed :
      groundMean H (A * S * B) = groundMean H (B * S * A) :=
    groundMean_mixed_transpose_symmetry_aux hP hS hAt hBt
  rw [hadj]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    neg_mul, Complex.I_mul_I, neg_neg, one_smul,
    groundMean_add_aux, groundMean_smul_aux]
  rw [hmixed]
  ring_nf <;> simp [pow_two, Complex.I_mul_I]

/-- The real and imaginary plane-wave fields give the Fourier mode and its total field cost. -/
private lemma fourier_real_field_decomposition_aux
    (q : Site L) (hq : 0 < dispersion g (angle q))
    (hplane : ∀ i : Site L,
      couplingForm g (planeWave q) i =
        (dispersion g (angle q) : ℂ) * planeWave q i) :
    ∃ h₁ h₂ : Site L → ℝ,
      fourierMode q =
        realFieldOperator_aux g 2 h₁ + I • realFieldOperator_aux g 2 h₂ ∧
      realFieldCost_aux g h₁ + realFieldCost_aux g h₂ =
        1 / (2 * dispersion g (angle q)) := by
  classical
  have hLn : (L : ℝ) ≠ 0 := by
    exact_mod_cast (NeZero.ne L)
  have he : dispersion g (angle q) ≠ 0 := ne_of_gt hq
  let c : ℝ := 1 / ((L : ℝ) * dispersion g (angle q))
  let h₁ : Site L → ℝ := fun i => c * (planeWave q i).re
  let h₂ : Site L → ℝ := fun i => c * (planeWave q i).im
  have hre (i : Site L) :
      realCoupling_aux g (fun j => (planeWave q j).re) i =
        dispersion g (angle q) * (planeWave q i).re := by
    simpa [realCoupling_aux, couplingForm, Complex.mul_re] using
      congrArg Complex.re (hplane i)
  have him (i : Site L) :
      realCoupling_aux g (fun j => (planeWave q j).im) i =
        dispersion g (angle q) * (planeWave q i).im := by
    simpa [realCoupling_aux, couplingForm, Complex.mul_im] using
      congrArg Complex.im (hplane i)
  have hh₁ (i : Site L) :
      realCoupling_aux g h₁ i = (planeWave q i).re / (L : ℝ) := by
    change realCoupling_aux g (fun j => c * (planeWave q j).re) i = _
    rw [realCoupling_scale_aux, hre]
    dsimp only [c]
    field_simp [hLn, he] <;> ring
  have hh₂ (i : Site L) :
      realCoupling_aux g h₂ i = (planeWave q i).im / (L : ℝ) := by
    change realCoupling_aux g (fun j => c * (planeWave q j).im) i = _
    rw [realCoupling_scale_aux, him]
    dsimp only [c]
    field_simp [hLn, he] <;> ring
  have hunit (i : Site L) :
      (planeWave q i).re ^ 2 + (planeWave q i).im ^ 2 = 1 := by
    have hn : ‖planeWave q i‖ = 1 := by
      simp only [planeWave, Complex.norm_exp, Complex.mul_re,
        Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im,
        Complex.natCast_re, Complex.natCast_im,
        Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul,
        zero_add, add_zero, sub_zero, zero_sub, neg_zero, Real.exp_zero]
    have hn2 := congrArg (fun t : ℝ => t ^ 2) hn
    simp only [Complex.sq_norm, Complex.normSq_apply] at hn2
    nlinarith
  have hpair (i : Site L) :
      h₁ i * realCoupling_aux g h₁ i +
          h₂ i * realCoupling_aux g h₂ i =
        1 / ((L : ℝ) ^ 2 * dispersion g (angle q)) := by
    rw [hh₁ i, hh₂ i]
    dsimp only [h₁, h₂, c]
    calc
      _ = ((planeWave q i).re ^ 2 + (planeWave q i).im ^ 2) /
          ((L : ℝ) ^ 2 * dispersion g (angle q)) := by
        field_simp [hLn, he] <;> ring
      _ = _ := by rw [hunit i]
  have hcard : (Fintype.card (Site L) : ℝ) = (L : ℝ) ^ 2 := by
    simp [Site, pow_two]
  refine ⟨h₁, h₂, ?_, ?_⟩
  · unfold fourierMode realFieldOperator_aux
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hh₁ i, hh₂ i]
    simp only [Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_natCast, smul_smul]
    rw [← add_smul]
    congr 1
    conv_lhs => rw [← Complex.re_add_im (planeWave q i)]
    ring
  · calc
      realFieldCost_aux g h₁ + realFieldCost_aux g h₂ =
          (1 / 2 : ℝ) * ∑ i : Site L,
            (h₁ i * realCoupling_aux g h₁ i +
              h₂ i * realCoupling_aux g h₂ i) := by
        simp only [realFieldCost_aux, Finset.sum_add_distrib, mul_add]
      _ = (1 / 2 : ℝ) * ∑ _i : Site L,
          1 / ((L : ℝ) ^ 2 * dispersion g (angle q)) := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        exact hpair i
      _ = (1 / 2 : ℝ) *
          ((L : ℝ) ^ 2 * (1 / ((L : ℝ) ^ 2 * dispersion g (angle q)))) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      _ = 1 / (2 * dispersion g (angle q)) := by
        field_simp [hLn, he] <;> ring

/-- Field-energy minimality and the plane-wave identity imply the infrared estimate. -/
private lemma infrared_bound_of_field_energy_minimum_aux
    (q : Site L) (hq : 0 < dispersion g (angle q))
    (hmin : ∀ h : Site L → ℝ,
      groundEnergy (hamiltonian L g) ≤
        groundEnergy (shiftedHamiltonian g 2 h))
    (hshift : ∀ h : Site L → ℝ,
      shiftedHamiltonian g 2 h = hamiltonian L g -
        ∑ i, (couplingForm g (fun j => (h j : ℂ)) i * (stag i : ℂ)) • spin 2 i +
        (1 / 2 * ∑ i, (h i : ℂ) * couplingForm g (fun j => (h j : ℂ)) i) • 1)
    (hplane : ∀ i : Site L,
      couplingForm g (planeWave q) i =
        (dispersion g (angle q) : ℂ) * planeWave q i) :
    groundProj (hamiltonian L g) * fourierMode q * groundProj (hamiltonian L g) = 0 ∧
    2 * spectralIntegral (hamiltonian L g) (fourierMode q) (fun ω => ω⁻¹) ≤
      1 / dispersion g (angle q) := by
  obtain ⟨h₁, h₂, hfourier, hcost⟩ :=
    fourier_real_field_decomposition_aux q hq hplane
  have hb₁ := real_field_second_order_aux 2 hmin hshift h₁
  have hb₂ := real_field_second_order_aux 2 hmin hshift h₂
  constructor
  · simp only [hfourier, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      hb₁.1, hb₂.1, smul_zero, add_zero]
  · have hsym := real_groundProj_and_resolvent
      (hamiltonian_isHermitian (L := L) g) (hamiltonian_real (L := L) g)
    rw [spectralIntegral_inv (hamiltonian_isHermitian g), hfourier]
    rw [groundMean_complex_pair_aux
      (realFieldOperator_isHermitian_aux g 2 h₁)
      (realFieldOperator_isHermitian_aux g 2 h₂)
      hsym.1 hsym.2
      (realFieldOperator_two_transpose_aux g h₁)
      (realFieldOperator_two_transpose_aux g h₂), Complex.add_re]
    have hsum := add_le_add hb₁.2 hb₂.2
    have hscaled :=
      mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)
    have htwo :
        (2 : ℝ) * (1 / (2 * dispersion g (angle q))) =
          1 / dispersion g (angle q) := by
      field_simp [ne_of_gt hq] <;> ring
    rw [hcost, htwo] at hscaled
    exact hscaled

/-- The proof of `theorem_1_1_infrared_bound`, see `MainTheorems.lean`. -/
theorem theorem_1_1_infrared_bound_proof (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (q : Site L) (hq : 0 < dispersion g (angle q)) :
    groundProj (hamiltonian L g) * fourierMode q * groundProj (hamiltonian L g) = 0 ∧
    2 * spectralIntegral (hamiltonian L g) (fourierMode q) (fun ω => ω⁻¹) ≤ 1 / dispersion g (angle q) := by
  have hgd := theorem_1_1_gaussian_domination_proof hL h4 hg hg'
  apply infrared_bound_of_field_energy_minimum_aux q hq
  · intro h
    exact shifted_groundEnergy_ge_aux hL h4 hg hg' 2 h
  · exact hgd.2.1 2
  · exact hgd.2.2.1 q

end J1J2NeelLRO
