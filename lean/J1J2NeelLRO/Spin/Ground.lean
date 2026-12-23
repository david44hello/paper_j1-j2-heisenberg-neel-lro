-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Defs

/-!
# Ground states, Gibbs states and the spectral measure of a Hermitian matrix
-/

public section

open Matrix Finset Complex Filter
open scoped ComplexOrder

namespace J1J2NeelLRO

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {H : Matrix n n ℂ}

set_option backward.isDefEq.respectTransparency.types false in
/-- The real eigenvalues defined by nonzero eigenvectors are precisely the spectral eigenvalues. -/
private theorem ground_eigenvalue_set_eq_range (hH : H.IsHermitian) :
    {E : ℝ | ∃ v : n → ℂ, v ≠ 0 ∧ H *ᵥ v = (E : ℂ) • v} =
      Set.range hH.eigenvalues := by
  ext E
  constructor
  · rintro ⟨v, hv, heig⟩
    have hEV : Module.End.HasEigenvalue (Matrix.toLpLin 2 2 H) (E : ℂ) := by
      apply Module.End.hasEigenvalue_iff.mpr
      intro hbot
      have hv_mem :
          (WithLp.toLp 2 v : EuclideanSpace ℂ n) ∈
            Module.End.eigenspace (Matrix.toLpLin 2 2 H) (E : ℂ) := by
        rw [Module.End.mem_eigenspace_iff]
        simpa only [Matrix.toLpLin_apply, WithLp.toLp_smul] using!
          congrArg (WithLp.toLp 2) heig
      rw [hbot, Submodule.mem_bot] at hv_mem
      apply hv
      exact congrArg (fun w : EuclideanSpace ℂ n => (w : n → ℂ)) hv_mem
    have hspec : E ∈ spectrum ℝ H := by
      rw [← spectrum.preimage_algebraMap ℂ]
      change (E : ℂ) ∈ spectrum ℂ H
      rw [← Matrix.spectrum_toLpLin 2]
      exact hEV.mem_spectrum
    rwa [hH.spectrum_real_eq_range_eigenvalues] at hspec
  · rintro ⟨i, rfl⟩
    refine ⟨⇑(hH.eigenvectorBasis i), ?_, ?_⟩
    · intro hzero
      apply hH.eigenvectorBasis.toBasis.ne_zero i
      exact congrArg (WithLp.toLp 2) hzero
    · simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ)] using!
        hH.mulVec_eigenvectorBasis i

/-- The infimum defining the ground energy belongs to the finite set of eigenvalues. -/
private theorem groundEnergy_mem_eigenvalue_range (hH : H.IsHermitian) :
    groundEnergy H ∈ Set.range hH.eigenvalues := by
  unfold groundEnergy
  rw [ground_eigenvalue_set_eq_range hH]
  exact (Set.finite_range hH.eigenvalues).isClosed.csInf_mem
    (Set.range_nonempty _) (Set.finite_range hH.eigenvalues).bddBelow

/-- The ground energy is an eigenvalue. -/
theorem exists_ground_vector (hH : H.IsHermitian) : ∃ v : n → ℂ, v ≠ 0 ∧ v ∈ groundSpace H := by
  have hmem := groundEnergy_mem_eigenvalue_range hH
  rw [← ground_eigenvalue_set_eq_range hH] at hmem
  exact hmem

theorem groundEnergy_le_eigenvalue (hH : H.IsHermitian) (i : n) : groundEnergy H ≤ hH.eigenvalues i := by
  unfold groundEnergy
  rw [ground_eigenvalue_set_eq_range hH]
  exact csInf_le (Set.finite_range hH.eigenvalues).bddBelow (Set.mem_range_self i)

theorem groundEnergy_eq_iInf (hH : H.IsHermitian) : ∃ i, hH.eigenvalues i = groundEnergy H := by
  exact groundEnergy_mem_eigenvalue_range hH

/-- Every real function is continuous on the finite real spectrum of a matrix. -/
private theorem continuousOn_ground_matrix_spectrum (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ H) := by
  exact (Matrix.finite_real_spectrum (A := H)).continuousOn f

set_option backward.isDefEq.respectTransparency.types false in
/-- Functional calculus of translation by the ground energy is the shifted matrix. -/
private theorem cfc_sub_groundEnergy_eq (hH : H.IsHermitian) :
    cfc (fun E : ℝ => E - groundEnergy H) H =
      H - (groundEnergy H : ℂ) • 1 := by
  have hid : cfc (fun E : ℝ => E) H = H :=
    cfc_id' ℝ H hH
  have hconst :
      cfc (fun _ : ℝ => groundEnergy H) H =
        (groundEnergy H : ℂ) • (1 : Matrix n n ℂ) := by
    calc
      cfc (fun _ : ℝ => groundEnergy H) H =
          algebraMap ℝ (Matrix n n ℂ) (groundEnergy H) :=
        cfc_const (groundEnergy H) H hH
      _ = (groundEnergy H : ℂ) • (1 : Matrix n n ℂ) := by
        rw [Algebra.algebraMap_eq_smul_one]
        ext i j
        simp [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  calc
    cfc (fun E : ℝ => E - groundEnergy H) H =
        cfc (fun E : ℝ => E) H - cfc (fun _ : ℝ => groundEnergy H) H :=
      cfc_sub (fun E : ℝ => E) (fun _ : ℝ => groundEnergy H) H
        continuous_id.continuousOn continuous_const.continuousOn
    _ = H - (groundEnergy H : ℂ) • 1 :=
      congrArg₂ (fun X Y : Matrix n n ℂ => X - Y) hid hconst

/-- A nonnegative function on the real spectrum gives a positive semidefinite matrix. -/
private theorem ground_cfc_posSemidef_of_nonneg (hH : H.IsHermitian)
    (f : ℝ → ℝ) (hf : ∀ E ∈ spectrum ℝ H, 0 ≤ f E) :
    (cfc f H).PosSemidef := by
  let g : ℝ → ℝ := fun E => Real.sqrt (f E)
  have hg : ContinuousOn g (spectrum ℝ H) :=
    continuousOn_ground_matrix_spectrum g
  have hsq : cfc g H * cfc g H = cfc f H := by
    rw [← cfc_mul g g H hg hg]
    apply cfc_congr
    intro E hE
    exact Real.mul_self_sqrt (hf E hE)
  have hsa : (cfc g H).IsHermitian := by
    change IsSelfAdjoint (cfc g H)
    exact cfc_predicate _ _
  simpa only [hsa.eq, hsq] using
    (Matrix.posSemidef_conjTranspose_mul_self (cfc g H))

theorem sub_groundEnergy_posSemidef (hH : H.IsHermitian) :
    (H - (groundEnergy H : ℂ) • 1).PosSemidef := by
  rw [← cfc_sub_groundEnergy_eq hH]
  apply ground_cfc_posSemidef_of_nonneg hH
  intro E hE
  rw [hH.spectrum_real_eq_range_eigenvalues] at hE
  obtain ⟨i, rfl⟩ := hE
  exact sub_nonneg.mpr (groundEnergy_le_eigenvalue hH i)

/-- The variational principle. -/
theorem groundEnergy_le_rayleigh (hH : H.IsHermitian) (v : n → ℂ) :
    groundEnergy H * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ H *ᵥ v).re := by
  have hshift :
      (H - (groundEnergy H : ℂ) • 1) *ᵥ v =
        H *ᵥ v - (groundEnergy H : ℂ) • v := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib, mul_ite, ite_mul]
  have hdot :
      star v ⬝ᵥ (H - (groundEnergy H : ℂ) • 1) *ᵥ v =
        star v ⬝ᵥ H *ᵥ v - (groundEnergy H : ℂ) * (star v ⬝ᵥ v) := by
    rw [hshift]
    simp [dotProduct, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_left_comm, mul_assoc]
  have hnonneg :
      0 ≤ (star v ⬝ᵥ (H - (groundEnergy H : ℂ) • 1) *ᵥ v).re :=
    (Complex.nonneg_iff.mp
      ((sub_groundEnergy_posSemidef hH).dotProduct_mulVec_nonneg v)).1
  rw [hdot] at hnonneg
  apply sub_nonneg.mp
  simpa only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] using hnonneg

theorem groundProj_isHermitian (hH : H.IsHermitian) : (groundProj H).IsHermitian := by
  change IsSelfAdjoint
    (cfc (fun E : ℝ => if E = groundEnergy H then (1 : ℝ) else 0) H)
  exact cfc_predicate _ _

theorem groundProj_mul_self (hH : H.IsHermitian) : groundProj H * groundProj H = groundProj H := by
  classical
  let f : ℝ → ℝ := fun E => if E = groundEnergy H then 1 else 0
  change cfc f H * cfc f H = cfc f H
  by_cases hf : ContinuousOn f (spectrum ℝ H)
  · rw [← cfc_mul f f H hf hf]
    apply cfc_congr
    intro E hE
    dsimp only [f]
    split_ifs <;> norm_num
  · simp only [cfc_apply_of_not_continuousOn H hf, zero_mul]

theorem mul_groundProj (hH : H.IsHermitian) : H * groundProj H = (groundEnergy H : ℂ) • groundProj H := by
  classical
  let f : ℝ → ℝ := fun E => if E = groundEnergy H then 1 else 0
  change H * cfc f H = (groundEnergy H : ℂ) • cfc f H
  by_cases hf : ContinuousOn f (spectrum ℝ H)
  · have hid : cfc (fun E : ℝ => E) H = H := by
      exact cfc_id' ℝ H hH
    calc
      H * cfc f H = cfc (fun E : ℝ => E) H * cfc f H :=
        congrArg (fun M : Matrix n n ℂ => M * cfc f H) hid.symm
      _ = cfc (fun E : ℝ => E * f E) H :=
        (cfc_mul (fun E : ℝ => E) f H continuous_id.continuousOn hf).symm
      _ = cfc (fun E : ℝ => groundEnergy H * f E) H := by
        apply cfc_congr
        intro E hE
        dsimp only [f]
        split_ifs with h
        · rw [h]
        · simp
      _ = groundEnergy H • cfc f H :=
        cfc_const_mul (groundEnergy H) f H hf
      _ = (groundEnergy H : ℂ) • cfc f H := by
        ext i j
        simp only [Matrix.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)]
        rfl
  · simp only [cfc_apply_of_not_continuousOn H hf, mul_zero, smul_zero]

theorem groundProj_mul (hH : H.IsHermitian) : groundProj H * H = (groundEnergy H : ℂ) • groundProj H := by
  simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
    (groundProj_isHermitian hH).eq, hH.eq] using
    congrArg (fun M : Matrix n n ℂ => Mᴴ) (mul_groundProj hH)

set_option backward.isDefEq.respectTransparency.types false in
/-- The indicator away from the ground energy gives the complementary projection. -/
private theorem cfc_ground_complement (hH : H.IsHermitian) :
    cfc (fun E : ℝ => if E = groundEnergy H then 0 else 1) H =
      1 - groundProj H := by
  classical
  let p : ℝ → ℝ := fun E => if E = groundEnergy H then 1 else 0
  let q : ℝ → ℝ := fun E => if E = groundEnergy H then 0 else 1
  have hfun : (fun E : ℝ => q E + p E) = (fun _ : ℝ => 1) := by
    funext E
    dsimp only [q, p]
    split_ifs <;> norm_num
  have hone :
      cfc (fun _ : ℝ => (1 : ℝ)) H = (1 : Matrix n n ℂ) :=
    cfc_const_one ℝ H hH
  have hadd := cfc_add H q p
    (continuousOn_ground_matrix_spectrum q)
    (continuousOn_ground_matrix_spectrum p)
  rw [hfun] at hadd
  have hadd' : (1 : Matrix n n ℂ) = cfc q H + cfc p H :=
    hone.symm.trans hadd
  change (1 : Matrix n n ℂ) = cfc q H + groundProj H at hadd'
  exact eq_sub_of_add_eq hadd'.symm

/-- The reduced resolvent, the inverse of `H - E` on the vectors orthogonal to the ground states. -/
noncomputable def reducedResolvent (H : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (fun E : ℝ => if E = groundEnergy H then 0 else (E - groundEnergy H)⁻¹) H

theorem reducedResolvent_spec (hH : H.IsHermitian) : (reducedResolvent H).PosSemidef ∧
    (H - (groundEnergy H : ℂ) • 1) * reducedResolvent H = 1 - groundProj H ∧
    reducedResolvent H * (H - (groundEnergy H : ℂ) • 1) = 1 - groundProj H ∧
    groundProj H * reducedResolvent H = 0 ∧ reducedResolvent H * groundProj H = 0 := by
  classical
  let s : ℝ → ℝ := fun E => E - groundEnergy H
  let r : ℝ → ℝ := fun E =>
    if E = groundEnergy H then 0 else (E - groundEnergy H)⁻¹
  let p : ℝ → ℝ := fun E => if E = groundEnergy H then 1 else 0
  have hscont : ContinuousOn s (spectrum ℝ H) :=
    continuousOn_ground_matrix_spectrum s
  have hrcont : ContinuousOn r (spectrum ℝ H) :=
    continuousOn_ground_matrix_spectrum r
  have hpcont : ContinuousOn p (spectrum ℝ H) :=
    continuousOn_ground_matrix_spectrum p
  have hs : cfc s H = H - (groundEnergy H : ℂ) • 1 :=
    cfc_sub_groundEnergy_eq hH
  have hR : reducedResolvent H = cfc r H := rfl
  have hP : groundProj H = cfc p H := rfl
  have hr_nonneg : ∀ E ∈ spectrum ℝ H, 0 ≤ r E := by
    intro E hE
    dsimp only [r]
    split_ifs with he
    · exact le_rfl
    · apply inv_nonneg.mpr
      rw [hH.spectrum_real_eq_range_eigenvalues] at hE
      obtain ⟨i, rfl⟩ := hE
      exact sub_nonneg.mpr (groundEnergy_le_eigenvalue hH i)
  have hpos : (reducedResolvent H).PosSemidef := by
    rw [hR]
    exact ground_cfc_posSemidef_of_nonneg hH r hr_nonneg
  have hsr :
      (H - (groundEnergy H : ℂ) • 1) * reducedResolvent H =
        1 - groundProj H := by
    rw [← hs, hR, ← cfc_mul s r H hscont hrcont]
    calc
      cfc (fun E => s E * r E) H =
          cfc (fun E : ℝ => if E = groundEnergy H then 0 else 1) H := by
        apply cfc_congr
        intro E hE
        by_cases he : E = groundEnergy H
        · simp [s, r, he]
        · simp [s, r, he, sub_ne_zero.mpr he]
      _ = 1 - groundProj H := cfc_ground_complement hH
  have hrs_comm :
      reducedResolvent H * (H - (groundEnergy H : ℂ) • 1) =
        (H - (groundEnergy H : ℂ) • 1) * reducedResolvent H := by
    rw [hR, ← hs, ← cfc_mul r s H hrcont hscont,
      ← cfc_mul s r H hscont hrcont]
    apply cfc_congr
    intro E hE
    exact mul_comm _ _
  have hpr : groundProj H * reducedResolvent H = 0 := by
    rw [hP, hR, ← cfc_mul p r H hpcont hrcont]
    calc
      cfc (fun E => p E * r E) H = cfc (fun _ : ℝ => 0) H := by
        apply cfc_congr
        intro E hE
        dsimp only [p, r]
        split_ifs <;> simp
      _ = 0 := by simp
  have hrp_comm :
      reducedResolvent H * groundProj H = groundProj H * reducedResolvent H := by
    rw [hR, hP, ← cfc_mul r p H hrcont hpcont,
      ← cfc_mul p r H hpcont hrcont]
    apply cfc_congr
    intro E hE
    exact mul_comm _ _
  exact ⟨hpos, hsr, hrs_comm.trans hsr, hpr, hrp_comm.trans hpr⟩

theorem groundProj_mulVec_eq_iff (hH : H.IsHermitian) (v : n → ℂ) : groundProj H *ᵥ v = v ↔ v ∈ groundSpace H := by
  constructor
  · intro hv
    change H *ᵥ v = (groundEnergy H : ℂ) • v
    have hmul :
        H *ᵥ (groundProj H *ᵥ v) =
          ((groundEnergy H : ℂ) • groundProj H) *ᵥ v := by
      simpa only [Matrix.mulVec_mulVec] using
        congrArg (fun M : Matrix n n ℂ => M *ᵥ v) (mul_groundProj hH)
    have hsmul :
        ((groundEnergy H : ℂ) • groundProj H) *ᵥ v =
          (groundEnergy H : ℂ) • (groundProj H *ᵥ v) := by
      ext i
      simp [Matrix.mulVec, dotProduct, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [hsmul, hv] at hmul
    exact hmul
  · intro hv
    have hshift :
        (H - (groundEnergy H : ℂ) • 1) *ᵥ v =
          H *ᵥ v - (groundEnergy H : ℂ) • v := by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply, smul_eq_mul,
        sub_mul, Finset.sum_sub_distrib, mul_ite, ite_mul]
    have hzero : (H - (groundEnergy H : ℂ) • 1) *ᵥ v = 0 := by
      change H *ᵥ v = (groundEnergy H : ℂ) • v at hv
      rw [hshift, hv, sub_self]
    have hcomp : (1 - groundProj H) *ᵥ v = 0 := by
      rw [← (reducedResolvent_spec hH).2.2.1,
        ← Matrix.mulVec_mulVec, hzero]
      simp
    have hcomp_vec :
        (1 - groundProj H) *ᵥ v = v - groundProj H *ᵥ v := by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.one_apply, smul_eq_mul,
        sub_mul, Finset.sum_sub_distrib, mul_ite, ite_mul]
    rw [hcomp_vec] at hcomp
    exact (sub_eq_zero.mp hcomp).symm

theorem groundProj_mulVec_mem (hH : H.IsHermitian) (v : n → ℂ) : groundProj H *ᵥ v ∈ groundSpace H := by
  apply (groundProj_mulVec_eq_iff hH _).mp
  simpa only [Matrix.mulVec_mulVec] using
    congrArg (fun M : Matrix n n ℂ => M *ᵥ v) (groundProj_mul_self hH)

theorem trace_groundProj (hH : H.IsHermitian) : (groundProj H).trace = Module.finrank ℂ (groundSpace H) := by
  have hp : LinearMap.IsProj (groundSpace H) (Matrix.toLin' (groundProj H)) := by
    constructor
    · intro v
      exact groundProj_mulVec_mem hH v
    · intro v hv
      exact (groundProj_mulVec_eq_iff hH v).mpr hv
  simpa only [Matrix.trace_toLin'_eq] using hp.trace

theorem finrank_groundSpace_pos (hH : H.IsHermitian) : 0 < Module.finrank ℂ (groundSpace H) := by
  obtain ⟨v, hv, hmem⟩ := exists_ground_vector hH
  have hv' : (⟨v, hmem⟩ : groundSpace H) ≠ 0 := by
    intro hzero
    apply hv
    exact congrArg (fun w : groundSpace H => (w : n → ℂ)) hzero
  letI : Nontrivial (groundSpace H) := ⟨⟨⟨v, hmem⟩, 0, hv'⟩⟩
  exact Module.finrank_pos (R := ℂ) (M := groundSpace H)

theorem groundProj_posSemidef (hH : H.IsHermitian) : (groundProj H).PosSemidef := by
  simpa only [(groundProj_isHermitian hH).eq, groundProj_mul_self hH] using
    (Matrix.posSemidef_conjTranspose_mul_self (groundProj H))

/-- Every nonzero vector spans a one-dimensional ground space. -/
private theorem groundSpace_exists_smul_of_finrank_eq_one
    (h1 : Module.finrank ℂ (groundSpace H) = 1)
    (ψ : groundSpace H) (hψ : ψ ≠ 0) (w : groundSpace H) :
    ∃ c : ℂ, c • ψ = w := by
  exact (finrank_eq_one_iff_of_nonzero' ψ hψ).mp h1 w

/-- A unique ground state gives a projection of rank one. -/
theorem groundProj_eq_vecMulVec (hH : H.IsHermitian) (h1 : Module.finrank ℂ (groundSpace H) = 1) {ψ : n → ℂ}
    (hψ : ψ ∈ groundSpace H) (hn : star ψ ⬝ᵥ ψ = 1) : groundProj H = vecMulVec ψ (star ψ) := by
  have hψne : ψ ≠ 0 := by
    intro hz
    have hbad : (0 : ℂ) = 1 := by
      simpa [hz] using hn
    exact zero_ne_one hbad
  let ψ₀ : groundSpace H := ⟨ψ, hψ⟩
  have hψ₀ : ψ₀ ≠ 0 := by
    intro hz
    apply hψne
    exact congrArg (fun w : groundSpace H => (w : n → ℂ)) hz
  have hspan (w : groundSpace H) : ∃ c : ℂ, c • ψ₀ = w :=
    groundSpace_exists_smul_of_finrank_eq_one h1 ψ₀ hψ₀ w
  ext i j
  have hcol : (fun k => groundProj H k j) ∈ groundSpace H := by
    change H *ᵥ (fun k => groundProj H k j) =
      (groundEnergy H : ℂ) • (fun k => groundProj H k j)
    exact congrArg (fun M : Matrix n n ℂ => fun k => M k j) (mul_groundProj hH)
  obtain ⟨c, hc⟩ := hspan ⟨_, hcol⟩
  have hcvec : (fun k => groundProj H k j) = c • ψ := by
    exact (congrArg (fun w : groundSpace H => (w : n → ℂ)) hc).symm
  have hcoeff :
      star ψ ⬝ᵥ (fun k => groundProj H k j) = star (ψ j) := by
    calc
      star ψ ⬝ᵥ (fun k => groundProj H k j) =
          star ((groundProj H *ᵥ ψ) j) := by
        change (∑ k, star (ψ k) * groundProj H k j) =
          star (∑ k, groundProj H j k * ψ k)
        rw [star_sum]
        apply Finset.sum_congr rfl
        intro k hk
        have hs : star (groundProj H j k) = groundProj H k j := by
          exact congrArg (fun M : Matrix n n ℂ => M k j)
            (groundProj_isHermitian hH).eq
        simp only [star_mul, hs, mul_comm]
      _ = star (ψ j) :=
        congrArg (fun w : n → ℂ => star (w j))
          ((groundProj_mulVec_eq_iff hH ψ).mpr hψ)
  have hdot_smul : star ψ ⬝ᵥ (c • ψ) = c * (star ψ ⬝ᵥ ψ) := by
    simp [dotProduct, smul_eq_mul, Finset.mul_sum, mul_left_comm, mul_assoc]
  have hcval : c = star (ψ j) := by
    calc
      c = c * (star ψ ⬝ᵥ ψ) := by rw [hn, mul_one]
      _ = star ψ ⬝ᵥ (c • ψ) := hdot_smul.symm
      _ = star ψ ⬝ᵥ (fun k => groundProj H k j) :=
        congrArg (fun w : n → ℂ => star ψ ⬝ᵥ w) hcvec.symm
      _ = star (ψ j) := hcoeff
  change groundProj H i j = ψ i * star (ψ j)
  calc
    groundProj H i j = (c • ψ) i := congrFun hcvec i
    _ = ψ i * star (ψ j) := by
      simp [hcval, smul_eq_mul, mul_comm]

theorem groundMean_one (hH : H.IsHermitian) : groundMean H 1 = 1 := by
  have htrace : (groundProj H).trace ≠ 0 := by
    rw [trace_groundProj hH]
    exact_mod_cast (ne_of_gt (finrank_groundSpace_pos hH))
  simp [groundMean, htrace]

/-- The mean of a positive semidefinite matrix is a nonnegative real number. -/
theorem groundMean_nonneg (hH : H.IsHermitian) {B : Matrix n n ℂ} (hB : B.PosSemidef) : 0 ≤ groundMean H B := by
  have hpos :
      (groundProj H * B * groundProj H).PosSemidef := by
    simpa only [(groundProj_isHermitian hH).eq] using
      hB.mul_mul_conjTranspose_same (groundProj H)
  have htr :
      (groundProj H * B * groundProj H).trace =
        (groundProj H * B).trace := by
    rw [Matrix.trace_mul_comm (groundProj H * B) (groundProj H),
      ← Matrix.mul_assoc, groundProj_mul_self hH]
  have hnum : 0 ≤ (groundProj H * B).trace := by
    rw [← htr]
    exact hpos.trace_nonneg
  change 0 ≤ (groundProj H * B).trace / (groundProj H).trace
  exact div_nonneg hnum (groundProj_posSemidef hH).trace_nonneg

/-- A function of `H` in the eigenbasis of `H`. -/
private theorem cfc_entry (hH : H.IsHermitian) (f : ℝ → ℝ) (i j : n) :
    cfc f H i j = ∑ k, (f (hH.eigenvalues k) : ℂ) * (⇑(hH.eigenvectorBasis k) i * star (⇑(hH.eigenvectorBasis k) j)) := by
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  simp only [Matrix.IsHermitian.eigenvectorUnitary_apply, Function.comp]
  change _ * (f (hH.eigenvalues k) : ℂ) * _ = _
  ring

private theorem trace_cfc_mul (hH : H.IsHermitian) (f : ℝ → ℝ) (B : Matrix n n ℂ) :
    (cfc f H * B).trace = ∑ k, (f (hH.eigenvalues k) : ℂ) *
      (star (⇑(hH.eigenvectorBasis k) : n → ℂ) ⬝ᵥ B *ᵥ (⇑(hH.eigenvectorBasis k) : n → ℂ)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cfc_entry hH, Finset.sum_mul, dotProduct, Matrix.mulVec, Finset.mul_sum,
    Pi.star_apply]
  rw [Finset.sum_comm]
  have h : ∀ j i : n, ∑ k, (f (hH.eigenvalues k) : ℂ) * (⇑(hH.eigenvectorBasis k) i * star (⇑(hH.eigenvectorBasis k) j)) * B j i =
      ∑ k, (f (hH.eigenvalues k) : ℂ) * (star (⇑(hH.eigenvectorBasis k) j) * (B j i * ⇑(hH.eigenvectorBasis k) i)) :=
    fun j i => Finset.sum_congr rfl fun k _ => by ring
  simp only [h]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]

private theorem eigenvector_unit (hH : H.IsHermitian) (k : n) :
    star (⇑(hH.eigenvectorBasis k) : n → ℂ) ⬝ᵥ (⇑(hH.eigenvectorBasis k) : n → ℂ) = 1 := by
  have h := congrFun (congrFun (Unitary.coe_star_mul_self hH.eigenvectorUnitary) k) k
  rw [Matrix.one_apply_eq, Matrix.mul_apply] at h
  exact h

private theorem trace_cfc (hH : H.IsHermitian) (f : ℝ → ℝ) : (cfc f H).trace = ((∑ k, f (hH.eigenvalues k) : ℝ) : ℂ) := by
  have h := trace_cfc_mul hH f 1
  rw [Matrix.mul_one] at h
  rw [h, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.one_mulVec, eigenvector_unit, mul_one]

private theorem tendsto_cfc_of_eigenvalues (hH : H.IsHermitian) {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {l : Filter ℝ}
    (h : ∀ k, Tendsto (fun β => f β (hH.eigenvalues k)) l (nhds (g (hH.eigenvalues k)))) :
    Tendsto (fun β => cfc (f β) H) l (nhds (cfc g H)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simp only [cfc_entry hH]
  exact tendsto_finsetSum _ fun k _ => ((Complex.continuous_ofReal.tendsto _).comp (h k)).mul_const _

section Exponential
open scoped Matrix.Norms.L2Operator

/-- The exponential of `-β (H - e)` as a function of `H`. -/
private theorem exp_neg_smul_sub_eq_cfc (hH : H.IsHermitian) (β e : ℝ) :
    NormedSpace.exp (-(β : ℂ) • (H - (e : ℂ) • 1)) = cfc (fun E : ℝ => Real.exp (-β * (E - e))) H := by
  have hHs : IsSelfAdjoint H := hH
  have h1 : -(β : ℂ) • (H - (e : ℂ) • 1) = cfc (fun E : ℝ => -β * (E - e)) H := by
    rw [cfc_const_mul (-β) (fun E : ℝ => E - e) H, cfc_sub (fun E : ℝ => E) (fun _ => e) H, cfc_id' ℝ H, cfc_const e H,
      Algebra.algebraMap_eq_smul_one, ← Complex.ofReal_neg, Complex.coe_smul, Complex.coe_smul]
  rw [h1, ← CFC.real_exp_eq_normedSpace_exp (cfc_predicate _ _), ← cfc_comp' Real.exp (fun E : ℝ => -β * (E - e)) H]

private theorem exp_neg_smul_eq_cfc (hH : H.IsHermitian) (β : ℝ) :
    NormedSpace.exp (-(β : ℂ) • H) = cfc (fun E : ℝ => Real.exp (-β * E)) H := by
  have h := exp_neg_smul_sub_eq_cfc hH β 0
  simpa using h

end Exponential

/-- The expectation of the adjoint is the conjugate. -/
private theorem groundMean_adjoint (hH : H.IsHermitian) (B : Matrix n n ℂ) : groundMean H Bᴴ = star (groundMean H B) := by
  have hP := groundProj_isHermitian hH
  have h1 : (groundProj H * Bᴴ).trace = star (groundProj H * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hP.eq, Matrix.trace_mul_comm]
  have h2 : (groundProj H).trace = star (groundProj H).trace := by
    rw [← Matrix.trace_conjTranspose, hP.eq]
  rw [groundMean, groundMean, star_div₀, h1, ← h2]

/-- The norm bound for a contraction. -/
theorem norm_groundMean_le (hH : H.IsHermitian) {B : Matrix n n ℂ} (hB : (1 - Bᴴ * B).PosSemidef) :
    ‖groundMean H B‖ ≤ 1 := by
  set z := groundMean H B with hz
  have h1 := (Complex.nonneg_iff.mp (groundMean_nonneg hH (Matrix.posSemidef_conjTranspose_mul_self (B - z • 1)))).1
  have h2 := (Complex.nonneg_iff.mp (groundMean_nonneg hH hB)).1
  have hadd : ∀ C D : Matrix n n ℂ, groundMean H (C - D) = groundMean H C - groundMean H D := fun C D => by
    simp only [groundMean, Matrix.mul_sub, Matrix.trace_sub, sub_div]
  have hsm : ∀ (c : ℂ) (C : Matrix n n ℂ), groundMean H (c • C) = c * groundMean H C := fun c C => by
    simp only [groundMean, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]
  have h3 : (B - z • 1)ᴴ * (B - z • 1) = Bᴴ * B - z • Bᴴ - (star z • B - (star z * z) • 1) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]
    congr 2
    rw [mul_comm]
  rw [h3, hadd, hadd, hadd, hsm, hsm, hsm, groundMean_adjoint hH, groundMean_one hH, ← hz] at h1
  rw [hadd, groundMean_one hH] at h2
  have h4 : (groundMean H (Bᴴ * B) - z * star z - (star z * z - star z * z * 1)).re = (groundMean H (Bᴴ * B)).re - ‖z‖ ^ 2 := by
    have h5 : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.sq_norm, Complex.star_def, Complex.mul_conj]
    rw [mul_one, sub_self, sub_zero, Complex.sub_re, h5, Complex.ofReal_re]
  rw [h4] at h1
  rw [Complex.sub_re, Complex.one_re] at h2
  exact (sq_le_one_iff₀ (norm_nonneg z)).mp (by linarith)

/-- Every matrix commuting with a Hermitian matrix commutes with its ground projection. -/
private theorem groundProj_commutes_with_matrix (hH : H.IsHermitian)
    (B : Matrix n n ℂ) (hBH : B * H = H * B) :
    groundProj H * B = B * groundProj H := by
  have hfix (C : Matrix n n ℂ) (hCH : C * H = H * C) :
      groundProj H * (C * groundProj H) = C * groundProj H := by
    ext i j
    have hp :
        H *ᵥ (fun k => groundProj H k j) =
          (groundEnergy H : ℂ) • (fun k => groundProj H k j) := by
      exact congrArg (fun M : Matrix n n ℂ => fun k => M k j) (mul_groundProj hH)
    have hCp : C *ᵥ (fun k => groundProj H k j) ∈ groundSpace H := by
      change H *ᵥ (C *ᵥ (fun k => groundProj H k j)) =
        (groundEnergy H : ℂ) • (C *ᵥ (fun k => groundProj H k j))
      rw [Matrix.mulVec_mulVec, ← hCH, ← Matrix.mulVec_mulVec,
        hp, Matrix.mulVec_smul]
    exact congrFun ((groundProj_mulVec_eq_iff hH _).mpr hCp) i
  have hBstar : Bᴴ * H = H * Bᴴ := by
    simpa only [Matrix.conjTranspose_mul, hH.eq] using
      (congrArg (fun M : Matrix n n ℂ => Mᴴ) hBH).symm
  have hright :
      groundProj H * (B * groundProj H) = groundProj H * B := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (groundProj_isHermitian hH).eq, Matrix.mul_assoc] using
      congrArg (fun M : Matrix n n ℂ => Mᴴ) (hfix Bᴴ hBstar)
  exact hright.symm.trans (hfix B hBH)

/-- A unitary symmetry of `H` is a symmetry of the ground state. -/
theorem groundMean_conj {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) (hUH : U * H = H * U) (hH : H.IsHermitian)
    (B : Matrix n n ℂ) : groundMean H (U * B * Uᴴ) = groundMean H B := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  have hcomm : groundProj H * U = U * groundProj H :=
    groundProj_commutes_with_matrix hH U hUH
  unfold groundMean
  apply congrArg (fun z : ℂ => z / (groundProj H).trace)
  calc
    (groundProj H * (U * B * Uᴴ)).trace =
        (((groundProj H * U) * B) * Uᴴ).trace := by
      simp only [Matrix.mul_assoc]
    _ = (Uᴴ * ((groundProj H * U) * B)).trace :=
      Matrix.trace_mul_comm _ _
    _ = (Uᴴ * ((U * groundProj H) * B)).trace := by rw [hcomm]
    _ = ((Uᴴ * U) * (groundProj H * B)).trace := by
      simp only [Matrix.mul_assoc]
    _ = (groundProj H * B).trace := by rw [hU', Matrix.one_mul]

theorem trace_exp_pos (hH : H.IsHermitian) (β : ℝ) : 0 < (NormedSpace.exp (-(β : ℂ) • H)).trace := by
  rw [exp_neg_smul_eq_cfc hH, trace_cfc hH]
  exact Complex.zero_lt_real.mpr (Finset.sum_pos (fun k _ => Real.exp_pos _) Finset.univ_nonempty)

/-- Bounds of the partition function by the ground energy. -/
theorem exp_groundEnergy_le_trace_exp (hH : H.IsHermitian) {β : ℝ} (hβ : 0 ≤ β) :
    Real.exp (-β * groundEnergy H) ≤ (NormedSpace.exp (-(β : ℂ) • H)).trace.re ∧
    (NormedSpace.exp (-(β : ℂ) • H)).trace.re ≤ Fintype.card n * Real.exp (-β * groundEnergy H) := by
  rw [exp_neg_smul_eq_cfc hH, trace_cfc hH, Complex.ofReal_re]
  constructor
  · obtain ⟨k, hk⟩ := groundEnergy_eq_iInf hH
    rw [← hk]
    exact Finset.single_le_sum (f := fun k => Real.exp (-β * hH.eigenvalues k)) (fun k _ => (Real.exp_pos _).le) (Finset.mem_univ k)
  · calc ∑ k, Real.exp (-β * hH.eigenvalues k) ≤ ∑ _k : n, Real.exp (-β * groundEnergy H) :=
        Finset.sum_le_sum fun k _ => Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (groundEnergy_le_eigenvalue hH k) (neg_nonpos.mpr hβ))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem tendsto_exp_shifted_aux (hH : H.IsHermitian) :
    Tendsto (fun β : ℝ => NormedSpace.exp (-(β : ℂ) • (H - (groundEnergy H : ℂ) • 1))) atTop (nhds (groundProj H)) := by
  simp only [exp_neg_smul_sub_eq_cfc hH]
  refine tendsto_cfc_of_eigenvalues hH fun k => ?_
  by_cases h : hH.eigenvalues k = groundEnergy H
  · simp [h]
  · have hpos : 0 < hH.eigenvalues k - groundEnergy H :=
      sub_pos.mpr (lt_of_le_of_ne (groundEnergy_le_eigenvalue hH k) (Ne.symm h))
    simp only [if_neg h]
    refine Real.tendsto_exp_atBot.comp ?_
    have h1 : (fun β : ℝ => -β * (hH.eigenvalues k - groundEnergy H)) = fun β => -(β * (hH.eigenvalues k - groundEnergy H)) := by
      funext β; ring
    rw [h1]
    exact tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hpos)

/-- At low temperature the Gibbs state tends to the ground state. -/
theorem tendsto_gibbsMean (hH : H.IsHermitian) (B : Matrix n n ℂ) :
    Tendsto (fun β : ℝ => gibbsMean β H B) atTop (nhds (groundMean H B)) := by
  have hP : (groundProj H).trace ≠ 0 := by
    rw [trace_groundProj hH]
    exact_mod_cast (finrank_groundSpace_pos hH).ne'
  have h1 : ∀ β : ℝ, gibbsMean β H B = (NormedSpace.exp (-(β : ℂ) • (H - (groundEnergy H : ℂ) • 1)) * B).trace /
      (NormedSpace.exp (-(β : ℂ) • (H - (groundEnergy H : ℂ) • 1))).trace := by
    intro β
    have h2 : NormedSpace.exp (-(β : ℂ) • (H - (groundEnergy H : ℂ) • 1)) =
        ((Real.exp (β * groundEnergy H) : ℝ) : ℂ) • NormedSpace.exp (-(β : ℂ) • H) := by
      rw [exp_neg_smul_sub_eq_cfc hH, exp_neg_smul_eq_cfc hH]
      ext i j
      rw [Matrix.smul_apply, cfc_entry hH, cfc_entry hH, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h5 : Real.exp (-β * (hH.eigenvalues k - groundEnergy H)) = Real.exp (β * groundEnergy H) * Real.exp (-β * hH.eigenvalues k) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h5, Complex.ofReal_mul]
      ring
    have h3 : ((Real.exp (β * groundEnergy H) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    rw [h2, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ h3, gibbsMean]
  simp only [h1, groundMean]
  have h4 := tendsto_exp_shifted_aux hH
  have hct : Continuous fun M : Matrix n n ℂ => M.trace := continuous_id.matrix_trace
  have hctB : Continuous fun M : Matrix n n ℂ => (M * B).trace := (continuous_id.matrix_mul continuous_const).matrix_trace
  exact ((hctB.tendsto _).comp h4).div ((hct.tendsto _).comp h4) hP

/-- The spectral integral as a sum over an orthonormal basis of eigenvectors. -/
theorem spectralIntegral_eq_sum (hH : H.IsHermitian) (A : Matrix n n ℂ) (f : ℝ → ℝ) :
    spectralIntegral H A f = (1 / Module.finrank ℂ (groundSpace H) : ℝ) *
      ∑ m, ∑ k, if hH.eigenvalues m = groundEnergy H ∧ hH.eigenvalues k ≠ groundEnergy H then
        ‖star (⇑(hH.eigenvectorBasis k) : n → ℂ) ⬝ᵥ A *ᵥ (⇑(hH.eigenvectorBasis m) : n → ℂ)‖ ^ 2 *
          f (hH.eigenvalues k - groundEnergy H) else 0 := by
  have hdim : (groundProj H).trace = ((Module.finrank ℂ (groundSpace H) : ℝ) : ℂ) := by
    rw [trace_groundProj hH]; norm_num
  have hP : ∀ C : Matrix n n ℂ, (groundProj H * C).trace = ∑ m, ((if hH.eigenvalues m = groundEnergy H then (1 : ℝ) else 0 : ℝ) : ℂ) *
      (star (⇑(hH.eigenvectorBasis m) : n → ℂ) ⬝ᵥ C *ᵥ (⇑(hH.eigenvectorBasis m) : n → ℂ)) := fun C => trace_cfc_mul hH _ C
  set g : ℝ → ℝ := fun E => if E = groundEnergy H then 0 else f (E - groundEnergy H) with hg
  -- the quadratic form of a function of `H`
  have hquad : ∀ w : n → ℂ, star w ⬝ᵥ cfc g H *ᵥ w = ((∑ k, g (hH.eigenvalues k) * ‖star (⇑(hH.eigenvectorBasis k) : n → ℂ) ⬝ᵥ w‖ ^ 2 : ℝ) : ℂ) := by
    intro w
    have h1 : ∀ k, ((‖star (⇑(hH.eigenvectorBasis k) : n → ℂ) ⬝ᵥ w‖ ^ 2 : ℝ) : ℂ) =
        (∑ i, star (w i) * ⇑(hH.eigenvectorBasis k) i) * ∑ j, star (⇑(hH.eigenvectorBasis k) j) * w j := by
      intro k
      rw [Complex.sq_norm, ← Complex.mul_conj, mul_comm]
      congr 1
      simp only [dotProduct, map_sum, map_mul, Pi.star_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.conj_conj, mul_comm]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, h1, Finset.sum_mul_sum, Finset.mul_sum]
    simp only [dotProduct, Matrix.mulVec, cfc_entry hH, Finset.sum_mul, Finset.mul_sum, Pi.star_apply]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hterm : ∀ m, star (⇑(hH.eigenvectorBasis m) : n → ℂ) ⬝ᵥ (Aᴴ * cfc g H * A) *ᵥ (⇑(hH.eigenvectorBasis m) : n → ℂ) =
      ((∑ k, g (hH.eigenvalues k) * ‖star (⇑(hH.eigenvectorBasis k) : n → ℂ) ⬝ᵥ A *ᵥ (⇑(hH.eigenvectorBasis m) : n → ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    intro m
    rw [← hquad]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  unfold spectralIntegral groundMean
  change ((groundProj H * (Aᴴ * cfc g H * A)).trace / (groundProj H).trace).re = _
  rw [hP, hdim]
  simp only [hterm, ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [div_eq_inv_mul, ← one_div]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hm : hH.eigenvalues m = groundEnergy H
  · by_cases hk : hH.eigenvalues k = groundEnergy H
    · simp [hg, hm, hk]
    · rw [if_pos hm, one_mul, if_pos ⟨hm, hk⟩]
      simp only [hg, if_neg hk]
      ring
  · rw [if_neg hm, if_neg (fun h => hm h.1), zero_mul]

theorem spectralIntegral_add (hH : H.IsHermitian) (A : Matrix n n ℂ) (f₁ f₂ : ℝ → ℝ) :
    spectralIntegral H A (fun ω => f₁ ω + f₂ ω) = spectralIntegral H A f₁ + spectralIntegral H A f₂ := by
  rw [spectralIntegral_eq_sum hH A, spectralIntegral_eq_sum hH A,
    spectralIntegral_eq_sum hH A, ← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  split_ifs <;> ring

theorem spectralIntegral_const_mul (hH : H.IsHermitian) (A : Matrix n n ℂ) (c : ℝ) (f : ℝ → ℝ) :
    spectralIntegral H A (fun ω => c * f ω) = c * spectralIntegral H A f := by
  rw [spectralIntegral_eq_sum hH A, spectralIntegral_eq_sum hH A]
  rw [mul_left_comm c]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  split_ifs <;> ring

theorem spectralIntegral_mono (hH : H.IsHermitian) (A : Matrix n n ℂ) {f₁ f₂ : ℝ → ℝ}
    (h : ∀ ω, 0 < ω → f₁ ω ≤ f₂ ω) : spectralIntegral H A f₁ ≤ spectralIntegral H A f₂ := by
  rw [spectralIntegral_eq_sum hH A, spectralIntegral_eq_sum hH A]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro m hm
  apply Finset.sum_le_sum
  intro k hk
  split_ifs with hmk
  · have hgap : 0 < hH.eigenvalues k - groundEnergy H := by
      have hmin := groundEnergy_le_eigenvalue hH k
      by_contra hnonpos
      apply hmk.2
      linarith
    exact mul_le_mul_of_nonneg_left (h _ hgap) (sq_nonneg _)
  · exact le_rfl

theorem spectralIntegral_congr (hH : H.IsHermitian) (A : Matrix n n ℂ) {f₁ f₂ : ℝ → ℝ}
    (h : ∀ ω, 0 < ω → f₁ ω = f₂ ω) : spectralIntegral H A f₁ = spectralIntegral H A f₂ := by
  apply le_antisymm
  · apply spectralIntegral_mono hH A
    intro ω hω
    exact le_of_eq (h ω hω)
  · apply spectralIntegral_mono hH A
    intro ω hω
    exact le_of_eq (h ω hω).symm

/-- A function nonnegative on positive energies has nonnegative spectral integral. -/
private theorem spectralIntegral_nonneg_of_nonneg (hH : H.IsHermitian)
    (A : Matrix n n ℂ) (f : ℝ → ℝ) (hf : ∀ ω, 0 < ω → 0 ≤ f ω) :
    0 ≤ spectralIntegral H A f := by
  have hz : spectralIntegral H A (fun _ => 0) = 0 := by
    simpa only [zero_mul] using
      (spectralIntegral_const_mul hH A 0 (fun _ => (0 : ℝ)))
  calc
    0 = spectralIntegral H A (fun _ => 0) := hz.symm
    _ ≤ spectralIntegral H A f := spectralIntegral_mono hH A hf

/-- Cauchy-Schwarz for the spectral measure. -/
theorem spectralIntegral_cauchy_schwarz (hH : H.IsHermitian) (A : Matrix n n ℂ) (f₁ f₂ : ℝ → ℝ) :
    spectralIntegral H A (fun ω => f₁ ω * f₂ ω) ^ 2 ≤
      spectralIntegral H A (fun ω => f₁ ω ^ 2) * spectralIntegral H A (fun ω => f₂ ω ^ 2) := by
  let a : ℝ := spectralIntegral H A (fun ω => f₁ ω ^ 2)
  let b : ℝ := spectralIntegral H A (fun ω => f₁ ω * f₂ ω)
  let c : ℝ := spectralIntegral H A (fun ω => f₂ ω ^ 2)
  change b ^ 2 ≤ a * c
  have ha : 0 ≤ a :=
    spectralIntegral_nonneg_of_nonneg hH A (fun ω => f₁ ω ^ 2)
      (fun ω _ => sq_nonneg (f₁ ω))
  have hc : 0 ≤ c :=
    spectralIntegral_nonneg_of_nonneg hH A (fun ω => f₂ ω ^ 2)
      (fun ω _ => sq_nonneg (f₂ ω))
  have hq (x y : ℝ) :
      0 ≤ x ^ 2 * a + (2 * x * y) * b + y ^ 2 * c := by
    have hp := spectralIntegral_nonneg_of_nonneg hH A
      (fun ω => (x * f₁ ω + y * f₂ ω) ^ 2)
      (fun ω _ => sq_nonneg (x * f₁ ω + y * f₂ ω))
    have heq :
        (fun ω => (x * f₁ ω + y * f₂ ω) ^ 2) =
          (fun ω => (x ^ 2 * f₁ ω ^ 2 + (2 * x * y) * (f₁ ω * f₂ ω)) +
            y ^ 2 * f₂ ω ^ 2) := by
      funext ω
      ring
    rw [heq, spectralIntegral_add hH A, spectralIntegral_add hH A,
      spectralIntegral_const_mul hH A, spectralIntegral_const_mul hH A,
      spectralIntegral_const_mul hH A] at hp
    exact hp
  rcases eq_or_lt_of_le ha with ha0 | ha_pos
  · have haz : a = 0 := ha0.symm
    have hq0 := hq (-(c + 1)) b
    have hcb : 0 ≤ c * b ^ 2 := mul_nonneg hc (sq_nonneg b)
    rw [haz] at hq0 ⊢
    nlinarith only [hq0, hcb]
  · have hprod : 0 ≤ a * (a * c - b ^ 2) := by
      nlinarith only [hq b (-a)]
    have hdet : 0 ≤ a * c - b ^ 2 := by
      by_contra hneg
      have hpneg : a * (a * c - b ^ 2) < 0 :=
        mul_neg_of_pos_of_neg ha_pos (lt_of_not_ge hneg)
      linarith only [hprod, hpneg]
    linarith only [hdet]

/-- The total mass, without the part between ground states. -/
theorem spectralIntegral_one (hH : H.IsHermitian) (A : Matrix n n ℂ) :
    spectralIntegral H A (fun _ => 1) = (groundMean H (Aᴴ * A) - groundMean H (Aᴴ * groundProj H * A)).re := by
  unfold spectralIntegral
  rw [cfc_ground_complement hH]
  have harg :
      Aᴴ * (1 - groundProj H) * A =
        Aᴴ * A - Aᴴ * groundProj H * A := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  rw [harg]
  simp only [groundMean, Matrix.mul_sub, Matrix.trace_sub, sub_div]

/-- The moments of positive order. -/
theorem spectralIntegral_pow (hH : H.IsHermitian) (A : Matrix n n ℂ) {j : ℕ} (hj : j ≠ 0) :
    spectralIntegral H A (fun ω => ω ^ j) = (groundMean H (Aᴴ * (H - (groundEnergy H : ℂ) • 1) ^ j * A)).re := by
  classical
  have hfc :
      cfc (fun E : ℝ => if E = groundEnergy H then 0 else (E - groundEnergy H) ^ j) H =
        (H - (groundEnergy H : ℂ) • 1) ^ j := by
    calc
      cfc (fun E : ℝ => if E = groundEnergy H then 0 else (E - groundEnergy H) ^ j) H =
          cfc (fun E : ℝ => (E - groundEnergy H) ^ j) H := by
        apply cfc_congr
        intro E hE
        by_cases he : E = groundEnergy H
        · simp [he, hj]
        · simp [he]
      _ = cfc (fun E : ℝ => E - groundEnergy H) H ^ j :=
        cfc_pow (fun E : ℝ => E - groundEnergy H) j H
          (continuous_id.sub continuous_const).continuousOn hH
      _ = (H - (groundEnergy H : ℂ) • 1) ^ j := by
        rw [cfc_sub_groundEnergy_eq hH]
  unfold spectralIntegral
  rw [hfc]

theorem spectralIntegral_inv (hH : H.IsHermitian) (A : Matrix n n ℂ) :
    spectralIntegral H A (fun ω => ω⁻¹) = (groundMean H (Aᴴ * reducedResolvent H * A)).re := by
  rfl

/-- For a Hermitian matrix with real entries the projection and the reduced resolvent are real symmetric. -/
theorem real_groundProj_and_resolvent (hH : H.IsHermitian) (hr : ∀ i j, (H i j).im = 0) :
    (groundProj H)ᵀ = groundProj H ∧ (reducedResolvent H)ᵀ = reducedResolvent H := by
  have hT : Hᵀ = H := by
    ext i j
    have h1 := hH.apply i j
    rw [Matrix.transpose_apply, ← h1, Complex.star_def, Complex.conj_eq_iff_im.mpr (hr j i)]
  have key : ∀ f : ℝ → ℝ, (cfc f H)ᵀ = cfc f H := by
    intro f
    classical
    set s : Finset ℝ := Finset.univ.image hH.eigenvalues with hs
    set q : Polynomial ℝ := Lagrange.interpolate s id f with hq
    have h1 : cfc f H = cfc (fun x => q.eval x) H := by
      ext i j
      rw [cfc_entry hH, cfc_entry hH]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h2 : q.eval (hH.eigenvalues k) = f (hH.eigenvalues k) :=
        Lagrange.eval_interpolate_at_node f (Function.injective_id.injOn) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      rw [h2]
    have h3 : cfc (fun x => q.eval x) H = Polynomial.aeval H q := cfc_polynomial q H hH
    rw [h1, h3, Polynomial.aeval_eq_sum_range, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.transpose_smul, Matrix.transpose_pow, hT]
  exact ⟨key _, key _⟩

/-- A polynomial of degree four without constant term that is nonnegative everywhere has no linear term and a nonnegative quadratic one. -/
private theorem quartic_nonneg {a b d e : ℝ} (h : ∀ t : ℝ, 0 ≤ t * a + t ^ 2 * b + t ^ 3 * d + t ^ 4 * e) : a = 0 ∧ 0 ≤ b := by
  have hside : ∀ a b d e : ℝ, (∀ t : ℝ, 0 ≤ t * a + t ^ 2 * b + t ^ 3 * d + t ^ 4 * e) → 0 ≤ a := by
    intro a b d e h
    have hc : Continuous fun t : ℝ => a + t * b + t ^ 2 * d + t ^ 3 * e := by fun_prop
    have h3 : Tendsto (fun t : ℝ => a + t * b + t ^ 2 * d + t ^ 3 * e) (nhdsWithin 0 (Set.Ioi 0)) (nhds (a + 0 * b + 0 ^ 2 * d + 0 ^ 3 * e)) :=
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h4 := ge_of_tendsto h3 (b := 0) (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => by
      have h2 : 0 ≤ t * (a + t * b + t ^ 2 * d + t ^ 3 * e) := by have := h t; linarith [this, (by ring : t * (a + t * b + t ^ 2 * d + t ^ 3 * e) = t * a + t ^ 2 * b + t ^ 3 * d + t ^ 4 * e)]
      exact nonneg_of_mul_nonneg_right h2 ht)
    simpa using h4
  have ha : a = 0 := by
    refine le_antisymm ?_ (hside a b d e h)
    have h1 := hside (-a) b (-d) e fun t => by have := h (-t); linarith [this, (by ring : -t * a + (-t) ^ 2 * b + (-t) ^ 3 * d + (-t) ^ 4 * e = t * -a + t ^ 2 * b + t ^ 3 * -d + t ^ 4 * e)]
    linarith
  refine ⟨ha, ?_⟩
  subst ha
  have hc : Continuous fun t : ℝ => b + t * d + t ^ 2 * e := by fun_prop
  have h1 : ∀ t : ℝ, t ≠ 0 → 0 ≤ b + t * d + t ^ 2 * e := by
    intro t ht
    have h2 : 0 ≤ t ^ 2 * (b + t * d + t ^ 2 * e) := by have := h t; nlinarith
    exact nonneg_of_mul_nonneg_right h2 (by positivity)
  have h3 : Tendsto (fun t : ℝ => b + t * d + t ^ 2 * e) (nhdsWithin 0 {0}ᶜ) (nhds (b + 0 * d + 0 ^ 2 * e)) :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h4 := ge_of_tendsto h3 (eventually_nhdsWithin_of_forall fun t ht => h1 t ht)
  simpa using h4

/-- **Second order perturbation.** If the ground energy of `H - t V + t² c` is at least the one of `H` for all real `t`,
then `V` has no matrix elements between ground states, and the reduced resolvent is bounded. -/
theorem second_order_bound (hH : H.IsHermitian) {V : Matrix n n ℂ} (hV : V.IsHermitian) {c : ℝ}
    (h : ∀ t : ℝ, groundEnergy H ≤ groundEnergy (H - (t : ℂ) • V + ((t ^ 2 * c : ℝ) : ℂ) • 1)) :
    groundProj H * V * groundProj H = 0 ∧ (groundMean H (V * reducedResolvent H * V)).re ≤ c := by
  set P := groundProj H with hPdef
  set S := reducedResolvent H with hSdef
  set K := H - (groundEnergy H : ℂ) • (1 : Matrix n n ℂ) with hK
  have hP : P.IsHermitian := groundProj_isHermitian hH
  have hPP : P * P = P := groundProj_mul_self hH
  obtain ⟨hS0, hKS, hSK, hPS, hSP⟩ := reducedResolvent_spec hH
  rw [← hSdef, ← hK] at hKS hSK
  rw [← hPdef] at hKS hSK hPS hSP
  rw [← hSdef] at hPS hSP hS0
  have hSh : S.IsHermitian := hS0.isHermitian
  have hKP : K * P = 0 := by
    rw [hK, Matrix.sub_mul, mul_groundProj hH, Matrix.smul_mul, Matrix.one_mul, sub_self]
  have hPK : P * K = 0 := by
    rw [hK, Matrix.mul_sub, groundProj_mul hH, Matrix.mul_smul, Matrix.mul_one, sub_self]
  have hSKS : S * K * S = S := by rw [hSK, Matrix.sub_mul, hPS, Matrix.one_mul, sub_zero]
  -- the shifted matrix with the parameter is positive
  have hpos : ∀ t : ℝ, (K - (t : ℂ) • V + ((t ^ 2 * c : ℝ) : ℂ) • 1).PosSemidef := by
    intro t
    set M := H - (t : ℂ) • V + ((t ^ 2 * c : ℝ) : ℂ) • (1 : Matrix n n ℂ) with hM
    have hr : ∀ (x : ℝ) (A : Matrix n n ℂ), A.IsHermitian → ((x : ℂ) • A).IsHermitian := by
      intro x A hA
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq]
      congr 1
      exact Complex.conj_ofReal x
    have hMh : M.IsHermitian := (hH.sub (hr t V hV)).add (hr _ _ Matrix.isHermitian_one)
    have h1 := sub_groundEnergy_posSemidef hMh
    have h2 : ((groundEnergy M - groundEnergy H : ℝ) : ℂ) • (1 : Matrix n n ℂ) |>.PosSemidef :=
      Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr (h t)))
    have h3 := h1.add h2
    have h4 : M - (groundEnergy M : ℂ) • 1 + ((groundEnergy M - groundEnergy H : ℝ) : ℂ) • (1 : Matrix n n ℂ) =
        K - (t : ℂ) • V + ((t ^ 2 * c : ℝ) : ℂ) • 1 := by
      rw [hM, hK, Complex.ofReal_sub, sub_smul]
      abel
    rwa [h4] at h3
  set A₃ := P * V * S * V * S * V * P with hA₃
  set A₄ := P * V * S * S * V * P with hA₄
  have hexp : ∀ t : ℝ, (P + (t : ℂ) • (S * V * P))ᴴ * (K - (t : ℂ) • V + ((t ^ 2 * c : ℝ) : ℂ) • 1) * (P + (t : ℂ) • (S * V * P)) =
      (t : ℂ) • (-(P * V * P)) + ((t ^ 2 : ℝ) : ℂ) • ((c : ℂ) • P - P * V * S * V * P) + ((t ^ 3 : ℝ) : ℂ) • (-A₃) +
        ((t ^ 4 : ℝ) : ℂ) • ((c : ℂ) • A₄) := by
    intro t
    have hct : (P + (t : ℂ) • (S * V * P))ᴴ = P + (t : ℂ) • (P * V * S) := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP.eq, hSh.eq, hV.eq,
        Matrix.mul_assoc]
      congr 2
      exact Complex.conj_ofReal t
    -- the products that occur
    have e1 : P * K * P = 0 := by rw [hPK, Matrix.zero_mul]
    have e2 : P * K * (S * V * P) = 0 := by rw [hPK, Matrix.zero_mul]
    have e3 : P * V * S * K * P = 0 := by rw [Matrix.mul_assoc, hKP, Matrix.mul_zero]
    have e4 : P * V * S * K * (S * V * P) = P * V * S * V * P := by
      calc P * V * S * K * (S * V * P) = P * V * (S * K * S) * V * P := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hSKS]
    have e5 : P * (S * V * P) = 0 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc P S, hPS, Matrix.zero_mul]
    have e6 : P * V * S * P = 0 := by rw [Matrix.mul_assoc, hSP, Matrix.mul_zero]
    have e7 : P * V * (S * V * P) = P * V * S * V * P := by simp only [Matrix.mul_assoc]
    have e8 : P * V * S * V * (S * V * P) = A₃ := by rw [hA₃]; simp only [Matrix.mul_assoc]
    have e9 : P * V * S * (S * V * P) = A₄ := by rw [hA₄]; simp only [Matrix.mul_assoc]
    rw [hct]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      e1, e2, e3, e4, e5, e6, e7, e8, e9, hPP, smul_zero]
    push_cast
    module
  -- the quadratic forms
  have hquad : ∀ x : n → ℂ, (star x ⬝ᵥ (-(P * V * P)) *ᵥ x).re = 0 ∧ 0 ≤ (star x ⬝ᵥ ((c : ℂ) • P - P * V * S * V * P) *ᵥ x).re := by
    intro x
    refine quartic_nonneg (d := (star x ⬝ᵥ (-A₃) *ᵥ x).re) (e := (star x ⬝ᵥ ((c : ℂ) • A₄) *ᵥ x).re) fun t => ?_
    have h1 := (hpos t).conjTranspose_mul_mul_same (P + (t : ℂ) • (S * V * P))
    have h2 := (Complex.nonneg_iff.mp (h1.dotProduct_mulVec_nonneg x)).1
    rw [hexp t] at h2
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul] at h2 ⊢
    linarith
  have hPVPh : (P * V * P).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP.eq, hV.eq, Matrix.mul_assoc]
  constructor
  · have him : ∀ x : n → ℂ, (star x ⬝ᵥ (P * V * P) *ᵥ x).im = 0 := fun x => hPVPh.im_star_dotProduct_mulVec_self x
    have h0 : ∀ x : n → ℂ, star x ⬝ᵥ (P * V * P) *ᵥ x = 0 := by
      intro x
      refine Complex.ext ?_ (him x)
      have := (hquad x).1
      rw [Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re] at this
      simpa using this
    have h1 : (P * V * P).PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hPVPh fun x => by rw [h0]
    refine (Matrix.PosSemidef.trace_eq_zero_iff h1).mp ?_
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h2 := h0 (Pi.single i 1)
    simpa using h2
  · have htr : 0 ≤ ((c : ℂ) • P - P * V * S * V * P).trace.re := by
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      have h2 := (hquad (Pi.single i 1)).2
      simpa using h2
    have h1 : (P * V * S * V * P).trace = (P * (V * S * V)).trace := by
      rw [Matrix.trace_mul_comm]
      calc (P * (P * V * S * V)).trace = ((P * P) * (V * S * V)).trace := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hPP]
    have hdim : P.trace = ((Module.finrank ℂ (groundSpace H) : ℝ) : ℂ) := by
      rw [hPdef, trace_groundProj hH]; norm_num
    have hdpos : (0 : ℝ) < Module.finrank ℂ (groundSpace H) := by exact_mod_cast finrank_groundSpace_pos hH
    rw [Matrix.trace_sub, Matrix.trace_smul, h1, hdim, smul_eq_mul, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re] at htr
    rw [groundMean, ← hPdef, hdim, Complex.div_ofReal_re, div_le_iff₀ hdpos]
    linarith

end J1J2NeelLRO
