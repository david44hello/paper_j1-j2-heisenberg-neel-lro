/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import J1J2NeelLRO.Defs.Core
public import J1J2NeelLRO.Defs.Inputs
import J1J2NeelLRO.Proofs.Section2BondRP
import J1J2NeelLRO.Proofs.Section3Bootstrap
import J1J2NeelLRO.Proofs.Section4Marshall
import J1J2NeelLRO.Proofs.Section5CertifiedLRO
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Non-Vacuity Witnesses and Main Paper Headline Theorems (Theorems 1.1–1.4) -/

@[expose] public section
noncomputable section

namespace J1J2NeelLRO.Proofs.Headlines

open Matrix Finset
open scoped ComplexOrder

theorem nv_bond_rp_system_input_proof : Nonempty (BondRPSystemInput 4 (Fin 2)) := by
  refine ⟨{
    hL_even := ⟨2, rfl⟩
    hL_ge4 := le_refl 4
    g := 0
    hg_nonneg := le_refl 0
    hg_le_half := by norm_num
    d := 1
    hd_pos := Nat.zero_lt_one
    m := 0
    Hminus := 0
    hHminus_herm := by simp [Matrix.IsHermitian]
    B := Fin.elim0
    hB_herm := fun ν => Fin.elim0 ν
    hIrred := by
      intro W _ _
      by_cases hbot : W = ⊥
      · exact Or.inl hbot
      · right
        rw [eq_top_iff]
        intro w _
        have hne : ∃ v ∈ W, v ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hbot
          ext v
          simp only [Submodule.mem_bot]
          exact ⟨hall v, fun hv => by rw [hv]; exact W.zero_mem⟩
        rcases hne with ⟨v, hvW, hv0⟩
        have hv00 : v 0 ≠ 0 := by
          intro h0
          apply hv0
          funext i
          fin_cases i
          exact h0
        have hw : w = (w 0 / v 0) • v := by
          funext i
          fin_cases i
          simp [div_mul_cancel₀ _ hv00]
        rw [hw]
        exact W.smul_mem _ hvW
    E0 := 0
    C0 := 1
    hC0_ne := by
      intro h
      have := congr_fun (congr_fun h 0) 0
      simp at this
    hC0_herm := by simp [Matrix.IsHermitian]
    hC0_eig := by simp [liebSchuppOp]
    hC0_ground := fun C _ => by simp [liebSchuppOp]
    hC0_eig_of_min := fun C _ _ => by simp [liebSchuppOp]
    e := ![0, 1]
    he_nonneg := fun n => by fin_cases n <;> norm_num
    hG_nonempty := ⟨0, rfl⟩
    a := fun _ _ => 0
    ha_nonneg := fun _ _ => le_refl 0
    ha_symm := fun _ _ => rfl
    k₁ := Real.pi
    k₂ := Real.pi
    hDuhamel := fun hdisp β _ => by
      have h0 : duhamelChi ![0, 1] (fun _ _ => (0 : ℝ)) β = 0 := by
        simp [duhamelChi]
      rw [h0]
      exact div_nonneg zero_le_one (le_of_lt hdisp)
  }⟩

theorem nv_bootstrap_continuum_input_proof : Nonempty (BootstrapContinuumInput (Fin 2) (Fin 1)) := by
  let μ0 : DiscreteSpectralMeasure (Fin 1) := {
    freqs := ∅
    omega := fun _ => 1
    weight := fun _ => 0
    omega_pos := fun _ h => absurd h (Finset.notMem_empty _)
    weight_nonneg := fun _ h => absurd h (Finset.notMem_empty _)
  }
  refine ⟨{
    k0 := 0
    U := {0}
    hk0_mem := Finset.mem_singleton_self 0
    μ := fun _ => μ0
    g := 0
    hg_nonneg := le_refl 0
    hg_lt_half := by norm_num
    Eg := fun _ => 1
    hEg_pos := fun _ _ => zero_lt_one
    hIR := fun _ _ => by
      simp [DiscreteSpectralMeasure.moment, μ0]
    qL := 0
    hm0_origin := by simp [DiscreteSpectralMeasure.moment, μ0]
    rates := ∅
    hrate_pos := fun _ h => absurd h (Finset.notMem_empty _)
    ψ0 := fun _ => 0
    ψa := fun _ _ => 0
    w := fun _ => 0
    b2 := fun _ => 0
    b4 := fun _ => 0
    lam0 := fun _ => 0
    lam1 := fun _ => 0
    lam3 := fun _ => 0
    lam5 := fun _ => 0
    hlam0_nonneg := fun _ _ => le_refl 0
    hRP_trace := by simp [DiscreteSpectralMeasure.eval, μ0]
    hOuterDom := fun _ _ _ _ => by simp
    K := 0
    Nquad := 0
    dimH := 0
    φ := Fin.elim0
    hφ_nonneg := fun j => Fin.elim0 j
    hφ_cont := fun j => Fin.elim0 j
    Rknot := Fin.elim0
    hRknot_psd := fun j => Fin.elim0 j
    pquad := Fin.elim0
    hpquad_nonneg := fun q => Fin.elim0 q
    θquad := Fin.elim0
    Hquad := Fin.elim0
    hHquad_psd := fun q => Fin.elim0 q
    Fbox := fun _ _ => 0
    eu := 0
    ev := 0
    heu_nonneg := le_refl 0
    hev_nonneg := le_refl 0
    hInterpU := fun _ _ _ _ => by simp [cubicInterp1D]
    hInterpV := fun _ _ _ _ => by simp [cubicInterp1D]
  }⟩

theorem nv_marshall_stability_input_proof : Nonempty MarshallStabilityInput := by
  refine ⟨{
    p := 2
    hp_ge2 := le_refl 2
    d := 1
    hd_pos := le_refl 1
    ρ := 1
    hρ_pos := zero_lt_one
    q := 1
    hq_pos := le_refl 1
    pC := 1
    hpC_pos := le_refl 1
    M := 1 / 2
    hM_eq := by norm_num
    pu := 1
    pv := 1
    hpu_ge := by norm_num
    hpu_le1 := le_refl 1
    hpv_nonneg := zero_le_one
    bSep := 1 / 2
    hbSep_pos := by norm_num
    hbSep_le := le_refl (1 / 2)
    Berr := (1 / 2 : ℝ) ^ 3 * (1 / 2) / 256
    hBerr_eq := rfl
    TSep := 0
    δSep := 0
    ρSep := 1
    hρSep_pos := zero_lt_one
    hT_small := by norm_num
    hδ_small := by norm_num
    hPSD_uv := by norm_num
    reOffDiag := 1
    hOffDiag := by norm_num
    eThermo := fun g => -(668 / 1000 : ℝ) + (39 / 100) * g
    c2S := fun _ => 1 / 12
    e0H0 := fun g => -(668 / 1000 : ℝ) - (11 / 100) * g
    v0 := 1 / 2
    hv0_le := le_refl (1 / 2)
    hEnergySplit := fun g _ => by ring
    hVar0 := fun g hg => by linarith
    hAffine512 := fun g _ hg => by unfold diagAnchorHPrime; linarith
    hCeil512 := fun g hg _ => by unfold mpsCeilingChi512; linarith
    hAffine3072 := fun g _ hg => by unfold diagAnchorHPrime; linarith
    hCeil3072 := fun g hg _ => by unfold mpsCeilingSlab; linarith
  }⟩

theorem nv_certified_lro_input_proof : Nonempty CertifiedLROInput := by
  refine ⟨{
    liminfMx2Slab := fun _ => 1
    liminfMx2Ord := fun _ => 1
    B := certB
    C := certC
    I := certI
    R1 := certR1
    R2 := certR2
    R3 := certR3
    R4 := certR4
    R5 := certR5
    μ0 := certMu0
    μ1 := certMu1
    hB := le_refl _
    hC := le_refl _
    hI_nonneg := by unfold certI; norm_num
    hI := le_refl _
    hR1 := le_refl _
    hR2 := le_refl _
    hR3 := le_refl _
    hR4 := le_refl _
    hR5 := le_refl _
    hμ0_nonneg := by unfold certMu0; norm_num
    hμ0 := le_refl _
    hμ1_nonneg := by unfold certMu1; norm_num
    hμ1 := le_refl _
    hContinuumSlab := fun g hg hg2 => by
      have h1 : 0 ≤ (2 * g / (1 - 2 * g)) * certI := by
        have : 0 < 1 - 2 * g := by linarith
        unfold certI; positivity
      have h2 : 0 ≤ certR1 * g + certR2 * g ^ 2 + certR3 * g ^ 3 +
          certR4 * g ^ 4 + certR5 * g ^ 5 := by
        unfold certR1 certR2 certR3 certR4 certR5; positivity
      have h3 : certB - certC < certNormExact * 1 := by
        unfold certB certC certNormExact; norm_num
      linarith
    hContinuumOrd := fun g hg hg2 => by
      have h1 : 0 ≤ (2 * g / (1 - 2 * g)) * certI := by
        have : 0 < 1 - 2 * g := by linarith
        unfold certI; positivity
      have h2 : 0 ≤ certR1 * g + certR2 * g ^ 2 + certR3 * g ^ 3 +
          certR4 * g ^ 4 + certR5 * g ^ 5 := by
        unfold certR1 certR2 certR3 certR4 certR5; positivity
      have h3 : 0 ≤ (certMu0 + g * certMu1) * (mpsCeilingOrd g - mpsCeilingSlab g) := by
        have hdiff : mpsCeilingOrd g - mpsCeilingSlab g =
            87120 / (10 : ℝ) ^ 10 + (137946 / (10 : ℝ) ^ 10) * g := by
          unfold mpsCeilingOrd mpsCeilingSlab; ring
        rw [hdiff]
        unfold certMu0 certMu1; positivity
      have h4 : certB - certC < certNormExact * 1 := by
        unfold certB certC certNormExact; norm_num
      linarith
  }⟩

theorem thm_1_bond_rp_ir_and_closed_interval_uniqueness_proof
    {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]
    (inp : BondRPSystemInput L ι) :
    (crossingKernel L inp.g).PosSemidef ∧
    (crossingKernelPhys L inp.g).PosSemidef ∧
    (∀ k₁ k₂ : ℝ, 0 ≤ dispersion inp.g k₁ k₂ ∧
      (1 - 2 * inp.g) * dispersion 0 k₁ k₂ ≤ dispersion inp.g k₁ k₂ ∧
      (inp.g < 1 / 2 → (Real.cos k₁ < 1 ∨ Real.cos k₂ < 1) →
        0 < dispersion inp.g k₁ k₂)) ∧
    (0 < dispersion inp.g inp.k₁ inp.k₂ →
      (∀ n m : ι, inp.e n = 0 → inp.e m = 0 → inp.a n m = 0) ∧
      let G := Finset.univ.filter (fun n : ι => inp.e n = 0)
      2 * (((G.card : ℝ)⁻¹) * ∑ n ∈ Gᶜ, ∑ m ∈ G, inp.a n m / inp.e n) ≤
        1 / dispersion inp.g inp.k₁ inp.k₂) ∧
    (∃ P : Matrix (Fin inp.d) (Fin inp.d) ℂ,
      P.PosDef ∧
      liebSchuppOp inp.Hminus inp.B P = (inp.E0 : ℂ) • P ∧
      (∀ C : Matrix (Fin inp.d) (Fin inp.d) ℂ,
        liebSchuppOp inp.Hminus inp.B C = (inp.E0 : ℂ) • C → ∃ c : ℂ, C = c • P) ∧
      (∀ X : Matrix (Fin inp.d) (Fin inp.d) ℂ, X ≠ 0 →
        0 < (P * X * P * Xᴴ).trace.re)) := by
  have hK := Section2BondRP.crossing_kernel_psd_and_singular_boundary_proof
    L inp.hL_even inp.hL_ge4
  have hK_psd := hK.1 inp.g inp.hg_nonneg inp.hg_le_half
  have hD := Section2BondRP.dispersion_factorization_and_envelope_proof
  have hLS := Section2BondRP.lieb_schupp_abs_variational_and_kernel_invariance_proof
    inp.Hminus inp.hHminus_herm inp.B inp.hB_herm
  refine ⟨hK_psd.1, hK_psd.2, ?_, ?_, ?_⟩
  · intro k₁ k₂
    exact ⟨hD.2.1 inp.g k₁ k₂ inp.hg_nonneg inp.hg_le_half,
      hD.2.2.1 inp.g k₁ k₂ inp.hg_nonneg,
      fun hlt hne => hD.2.2.2.1 inp.g k₁ k₂ inp.hg_nonneg hlt hne⟩
  · intro hdisp
    have hDuh := Section2BondRP.duhamel_zero_temp_limit_degeneracy_safe_proof
      inp.e inp.he_nonneg inp.hG_nonempty inp.a inp.ha_nonneg inp.ha_symm
      (1 / dispersion inp.g inp.k₁ inp.k₂) (inp.hDuhamel hdisp)
    exact ⟨hDuh.1, hDuh.2.2⟩
  · let P : Matrix (Fin inp.d) (Fin inp.d) ℂ := hermitianAbs inp.hC0_herm
    have hP_prop := hLS.2.1 inp.C0 inp.hC0_herm
    have hP_psd : P.PosSemidef := hP_prop.1
    have hP_herm : P.IsHermitian := hP_psd.isHermitian
    have hP_ne : P ≠ 0 := by
      intro hP0
      have htr0 : (inp.C0ᴴ * inp.C0).trace = 0 := by
        rw [← hP_prop.2.1]
        change (Pᴴ * P).trace = 0
        rw [hP0]; simp
      have hsum : ∑ i : Fin inp.d, ∑ j : Fin inp.d, Complex.normSq (inp.C0 j i) = 0 := by
        have hre := congr_arg Complex.re htr0
        simp only [Complex.zero_re, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Complex.re_sum] at hre
        have hterm : ∀ i j : Fin inp.d, (star (inp.C0 j i) * inp.C0 j i).re =
            Complex.normSq (inp.C0 j i) := by
          intro i j
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        simp_rw [hterm] at hre
        exact hre
      apply inp.hC0_ne
      ext j i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        Finset.sum_nonneg (fun l _ => Complex.normSq_nonneg _))).mp hsum i (Finset.mem_univ i)
      have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => Complex.normSq_nonneg _)).mp
        hi j (Finset.mem_univ j)
      exact Complex.normSq_eq_zero.mp hij
    have hC0_val : (inp.C0ᴴ * liebSchuppOp inp.Hminus inp.B inp.C0).trace.re =
        inp.E0 * (inp.C0ᴴ * inp.C0).trace.re := by
      rw [inp.hC0_eig, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hP_val_le : (Pᴴ * liebSchuppOp inp.Hminus inp.B P).trace.re ≤
        inp.E0 * (Pᴴ * P).trace.re := by
      have h1 := hP_prop.2.2
      rw [hC0_val, ← hP_prop.2.1] at h1
      exact h1
    have hP_val_ge : inp.E0 * (Pᴴ * P).trace.re ≤
        (Pᴴ * liebSchuppOp inp.Hminus inp.B P).trace.re :=
      inp.hC0_ground P hP_herm
    have hP_eig : liebSchuppOp inp.Hminus inp.B P = (inp.E0 : ℂ) • P :=
      inp.hC0_eig_of_min P hP_herm (le_antisymm hP_val_le hP_val_ge)
    have hU := Section2BondRP.ground_uniqueness_and_strict_bond_rp_proof
      inp.Hminus inp.hHminus_herm inp.B inp.hB_herm inp.hIrred inp.E0 P hP_ne hP_psd hP_eig
    exact ⟨P, hU.1, hP_eig, hU.2.1, fun X hX => (hU.2.2 X hX).1⟩

theorem thm_2_spacetime_laplace_bootstrap_and_bicubic_cert_proof
    {Λ α : Type} [Fintype Λ] [DecidableEq Λ]
    (inp : BootstrapContinuumInput Λ α) :
    (∀ a b ω : ℝ, a ∈ inp.rates → b ∈ inp.rates → 0 < ω →
      1 - a / (ω + a) - b / (ω + b) + (a * b / (a + b)) * (1 / (ω + a) + 1 / (ω + b)) =
        projectedTimeKernel a b ω) ∧
    (let N : ℝ := (Fintype.card Λ : ℝ)
     let outerTerm := N⁻¹ * ∑ k ∈ inp.Uᶜ,
       (inp.lam0 k / (2 * inp.Eg k) + inp.lam1 k * (inp.μ k).moment 1 +
         inp.lam3 k * (inp.μ k).moment 3 + inp.lam5 k * (inp.μ k).moment 5)
     let wholeTerm := N⁻¹ * ∑ k : Λ,
       (inp.w k * (inp.μ k).moment 0 + inp.b2 k * (inp.μ k).moment 2 +
         inp.b4 k * (inp.μ k).moment 4)
     let CL := N⁻¹ * ∑ k ∈ inp.U.erase inp.k0,
         posPart (inp.ψ0 k - inp.w k) * (inp.μ k).moment 0 +
       N⁻¹ * ∑ k ∈ inp.U,
         (posPart (-inp.b2 k) * (inp.μ k).moment 2 + posPart (-inp.b4 k) * (inp.μ k).moment 4 +
           (inp.μ k).eval (fun ω => ∑ a ∈ inp.rates, inp.ψa a k * laplaceFactor a ω))
     (-inp.w inp.k0 + inp.ψ0 inp.k0) * inp.qL ≥ -outerTerm - wholeTerm - CL) ∧
    (Continuous (fun θ : ℝ => ∑ j : Fin inp.K, inp.φ j θ • inp.Rknot j) ∧
      (∀ θ : ℝ, (∑ j : Fin inp.K, inp.φ j θ • inp.Rknot j).PosSemidef)) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |bicubicInterp2D inp.Fbox u v - inp.Fbox u v| ≤
        min (inp.eu + (5 / 3) * inp.ev) ((5 / 3) * inp.eu + inp.ev)) := by
  have hL := Section3Bootstrap.laplace_projected_time_kernel_proof
  have hU := Section3Bootstrap.unbuffered_finite_torus_lower_bound_proof
    inp.k0 inp.U inp.hk0_mem inp.μ inp.Eg inp.hEg_pos inp.hIR inp.qL inp.hm0_origin
    inp.rates inp.ψ0 inp.ψa inp.w inp.b2 inp.b4 inp.lam0 inp.lam1 inp.lam3 inp.lam5
    inp.hlam0_nonneg inp.hRP_trace inp.hOuterDom
  have hH := Section3Bootstrap.hat_basis_primal_dual_psd_proof
    inp.φ inp.hφ_nonneg inp.hφ_cont inp.Rknot inp.hRknot_psd
    inp.pquad inp.hpquad_nonneg inp.θquad inp.Hquad inp.hHquad_psd
  have hB := Section3Bootstrap.bicubic_bernstein_constants_and_tensor_error_proof
  refine ⟨?_, hU, ⟨hH.1, hH.2.1⟩, ?_⟩
  · intro a b ω ha hb hω
    exact (hL.2.1 a b ω (inp.hrate_pos a ha) (inp.hrate_pos b hb) hω).1
  · exact hB.2.2.2.2.2.1 inp.Fbox inp.eu inp.ev inp.heu_nonneg inp.hev_nonneg
      inp.hInterpU inp.hInterpV

theorem thm_3_local_marshall_stability_and_diagonal_ferromagnetism_proof
    (inp : MarshallStabilityInput) :
    (∃ C : ℝ, 0 < C ∧
      ∀ δ ωX ωP : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ ωP →
        (∀ R : ℕ, 1 ≤ R →
          ωX ≥ (connectedB inp.d R (1 / 256) / 4) * ωP -
            (16 / 3 : ℝ) * (16 : ℝ) ^ (inp.p - 1) * (4 : ℝ) ^ (-(R : ℤ)) -
            8 * (1 / 256 : ℝ) * δ / (inp.ρ * connectedB inp.d R (1 / 256))) →
        ωX ≥ -C * δ * (1 + |Real.log δ|) ^ inp.d) ∧
    (inp.bSep ^ 2 * inp.M / 64 ≤ inp.pv ∧
      inp.Berr / 2 ≤ inp.reOffDiag ∧ 0 < inp.Berr / 2) ∧
    (∀ g : ℝ, 0 ≤ g → g ≤ 1 / 3 → 1 / 1500 < inp.c2S g) ∧
    (∀ g : ℝ, 0 ≤ g → g ≤ 1045 / 10000 → 1 / 30 < inp.c2S g ∧ 1 / 5 < 6 * inp.c2S g) ∧
    (∀ g : ℝ, 0 ≤ g → g ≤ 1 / 10 → inp.e0H0 g - inp.e0H0 0 ≤ (2981 / 10000) * g) := by
  have hRate := Section4Marshall.near_linear_sign_loss_rate_proof.2 inp.p inp.d inp.ρ
    inp.hp_ge2 inp.hd_pos inp.hρ_pos
  have hStrict := Section4Marshall.strict_local_marshall_from_separated_bound_proof.{0}.2.1
    inp.M inp.pu inp.pv inp.bSep inp.TSep inp.δSep inp.ρSep inp.reOffDiag
    (by
      rw [inp.hM_eq]
      have hpC : (0 : ℝ) < (inp.pC : ℝ) := Nat.cast_pos.mpr inp.hpC_pos
      positivity)
    inp.hpu_ge inp.hpv_nonneg inp.hbSep_pos inp.hbSep_le inp.hρSep_pos
    (by rw [← inp.hBerr_eq]; exact inp.hT_small)
    (by rw [← inp.hBerr_eq]; exact inp.hδ_small)
    inp.hPSD_uv inp.hOffDiag
  have hDiag := Section4Marshall.certified_diagonal_ferromagnetism_windows_proof
  have hDef := Section4Marshall.energy_defect_variational_bound_proof.2
  refine ⟨hRate, ?_, ?_, ?_, ?_⟩
  · rw [inp.hBerr_eq]
    exact hStrict
  · intro g hg0 hg1
    exact hDiag.2.1 g (inp.eThermo g) (inp.c2S g) hg0 hg1
      (inp.hAffine512 g hg0 hg1) (inp.hCeil512 g hg0 hg1)
  · intro g hg0 hg1
    exact hDiag.2.2.1 g (inp.eThermo g) (inp.c2S g) hg0 hg1
      (inp.hAffine3072 g hg0 hg1) (inp.hCeil3072 g hg0 hg1)
  · intro g hg0 hg1
    have hg1045 : g ≤ 1045 / 10000 := by linarith
    have hc2 := hDiag.2.2.2.2 g (inp.eThermo g) (inp.c2S g) hg0 hg1
      (inp.hAffine3072 g hg0 hg1045) (inp.hCeil3072 g hg0 hg1045)
    have hvar : inp.e0H0 g + g * (6 * inp.c2S g) ≤ inp.e0H0 0 + g * inp.v0 := by
      rw [← inp.hEnergySplit g hg0]
      exact inp.hVar0 g hg0
    have hbound := hDef g (inp.e0H0 0) (inp.e0H0 g) inp.v0 (6 * inp.c2S g) (2019 / 10000)
      hg0 hvar (le_of_lt hc2) inp.hv0_le
    linarith

theorem thm_4_cold_certified_frustrated_neel_lro_proof
    (inp : CertifiedLROInput) :
    (∀ g : ℝ, 0 ≤ g → g ≤ 1 / 20000 →
      9476 / (10 : ℝ) ^ 9 < inp.liminfMx2Slab g ∧
      2842 / (10 : ℝ) ^ 8 < 3 * inp.liminfMx2Slab g) ∧
    (∀ g : ℝ, 0 ≤ g → g ≤ 54 / 1000000 →
      529 / (10 : ℝ) ^ 9 < inp.liminfMx2Slab g ∧
      1587 / (10 : ℝ) ^ 9 < 3 * inp.liminfMx2Slab g) ∧
    (∀ g : ℝ, 0 ≤ g → g ≤ 1 / 25000 →
      3184 / (10 : ℝ) ^ 8 < inp.liminfMx2Slab g ∧
      1776 / (10 : ℝ) ^ 8 < inp.liminfMx2Ord g) ∧
    (∀ g : ℝ, 0 ≤ g → g ≤ 47 / 1000000 →
      211 / (10 : ℝ) ^ 8 < inp.liminfMx2Ord g ∧
      633 / (10 : ℝ) ^ 8 < 3 * inp.liminfMx2Ord g) ∧
    (∀ g : ℝ, 0 ≤ g → g ≤ 1 / 50000 →
      7655 / (10 : ℝ) ^ 8 < inp.liminfMx2Slab g ∧
      6248 / (10 : ℝ) ^ 8 < inp.liminfMx2Ord g) := by
  have hM := Section5CertifiedLRO.monotone_ir_integral_shift_and_master_eq_5_4_proof.2.2
  have hT := Section5CertifiedLRO.table_5_2_certified_lro_endpoints_proof
  have hSlab : ∀ g gb : ℝ, 0 ≤ g → g ≤ gb → gb ≤ 1 / 5000 → 0 ≤ eq54Slab gb →
      eq54Slab gb ≤ inp.liminfMx2Slab g := fun g gb hg hggb hgb hpos =>
    (hM g gb (inp.liminfMx2Slab g) inp.B inp.C inp.I inp.R1 inp.R2 inp.R3 inp.R4 inp.R5
      inp.μ0 inp.μ1 hg hggb (by linarith) inp.hB inp.hC inp.hI_nonneg inp.hI
      inp.hR1 inp.hR2 inp.hR3 inp.hR4 inp.hR5 inp.hμ0_nonneg inp.hμ0 inp.hμ1_nonneg inp.hμ1).1
      hpos (inp.hContinuumSlab g hg (le_trans hggb hgb))
  have hOrd : ∀ g gb : ℝ, 0 ≤ g → g ≤ gb → gb ≤ 1 / 5000 → 0 ≤ eq54Ord gb →
      eq54Ord gb ≤ inp.liminfMx2Ord g := fun g gb hg hggb hgb hpos =>
    (hM g gb (inp.liminfMx2Ord g) inp.B inp.C inp.I inp.R1 inp.R2 inp.R3 inp.R4 inp.R5
      inp.μ0 inp.μ1 hg hggb (by linarith) inp.hB inp.hC inp.hI_nonneg inp.hI
      inp.hR1 inp.hR2 inp.hR3 inp.hR4 inp.hR5 inp.hμ0_nonneg inp.hμ0 inp.hμ1_nonneg inp.hμ1).2
      hpos (inp.hContinuumOrd g hg (le_trans hggb hgb))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg hg1
    have hs := hSlab g (1 / 20000) hg hg1 (by norm_num) (by linarith [hT.2.2.2.2.2.1.1])
    constructor <;> linarith [hT.2.2.2.2.2.1.1, hT.2.2.2.2.2.1.2]
  · intro g hg hg1
    have hs := hSlab g (54 / 1000000) hg hg1 (by norm_num) (by linarith [hT.2.2.2.2.2.2.1])
    constructor <;> linarith [hT.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2]
  · intro g hg hg1
    have hs := hSlab g (1 / 25000) hg hg1 (by norm_num) (by linarith [hT.2.2.1.1])
    have ho := hOrd g (1 / 25000) hg hg1 (by norm_num) (by linarith [hT.2.2.2.1.1])
    constructor <;> linarith [hT.2.2.1.1, hT.2.2.2.1.1]
  · intro g hg hg1
    have ho := hOrd g (47 / 1000000) hg hg1 (by norm_num) (by linarith [hT.2.2.2.2.1.1])
    constructor <;> linarith [hT.2.2.2.2.1.1, hT.2.2.2.2.1.2]
  · intro g hg hg1
    have hs := hSlab g (1 / 50000) hg hg1 (by norm_num) (by linarith [hT.1.1])
    have ho := hOrd g (1 / 50000) hg hg1 (by norm_num) (by linarith [hT.2.1.1])
    constructor <;> linarith [hT.1.1, hT.2.1.1]

end J1J2NeelLRO.Proofs.Headlines
end
