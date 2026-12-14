/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import J1J2NeelLRO.Defs.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt

/-! # Section 5 Proofs: Cold-Certified Continuum Frustrated Néel LRO -/

@[expose] public section
noncomputable section

namespace J1J2NeelLRO.Proofs.Section5CertifiedLRO

open Finset

theorem four_site_corner_rp_elimination_proof
    (Bc q RD RXZ Rdiff : ℝ)
    (hID : -(2 : ℝ) ^ 38 * Bc =
      (1559513 / 3 : ℝ) * RD + 825980 * RXZ + 3603448 * Rdiff)
    (hRD : 9 * q ^ 2 ≤ RD) (hRXZ : 0 ≤ RXZ) (hRdiff : 0 ≤ Rdiff) :
    Bc ≤ (4678539 / (2 : ℝ) ^ 38) * (1 / 25 - 2 * q / 5) := by
  have hsq : 0 ≤ (q - 1 / 5) ^ 2 := sq_nonneg _
  have hRD' : 9 * (2 * q / 5 - 1 / 25) ≤ RD := by nlinarith
  have hpow : (0 : ℝ) < (2 : ℝ) ^ 38 := by positivity
  have hmul : (4678539 : ℝ) * (2 * q / 5 - 1 / 25) ≤ -(2 : ℝ) ^ 38 * Bc := by
    linarith
  have hbc : (2 : ℝ) ^ 38 * Bc ≤ 4678539 * (1 / 25 - 2 * q / 5) := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀' hpow]
  exact hbc

theorem affine_dual_witness_residual_and_unit_pauli_proof :
    (∀ {E : Type*} [AddCommMonoid E] [Module ℝ E]
      (K : ConvexCone ℝ E) (z0 z1 : E),
      z0 ∈ K → z1 ∈ K → ∀ g : ℝ, 0 < g → z0 + g • z1 ∈ K) ∧
    (∀ {W R : Type*} [Fintype W] [Fintype R]
      (F0 F1 F2 F3 F4 F5 H : W → ℝ)
      (A0 A1 : R → W → ℝ) (z0 z1 : R → ℝ) (g : ℝ) (w : W),
      let at0 := fun z : R → ℝ => ∑ i : R, A0 i w * z i
      let at1 := fun z : R → ℝ => ∑ i : R, A1 i w * z i
      (F0 w + g * F1 w + g ^ 2 * F2 w + g ^ 3 * F3 w + g ^ 4 * F4 w + g ^ 5 * F5 w) -
        (∑ i : R, (z0 i + g * z1 i) * (A0 i w + g * A1 i w)) - H w =
      (F0 w - at0 z0 - H w) + g * (F1 w - at1 z0 - at0 z1) +
        g ^ 2 * (F2 w - at1 z1) + g ^ 3 * F3 w + g ^ 4 * F4 w + g ^ 5 * F5 w) ∧
    (∀ {W : Type*} [Fintype W] [DecidableEq W]
      (idW : W) (r y : W → ℝ),
      y idW = 1 → (∀ w : W, w ≠ idW → |y w| ≤ 1) →
      -pauliDualLoss idW r ≤ ∑ w : W, r w * y w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ K z0 z1 hz0 hz1 g hg
    exact K.add_mem hz0 (K.smul_mem hg hz1)
  · intro W R _ _ F0 F1 F2 F3 F4 F5 H A0 A1 z0 z1 g w
    have hsum :
        (∑ i : R, (z0 i + g * z1 i) * (A0 i w + g * A1 i w)) =
          (∑ i : R, A0 i w * z0 i) +
            g * ((∑ i : R, A1 i w * z0 i) + (∑ i : R, A0 i w * z1 i)) +
            g ^ 2 * (∑ i : R, A1 i w * z1 i) := by
      have hterm : ∀ i : R,
          (z0 i + g * z1 i) * (A0 i w + g * A1 i w) =
            A0 i w * z0 i + g * (A1 i w * z0 i + A0 i w * z1 i) + g ^ 2 * (A1 i w * z1 i) := by
        intro i; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_add_distrib]
    dsimp only
    rw [hsum]
    ring
  · intro W _ _ idW r y hid hy
    unfold pauliDualLoss
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idW), hid, mul_one]
    have hle : ∑ w ∈ Finset.univ.erase idW, (-|r w|) ≤ ∑ w ∈ Finset.univ.erase idW, r w * y w := by
      apply Finset.sum_le_sum
      intro w hw
      have hne : w ≠ idW := (Finset.mem_erase.mp hw).1
      have h1 : |r w * y w| ≤ |r w| := by
        rw [abs_mul]
        calc |r w| * |y w| ≤ |r w| * 1 :=
              mul_le_mul_of_nonneg_left (hy w hne) (abs_nonneg _)
          _ = |r w| := mul_one _
      linarith [neg_abs_le (r w * y w)]
    rw [Finset.sum_neg_distrib] at hle
    linarith

theorem monotone_ir_integral_shift_and_master_eq_5_4_proof :
    (∀ g gb E0 Eg : ℝ, 0 ≤ g → g ≤ gb → gb < 1 / 2 → 0 < E0 → (1 - 2 * g) * E0 ≤ Eg →
      1 / (2 * Eg) - 1 / (2 * E0) ≤ (2 * gb / (1 - 2 * gb)) * (1 / (2 * E0))) ∧
    (0 < certNormExact ∧ certNormExact < certNormUpper ∧
      certMu0Exact < certMu0 ∧ certMu1Exact < certMu1 ∧
      (∀ gb : ℝ, mpsCeilingOrd gb - mpsCeilingSlab gb =
        87120 / (10 : ℝ) ^ 10 + (137946 / (10 : ℝ) ^ 10) * gb)) ∧
    (∀ g gb mx2 B C I R1 R2 R3 R4 R5 μ0 μ1 : ℝ,
      0 ≤ g → g ≤ gb → gb < 1 / 2 →
      certB ≤ B → C ≤ certC → 0 ≤ I → I ≤ certI →
      R1 ≤ certR1 → R2 ≤ certR2 → R3 ≤ certR3 → R4 ≤ certR4 → R5 ≤ certR5 →
      0 ≤ μ0 → μ0 ≤ certMu0 → 0 ≤ μ1 → μ1 ≤ certMu1 →
      (0 ≤ eq54Slab gb →
        certNormExact * mx2 ≥ B - C - (2 * g / (1 - 2 * g)) * I -
          (R1 * g + R2 * g ^ 2 + R3 * g ^ 3 + R4 * g ^ 4 + R5 * g ^ 5) →
        eq54Slab gb ≤ mx2) ∧
      (0 ≤ eq54Ord gb →
        certNormExact * mx2 ≥ B - C - (2 * g / (1 - 2 * g)) * I -
          (R1 * g + R2 * g ^ 2 + R3 * g ^ 3 + R4 * g ^ 4 + R5 * g ^ 5) -
          (μ0 + g * μ1) * (mpsCeilingOrd g - mpsCeilingSlab g) →
        eq54Ord gb ≤ mx2)) := by
  have hconst :
      0 < certNormExact ∧ certNormExact < certNormUpper ∧
      certMu0Exact < certMu0 ∧ certMu1Exact < certMu1 ∧
      (∀ gb : ℝ, mpsCeilingOrd gb - mpsCeilingSlab gb =
        87120 / (10 : ℝ) ^ 10 + (137946 / (10 : ℝ) ^ 10) * gb) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold certNormExact; norm_num
    · unfold certNormExact certNormUpper; norm_num
    · unfold certMu0Exact certMu0; norm_num
    · unfold certMu1Exact certMu1; norm_num
    · intro gb; unfold mpsCeilingOrd mpsCeilingSlab; ring
  refine ⟨?_, hconst, ?_⟩
  · intro g gb E0 Eg hg hggb hgb hE0 hEg
    have h1g : 0 < 1 - 2 * g := by linarith
    have h1gb : 0 < 1 - 2 * gb := by linarith
    have hEg_pos : 0 < Eg := by nlinarith
    have hstep1 : 1 / (2 * Eg) ≤ 1 / (2 * ((1 - 2 * g) * E0)) := by
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hident : 1 / (2 * ((1 - 2 * g) * E0)) - 1 / (2 * E0) =
        (2 * g / (1 - 2 * g)) * (1 / (2 * E0)) := by
      field_simp
      ring
    have hfrac : 2 * g / (1 - 2 * g) ≤ 2 * gb / (1 - 2 * gb) := by
      rw [div_le_div_iff₀ h1g h1gb]
      nlinarith
    have hstep2 : (2 * g / (1 - 2 * g)) * (1 / (2 * E0)) ≤
        (2 * gb / (1 - 2 * gb)) * (1 / (2 * E0)) := by
      exact mul_le_mul_of_nonneg_right hfrac (by positivity)
    linarith
  · intro g gb mx2 B C I R1 R2 R3 R4 R5 μ0 μ1
      hg hggb hgb hB hC hI0 hI hR1 hR2 hR3 hR4 hR5 hμ00 hμ0 hμ10 hμ1
    have hgb0 : 0 ≤ gb := le_trans hg hggb
    have h1g : 0 < 1 - 2 * g := by linarith
    have h1gb : 0 < 1 - 2 * gb := by linarith
    have hfrac : 2 * g / (1 - 2 * g) ≤ 2 * gb / (1 - 2 * gb) := by
      rw [div_le_div_iff₀ h1g h1gb]
      nlinarith
    have hIterm : (2 * g / (1 - 2 * g)) * I ≤ (2 * gb / (1 - 2 * gb)) * certI := by
      have h1 : (2 * g / (1 - 2 * g)) * I ≤ (2 * g / (1 - 2 * g)) * certI :=
        mul_le_mul_of_nonneg_left hI (by positivity)
      have h2 : (2 * g / (1 - 2 * g)) * certI ≤ (2 * gb / (1 - 2 * gb)) * certI :=
        mul_le_mul_of_nonneg_right hfrac (by unfold certI; norm_num)
      exact le_trans h1 h2
    have hRpoly :
        R1 * g + R2 * g ^ 2 + R3 * g ^ 3 + R4 * g ^ 4 + R5 * g ^ 5 ≤
          certR1 * gb + certR2 * gb ^ 2 + certR3 * gb ^ 3 + certR4 * gb ^ 4 + certR5 * gb ^ 5 := by
      have h1 : R1 * g ≤ certR1 * gb := by
        have h1a : R1 * g ≤ certR1 * g := mul_le_mul_of_nonneg_right hR1 hg
        have h1b : certR1 * g ≤ certR1 * gb :=
          mul_le_mul_of_nonneg_left hggb (by unfold certR1; norm_num)
        exact le_trans h1a h1b
      have h2 : R2 * g ^ 2 ≤ certR2 * gb ^ 2 := by
        have hg2 : g ^ 2 ≤ gb ^ 2 := pow_le_pow_left₀ hg hggb 2
        have h2a : R2 * g ^ 2 ≤ certR2 * g ^ 2 := mul_le_mul_of_nonneg_right hR2 (by positivity)
        have h2b : certR2 * g ^ 2 ≤ certR2 * gb ^ 2 :=
          mul_le_mul_of_nonneg_left hg2 (by unfold certR2; norm_num)
        exact le_trans h2a h2b
      have h3 : R3 * g ^ 3 ≤ certR3 * gb ^ 3 := by
        have hg3 : g ^ 3 ≤ gb ^ 3 := pow_le_pow_left₀ hg hggb 3
        have h3a : R3 * g ^ 3 ≤ certR3 * g ^ 3 := mul_le_mul_of_nonneg_right hR3 (by positivity)
        have h3b : certR3 * g ^ 3 ≤ certR3 * gb ^ 3 :=
          mul_le_mul_of_nonneg_left hg3 (by unfold certR3; norm_num)
        exact le_trans h3a h3b
      have h4 : R4 * g ^ 4 ≤ certR4 * gb ^ 4 := by
        have hg4 : g ^ 4 ≤ gb ^ 4 := pow_le_pow_left₀ hg hggb 4
        have h4a : R4 * g ^ 4 ≤ certR4 * g ^ 4 := mul_le_mul_of_nonneg_right hR4 (by positivity)
        have h4b : certR4 * g ^ 4 ≤ certR4 * gb ^ 4 :=
          mul_le_mul_of_nonneg_left hg4 (by unfold certR4; norm_num)
        exact le_trans h4a h4b
      have h5 : R5 * g ^ 5 ≤ certR5 * gb ^ 5 := by
        have hg5 : g ^ 5 ≤ gb ^ 5 := pow_le_pow_left₀ hg hggb 5
        have h5a : R5 * g ^ 5 ≤ certR5 * g ^ 5 := mul_le_mul_of_nonneg_right hR5 (by positivity)
        have h5b : certR5 * g ^ 5 ≤ certR5 * gb ^ 5 :=
          mul_le_mul_of_nonneg_left hg5 (by unfold certR5; norm_num)
        exact le_trans h5a h5b
      linarith
    have hnorm_pos : 0 < certNormExact := hconst.1
    have hnorm_lt : certNormExact < certNormUpper := hconst.2.1
    have hnormU_pos : 0 < certNormUpper := lt_trans hnorm_pos hnorm_lt
    refine ⟨?_, ?_⟩
    · intro hpos hSlab
      have hnum : certNormUpper * eq54Slab gb ≤ certNormExact * mx2 := by
        have hmul : certNormUpper * eq54Slab gb =
            certB - certC - (2 * gb / (1 - 2 * gb)) * certI -
              (certR1 * gb + certR2 * gb ^ 2 + certR3 * gb ^ 3 +
                certR4 * gb ^ 4 + certR5 * gb ^ 5) := by
          unfold eq54Slab eq54LowerBound
          field_simp
          ring
        linarith
      have hcmp : certNormExact * eq54Slab gb ≤ certNormUpper * eq54Slab gb :=
        mul_le_mul_of_nonneg_right (le_of_lt hnorm_lt) hpos
      nlinarith
    · intro hpos hOrd
      have hdE_le : (μ0 + g * μ1) * (mpsCeilingOrd g - mpsCeilingSlab g) ≤ deltaEnergyOrd gb := by
        unfold deltaEnergyOrd
        rw [hconst.2.2.2.2 g, hconst.2.2.2.2 gb]
        have hdiff_nonneg : 0 ≤ 87120 / (10 : ℝ) ^ 10 + (137946 / (10 : ℝ) ^ 10) * g := by
          positivity
        have hdiff_le : 87120 / (10 : ℝ) ^ 10 + (137946 / (10 : ℝ) ^ 10) * g ≤
            87120 / (10 : ℝ) ^ 10 + (137946 / (10 : ℝ) ^ 10) * gb := by
          nlinarith
        have hmu_le : μ0 + g * μ1 ≤ certMu0 + gb * certMu1 := by
          have hgmu : g * μ1 ≤ gb * certMu1 := by
            have h1 : g * μ1 ≤ g * certMu1 := mul_le_mul_of_nonneg_left hμ1 hg
            have h2 : g * certMu1 ≤ gb * certMu1 :=
              mul_le_mul_of_nonneg_right hggb (by unfold certMu1; norm_num)
            exact le_trans h1 h2
          linarith
        have hmu_nonneg : 0 ≤ certMu0 + gb * certMu1 := by
          unfold certMu0 certMu1; positivity
        calc (μ0 + g * μ1) * (87120 / (10 : ℝ) ^ 10 + (137946 / (10 : ℝ) ^ 10) * g)
            ≤ (certMu0 + gb * certMu1) *
                (87120 / (10 : ℝ) ^ 10 + (137946 / (10 : ℝ) ^ 10) * g) :=
              mul_le_mul_of_nonneg_right hmu_le hdiff_nonneg
          _ ≤ (certMu0 + gb * certMu1) *
                (87120 / (10 : ℝ) ^ 10 + (137946 / (10 : ℝ) ^ 10) * gb) :=
              mul_le_mul_of_nonneg_left hdiff_le hmu_nonneg
      have hnum : certNormUpper * eq54Ord gb ≤ certNormExact * mx2 := by
        have hmul : certNormUpper * eq54Ord gb =
            certB - certC - (2 * gb / (1 - 2 * gb)) * certI -
              (certR1 * gb + certR2 * gb ^ 2 + certR3 * gb ^ 3 +
                certR4 * gb ^ 4 + certR5 * gb ^ 5) - deltaEnergyOrd gb := by
          unfold eq54Ord eq54LowerBound
          field_simp
        linarith
      have hcmp : certNormExact * eq54Ord gb ≤ certNormUpper * eq54Ord gb :=
        mul_le_mul_of_nonneg_right (le_of_lt hnorm_lt) hpos
      nlinarith

theorem table_5_2_certified_lro_endpoints_proof :
    (76554 / (10 : ℝ) ^ 9 < eq54Slab (1 / 50000) ∧
      22966 / (10 : ℝ) ^ 8 < 3 * eq54Slab (1 / 50000)) ∧
    (62482 / (10 : ℝ) ^ 9 < eq54Ord (1 / 50000) ∧
      18744 / (10 : ℝ) ^ 8 < 3 * eq54Ord (1 / 50000)) ∧
    (31841 / (10 : ℝ) ^ 9 < eq54Slab (1 / 25000) ∧
      95523 / (10 : ℝ) ^ 9 < 3 * eq54Slab (1 / 25000)) ∧
    (17769 / (10 : ℝ) ^ 9 < eq54Ord (1 / 25000) ∧
      53307 / (10 : ℝ) ^ 9 < 3 * eq54Ord (1 / 25000)) ∧
    (21100 / (10 : ℝ) ^ 10 < eq54Ord (47 / 1000000) ∧
      63300 / (10 : ℝ) ^ 10 < 3 * eq54Ord (47 / 1000000)) ∧
    (94760 / (10 : ℝ) ^ 10 < eq54Slab (1 / 20000) ∧
      28428 / (10 : ℝ) ^ 9 < 3 * eq54Slab (1 / 20000)) ∧
    (52900 / (10 : ℝ) ^ 11 < eq54Slab (54 / 1000000) ∧
      15870 / (10 : ℝ) ^ 10 < 3 * eq54Slab (54 / 1000000)) := by
  unfold eq54Slab eq54Ord eq54LowerBound deltaEnergyOrd mpsCeilingOrd mpsCeilingSlab
    certB certC certI certR1 certR2 certR3 certR4 certR5 certMu0 certMu1 certNormUpper
  norm_num

theorem anticommuting_pauli_universal_bound_proof
    {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (ω : 𝒜 →ₗ[ℝ] ℝ) (hω1 : ω 1 = 1)
    (P Q : 𝒜) (hP2 : P * P = 1) (hQ2 : Q * Q = 1)
    (hAnti : P * Q + Q * P = 0) (hEq : ω P = ω Q)
    (hPos : ∀ t : ℝ, 0 ≤ ω ((P + Q - t • (1 : 𝒜)) * (P + Q - t • (1 : 𝒜)))) :
    |ω P| ≤ (Real.sqrt 2)⁻¹ := by
  have hPQ2 : (P + Q) * (P + Q) = (2 : ℝ) • (1 : 𝒜) := by
    calc (P + Q) * (P + Q)
        = P * P + (P * Q + Q * P) + Q * Q := by noncomm_ring
      _ = 1 + 0 + 1 := by rw [hP2, hAnti, hQ2]
      _ = (2 : ℝ) • (1 : 𝒜) := by rw [add_zero, two_smul]
  have hquad : ∀ t : ℝ, 0 ≤ 2 - 4 * t * ω P + t ^ 2 := by
    intro t
    have h := hPos t
    have hexp : (P + Q - t • (1 : 𝒜)) * (P + Q - t • (1 : 𝒜)) =
        (P + Q) * (P + Q) - (2 * t) • (P + Q) + (t ^ 2) • (1 : 𝒜) := by
      rw [sub_mul, mul_sub, mul_sub, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
        smul_mul_smul_comm, mul_one, two_mul, add_smul, sq]
      abel
    rw [hexp, hPQ2, map_add, map_sub, map_smul, map_smul, map_smul,
      map_add, hω1, ← hEq] at h
    simp only [smul_eq_mul, mul_one] at h
    linarith
  have h0 := hquad (2 * ω P)
  have hsq : (ω P) ^ 2 ≤ (1 / 2 : ℝ) := by linarith
  have hsq2 : |ω P| ^ 2 ≤ ((Real.sqrt 2)⁻¹) ^ 2 := by
    rw [sq_abs, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hrt : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
  nlinarith [abs_nonneg (ω P)]

end J1J2NeelLRO.Proofs.Section5CertifiedLRO
end
