/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import J1J2NeelLRO.Defs.Core

/-! # Explicit External and Numerical Input Interfaces for Theorems 1.1–1.4

Each structure packages the genuinely external, finite-volume many-body, or independently
computer-certified inputs required by the corresponding paper headline theorem, without
assuming any of the theorem's conclusions. Non-vacuity of every structure is proved in
`nv_*` consistency witnesses. -/

@[expose] public section
noncomputable section

namespace J1J2NeelLRO

open Matrix Finset

/-- Input interface for Theorem 1.1 (frustrated bond reflection positivity, infrared bound,
and closed-interval uniqueness on an even square torus `Λ_L`, `L ≥ 4`, `0 ≤ g ≤ 1/2`). -/
structure BondRPSystemInput (L : ℕ) [NeZero L] (ι : Type) [Fintype ι] [DecidableEq ι] where
  hL_even : Even L
  hL_ge4 : 4 ≤ L
  g : ℝ
  hg_nonneg : 0 ≤ g
  hg_le_half : g ≤ 1 / 2
  d : ℕ
  hd_pos : 0 < d
  m : ℕ
  Hminus : Matrix (Fin d) (Fin d) ℂ
  hHminus_herm : Hminus.IsHermitian
  B : Fin m → Matrix (Fin d) (Fin d) ℂ
  hB_herm : ∀ ν : Fin m, (B ν).IsHermitian
  hIrred : IsIrreducibleFamily Hminus B
  E0 : ℝ
  C0 : Matrix (Fin d) (Fin d) ℂ
  hC0_ne : C0 ≠ 0
  hC0_herm : C0.IsHermitian
  hC0_eig : liebSchuppOp Hminus B C0 = (E0 : ℂ) • C0
  hC0_ground : ∀ C : Matrix (Fin d) (Fin d) ℂ, C.IsHermitian →
    (E0 : ℝ) * (Cᴴ * C).trace.re ≤ (Cᴴ * liebSchuppOp Hminus B C).trace.re
  hC0_eig_of_min : ∀ C : Matrix (Fin d) (Fin d) ℂ, C.IsHermitian →
    (Cᴴ * liebSchuppOp Hminus B C).trace.re = (E0 : ℝ) * (Cᴴ * C).trace.re →
    liebSchuppOp Hminus B C = (E0 : ℂ) • C
  e : ι → ℝ
  he_nonneg : ∀ n : ι, 0 ≤ e n
  hG_nonempty : ∃ n : ι, e n = 0
  a : ι → ι → ℝ
  ha_nonneg : ∀ n m : ι, 0 ≤ a n m
  ha_symm : ∀ n m : ι, a n m = a m n
  k₁ : ℝ
  k₂ : ℝ
  hDuhamel : 0 < dispersion g k₁ k₂ →
    ∀ β : ℝ, 0 < β → duhamelChi e a β ≤ 1 / dispersion g k₁ k₂

/-- Input interface for Theorem 1.2 (spacetime Laplace bond-RP bootstrap, unbuffered finite-torus
bound, hat-basis oversampled primal, and bicubic Bernstein box certification). -/
structure BootstrapContinuumInput (Λ α : Type) [Fintype Λ] [DecidableEq Λ] where
  k0 : Λ
  U : Finset Λ
  hk0_mem : k0 ∈ U
  μ : Λ → DiscreteSpectralMeasure α
  g : ℝ
  hg_nonneg : 0 ≤ g
  hg_lt_half : g < 1 / 2
  Eg : Λ → ℝ
  hEg_pos : ∀ k ∈ Uᶜ, 0 < Eg k
  hIR : ∀ k ∈ Uᶜ, 2 * (μ k).moment (-1) ≤ 1 / Eg k
  qL : ℝ
  hm0_origin : (μ k0).moment 0 = (Fintype.card Λ : ℝ) * qL
  rates : Finset ℝ
  hrate_pos : ∀ a ∈ rates, 0 < a
  ψ0 : Λ → ℝ
  ψa : ℝ → Λ → ℝ
  w : Λ → ℝ
  b2 : Λ → ℝ
  b4 : Λ → ℝ
  lam0 : Λ → ℝ
  lam1 : Λ → ℝ
  lam3 : Λ → ℝ
  lam5 : Λ → ℝ
  hlam0_nonneg : ∀ k ∈ Uᶜ, 0 ≤ lam0 k
  hRP_trace :
    0 ≤ ((Fintype.card Λ : ℝ)⁻¹) *
      ∑ k : Λ, (μ k).eval (fun ω => ψ0 k + ∑ a ∈ rates, ψa a k * laplaceFactor a ω)
  hOuterDom : ∀ k ∈ Uᶜ, ∀ ω : ℝ, 0 < ω →
    0 ≤ lam0 k / ω + lam1 k * ω + lam3 k * ω ^ 3 + lam5 k * ω ^ 5 +
        w k + b2 k * ω ^ 2 + b4 k * ω ^ 4 -
        (ψ0 k + ∑ a ∈ rates, ψa a k * laplaceFactor a ω)
  K : ℕ
  Nquad : ℕ
  dimH : ℕ
  φ : Fin K → ℝ → ℝ
  hφ_nonneg : ∀ j : Fin K, ∀ θ : ℝ, 0 ≤ φ j θ
  hφ_cont : ∀ j : Fin K, Continuous (φ j)
  Rknot : Fin K → Matrix (Fin dimH) (Fin dimH) ℝ
  hRknot_psd : ∀ j : Fin K, (Rknot j).PosSemidef
  pquad : Fin Nquad → ℝ
  hpquad_nonneg : ∀ q : Fin Nquad, 0 ≤ pquad q
  θquad : Fin Nquad → ℝ
  Hquad : Fin Nquad → Matrix (Fin dimH) (Fin dimH) ℝ
  hHquad_psd : ∀ q : Fin Nquad, (Hquad q).PosSemidef
  Fbox : ℝ → ℝ → ℝ
  eu : ℝ
  ev : ℝ
  heu_nonneg : 0 ≤ eu
  hev_nonneg : 0 ≤ ev
  hInterpU : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
    |cubicInterp1D (fun x => Fbox x v) u - Fbox u v| ≤ eu
  hInterpV : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
    |cubicInterp1D (fun y => Fbox u y) v - Fbox u v| ≤ ev

/-- Input interface for Theorem 1.3 (local Marshall-sign stability and certified local diagonal
ferromagnetism across `0 ≤ g ≤ 1/3` and `0 ≤ g ≤ 0.1045`). -/
structure MarshallStabilityInput where
  p : ℕ
  hp_ge2 : 2 ≤ p
  d : ℕ
  hd_pos : 1 ≤ d
  ρ : ℝ
  hρ_pos : 0 < ρ
  q : ℕ
  hq_pos : 1 ≤ q
  pC : ℕ
  hpC_pos : 1 ≤ pC
  M : ℝ
  hM_eq : M = ((pC : ℝ) * (2 : ℝ) ^ pC)⁻¹
  pu : ℝ
  pv : ℝ
  hpu_ge : M ≤ pu
  hpu_le1 : pu ≤ 1
  hpv_nonneg : 0 ≤ pv
  bSep : ℝ
  hbSep_pos : 0 < bSep
  hbSep_le : bSep ≤ 1 / 2
  Berr : ℝ
  hBerr_eq : Berr = bSep ^ 3 * M / 256
  TSep : ℝ
  δSep : ℝ
  ρSep : ℝ
  hρSep_pos : 0 < ρSep
  hT_small : 2 * TSep ≤ Berr / 2
  hδ_small : 8 * (1 / 64 : ℝ) * δSep / (ρSep * bSep) ≤ Berr / 2
  hPSD_uv : 2 * Real.sqrt (pu * pv) ≥ (bSep / 2) * pu - (2 * TSep + 8 * (1 / 64 : ℝ) * δSep / (ρSep * bSep))
  reOffDiag : ℝ
  hOffDiag : 2 * reOffDiag ≥ (bSep / 2) * pv - (2 * TSep + 8 * (1 / 64 : ℝ) * δSep / (ρSep * bSep))
  eThermo : ℝ → ℝ
  c2S : ℝ → ℝ
  e0H0 : ℝ → ℝ
  v0 : ℝ
  hv0_le : v0 ≤ 1 / 2
  hEnergySplit : ∀ g : ℝ, 0 ≤ g → eThermo g = e0H0 g + g * (6 * c2S g)
  hVar0 : ∀ g : ℝ, 0 ≤ g → eThermo g ≤ e0H0 0 + g * v0
  hAffine512 : ∀ g : ℝ, 0 ≤ g → g ≤ 1 / 3 →
    eThermo g + (diagAnchorHPrime - g) * (6 * c2S g) ≥ -(5318 / (10 : ℝ) ^ 4)
  hCeil512 : ∀ g : ℝ, 0 ≤ g → g ≤ 1 / 3 → eThermo g ≤ mpsCeilingChi512 g
  hAffine3072 : ∀ g : ℝ, 0 ≤ g → g ≤ 1045 / 10000 →
    eThermo g + (diagAnchorHPrime - g) * (6 * c2S g) ≥ -(531764 / (10 : ℝ) ^ 6)
  hCeil3072 : ∀ g : ℝ, 0 ≤ g → g ≤ 1045 / 10000 → eThermo g ≤ mpsCeilingSlab g

/-- Input interface for Theorem 1.4 (cold-certified continuum frustrated Néel LRO over
`g ∈ [0, 1/20,000]` and `[0, 54/1,000,000]`, zero Marshall signs). -/
structure CertifiedLROInput where
  liminfMx2Slab : ℝ → ℝ
  liminfMx2Ord : ℝ → ℝ
  B : ℝ
  C : ℝ
  I : ℝ
  R1 : ℝ
  R2 : ℝ
  R3 : ℝ
  R4 : ℝ
  R5 : ℝ
  μ0 : ℝ
  μ1 : ℝ
  hB : certB ≤ B
  hC : C ≤ certC
  hI_nonneg : 0 ≤ I
  hI : I ≤ certI
  hR1 : R1 ≤ certR1
  hR2 : R2 ≤ certR2
  hR3 : R3 ≤ certR3
  hR4 : R4 ≤ certR4
  hR5 : R5 ≤ certR5
  hμ0_nonneg : 0 ≤ μ0
  hμ0 : μ0 ≤ certMu0
  hμ1_nonneg : 0 ≤ μ1
  hμ1 : μ1 ≤ certMu1
  hContinuumSlab : ∀ g : ℝ, 0 ≤ g → g ≤ 1 / 5000 →
    certNormExact * liminfMx2Slab g ≥
      B - C - (2 * g / (1 - 2 * g)) * I -
        (R1 * g + R2 * g ^ 2 + R3 * g ^ 3 + R4 * g ^ 4 + R5 * g ^ 5)
  hContinuumOrd : ∀ g : ℝ, 0 ≤ g → g ≤ 1 / 5000 →
    certNormExact * liminfMx2Ord g ≥
      B - C - (2 * g / (1 - 2 * g)) * I -
        (R1 * g + R2 * g ^ 2 + R3 * g ^ 3 + R4 * g ^ 4 + R5 * g ^ 5) -
        (μ0 + g * μ1) * (mpsCeilingOrd g - mpsCeilingSlab g)

end J1J2NeelLRO
end
