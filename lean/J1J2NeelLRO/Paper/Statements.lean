/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import J1J2NeelLRO.Defs.Core
public import J1J2NeelLRO.Defs.Inputs
import J1J2NeelLRO.Proofs.Section2BondRP
import J1J2NeelLRO.Proofs.Section3Bootstrap
import J1J2NeelLRO.Proofs.Section4Marshall
import J1J2NeelLRO.Proofs.Section5CertifiedLRO
import J1J2NeelLRO.Proofs.Headlines

/-! # Public Paper Theorem Statements for `J1J2NeelLRO`

Collects the 31 supporting declarations with their original hypotheses. -/

@[expose] public section
noncomputable section

namespace J1J2NeelLRO

open Matrix Finset Filter Topology MeasureTheory
open scoped ComplexOrder

/-! ## Section 2: Frustrated Bond Reflection Positivity, IR Bound & Closed-Interval Uniqueness -/

theorem dispersion_factorization_and_envelope :
    (∀ g k₁ k₂ : ℝ,
      dispersion g k₁ k₂ =
        2 * (1 - 2 * g) * (2 - Real.cos k₁ - Real.cos k₂) +
          4 * g * (1 - Real.cos k₁) * (1 - Real.cos k₂)) ∧
    (∀ g k₁ k₂ : ℝ, 0 ≤ g → g ≤ 1 / 2 → 0 ≤ dispersion g k₁ k₂) ∧
    (∀ g k₁ k₂ : ℝ, 0 ≤ g → (1 - 2 * g) * dispersion 0 k₁ k₂ ≤ dispersion g k₁ k₂) ∧
    (∀ g k₁ k₂ : ℝ, 0 ≤ g → g < 1 / 2 → (Real.cos k₁ < 1 ∨ Real.cos k₂ < 1) →
      0 < dispersion g k₁ k₂) ∧
    (∀ k₁ k₂ : ℝ,
      dispersion (1 / 2) k₁ k₂ = 0 ↔ Real.cos k₁ = 1 ∨ Real.cos k₂ = 1) ∧
    (∀ g b h k₁ k₂ : ℝ,
      0 ≤ g → g ≤ b → b < 1 / 2 → 0 < h → h < 1 →
      |k₁| ≤ Real.pi * h → |k₂| ≤ Real.pi * h →
      (1 - 2 * b) * (1 - h ^ 2) * (k₁ ^ 2 + k₂ ^ 2) ≤ dispersion g k₁ k₂) :=
  Proofs.Section2BondRP.dispersion_factorization_and_envelope_proof

theorem crossing_kernel_psd_and_singular_boundary
    (L : ℕ) [NeZero L] (hL_even : Even L) (hL_ge4 : 4 ≤ L) :
    (∀ g : ℝ, 0 ≤ g → g ≤ 1 / 2 →
      (crossingKernel L g).PosSemidef ∧ (crossingKernelPhys L g).PosSemidef) ∧
    (∀ g : ℝ, 0 ≤ g → g < 1 / 2 →
      (crossingKernelPhys L g).PosDef ∧ IsUnit (crossingKernelPhys L g).det) ∧
    (crossingKernelPhys L (1 / 2) =
      (1 / 2 : ℝ) • (((1 : Matrix (ZMod L) (ZMod L) ℝ) + cyclicShift L)ᵀ *
        ((1 : Matrix (ZMod L) (ZMod L) ℝ) + cyclicShift L))) ∧
    (∀ v : ZMod L → ℝ,
      crossingKernelPhys L (1 / 2) *ᵥ v = 0 ↔
        ((1 : Matrix (ZMod L) (ZMod L) ℝ) + cyclicShift L) *ᵥ v = 0) ∧
    (alternatingMode L ≠ 0 ∧ crossingKernelPhys L (1 / 2) *ᵥ alternatingMode L = 0) :=
  Proofs.Section2BondRP.crossing_kernel_psd_and_singular_boundary_proof L hL_even hL_ge4

theorem singular_boundary_commutator_generation
    {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
    (L : ℕ) [NeZero L] (hL_ge4 : 4 ≤ L)
    (S : ZMod L → Fin 3 → 𝒜) (hS : IsSiteSU2 S) :
    (∀ y : ZMod L,
      (S (y - 1) 0 + S y 0) * (S y 1 + S (y + 1) 1) -
        (S y 1 + S (y + 1) 1) * (S (y - 1) 0 + S y 0) = Complex.I • S y 2 ∧
      (S (y - 1) 1 + S y 1) * (S y 2 + S (y + 1) 2) -
        (S y 2 + S (y + 1) 2) * (S (y - 1) 1 + S y 1) = Complex.I • S y 0 ∧
      (S (y - 1) 2 + S y 2) * (S y 0 + S (y + 1) 0) -
        (S y 0 + S (y + 1) 0) * (S (y - 1) 2 + S y 2) = Complex.I • S y 1) ∧
    (∀ ℬ : Subalgebra ℂ 𝒜,
      (∀ y : ZMod L, ∀ a : Fin 3,
        S y a + ((1 / 2 : ℝ) : ℂ) • (S (y - 1) a + S (y + 1) a) ∈ ℬ) →
      ∀ y : ZMod L, ∀ a : Fin 3, S y a ∈ ℬ) :=
  Proofs.Section2BondRP.singular_boundary_commutator_generation_proof L hL_ge4 S hS

theorem duhamel_zero_temp_limit_degeneracy_safe
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ℝ) (he : ∀ n : ι, 0 ≤ e n)
    (hG : ∃ n : ι, e n = 0)
    (a : ι → ι → ℝ) (ha : ∀ n m : ι, 0 ≤ a n m) (ha_symm : ∀ n m : ι, a n m = a m n)
    (C : ℝ) (hC : ∀ β : ℝ, 0 < β → duhamelChi e a β ≤ C) :
    (∀ n m : ι, e n = 0 → e m = 0 → a n m = 0) ∧
    let G := Finset.univ.filter (fun n : ι => e n = 0)
    let mNeg1 := ((G.card : ℝ)⁻¹) * ∑ n ∈ Gᶜ, ∑ m ∈ G, a n m / e n
    Filter.Tendsto (duhamelChi e a) Filter.atTop (𝓝 (2 * mNeg1)) ∧
    2 * mNeg1 ≤ C :=
  Proofs.Section2BondRP.duhamel_zero_temp_limit_degeneracy_safe_proof e he hG a ha ha_symm C hC

theorem lieb_schupp_abs_variational_and_kernel_invariance
    {d m : ℕ}
    (Hminus : Matrix (Fin d) (Fin d) ℂ) (hH : Hminus.IsHermitian)
    (B : Fin m → Matrix (Fin d) (Fin d) ℂ) (hB : ∀ ν : Fin m, (B ν).IsHermitian) :
    (∀ C : Matrix (Fin d) (Fin d) ℂ,
      liebSchuppOp Hminus B Cᴴ = (liebSchuppOp Hminus B C)ᴴ) ∧
    (∀ (C : Matrix (Fin d) (Fin d) ℂ) (hC : C.IsHermitian),
      (hermitianAbs hC).PosSemidef ∧
      ((hermitianAbs hC)ᴴ * hermitianAbs hC).trace = (Cᴴ * C).trace ∧
      ((hermitianAbs hC)ᴴ * liebSchuppOp Hminus B (hermitianAbs hC)).trace.re ≤
        (Cᴴ * liebSchuppOp Hminus B C).trace.re) ∧
    (∀ (P : Matrix (Fin d) (Fin d) ℂ) (E0 : ℝ),
      P.PosSemidef → liebSchuppOp Hminus B P = (E0 : ℂ) • P →
      ∀ v : Fin d → ℂ, P *ᵥ v = 0 →
        Hminus *ᵥ v ∈ LinearMap.ker P.mulVecLin ∧
        ∀ ν : Fin m, B ν *ᵥ v ∈ LinearMap.ker P.mulVecLin) :=
  Proofs.Section2BondRP.lieb_schupp_abs_variational_and_kernel_invariance_proof Hminus hH B hB

theorem ground_uniqueness_and_strict_bond_rp
    {d m : ℕ}
    (Hminus : Matrix (Fin d) (Fin d) ℂ) (hH : Hminus.IsHermitian)
    (B : Fin m → Matrix (Fin d) (Fin d) ℂ) (hB : ∀ ν : Fin m, (B ν).IsHermitian)
    (hIrred : IsIrreducibleFamily Hminus B)
    (E0 : ℝ) (P : Matrix (Fin d) (Fin d) ℂ)
    (hP_ne : P ≠ 0) (hP_psd : P.PosSemidef)
    (hP_eig : liebSchuppOp Hminus B P = (E0 : ℂ) • P) :
    P.PosDef ∧
    (∀ C : Matrix (Fin d) (Fin d) ℂ,
      liebSchuppOp Hminus B C = (E0 : ℂ) • C → ∃ c : ℂ, C = c • P) ∧
    (∀ X : Matrix (Fin d) (Fin d) ℂ, X ≠ 0 →
      0 < (P * X * P * Xᴴ).trace.re ∧ (P * X * P * Xᴴ).trace.im = 0) :=
  Proofs.Section2BondRP.ground_uniqueness_and_strict_bond_rp_proof
    Hminus hH B hB hIrred E0 P hP_ne hP_psd hP_eig

/-! ## Section 3: Spacetime Laplace Bond-RP Bootstrap and Bicubic Outer Certification -/

theorem laplace_projected_time_kernel :
    (∀ a ω : ℝ, 0 < a → 0 < ω →
      (∫ t in Set.Ioi (0 : ℝ), a * Real.exp (-a * t) * Real.exp (-ω * t)) = a / (ω + a)) ∧
    (∀ a b ω : ℝ, 0 < a → 0 < b → 0 < ω →
      1 - a / (ω + a) - b / (ω + b) + (a * b / (a + b)) * (1 / (ω + a) + 1 / (ω + b)) =
        projectedTimeKernel a b ω ∧
      projectedTimeKernel a a ω = laplaceFactor a ω ∧
      0 < projectedTimeKernel a b ω ∧ projectedTimeKernel a b ω < 1) ∧
    (∀ (rates : Finset ℝ) (a : ℝ), a ∈ rates →
      ∀ ω : ℝ, (∀ r ∈ rates, 0 < r) → 0 < ω →
      laplaceFactor a ω * (ω * ∏ r ∈ rates, (ω + r)) =
        ω ^ 2 * ∏ r ∈ rates.erase a, (ω + r)) :=
  Proofs.Section3Bootstrap.laplace_projected_time_kernel_proof

theorem unbuffered_finite_torus_lower_bound
    {Λ α : Type*} [Fintype Λ] [DecidableEq Λ]
    (k0 : Λ) (U : Finset Λ) (hk0 : k0 ∈ U)
    (μ : Λ → DiscreteSpectralMeasure α)
    (Eg : Λ → ℝ) (hEg : ∀ k ∈ Uᶜ, 0 < Eg k)
    (hIR : ∀ k ∈ Uᶜ, 2 * (μ k).moment (-1) ≤ 1 / Eg k)
    (qL : ℝ) (hm0 : (μ k0).moment 0 = (Fintype.card Λ : ℝ) * qL)
    (rates : Finset ℝ) (ψ0 : Λ → ℝ) (ψa : ℝ → Λ → ℝ)
    (w b2 b4 lam0 lam1 lam3 lam5 : Λ → ℝ)
    (hlam0 : ∀ k ∈ Uᶜ, 0 ≤ lam0 k)
    (hRP : 0 ≤ ((Fintype.card Λ : ℝ)⁻¹) *
      ∑ k : Λ, (μ k).eval (fun ω => ψ0 k + ∑ a ∈ rates, ψa a k * laplaceFactor a ω))
    (hOuter : ∀ k ∈ Uᶜ, ∀ ω : ℝ, 0 < ω →
      0 ≤ lam0 k / ω + lam1 k * ω + lam3 k * ω ^ 3 + lam5 k * ω ^ 5 +
          w k + b2 k * ω ^ 2 + b4 k * ω ^ 4 -
          (ψ0 k + ∑ a ∈ rates, ψa a k * laplaceFactor a ω)) :
    let N : ℝ := (Fintype.card Λ : ℝ)
    let outerTerm := N⁻¹ * ∑ k ∈ Uᶜ,
      (lam0 k / (2 * Eg k) + lam1 k * (μ k).moment 1 +
        lam3 k * (μ k).moment 3 + lam5 k * (μ k).moment 5)
    let wholeTerm := N⁻¹ * ∑ k : Λ,
      (w k * (μ k).moment 0 + b2 k * (μ k).moment 2 + b4 k * (μ k).moment 4)
    let CL := N⁻¹ * ∑ k ∈ U.erase k0, posPart (ψ0 k - w k) * (μ k).moment 0 +
      N⁻¹ * ∑ k ∈ U,
        (posPart (-b2 k) * (μ k).moment 2 + posPart (-b4 k) * (μ k).moment 4 +
          (μ k).eval (fun ω => ∑ a ∈ rates, ψa a k * laplaceFactor a ω))
    (-w k0 + ψ0 k0) * qL ≥ -outerTerm - wholeTerm - CL :=
  Proofs.Section3Bootstrap.unbuffered_finite_torus_lower_bound_proof
    k0 U hk0 μ Eg hEg hIR qL hm0 rates ψ0 ψa w b2 b4 lam0 lam1 lam3 lam5 hlam0 hRP hOuter

theorem uniform_first_moment_and_spectral_cs :
    (∀ g u v c1 c2 : ℝ,
      0 ≤ g → g ≤ 1 / 2 → -1 ≤ u → u ≤ 1 → -1 ≤ v → v ≤ 1 →
      -(3 / 2 : ℝ) ≤ 12 * c1 → -(3 / 2 : ℝ) ≤ 12 * c2 →
      -2 * c1 * (2 + u + v) - 4 * g * c2 * (1 - u * v) ≤ (3 + u + v - u * v) / 4 ∧
      (3 + u + v - u * v) / 4 ≤ 1) ∧
    (∀ {α : Type*} (μ : DiscreteSpectralMeasure α),
      (μ.moment 2) ^ 2 ≤ μ.moment 1 * μ.moment 3 ∧
      (μ.moment 4) ^ 2 ≤ μ.moment 3 * μ.moment 5 ∧
      (μ.moment 0) ^ 2 ≤ μ.moment (-1) * μ.moment 1) ∧
    (∀ {α : Type*} (μ : DiscreteSpectralMeasure α) (b h r Eg : ℝ),
      0 ≤ b → b < 1 / 2 → 0 < h → h < 1 → 0 < r →
      (1 - 2 * b) * (1 - h ^ 2) * r ^ 2 ≤ Eg →
      2 * μ.moment (-1) ≤ 1 / Eg → μ.moment 1 ≤ 1 →
      μ.moment 0 ≤ (Real.sqrt (2 * (1 - 2 * b) * (1 - h ^ 2)))⁻¹ * r⁻¹) :=
  Proofs.Section3Bootstrap.uniform_first_moment_and_spectral_cs_proof

theorem hat_basis_primal_dual_psd
    {K Nquad d : ℕ}
    (φ : Fin K → ℝ → ℝ) (hφ_nonneg : ∀ j θ, 0 ≤ φ j θ) (hφ_cont : ∀ j, Continuous (φ j))
    (R : Fin K → Matrix (Fin d) (Fin d) ℝ) (hR_psd : ∀ j, (R j).PosSemidef)
    (p : Fin Nquad → ℝ) (hp_nonneg : ∀ q, 0 ≤ p q)
    (θq : Fin Nquad → ℝ)
    (H : Fin Nquad → Matrix (Fin d) (Fin d) ℝ) (hH_psd : ∀ q, (H q).PosSemidef) :
    let Rprof : ℝ → Matrix (Fin d) (Fin d) ℝ := fun θ => ∑ j : Fin K, φ j θ • R j
    let Hhat : Fin K → Matrix (Fin d) (Fin d) ℝ :=
      fun j => ∑ q : Fin Nquad, (p q * φ j (θq q)) • H q
    Continuous Rprof ∧
    (∀ θ : ℝ, (Rprof θ).PosSemidef) ∧
    (∀ j : Fin K, (Hhat j).PosSemidef) ∧
    (∑ j : Fin K, (R j * Hhat j).trace = ∑ q : Fin Nquad, p q * (Rprof (θq q) * H q).trace) ∧
    0 ≤ ∑ j : Fin K, (R j * Hhat j).trace :=
  Proofs.Section3Bootstrap.hat_basis_primal_dual_psd_proof
    φ hφ_nonneg hφ_cont R hR_psd p hp_nonneg θq H hH_psd

theorem bicubic_bernstein_constants_and_tensor_error :
    (∀ (y : Fin 4 → ℝ) (s : ℝ),
      ∑ j : Fin 4, y j * cubicLagrange j s =
        ∑ i : Fin 4, (bernsteinTransformMatrix *ᵥ y) i * cubicBernstein i s) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      |t * (t - 1 / 4) * (t - 3 / 4) * (t - 1)| / 24 ≤ 1 / 1536) ∧
    (|(1 / 2 : ℝ) * (1 / 2 - 1 / 4) * (1 / 2 - 3 / 4) * (1 / 2 - 1)| / 24 = 1 / 1536) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ i : Fin 4, |cubicLagrange i t| ≤ 5 / 3) ∧
    (∑ i : Fin 4, |cubicLagrange i (1 / 2)| = 5 / 3) ∧
    (∀ (F : ℝ → ℝ → ℝ) (eu ev : ℝ), 0 ≤ eu → 0 ≤ ev →
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
        |cubicInterp1D (fun x => F x v) u - F u v| ≤ eu) →
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
        |cubicInterp1D (fun y => F u y) v - F u v| ≤ ev) →
      ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
        |bicubicInterp2D F u v - F u v| ≤ min (eu + (5 / 3) * ev) ((5 / 3) * eu + ev)) ∧
    (∀ (c : Fin 4 → Fin 4 → ℝ), (∀ i j, 0 ≤ c i j) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, c i j * cubicBernstein i s * cubicBernstein j t) :=
  Proofs.Section3Bootstrap.bicubic_bernstein_constants_and_tensor_error_proof

theorem geometric_remainder_inverse_stiffness :
    (∀ E0 c : ℝ, 0 < E0 → 0 < c →
      1 / (2 * E0) =
        (∑ n ∈ Finset.range 12, (c - E0) ^ n / (2 * c ^ (n + 1))) +
          (c - E0) ^ 12 / (2 * c ^ 12 * E0)) ∧
    (∀ a b E0 : ℝ, 0 < a → a ≤ E0 → E0 ≤ b → b < 2 * a →
      let c := (a + b) / 2
      |c - E0| / c < 1 / 3 ∧
      0 ≤ (c - E0) ^ 12 / (2 * c ^ 12 * E0) ∧
      (c - E0) ^ 12 / (2 * c ^ 12 * E0) ≤ (1 / 3 : ℝ) ^ 12 / (2 * a)) :=
  Proofs.Section3Bootstrap.geometric_remainder_inverse_stiffness_proof

/-! ## Section 4: Local Marshall-Sign Stability and Certified Diagonal Ferromagnetism -/

theorem energy_defect_variational_bound :
    (∀ g e0_0 e0_g v0 vg : ℝ,
      0 ≤ g → e0_g + g * vg ≤ e0_0 + g * v0 →
      -(3 / 4 : ℝ) ≤ vg → v0 ≤ 1 / 2 →
      e0_g - e0_0 ≤ (5 / 4) * g) ∧
    (∀ g e0_0 e0_g v0 vg cstar : ℝ,
      0 ≤ g → e0_g + g * vg ≤ e0_0 + g * v0 →
      cstar ≤ vg → v0 ≤ 1 / 2 →
      e0_g - e0_0 ≤ (1 / 2 - cstar) * g) :=
  Proofs.Section4Marshall.energy_defect_variational_bound_proof

theorem connected_component_alternating_bound :
    (∀ (m : ℕ) (b : ℝ) (Ss Sl : Fin (m + 1) → ℝ),
      0 < b → b ≤ 1 →
      (∀ j : Fin (m + 1), 0 ≤ Ss j ∧ 0 ≤ Sl j) →
      (∀ (j : ℕ) (hj : j + 1 ≤ m),
        b * ((j + 1 : ℕ) : ℝ) * Ss ⟨j + 1, Nat.lt_succ_of_le hj⟩ ≤
          Ss ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ +
          Sl ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩) →
      (∀ hm : 1 ≤ m,
        b * (m : ℝ) * Ss ⟨0, Nat.zero_lt_succ m⟩ ≤
          Ss ⟨1, Nat.lt_succ_of_le hm⟩ + Sl ⟨1, Nat.lt_succ_of_le hm⟩) →
      let a := b / 8
      let u := 1 + a * b / 2
      let c := a / u
      let S := fun j : Fin (m + 1) => Ss j + Sl j
      let val := u ^ m * (∑ j : Fin (m + 1), (-c) ^ (j : ℕ) * S j)
      let err := u ^ m * (∑ j : Fin (m + 1), c ^ (j : ℕ) * Sl j) - Sl ⟨0, Nat.zero_lt_succ m⟩;
      -(S ⟨0, Nat.zero_lt_succ m⟩ + err) ≤ val ∧ val ≤ S ⟨0, Nat.zero_lt_succ m⟩ + err) ∧
    (∀ p R : ℕ, 1 ≤ p →
      (∑' k : ℕ, 4 * (16 : ℝ) ^ (p - 1) * (64 * (1 / 256 : ℝ)) ^ (R + k)) =
        (16 / 3 : ℝ) * (16 : ℝ) ^ (p - 1) * (4 : ℝ) ^ (-(R : ℤ))) ∧
    (∀ b : ℝ, 0 < b → b ≤ 1 / 2 →
      let a := b / 8
      Real.log (1 + a * b / 2 - a) ≥ -a + a * b / 4 ∧
      Real.log (1 + a * b / 2 + a) ≥ a + a * b / 4) :=
  Proofs.Section4Marshall.connected_component_alternating_bound_proof

theorem near_linear_sign_loss_rate :
    (∀ (d : ℕ) (B cp ρ : ℝ), 1 ≤ d → 0 ≤ B → 0 < cp → 0 < ρ →
      ∃ C1 : ℝ, 0 < C1 ∧
        ∀ δ ωX : ℝ, 0 < δ → δ ≤ 1 →
          (∀ τ : ℝ, 0 < τ → τ ≤ 1 →
            ωX ≥ -B * τ - cp * τ ^ d - τ * δ / (ρ * (cp * τ ^ d))) →
          ωX ≥ -C1 * δ ^ ((1 : ℝ) / (d : ℝ))) ∧
    (∀ (p d : ℕ) (ρ : ℝ), 2 ≤ p → 1 ≤ d → 0 < ρ →
      ∃ C : ℝ, 0 < C ∧
        ∀ δ ωX ωP : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ ωP →
          (∀ R : ℕ, 1 ≤ R →
            ωX ≥ (connectedB d R (1 / 256) / 4) * ωP -
              (16 / 3 : ℝ) * (16 : ℝ) ^ (p - 1) * (4 : ℝ) ^ (-(R : ℤ)) -
              8 * (1 / 256 : ℝ) * δ / (ρ * connectedB d R (1 / 256))) →
          ωX ≥ -C * δ * (1 + |Real.log δ|) ^ d) :=
  Proofs.Section4Marshall.near_linear_sign_loss_rate_proof

theorem separated_component_pulse_inequality :
    (∀ a b As Al Bs Bl : ℝ,
      0 < a → a ≤ b → 0 ≤ As → 0 ≤ Al → 0 ≤ Bs → 0 ≤ Bl →
      b * As ≤ Bs + Bl → b * Bs ≤ As + Al →
      -a * Bl ≤ (1 + a * b) * (As + Al) - a * (Bs + Bl) ∧
      (1 + a * b) * (As + Al) - a * (Bs + Bl) ≤ (As + Al) + a * b * Al) ∧
    (∀ b : ℝ, 0 < b → b ≤ 1 / 2 →
      let a := b / 8
      Real.log (1 + a * b - a) ≥ -a + a * b / 2 ∧
      Real.log (1 + a * b + a) ≥ a + a * b / 2) :=
  Proofs.Section4Marshall.separated_component_pulse_inequality_proof

theorem strict_local_marshall_from_separated_bound :
    (∀ {α : Type*} [Fintype α] (q p : ℕ) (prob : α → ℝ) (K : α → ℕ),
      1 ≤ q → 1 ≤ p → Fintype.card α ≤ 2 ^ p →
      (∀ x, 0 ≤ prob x) → (∑ x, prob x) = 1 →
      (∀ x, K x ≤ p) → (2 * (q : ℝ) ≤ ∑ x, prob x * (K x : ℝ)) →
      (q : ℝ) / (p : ℝ) ≤ ∑ x ∈ Finset.univ.filter (fun x => q ≤ K x), prob x ∧
      ∃ u : α, q ≤ K u ∧ ((p : ℝ) * (2 : ℝ) ^ p)⁻¹ ≤ prob u) ∧
    (∀ M pu pv b T δ ρ reOff : ℝ,
      0 < M → M ≤ pu → 0 ≤ pv → 0 < b → b ≤ 1 / 2 → 0 < ρ →
      let Berr := b ^ 3 * M / 256
      2 * T ≤ Berr / 2 →
      8 * (1 / 64 : ℝ) * δ / (ρ * b) ≤ Berr / 2 →
      2 * Real.sqrt (pu * pv) ≥ (b / 2) * pu - (2 * T + 8 * (1 / 64 : ℝ) * δ / (ρ * b)) →
      2 * reOff ≥ (b / 2) * pv - (2 * T + 8 * (1 / 64 : ℝ) * δ / (ρ * b)) →
      b ^ 2 * M / 64 ≤ pv ∧ Berr / 2 ≤ reOff ∧ 0 < Berr / 2) ∧
    (∀ b cz T δ ρ ωX : ℝ,
      0 < b → 0 < ρ → cz ≤ 1 / 12 →
      2 * T ≤ b / 24 → 8 * (1 / 64 : ℝ) * δ / (ρ * b) ≤ b / 24 →
      ωX ≥ (b / 2) * (1 / 2 - 2 * cz) - 2 * T - 8 * (1 / 64 : ℝ) * δ / (ρ * b) →
      b / 12 ≤ ωX) :=
  Proofs.Section4Marshall.strict_local_marshall_from_separated_bound_proof

theorem certified_diagonal_ferromagnetism_windows :
    diagAnchorHPrime = 300429 / 524288 ∧
    (∀ g e c2S : ℝ, 0 ≤ g → g ≤ 1 / 3 →
      e + (diagAnchorHPrime - g) * (6 * c2S) ≥ -(5318 / (10 : ℝ) ^ 4) →
      e ≤ mpsCeilingChi512 g →
      1 / 1500 < c2S) ∧
    (∀ g e c2S : ℝ, 0 ≤ g → g ≤ 1045 / 10000 →
      e + (diagAnchorHPrime - g) * (6 * c2S) ≥ -(531764 / (10 : ℝ) ^ 6) →
      e ≤ mpsCeilingSlab g →
      1 / 30 < c2S ∧ 1 / 5 < 6 * c2S) ∧
    (-(531764 / (10 : ℝ) ^ 6) - mpsCeilingSlab (1045 / 10000) -
      (diagAnchorHPrime - 1045 / 10000) * (1 / 5) =
        5814562883 / 640000000000000) ∧
    (∀ g e c2S : ℝ, 0 ≤ g → g ≤ 1 / 10 →
      e + (diagAnchorHPrime - g) * (6 * c2S) ≥ -(531764 / (10 : ℝ) ^ 6) →
      e ≤ mpsCeilingSlab g →
      2019 / 10000 < 6 * c2S) :=
  Proofs.Section4Marshall.certified_diagonal_ferromagnetism_windows_proof

/-! ## Section 5: Cold-Certified Continuum Frustrated Néel LRO -/

theorem four_site_corner_rp_elimination
    (Bc q RD RXZ Rdiff : ℝ)
    (hID : -(2 : ℝ) ^ 38 * Bc =
      (1559513 / 3 : ℝ) * RD + 825980 * RXZ + 3603448 * Rdiff)
    (hRD : 9 * q ^ 2 ≤ RD) (hRXZ : 0 ≤ RXZ) (hRdiff : 0 ≤ Rdiff) :
    Bc ≤ (4678539 / (2 : ℝ) ^ 38) * (1 / 25 - 2 * q / 5) :=
  Proofs.Section5CertifiedLRO.four_site_corner_rp_elimination_proof Bc q RD RXZ Rdiff hID hRD hRXZ hRdiff

theorem affine_dual_witness_residual_and_unit_pauli :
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
      -pauliDualLoss idW r ≤ ∑ w : W, r w * y w) :=
  Proofs.Section5CertifiedLRO.affine_dual_witness_residual_and_unit_pauli_proof

theorem monotone_ir_integral_shift_and_master_eq_5_4 :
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
        eq54Ord gb ≤ mx2)) :=
  Proofs.Section5CertifiedLRO.monotone_ir_integral_shift_and_master_eq_5_4_proof

theorem table_5_2_certified_lro_endpoints :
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
      15870 / (10 : ℝ) ^ 10 < 3 * eq54Slab (54 / 1000000)) :=
  Proofs.Section5CertifiedLRO.table_5_2_certified_lro_endpoints_proof

theorem anticommuting_pauli_universal_bound
    {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (ω : 𝒜 →ₗ[ℝ] ℝ) (hω1 : ω 1 = 1)
    (P Q : 𝒜) (hP2 : P * P = 1) (hQ2 : Q * Q = 1)
    (hAnti : P * Q + Q * P = 0) (hEq : ω P = ω Q)
    (hPos : ∀ t : ℝ, 0 ≤ ω ((P + Q - t • (1 : 𝒜)) * (P + Q - t • (1 : 𝒜)))) :
    |ω P| ≤ (Real.sqrt 2)⁻¹ :=
  Proofs.Section5CertifiedLRO.anticommuting_pauli_universal_bound_proof
    ω hω1 P Q hP2 hQ2 hAnti hEq hPos

/-! ## Non-Vacuity Consistency Witnesses for Input Interfaces -/

theorem nv_bond_rp_system_input : Nonempty (BondRPSystemInput 4 (Fin 2)) :=
  Proofs.Headlines.nv_bond_rp_system_input_proof

theorem nv_bootstrap_continuum_input : Nonempty (BootstrapContinuumInput (Fin 2) (Fin 1)) :=
  Proofs.Headlines.nv_bootstrap_continuum_input_proof

theorem nv_marshall_stability_input : Nonempty MarshallStabilityInput :=
  Proofs.Headlines.nv_marshall_stability_input_proof

theorem nv_certified_lro_input : Nonempty CertifiedLROInput :=
  Proofs.Headlines.nv_certified_lro_input_proof

/-! ## Main Paper Headline Theorems (Theorems 1.1–1.4) -/

theorem thm_1_bond_rp_ir_and_closed_interval_uniqueness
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
        0 < (P * X * P * Xᴴ).trace.re)) :=
  Proofs.Headlines.thm_1_bond_rp_ir_and_closed_interval_uniqueness_proof inp

theorem thm_2_spacetime_laplace_bootstrap_and_bicubic_cert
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
        min (inp.eu + (5 / 3) * inp.ev) ((5 / 3) * inp.eu + inp.ev)) :=
  Proofs.Headlines.thm_2_spacetime_laplace_bootstrap_and_bicubic_cert_proof inp

theorem thm_3_local_marshall_stability_and_diagonal_ferromagnetism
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
    (∀ g : ℝ, 0 ≤ g → g ≤ 1 / 10 → inp.e0H0 g - inp.e0H0 0 ≤ (2981 / 10000) * g) :=
  Proofs.Headlines.thm_3_local_marshall_stability_and_diagonal_ferromagnetism_proof inp

theorem thm_4_cold_certified_frustrated_neel_lro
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
      6248 / (10 : ℝ) ^ 8 < inp.liminfMx2Ord g) :=
  Proofs.Headlines.thm_4_cold_certified_frustrated_neel_lro_proof inp

end J1J2NeelLRO
end
