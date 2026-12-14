/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Core Mathematical Definitions for the Frustrated 2D Spin-1/2 `J₁`–`J₂` Heisenberg Model

Shared mathematical definitions used in the supporting library. -/

@[expose] public section
noncomputable section

namespace J1J2NeelLRO

open Matrix Finset
open scoped ComplexOrder

/-! ## Section 2: Dispersion, Cross-Plane Kernel, Spin Algebra, Duhamel & Lieb–Schupp -/

/-- The frustrated spin-wave dispersion `E_g(k₁, k₂)` of eq. (1.4). -/
def dispersion (g k₁ k₂ : ℝ) : ℝ :=
  2 * (2 - Real.cos k₁ - Real.cos k₂) - 4 * g * (1 - Real.cos k₁ * Real.cos k₂)

/-- The cyclic shift matrix `T` along the transverse ring `ℤ/Lℤ`. -/
def cyclicShift (L : ℕ) : Matrix (ZMod L) (ZMod L) ℝ :=
  fun i j => if j = i + 1 then 1 else 0

/-- The staggered cross-plane kernel `K(g) = I - g (T + Tᵀ)` of eq. (2.2). -/
def crossingKernel (L : ℕ) (g : ℝ) : Matrix (ZMod L) (ZMod L) ℝ :=
  (1 : Matrix (ZMod L) (ZMod L) ℝ) - g • (cyclicShift L + (cyclicShift L)ᵀ)

/-- The physical cross-plane kernel `K_phys(g) = I + g (T + Tᵀ)` of Section 2.1 and 2.3. -/
def crossingKernelPhys (L : ℕ) (g : ℝ) : Matrix (ZMod L) (ZMod L) ℝ :=
  (1 : Matrix (ZMod L) (ZMod L) ℝ) + g • (cyclicShift L + (cyclicShift L)ᵀ)

/-- Alternating transverse mode `(-1)^(y.val)` on `ℤ/Lℤ`. -/
def alternatingMode (L : ℕ) : ZMod L → ℝ :=
  fun y => (-1 : ℝ) ^ y.val

/-- Site-commuting `su(2)` spin generators along a transverse column `ℤ/Lℤ`. -/
structure IsSiteSU2 {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] {L : ℕ}
    (S : ZMod L → Fin 3 → 𝒜) : Prop where
  comm_ne : ∀ y y' : ZMod L, y ≠ y' → ∀ a b : Fin 3, S y a * S y' b = S y' b * S y a
  comm_xy : ∀ y : ZMod L, S y 0 * S y 1 - S y 1 * S y 0 = Complex.I • S y 2
  comm_yz : ∀ y : ZMod L, S y 1 * S y 2 - S y 2 * S y 1 = Complex.I • S y 0
  comm_zx : ∀ y : ZMod L, S y 2 * S y 0 - S y 0 * S y 2 = Complex.I • S y 1

/-- Finite-temperature Duhamel kernel weight for eigenvalue pair `(e₁, e₂)`. -/
def duhamelWeight (β e₁ e₂ : ℝ) : ℝ :=
  if e₁ = e₂ then β * Real.exp (-β * e₁)
  else (Real.exp (-β * e₂) - Real.exp (-β * e₁)) / (e₁ - e₂)

/-- Finite-temperature Duhamel susceptibility `χ_β` in an energy eigenbasis (Section 2.2),
where `a n m` denotes the symmetrized squared matrix-element weights `(|A_{nm}|² + |A_{mn}|²)/2`. -/
def duhamelChi {ι : Type*} [Fintype ι] (e : ι → ℝ) (a : ι → ι → ℝ) (β : ℝ) : ℝ :=
  (∑ n : ι, Real.exp (-β * e n))⁻¹ *
    ∑ n : ι, ∑ m : ι, a n m * duhamelWeight β (e n) (e m)

/-- The Lieb–Schupp coefficient-matrix superoperator `ℋ(C) = H_- C + C H_- - ∑ B_ν C B_ν`
of eq. (2.7). -/
def liebSchuppOp {d m : ℕ}
    (Hminus : Matrix (Fin d) (Fin d) ℂ)
    (B : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (C : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Hminus * C + C * Hminus - ∑ ν : Fin m, B ν * C * B ν

/-- Matrix absolute value `|C|` of a Hermitian matrix via its spectral decomposition. -/
def hermitianAbs {d : ℕ} {C : Matrix (Fin d) (Fin d) ℂ} (hC : C.IsHermitian) :
    Matrix (Fin d) (Fin d) ℂ :=
  (hC.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
    Matrix.diagonal (fun i => ((|hC.eigenvalues i| : ℝ) : ℂ)) *
    star (hC.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)

/-- Irreducibility of the action of `{H_-} ∪ {B_ν}` on `ℂ^d`: no nontrivial common invariant
subspace exists. -/
def IsIrreducibleFamily {d m : ℕ}
    (Hminus : Matrix (Fin d) (Fin d) ℂ)
    (B : Fin m → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ W : Submodule ℂ (Fin d → ℂ),
    (∀ v ∈ W, Hminus *ᵥ v ∈ W) →
    (∀ ν : Fin m, ∀ v ∈ W, B ν *ᵥ v ∈ W) →
    W = ⊥ ∨ W = ⊤

/-! ## Section 3: Spacetime Laplace Bootstrap, Hat Basis, Bicubic Bernstein & Geometric Remainder -/

/-- Single-rate Laplace factor `f_a(ω) = ω / (ω + a)` (Section 3.1). -/
def laplaceFactor (a ω : ℝ) : ℝ := ω / (ω + a)

/-- Projected-time Laplace kernel `G_{ab}(ω) = (a f_a(ω) + b f_b(ω)) / (a + b)` of eq. (3.3). -/
def projectedTimeKernel (a b ω : ℝ) : ℝ :=
  (a * laplaceFactor a ω + b * laplaceFactor b ω) / (a + b)

/-- Discrete positive spectral measure supported on strictly positive frequencies `ω > 0`. -/
structure DiscreteSpectralMeasure (α : Type*) where
  freqs : Finset α
  omega : α → ℝ
  weight : α → ℝ
  omega_pos : ∀ j ∈ freqs, 0 < omega j
  weight_nonneg : ∀ j ∈ freqs, 0 ≤ weight j

/-- Integer spectral moment `m_n = ∫ ω^n dμ(ω)` of a discrete spectral measure. -/
def DiscreteSpectralMeasure.moment {α : Type*} (μ : DiscreteSpectralMeasure α) (n : ℤ) : ℝ :=
  ∑ j ∈ μ.freqs, μ.weight j * (μ.omega j) ^ n

/-- Integral of a real function `F` against a discrete spectral measure. -/
def DiscreteSpectralMeasure.eval {α : Type*} (μ : DiscreteSpectralMeasure α) (F : ℝ → ℝ) : ℝ :=
  ∑ j ∈ μ.freqs, μ.weight j * F (μ.omega j)

/-- Positive part `y_+ = max(y, 0)`. -/
def posPart (y : ℝ) : ℝ := max y 0

/-- Rational cubic interpolation nodes `{0, 1/4, 3/4, 1}` of Section 3.3. -/
def lagrangeNode : Fin 4 → ℝ
  | 0 => 0
  | 1 => 1 / 4
  | 2 => 3 / 4
  | 3 => 1

/-- Cubic Lagrange basis polynomials `ℓ_i(t)` on `{0, 1/4, 3/4, 1}`. -/
def cubicLagrange : Fin 4 → ℝ → ℝ
  | 0, t => -(16 / 3 : ℝ) * (t - 1 / 4) * (t - 3 / 4) * (t - 1)
  | 1, t => (32 / 3 : ℝ) * t * (t - 3 / 4) * (t - 1)
  | 2, t => -(32 / 3 : ℝ) * t * (t - 1 / 4) * (t - 1)
  | 3, t => (16 / 3 : ℝ) * t * (t - 1 / 4) * (t - 3 / 4)

/-- Cubic Bernstein basis polynomials `B_i(s) = C(3, i) s^i (1 - s)^(3 - i)`. -/
def cubicBernstein : Fin 4 → ℝ → ℝ
  | 0, s => (1 - s) ^ 3
  | 1, s => 3 * s * (1 - s) ^ 2
  | 2, s => 3 * s ^ 2 * (1 - s)
  | 3, s => s ^ 3

/-- Exact rational Lagrange-to-Bernstein conversion matrix `T` of eq. (3.11). -/
def bernsteinTransformMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 9 : ℝ) • !![9, 0, 0, 0; -10, 24, -8, 3; 3, -8, 24, -10; 0, 0, 0, 9]

/-- Univariate cubic Lagrange interpolation operator `I_u` on `{0, 1/4, 3/4, 1}`. -/
def cubicInterp1D (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin 4, f (lagrangeNode i) * cubicLagrange i t

/-- Tensor bicubic Lagrange interpolation operator `I_u I_v` on `{0, 1/4, 3/4, 1}²`. -/
def bicubicInterp2D (F : ℝ → ℝ → ℝ) (u v : ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    F (lagrangeNode i) (lagrangeNode j) * cubicLagrange i u * cubicLagrange j v

/-! ## Section 4: Local Marshall-Sign Stability & Diagonal Ferromagnetism Constants -/

/-- Exchange-path parameter `b = (τ/2)^d / [R (R+1) ⋯ (R+d-1)]` of Theorem 4.2 and Lemma 4.3. -/
def connectedB (d R : ℕ) (τ : ℝ) : ℝ :=
  (τ / 2) ^ d / (∏ k ∈ Finset.range d, ((R + k : ℕ) : ℝ))

/-- Exact rational anchor parameter `h' = 73/128 + 2842/2^20 = 300429/524288` (Section 4.2). -/
def diagAnchorHPrime : ℝ := 73 / 128 + 2842 / (2 : ℝ) ^ 20

/-- Cold-verified `W = 12`, `χ = 512` strip-MPS energy ceiling `U₁(g)` (Section 4.2). -/
def mpsCeilingChi512 (g : ℝ) : ℝ :=
  -(6649709172 / (10 : ℝ) ^ 10) + (3965521250 / (10 : ℝ) ^ 10) * g

/-- Cold-verified `W = 12`, `χ = 3072` slab-rotated strip-MPS energy ceiling (Table 2). -/
def mpsCeilingSlab (g : ℝ) : ℝ :=
  -(6679209412 / (10 : ℝ) ^ 10) + (4061558609 / (10 : ℝ) ^ 10) * g

/-- Cold-verified `W = 12`, `χ = 3072` conservative ordinary-averaged strip-MPS ceiling (Table 2). -/
def mpsCeilingOrd (g : ℝ) : ℝ :=
  -(6679122292 / (10 : ℝ) ^ 10) + (4061696555 / (10 : ℝ) ^ 10) * g

/-! ## Section 5: Affine Dual Contraction, Unit-Pauli Norm & Certified Table 3 Bounds -/

/-- Pure unit-Pauli `ℓ₁` residual charge `d(r) = ∑_{W ≠ I} |r_W| - r_I` (eq. (5.1)). -/
def pauliDualLoss {W : Type*} [Fintype W] [DecidableEq W] (idW : W) (r : W → ℝ) : ℝ :=
  (∑ w ∈ Finset.univ.erase idW, |r w|) - r idW

/-- Certified pre-center lower bound `B = 0.0001242716` (eq. (5.1)). -/
def certB : ℝ := 1242716 / (10 : ℝ) ^ 10

/-- Certified uniform central-square charge upper bound `C = 3.028 × 10⁻⁶` (Section 5.3). -/
def certC : ℝ := 3028 / (10 : ℝ) ^ 9

/-- Certified outer inverse-stiffness integral upper bound `I = 0.018905342` (Section 5.3). -/
def certI : ℝ := 18905342 / (10 : ℝ) ^ 9

/-- Certified affine dual residual slope bounds `R₁..R₅` of eq. (5.3). -/
def certR1 : ℝ := 2196078 / (10 : ℝ) ^ 6
def certR2 : ℝ := 28792174 / (10 : ℝ) ^ 6
def certR3 : ℝ := 5447308 / (10 : ℝ) ^ 6
def certR4 : ℝ := 1384304 / (10 : ℝ) ^ 6
def certR5 : ℝ := 134373 / (10 : ℝ) ^ 6

/-- Exact dyadic energy dual weights `μ₀`, `μ₁` and their rounded upper bounds (Section 5.3). -/
def certMu0Exact : ℝ := 28404658337731 / (2 : ℝ) ^ 44
def certMu1Exact : ℝ := 349152130700381 / (2 : ℝ) ^ 46
def certMu0 : ℝ := 1615 / 1000
def certMu1 : ℝ := 4962 / 1000

/-- Exact normalization denominator `s + α₀` and its upper bound `1.000002` (Section 5.3). -/
def certNormExact : ℝ := 19342841528579012869756483 / 19342813113834066795298816
def certNormUpper : ℝ := 1000002 / (10 : ℝ) ^ 6

/-- Ordinary-averaged ceiling energy penalty `Δ_energy(g_b)` of eq. (5.4). -/
def deltaEnergyOrd (gb : ℝ) : ℝ :=
  (certMu0 + gb * certMu1) * (mpsCeilingOrd gb - mpsCeilingSlab gb)

/-- Master eq. (5.4) continuum staggered-magnetization lower bound functional. -/
def eq54LowerBound (B C I R1 R2 R3 R4 R5 normU dE gb : ℝ) : ℝ :=
  (B - C - (2 * gb / (1 - 2 * gb)) * I -
    (R1 * gb + R2 * gb ^ 2 + R3 * gb ^ 3 + R4 * gb ^ 4 + R5 * gb ^ 5) - dE) / normU

/-- Eq. (5.4) evaluated with the slab-rotated energy ceiling (`Δ_energy = 0`). -/
def eq54Slab (gb : ℝ) : ℝ :=
  eq54LowerBound certB certC certI certR1 certR2 certR3 certR4 certR5 certNormUpper 0 gb

/-- Eq. (5.4) evaluated with the conservative ordinary-averaged energy ceiling. -/
def eq54Ord (gb : ℝ) : ℝ :=
  eq54LowerBound certB certC certI certR1 certR2 certR3 certR4 certR5 certNormUpper
    (deltaEnergyOrd gb) gb

end J1J2NeelLRO
end
