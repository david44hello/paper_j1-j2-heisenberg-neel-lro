/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Ground-state simplicity on the reflected spin cylinder

In the time-reversed reflection basis, Pauli normalization gives four
times the spin-half Hamiltonian in §2.3. Width L/2 gives the square
torus. The conclusion includes the singular endpoint and strict
positivity of the unnormalized reflected trace. This result concerns
the coefficient-matrix representation.
-/

@[expose] public section
noncomputable section
namespace PauliGround

open Matrix Finset
open scoped ComplexOrder
variable {d m : ℕ} {V : Type} [Fintype V]

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Spins (V : Type) (d : ℕ) := V → Fin 3 → Mat d

/-- Pauli normalization. Matrices on distinct sites commute. -/
def pauli (S : Spins V d) : Prop :=
  (∀ x a, (S x a).IsHermitian) ∧
  (∀ x a, S x a * S x a = 1) ∧
  (∀ x a b, a ≠ b → S x a * S x b = -(S x b * S x a)) ∧
  (∀ x a, S x (a + 1) * S x (a + 2) = Complex.I • S x a) ∧
  (∀ x y, x ≠ y → ∀ a b, S x a * S y b = S y b * S x a)

def fieldAt (S : Spins V d) (w : V → ℝ) (a : Fin 3) : Mat d :=
  ∑ x, (w x : ℂ) • S x a

/-- Boundary channels, with one copy for each spin axis. -/
def channels (S : Spins V d) (b : Fin m → V → ℝ) (i : Fin (m * 3)) : Mat d :=
  fieldAt S (b (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2

def crossing (b : Fin m → V → ℝ) (x y : V) : ℝ :=
  ∑ i, b i x * b i y

/-- Each exchange pair occurs twice in this sum. -/
def half (S : Spins V d) (J : V → V → ℝ) : Mat d :=
  (2 : ℂ)⁻¹ • ∑ x, ∑ y, ∑ a : Fin 3, (J x y : ℂ) • (S x a * S y a)

/-- The coefficient-matrix Hamiltonian. -/
def action (H : Mat d) (B : Fin m → Mat d) (C : Mat d) : Mat d :=
  H * C + C * H - ∑ i, B i * C * B i

abbrev Sites (w L : ℕ) := Fin w × ZMod L

section Cylinder
variable {w L : ℕ} [NeZero L]

/-- One horizontal bond and two diagonal bonds across neighboring columns. -/
def rowKernel (g : ℝ) (x y : ZMod L) : ℝ :=
  if x = y then 1 else if y = x + 1 ∨ x = y + 1 then g else 0

/-- Exchange coefficients on the open cylinder, periodic in the second index. -/
def exchange (g : ℝ) (x y : Sites w L) : ℝ :=
  if x.1 = y.1 then
    if y.2 = x.2 + 1 ∨ x.2 = y.2 + 1 then 1 else 0
  else if x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val then rowKernel g x.2 y.2 else 0

/-- Two copies of the physical crossing matrix, one on each boundary column. -/
def boundaryGram (g : ℝ) (x y : Sites w L) : ℝ :=
  if x.1 = y.1 ∧ (x.1.val = 0 ∨ x.1.val + 1 = w) then rowKernel g x.2 y.2 else 0
end Cylinder

/-- For an open half-cylinder of width w at least two and even circumference
L at least four, the local Pauli triples and the prescribed boundary Gram
factorization both exist. Every such realization has irreducible half-system
action, a positive definite minimizing coefficient matrix, a simple lowest
eigenvalue and strictly positive unnormalized reflected trace. No inverse
of the crossing matrix is needed, including at g = 1/2. -/
theorem cylinder_ground_simplicity
    (w L : ℕ) [NeZero L] (_hw : 2 ≤ w) (hl : 4 ≤ L) (hev : Even L)
    (g : ℝ) (hg : 0 ≤ g) (hg' : g ≤ 1/2) :
    let d := 2 ^ (w * L)
    (∃ S : Spins (Sites w L) d, pauli S) ∧
    (∃ m : ℕ, ∃ b : Fin m → Sites w L → ℝ, crossing b = boundaryGram g) ∧
    ∀ (S : Spins (Sites w L) d) (_hp : pauli S)
      (m : ℕ) (b : Fin m → Sites w L → ℝ), crossing b = boundaryGram g →
    let H := half S (exchange g)
    let B := channels S b
    (∀ W : Submodule ℂ (Fin d → ℂ),
      (∀ v ∈ W, H *ᵥ v ∈ W) →
      (∀ i, ∀ v ∈ W, B i *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    ∃ (e : ℝ) (P : Mat d), P.PosDef ∧ action H B P = (e : ℂ) • P ∧
      (∀ C : Mat d, e * (Cᴴ * C).trace.re ≤ (Cᴴ * action H B C).trace.re) ∧
      (∀ C : Mat d, (Cᴴ * action H B C).trace.re = e * (Cᴴ * C).trace.re ↔
        ∃ z : ℂ, C = z • P) ∧
      (∀ C : Mat d, action H B C = (e : ℂ) • C → ∃ z : ℂ, C = z • P) ∧
      (∀ X : Mat d, X ≠ 0 →
        0 < (P * X * P * Xᴴ).trace.re ∧ (P * X * P * Xᴴ).trace.im = 0) := by
  sorry

end PauliGround
