-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

/-!
# The definitions of the main theorems

Spin `1/2` operators on a finite set of sites are complex matrices whose rows and columns are the configurations
`V → Bool`, where `true` is spin up. The numbers of theorems, equations and sections are those of the paper.
-/

@[expose] public noncomputable section

open Matrix Finset Complex
open scoped ComplexConjugate ComplexOrder

namespace J1J2NeelLRO

/-! ### Spin operators on a finite set of sites -/

/-- A configuration gives every site spin up (`true`) or spin down (`false`). -/
abbrev Conf (V : Type*) := V → Bool

/-- Operators of the spin system on `V`, in the basis of the configurations. -/
abbrev Op (V : Type*) := Matrix (Conf V) (Conf V) ℂ

/-- The three Pauli matrices `σ^x, σ^y, σ^z`, for `a = 0, 1, 2`. -/
def pauli (a : Fin 3) : Matrix Bool Bool ℂ := fun s t =>
  match a with
  | 0 => if s = t then 0 else 1
  | 1 => if s = t then 0 else if s then -I else I
  | 2 => if s = t then (if s then 1 else -1) else 0

section Generic
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The matrix `m` at the site `i`, and the identity at all other sites. -/
def siteOp (i : V) (m : Matrix Bool Bool ℂ) : Op V := fun x y =>
  if ∀ j, j ≠ i → x j = y j then m (x i) (y i) else 0

/-- The spin operator `S_i^a = σ_i^a / 2`. -/
def spin (a : Fin 3) (i : V) : Op V := (1 / 2 : ℂ) • siteOp i (pauli a)

/-- The exchange `S_i · S_j`. -/
def exchange (i j : V) : Op V := ∑ a, spin a i * spin a j

/-- The total spin `∑_i S_i^a`. -/
def totalSpin (a : Fin 3) : Op V := ∑ i, spin a i

/-- The operator `b` on the sites of `A`, times the identity on the other sites. -/
def extend (A : Set V) [DecidablePred (· ∈ A)] (b : Op A) : Op V := fun x y =>
  if ∀ j, j ∉ A → x j = y j then b (fun i => x i) (fun i => y i) else 0

/-- `B` is an operator on the sites of `A`. -/
def SupportedOn (A : Set V) [DecidablePred (· ∈ A)] (B : Op V) : Prop := ∃ b : Op A, B = extend A b

/-- The configuration that is `x` on `A` and `e` on the other sites. -/
def join (A : Set V) [DecidablePred (· ∈ A)] (x : Conf A) (e : Conf (Aᶜ : Set V)) : Conf V := fun i =>
  if h : i ∈ A then x ⟨i, h⟩ else e ⟨i, h⟩

/-- The reduced density matrix on `A`: the partial trace of `ρ` over the other sites. -/
def reduced (A : Set V) [DecidablePred (· ∈ A)] (ρ : Op V) : Op A := fun x y =>
  ∑ e : Conf (Aᶜ : Set V), ρ (join A x e) (join A y e)

end Generic

/-! ### Ground states, Gibbs states and the spectral measure -/

section States
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The smallest eigenvalue of a Hermitian matrix. -/
def groundEnergy (H : Matrix n n ℂ) : ℝ :=
  sInf {E : ℝ | ∃ v : n → ℂ, v ≠ 0 ∧ H *ᵥ v = (E : ℂ) • v}

/-- The space of the ground states of a Hermitian matrix: the eigenvectors of the smallest eigenvalue, and `0`. -/
def groundSpace (H : Matrix n n ℂ) : Submodule ℂ (n → ℂ) where
  carrier := {v | H *ᵥ v = (groundEnergy H : ℂ) • v}
  add_mem' := by intro v w hv hw; simp only [Set.mem_ofPred_eq] at *; rw [Matrix.mulVec_add, hv, hw, smul_add]
  zero_mem' := by simp
  smul_mem' := by intro c v hv; simp only [Set.mem_ofPred_eq] at *; rw [Matrix.mulVec_smul, hv, smul_comm]

/-- `P_0`, the orthogonal projection onto the ground states of a Hermitian matrix `H`, as a function of `H`: it has the
eigenvectors of `H`, with the value `1` at the smallest eigenvalue and `0` at all others. -/
def groundProj (H : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (fun E : ℝ => if E = groundEnergy H then (1 : ℝ) else 0) H

/-- The ground state expectation `ω_0(B) = Tr(P_0 B) / Tr P_0`, for a Hermitian matrix `H`. -/
def groundMean (H B : Matrix n n ℂ) : ℂ := (groundProj H * B).trace / (groundProj H).trace

/-- The Gibbs expectation `ω_β(B) = Tr(e^(-βH) B) / Tr e^(-βH)`. -/
def gibbsMean (β : ℝ) (H B : Matrix n n ℂ) : ℂ :=
  (NormedSpace.exp (-(β : ℂ) • H) * B).trace / (NormedSpace.exp (-(β : ℂ) • H)).trace

/-- The integral `∫ f dμ` over the spectral measure of `A` in the ground states of a Hermitian matrix `H`, (2.6): the mean
over the ground states `m` of `∑_n |⟨n, A m⟩|^2 f(e_n)`, where `n` runs through the eigenvectors above the ground energy and
`e_n > 0` is the distance of the eigenvalue from the ground energy. -/
def spectralIntegral (H A : Matrix n n ℂ) (f : ℝ → ℝ) : ℝ :=
  (groundMean H (Aᴴ * cfc (fun E : ℝ => if E = groundEnergy H then 0 else f (E - groundEnergy H)) H * A)).re

end States

/-! ### The model on the torus -/

/-- The sites of the square torus of side `L`. -/
abbrev Site (L : ℕ) := ZMod L × ZMod L

section Torus
variable (L : ℕ) [NeZero L]

/-- The Hamiltonian (1.1). For `L ≥ 4` each of the `2 L^2` nearest pairs and of the `2 L^2` diagonal pairs occurs once. -/
def hamiltonian (g : ℝ) : Op (Site L) :=
  ∑ i : Site L, (exchange i (i + (1, 0)) + exchange i (i + (0, 1))) +
    (g : ℂ) • ∑ i : Site L, (exchange i (i + (1, 1)) + exchange i (i + (1, -1)))

variable {L}

/-- The staggered sign `η_i = (-1)^(i_1 + i_2)`, for even `L`. -/
def stag (i : Site L) : ℝ := (-1) ^ (i.1.val + i.2.val)

/-- The momentum `k ∈ (2π/L) ℤ^2` with the number `q`, as a pair of angles in `(-π, π]`. -/
def angle (q : Site L) : ℝ × ℝ := (2 * Real.pi * q.1.valMinAbs / L, 2 * Real.pi * q.2.valMinAbs / L)

/-- The plane wave `e^(i k · i)` with the momentum number `q`. -/
def planeWave (q i : Site L) : ℂ := Complex.exp (I * ((angle q).1 * i.1.val + (angle q).2 * i.2.val))

/-- The staggered Fourier mode `A(k) = N^(-1/2) ∑_i e^(i k · i) η_i S_i^z`, (1.2). -/
def fourierMode (q : Site L) : Op (Site L) :=
  (1 / L : ℂ) • ∑ i : Site L, (planeWave q i * (stag i : ℂ)) • spin 2 i

/-- The magnetization squared `m_x^2(g; L)`, (1.3). -/
def magnetizationSq (L : ℕ) [NeZero L] (g : ℝ) : ℝ :=
  (1 / (L : ℝ) ^ 4) * ∑ i : Site L, ∑ j : Site L,
    stag i * stag j * (groundMean (hamiltonian L g) (spin 0 i * spin 0 j)).re

/-- The full Néel order parameter squared, `N^(-2) ∑_(i,j) η_i η_j ω(S_i · S_j)`. -/
def neelSq (L : ℕ) [NeZero L] (g : ℝ) : ℝ :=
  (1 / (L : ℝ) ^ 4) * ∑ i : Site L, ∑ j : Site L,
    stag i * stag j * (groundMean (hamiltonian L g) (exchange i j)).re

/-- The dispersion `E_g(k)`, (1.4). -/
def dispersion (g : ℝ) (k : ℝ × ℝ) : ℝ :=
  2 * (2 - Real.cos k.1 - Real.cos k.2) - 4 * g * (1 - Real.cos k.1 * Real.cos k.2)

/-- The matrix `D_g` of Section 2.2 applied to a field `h`: `(D_g h)_i = ∑_j J'_ij (h_i - h_j)`, where `J'_ij` is `1` for the
four nearest neighbors `j` of `i` and `-g` for its four diagonal neighbors. So `(h, D_g h)` is the sum of
`J'_ij (h_i - h_j)^2` over the pairs. -/
def couplingForm (g : ℝ) (h : Site L → ℂ) (i : Site L) : ℂ :=
  (4 * h i - h (i + (1, 0)) - h (i - (1, 0)) - h (i + (0, 1)) - h (i - (0, 1))) -
    g * (4 * h i - h (i + (1, 1)) - h (i - (1, 1)) - h (i + (1, -1)) - h (i - (1, -1)))

/-- The staggered spin `X_i^b = η_i S_i^b`, minus `h_i` for the component `b = a`. -/
def shiftedSpin (a : Fin 3) (h : Site L → ℝ) (b : Fin 3) (i : Site L) : Op (Site L) :=
  (stag i : ℂ) • spin b i - (if b = a then (h i : ℂ) else 0) • 1

/-- The Hamiltonian `H_L(g; h)` of Section 2.1: (2.1) with `X_i^a - h_i` in place of `X_i^a` for one component `a`. The
constant is chosen so that `h = 0` gives the Hamiltonian (1.1), for even `L`. -/
def shiftedHamiltonian (g : ℝ) (a : Fin 3) (h : Site L → ℝ) : Op (Site L) :=
  (1 / 2 : ℂ) • ∑ i : Site L, ∑ b : Fin 3,
      ((shiftedSpin a h b i - shiftedSpin a h b (i + (1, 0))) ^ 2 +
        (shiftedSpin a h b i - shiftedSpin a h b (i + (0, 1))) ^ 2) -
    (g / 2 : ℂ) • ∑ i : Site L, ∑ b : Fin 3,
      ((shiftedSpin a h b i - shiftedSpin a h b (i + (1, 1))) ^ 2 +
        (shiftedSpin a h b i - shiftedSpin a h b (i + (1, -1))) ^ 2) -
    (3 / 2 * (L : ℂ) ^ 2 * (1 - g)) • 1

/-! ### Bond mirrors and reflection positivity -/

/-- The columns (`ax = false`) or the rows (`ax = true`) with the numbers `n + 1, …, n + L/2`: one half of the torus, for even
`L`. -/
def halfTorus (ax : Bool) (n : ZMod L) : Set (Site L) :=
  {i | ((if ax then i.2 else i.1) - (n + 1)).val < L / 2}

instance (ax : Bool) (n : ZMod L) : DecidablePred (· ∈ halfTorus ax n) := fun i =>
  inferInstanceAs (Decidable (((if ax then i.2 else i.1) - (n + 1)).val < L / 2))

/-- The reflection at the mirror between the columns (or rows) `n` and `n + 1`. For even `L` it exchanges the half
`halfTorus ax n` with the other half. The second mirror lies opposite, and is the same map. -/
def mirror (ax : Bool) (n : ZMod L) (i : Site L) : Site L :=
  if ax then (i.1, 2 * n + 1 - i.2) else (2 * n + 1 - i.1, i.2)

/-- The antilinear map `Θ` of Section 2.1: the reflection of the sites together with the time reversal of every spin,
`(Θ B)(x, y) = ε(x) ε(y) conj B(x', y')`. Here `x'` is `x` reflected and with all spins turned over, and `ε(x)` is `-1` to the
number of down spins of `x`. So `Θ(S_i^a) = -S_{θ i}^a`. -/
def timeReflection (ax : Bool) (n : ZMod L) (B : Op (Site L)) : Op (Site L) := fun x y =>
  (∏ i, if x i then 1 else -1) * (∏ i, if y i then 1 else -1) *
    conj (B (fun i => !x (mirror ax n i)) (fun i => !y (mirror ax n i)))

/-! ### The Laplace matrices and the outer certificate of Section 3 -/

/-- The imaginary time evolution `e^(tH) B e^(-tH)`. -/
def evolve (H : Op (Site L)) (t : ℝ) (B : Op (Site L)) : Op (Site L) :=
  NormedSpace.exp ((t : ℂ) • H) * B * NormedSpace.exp (-(t : ℂ) • H)

/-- `ω_β(T X_u(s) X_v(t))`, where `X_u = η_u S_u^z` and the later insertion stands on the left, as in (3.1). -/
def timeKernel (β g : ℝ) (u v : Site L) (s t : ℝ) : ℂ :=
  let H := hamiltonian L g
  let Xu := evolve H s ((stag u : ℂ) • spin 2 u)
  let Xv := evolve H t ((stag v : ℂ) • spin 2 v)
  gibbsMean β H (if t ≤ s then Xu * Xv else Xv * Xu)

/-- The kernel `G_ab(ω)` of (3.3) for rates `a, b ≥ 0`, with `f_a(ω) = ω / (ω + a)`. The rate `0` stands for the equal-time
index `0` of the paper. -/
def laplaceKernel (a b ω : ℝ) : ℝ :=
  if a = 0 then (if b = 0 then 1 else ω / (ω + b))
  else if b = 0 then ω / (ω + a) else (a * (ω / (ω + a)) + b * (ω / (ω + b))) / (a + b)

/-- The reflection matrix (3.4) at the transverse momentum number `p`, for the rates `rate` and `r` distances from the mirror.
For `ax = true` the two coordinates are exchanged. -/
def laplaceMatrix (g : ℝ) {κ : Type} (rate : κ → ℝ) (r : ℕ) (ax : Bool) (p : ZMod L) :
    Matrix (κ × Fin r) (κ × Fin r) ℝ := fun u v =>
  (1 / L : ℝ) * ∑ q : ZMod L, Real.cos ((u.2 + v.2 + 1 : ℝ) * (2 * Real.pi * q.valMinAbs / L)) *
    spectralIntegral (hamiltonian L g) (fourierMode (if ax then (p, q) else (q, p)))
      (laplaceKernel (rate u.1) (rate v.1))

/-- The spectral moment `m_n(k) = ∫ ω^n dμ_k(ω)`. -/
def moment (g : ℝ) (n : ℕ) (q : Site L) : ℝ :=
  spectralIntegral (hamiltonian L g) (fourierMode q) (fun ω => ω ^ n)

/-- The average `⟨1_S F⟩_L`: the sum of `F` over the momenta in `S`, divided by the number `L^2` of all momenta of the torus.
-/
def zoneMean (S : Set (ℝ × ℝ)) (F : Site L → ℝ) : ℝ := by
  classical exact (1 / (L : ℝ) ^ 2) * ∑ q : Site L, if angle q ∈ S then F q else 0

end Torus

/-- A general real trigonometric polynomial on `[-π, π]^2`:
`∑_{ℓ ∈ ℤ × ℤ} (c_ℓ.1 cos(ℓ_1 k_1 + ℓ_2 k_2) + c_ℓ.2 sin(ℓ_1 k_1 + ℓ_2 k_2))`. -/
def realTrigPoly (c : ℤ × ℤ →₀ ℝ × ℝ) (k : ℝ × ℝ) : ℝ :=
  c.sum fun l a => a.1 * Real.cos (l.1 * k.1 + l.2 * k.2) + a.2 * Real.sin (l.1 * k.1 + l.2 * k.2)

/-- The cosine-product polynomial `∑_ℓ c_ℓ cos(ℓ_1 k_1) cos(ℓ_2 k_2)` used in the outer table of Section 5.3. -/
def trigPoly (c : ℕ × ℕ →₀ ℝ) (k : ℝ × ℝ) : ℝ :=
  c.sum fun l a => a * Real.cos (l.1 * k.1) * Real.cos (l.2 * k.2)

/-- Convert a cosine-product polynomial `∑_ℓ c_ℓ cos(ℓ_1 k_1) cos(ℓ_2 k_2)` into a general real trigonometric polynomial via
`cos(ℓ_1 k_1) cos(ℓ_2 k_2) = (cos(ℓ_1 k_1 + ℓ_2 k_2) + cos(ℓ_1 k_1 - ℓ_2 k_2)) / 2`. -/
def cosPolyToReal (c : ℕ × ℕ →₀ ℝ) : ℤ × ℤ →₀ ℝ × ℝ :=
  c.sum fun l a =>
    Finsupp.single ((l.1 : ℤ), (l.2 : ℤ)) (a / 2, 0) +
    Finsupp.single ((l.1 : ℤ), -(l.2 : ℤ)) (a / 2, 0)

/-- The central square `U = {|k_1|, |k_2| ≤ π h}`. -/
def centralSquare (h : ℝ) : Set (ℝ × ℝ) := {k | |k.1| ≤ Real.pi * h ∧ |k.2| ≤ Real.pi * h}

/-- The outer zone `U^c = [-π, π]^2 \ U`. -/
def outerZone (h : ℝ) : Set (ℝ × ℝ) :=
  (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) \ centralSquare h

/-- The data of an outer certificate, Section 3.2: finitely many rates `a > 0`, the profile `R(θ)` of positive semidefinite
matrices for `0 ≤ θ ≤ π`, whose index `none` is the equal-time index `0`, the general real trigonometric polynomials `w`,
`b_2`, `b_4`, and the prices `λ_n` on the outer zone. The conditions on these data are not a part of the structure, they stand
in `IsCertificate`. -/
structure OuterData (κ : Type) (r : ℕ) where
  /-- the rates -/
  rate : κ → ℝ
  /-- the dual profile `R(θ)` -/
  R : ℝ → Matrix (Option κ × Fin r) (Option κ × Fin r) ℝ
  /-- the real trigonometric polynomial `w = p_0` -/
  w : ℤ × ℤ →₀ ℝ × ℝ
  /-- the real trigonometric polynomial `b_2 = p_2` -/
  b₂ : ℤ × ℤ →₀ ℝ × ℝ
  /-- the real trigonometric polynomial `b_4 = p_4` -/
  b₄ : ℤ × ℤ →₀ ℝ × ℝ
  /-- the prices `λ_0, λ_1, λ_3, λ_5`; the other values are not used -/
  price : ℕ → ℝ × ℝ → ℝ

namespace OuterData
variable {κ : Type} [Fintype κ] {r : ℕ} (D : OuterData κ r)

/-- `Ψ(k, ω)` of (3.5). For positive rates its value at `ω = 0` is `ψ_0(k)`, and `Ψ(k, ω) - Ψ(k, 0)` is the sum of
`ψ_a(k) f_a(ω)`. -/
def Psi (k : ℝ × ℝ) (ω : ℝ) : ℝ :=
  (1 / 2) * ∑ u, ∑ v, (D.R |k.2| u v * Real.cos ((u.2 + v.2 + 1 : ℝ) * k.1) +
    D.R |k.1| u v * Real.cos ((u.2 + v.2 + 1 : ℝ) * k.2)) *
      laplaceKernel (u.1.elim 0 D.rate) (v.1.elim 0 D.rate) ω

/-- `s = -w(0)`. -/
def s : ℝ := -realTrigPoly D.w (0, 0)

/-- `α_0 = ψ_0(0)`. -/
def α₀ : ℝ := D.Psi (0, 0) 0

/-- The conditions of Theorem 1.2 (2) on the data: the rates are positive, `R(θ)` is continuous and positive semidefinite on
`[0, π]`, `λ_0 ≥ 0`, and the rational function (3.6) is nonnegative on the outer zone for every `ω > 0`. -/
def IsCertificate (h : ℝ) : Prop :=
  (∀ a, 0 < D.rate a) ∧ ContinuousOn D.R (Set.Icc 0 Real.pi) ∧ (∀ θ ∈ Set.Icc 0 Real.pi, (D.R θ).PosSemidef) ∧
  (∀ k ∈ outerZone h, 0 ≤ D.price 0 k) ∧
  ∀ k ∈ outerZone h, ∀ ω : ℝ, 0 < ω →
    0 ≤ D.price 0 k / ω + D.price 1 k * ω + D.price 3 k * ω ^ 3 + D.price 5 k * ω ^ 5 +
      realTrigPoly D.w k + realTrigPoly D.b₂ k * ω ^ 2 + realTrigPoly D.b₄ k * ω ^ 4 - D.Psi k ω

/-- The prices are bounded on the outer zone, and continuous there outside a closed set of area zero. The paper says
"piecewise continuous". -/
def PricesRegular (h : ℝ) : Prop :=
  ∃ (Z : Set (ℝ × ℝ)) (B : ℝ), IsClosed Z ∧ MeasureTheory.volume Z = 0 ∧
    ∀ n ∈ ({0, 1, 3, 5} : Finset ℕ), ContinuousOn (D.price n) (outerZone h \ Z) ∧ ∀ k ∈ outerZone h, |D.price n k| ≤ B

/-- The upper charge `C_L` of the central square, (3.8). -/
def centralCharge (L : ℕ) [NeZero L] (g h : ℝ) : ℝ :=
  zoneMean (L := L) (centralSquare h) (fun q =>
      if q = 0 then 0 else max (D.Psi (angle q) 0 - realTrigPoly D.w (angle q)) 0 * moment g 0 q) +
    zoneMean (L := L) (centralSquare h) (fun q =>
      max (-realTrigPoly D.b₂ (angle q)) 0 * moment g 2 q + max (-realTrigPoly D.b₄ (angle q)) 0 * moment g 4 q +
        spectralIntegral (hamiltonian L g) (fourierMode q) (fun ω => D.Psi (angle q) ω - D.Psi (angle q) 0))

end OuterData

/-- The even sides `4, 6, 8, …` of the tori, numbered by `t = 0, 1, 2, …`. -/
def side (t : ℕ) : ℕ := 2 * (t + 2)

instance (t : ℕ) : NeZero (side t) := ⟨Nat.mul_ne_zero two_ne_zero (Nat.succ_ne_zero (t + 1))⟩

/-- The coefficient of `m_n` at the harmonic `ℓ`: the average of `cos(ℓ_1 k_1) cos(ℓ_2 k_2) m_n(k)` over the momenta. For even
`L ≥ 4` and `0 ≤ g ≤ 1/2` it is a combination of ground state correlations at a bounded distance. -/
def momentCoeff (L : ℕ) [NeZero L] (g : ℝ) (n : ℕ) (l : ℕ × ℕ) : ℝ :=
  zoneMean (L := L) Set.univ (fun q =>
    Real.cos (l.1 * (angle q).1) * Real.cos (l.2 * (angle q).2) * moment g n q)

/-- The trigonometric polynomial with the harmonics `0 ≤ ℓ_1, ℓ_2 ≤ n` and the coefficients `μ`, where each harmonic with
`ℓ_i > 0` stands for `ℓ_i` and `-ℓ_i`. For `n = 1, 3, 5`, even `L > 2n + 1` and `0 ≤ g ≤ 1/2` the moment `m_n` is the one with
`momentCoeff`. -/
def momentPoly (n : ℕ) (μ : ℕ × ℕ → ℝ) (k : ℝ × ℝ) : ℝ :=
  ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
    (if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * μ (i, j) * Real.cos (i * k.1) * Real.cos (j * k.2)

/-- The bound `M_n = (n+1)! (4(1+b))^n / 4` of the odd moments, for `0 ≤ g ≤ b`. -/
def momentBound (b : ℝ) (n : ℕ) : ℝ := (n + 1).factorial * (4 * (1 + b)) ^ n / 4

/-- The right side of (3.9), for `0 ≤ b < 1/2` and `0 < h < 1`. -/
def chargeBound (b h W V₂ V₄ T : ℝ) : ℝ :=
  2 * W * h * Real.arsinh 1 / (Real.pi * √(2 * (1 - 2 * b) * (1 - h ^ 2))) +
    h ^ 2 * (T + V₂ * √(momentBound b 3) + V₄ * √(momentBound b 3 * momentBound b 5))

/-! ### Local observables and arbitrary states, Section 4 -/

/-- A state of the spin system: a density matrix. -/
def IsState {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- The number of up spins. -/
def upCount {V : Type*} [Fintype V] (x : Conf V) : ℕ := (univ.filter fun i => x i = true).card

/-- Nearest neighbors in `ℤ^2`. -/
def Adjacent (c d : ℤ × ℤ) : Prop := |c.1 - d.1| + |c.2 - d.2| = 1

/-- The set `C` of lattice sites is connected by nearest neighbor steps inside `C`. -/
def IsConnectedCore (C : Finset (ℤ × ℤ)) : Prop :=
  ∀ c d : C, Relation.ReflTransGen (fun a b : C => Adjacent a b) c d

/-- `y` arises from `x` by exchanging two opposite spins at nearest neighbors in `C`. -/
def ExchangeStep {C : Finset (ℤ × ℤ)} (x y : Conf C) : Prop :=
  ∃ c d : C, Adjacent c d ∧ x c ≠ x d ∧ y = x ∘ Equiv.swap c d

/-- `y` arises from `x` by at most `m` exchanges of opposite spins at nearest neighbors in `C`. -/
def ExchangeReach {C : Finset (ℤ × ℤ)} : ℕ → Conf C → Conf C → Prop
  | 0, x, y => x = y
  | m + 1, x, y => x = y ∨ ∃ z, ExchangeStep x z ∧ ExchangeReach m z y

/-- A balanced spin flip on `C`: an involution of the configurations that keeps the number of up spins. -/
def IsBalancedFlip {C : Finset (ℤ × ℤ)} (f : Conf C → Conf C) : Prop :=
  Function.Involutive f ∧ ∀ x, upCount (f x) = upCount x

/-- For an involution `f`, the real symmetric partial permutation `X` of Section 4.1: it exchanges `x` and `f x` where they
are different, and is zero on the configurations that `f` keeps. -/
def flipOp {C : Finset (ℤ × ℤ)} (f : Conf C → Conf C) : Op C := fun x y => if y = f x ∧ x ≠ y then 1 else 0

/-- The projection onto the active configurations, those with `f x ≠ x`. It is `P = X^2` for an involution `f`. -/
def activeOp {C : Finset (ℤ × ℤ)} (f : Conf C → Conf C) : Op C := fun x y => if x = y ∧ f x ≠ x then 1 else 0

section Observables
variable {L : ℕ} [NeZero L]

/-- The site `t + c` of the torus. -/
def shift (t : Site L) (c : ℤ × ℤ) : Site L := (t.1 + c.1, t.2 + c.2)

/-- The operator `b` on the copy `t + C` of `C`, times the identity elsewhere. It has this meaning if the sites `t + c` are
different for different `c`. -/
def place {C : Finset (ℤ × ℤ)} (b : Op C) (t : Site L) : Op (Site L) := fun x y =>
  if ∀ j, (∀ c ∈ C, j ≠ shift t c) → x j = y j then b (fun c => x (shift t c)) (fun c => y (shift t c)) else 0

/-- The sign of the Marshall gauge: `-1` to the number of up spins at the sites with odd `i_1 + i_2`. -/
def gaugeSign (x : Conf (Site L)) : ℝ :=
  ∏ i : Site L, if (i.1.val + i.2.val) % 2 = 1 ∧ x i = true then -1 else 1

/-- An operator in the Marshall gauge: conjugated with the rotation by `π` about the `z`-axis on one sublattice. -/
def gauge (B : Op (Site L)) : Op (Site L) := fun x y => ((gaugeSign x * gaugeSign y : ℝ) : ℂ) * B x y

/-- The expectation `Re ω(X̄)` in the state `ρ` of the average over the copies `t + C`, `t ∈ T`, of the operator `b`, which is
given in the Marshall gauge. It has this meaning if `T` is not empty and the sites `t + c` are different for different `c`. -/
def meanOver {C : Finset (ℤ × ℤ)} (T : Finset (Site L)) (ρ : Op (Site L)) (b : Op C) : ℝ :=
  (1 / T.card : ℝ) * ∑ t ∈ T, (ρ * gauge (place b t)).trace.re

/-- The excess `δ` of the energy per site over the ground state of the unfrustrated Hamiltonian `H_(0,L)`, (4.1). -/
def energyDefect (ρ : Op (Site L)) : ℝ :=
  ((ρ * hamiltonian L 0).trace.re - groundEnergy (hamiltonian L 0)) / (L : ℝ) ^ 2

/-- The number of nearest neighbor steps between two sites of the torus. -/
def torusDist (i j : Site L) : ℕ := (i.1 - j.1).valMinAbs.natAbs + (i.2 - j.2).valMinAbs.natAbs

/-- Different copies `t + C`, `t ∈ T`, have a distance greater than `D`. -/
def IsPacking (C : Finset (ℤ × ℤ)) (D : ℕ) (T : Finset (Site L)) : Prop :=
  ∀ t ∈ T, ∀ u ∈ T, t ≠ u → ∀ c ∈ C, ∀ d ∈ C, D < torusDist (shift t c) (shift u d)

/-- The entry `(σ_A)_(x,y)` of the reduced density matrix on `A` in the Marshall gauge, averaged over all translates. It has
this meaning if the sites `t + c`, `c ∈ A`, are different. -/
def averagedReduced (A : Finset (ℤ × ℤ)) (ρ : Op (Site L)) (x y : Conf A) : ℂ :=
  (1 / (L : ℂ) ^ 2) * ∑ t : Site L, (ρ * gauge (place (Matrix.single y x 1) t)).trace

/-- The ground state `ω_(0,L,g)` as a density matrix, `P_0 / Tr P_0`. -/
def groundState (L : ℕ) [NeZero L] (g : ℝ) : Op (Site L) :=
  (groundProj (hamiltonian L g)).trace⁻¹ • groundProj (hamiltonian L g)

end Observables

/-- The exchange of the two spins at `0` and `u`, as a flip of the configurations on `C = {0, u}`. -/
def pairFlip (u : ℤ × ℤ) (x : Conf ({(0, 0), u} : Finset (ℤ × ℤ))) : Conf ({(0, 0), u} : Finset (ℤ × ℤ)) :=
  x ∘ Equiv.swap ⟨(0, 0), Finset.mem_insert_self _ _⟩ ⟨u, Finset.mem_insert_of_mem (Finset.mem_singleton_self u)⟩

/-! ### Hat functions and cubic interpolation, Section 3.3 -/

/-- The hat function `φ_j` of the knots `τ_0 < τ_1 < …`: `1` at `τ_j`, `0` at the other knots, linear between neighboring
knots, and constant outside of the outer knots. -/
def hat {K : ℕ} (τ : Fin K → ℝ) (j : Fin K) (θ : ℝ) : ℝ :=
  max 0 (min
    (if _h : 0 < j.val then (θ - τ ⟨j.val - 1, (j.val.sub_le 1).trans_lt j.isLt⟩) / (τ j - τ ⟨j.val - 1, (j.val.sub_le 1).trans_lt j.isLt⟩) else 1)
    (if h : j.val + 1 < K then (τ ⟨j.val + 1, h⟩ - θ) / (τ ⟨j.val + 1, h⟩ - τ j) else 1))

/-- The interpolation nodes `0, 1/4, 3/4, 1`. -/
def cubicNode : Fin 4 → ℝ := ![0, 1 / 4, 3 / 4, 1]

/-- The cubic Lagrange polynomial `ℓ_i`: `1` at the node `i` and `0` at the other nodes. -/
def cubicLagrange (i : Fin 4) (x : ℝ) : ℝ :=
  ∏ j ∈ univ.erase i, (x - cubicNode j) / (cubicNode i - cubicNode j)

/-- The cubic Bernstein polynomial `B_i(x) = C(3, i) x^i (1 - x)^(3 - i)`. -/
def cubicBernstein (i : Fin 4) (x : ℝ) : ℝ := (Nat.choose 3 i : ℝ) * x ^ (i : ℕ) * (1 - x) ^ (3 - (i : ℕ))

/-- The matrix `T` of (3.11). -/
def bernsteinMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 9 : ℝ) • !![9, 0, 0, 0; -10, 24, -8, 3; 3, -8, 24, -10; 0, 0, 0, 9]

/-- The point of the box `[p.1, p.1 + a] × [p.2, p.2 + b]` with the relative coordinates `x, y` in `[0, 1]`. -/
def boxPoint (p : ℝ × ℝ) (a b x y : ℝ) : ℝ × ℝ := (p.1 + a * x, p.2 + b * y)

/-- The Bernstein coefficient `(i, j)` of the bicubic interpolation of `F` on a box. -/
def bernsteinCoeff (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (a b : ℝ) (i j : Fin 4) : ℝ :=
  ∑ k, ∑ l, bernsteinMatrix i k * bernsteinMatrix j l * F (boxPoint p a b (cubicNode k) (cubicNode l))

/-! ## The finite data of the computer checks

Three kinds of finite data enter Theorems 1.3 (3) and 1.4: matrix product tensors for the energy ceilings (Section 5.1), the
operator `K'` of a `3 × 3` patch (Section 4.2), and the outer table with the dual witness (Section 5.3). The operator `K'` is
written out here, and its bound is proved in Lean. The other two are large. For them this file states the finite facts that computer
programs have checked, and Lean proves everything that follows from these facts. Lean does not repeat the computer checks.
-/

section FiniteData
open Polynomial

/-- The operator `b` at the sites `φ a`, times the identity at all other sites. It has this meaning for an injective `φ`. -/
def embed {A V : Type*} [Fintype A] [Fintype V] [DecidableEq V] (φ : A → V) (b : Op A) : Op V := fun x y =>
  if ∀ j, (∀ a, j ≠ φ a) → x j = y j then b (x ∘ φ) (y ∘ φ) else 0

/-! ### Strip states, Section 5.1 -/

/-- The sites of a window of two strips: four columns and `24` rows. The rows `12 k + y`, `0 ≤ y < 12`, belong to the strip
`k`, and the columns `2 j`, `2 j + 1` to the cell `j`. The seam between the strips lies between the rows `11` and `12`. -/
abbrev Window := Fin 4 × Fin 24

/-- The site with the number `i = 12 x + y` in the cell `j` of the strip `k`. -/
def windowSite (k j : Fin 2) (i : Fin 24) : Window := (Fin.ofNat 4 (2 * j + i / 12), Fin.ofNat 24 (12 * k + i % 12))

/-- The trace norm of the Hermitian matrix `X` is at most `ε`: it is the difference of two positive semidefinite matrices
whose traces add up to at most `ε`. -/
def TraceNormLE {n : Type*} [Fintype n] (X : Matrix n n ℂ) (ε : ℝ) : Prop :=
  ∃ P Q : Matrix n n ℂ, P.PosSemidef ∧ Q.PosSemidef ∧ X = P - Q ∧ P.trace.re + Q.trace.re ≤ ε

/-- Squared Frobenius norm `∑_{i, j} ‖A i j‖^2`. -/
def frobNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2
/-- Frobenius norm `‖A‖_F = √(∑_{i, j} ‖A i j‖^2)`. -/
def frobNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ := Real.sqrt (frobNormSq A)
/-- One site contraction instruction: `some (a, b)` for open spins `(bra a, ket b)`, or `none` for a traced site. -/
abbrev SiteAction := Option (Bool × Bool)
/-- `C` is a rounded product of `A` and `B` at resolution `u` (`‖C_{ij} - (AB)_{ij}‖ ≤ u/2`). -/
def IsRoundedProd {D : ℕ} (u : ℝ) (A B C : Matrix (Fin D) (Fin D) ℂ) : Prop := ∀ i j, ‖C i j - (A * B) i j‖ ≤ u / 2
/-- `C` is a rounded triple product of `A * X * B` at resolution `u` in either parenthesization. -/
def IsRoundedTripleProd {D : ℕ} (u : ℝ) (A X B C : Matrix (Fin D) (Fin D) ℂ) : Prop :=
  (∃ Y, IsRoundedProd u A X Y ∧ IsRoundedProd u Y B C) ∨ (∃ Y, IsRoundedProd u X B Y ∧ IsRoundedProd u A Y C)
/-- One rounded left contraction step along a strip (either parenthesization). -/
def IsRoundedLeftStep {D : ℕ} (Btilde : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ) (u : ℝ) (i : Fin 24)
    (act : SiteAction) (X X' : Matrix (Fin D) (Fin D) ℂ) : Prop :=
  match act with
  | some (a, b) => IsRoundedTripleProd u (Btilde i a)ᴴ X (Btilde i b) X'
  | none => ∃ Z : Bool → Matrix (Fin D) (Fin D) ℂ, (∀ s, IsRoundedTripleProd u (Btilde i s)ᴴ X (Btilde i s) (Z s)) ∧ X' = ∑ s, Z s
/-- One rounded right contraction step along a strip (either parenthesization). -/
def IsRoundedRightStep {D : ℕ} (Btilde : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ) (u : ℝ) (i : Fin 24)
    (act : SiteAction) (Z Z' : Matrix (Fin D) (Fin D) ℂ) : Prop :=
  match act with
  | some (a, b) => IsRoundedTripleProd u (Btilde i b) Z (Btilde i a)ᴴ Z'
  | none => ∃ W : Bool → Matrix (Fin D) (Fin D) ℂ, (∀ s, IsRoundedTripleProd u (Btilde i s) Z (Btilde i s)ᴴ (W s)) ∧ Z' = ∑ s, W s
/-- One-step contraction error budget `e₁ = 6 β + 3 D (1 + ⌊√D⌋) u`. -/
def stepBudget (D : ℕ) (β u : ℝ) : ℝ := 6 * β + 3 * (D : ℝ) * (1 + (Nat.sqrt D : ℝ)) * u
/-- Entrywise contraction error budget `ε = 183 e₁ + D^2 u`. -/
def entryBudget (D : ℕ) (β u : ℝ) : ℝ := 183 * stepBudget D β u + (D : ℝ) ^ 2 * u
/-- Sequence of rounded left contraction steps from `X` to `X'`. -/
def IsRoundedLeftChain {D : ℕ} (Btilde : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ) (u : ℝ) :
    List (Fin 24 × SiteAction) → Matrix (Fin D) (Fin D) ℂ → Matrix (Fin D) (Fin D) ℂ → Prop
  | [], X, X' => X' = X
  | (i, act) :: rest, X, X' => ∃ X₁, IsRoundedLeftStep Btilde u i act X X₁ ∧ IsRoundedLeftChain Btilde u rest X₁ X'
/-- Sequence of rounded right contraction steps from `Z` to `Z'`. -/
def IsRoundedRightChain {D : ℕ} (Btilde : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ) (u : ℝ) :
    List (Fin 24 × SiteAction) → Matrix (Fin D) (Fin D) ℂ → Matrix (Fin D) (Fin D) ℂ → Prop
  | [], Z, Z' => Z' = Z
  | (i, act) :: rest, Z, Z' => ∃ Z₁, IsRoundedRightChain Btilde u rest Z Z₁ ∧ IsRoundedRightStep Btilde u i act Z₁ Z'
/-- The four bond classes by incidence with the two seam gates. -/
inductive BondClass | noGate | oneGateBoth | oneGateOne | twoGates deriving DecidableEq
/-- Site `(x, y)` lies in gate 0 (`columns 0, 1`, `rows 10..13`). -/
def inGate0 (w : Window) : Bool := w.1.1 < 2 && 10 ≤ w.2.1 && w.2.1 < 14
/-- Site `(x, y)` lies in gate 1 (`columns 2, 3`, `rows 10..13`). -/
def inGate1 (w : Window) : Bool := 2 ≤ w.1.1 && 10 ≤ w.2.1 && w.2.1 < 14
/-- Classification of a bond `(u, v)` on `Window`. -/
def classifyBond (u v : Window) : BondClass :=
  let g0 := inGate0 u || inGate0 v; let g1 := inGate1 u || inGate1 v
  if g0 && g1 then .twoGates else if g0 then (if inGate0 u && inGate0 v then .oneGateBoth else .oneGateOne)
  else if g1 then (if inGate1 u && inGate1 v then .oneGateBoth else .oneGateOne) else .noGate
/-- The 48 nearest bonds of the seam cell. -/
def nearestBondList : List (Window × Window) :=
  ((List.range 2).flatMap fun X => (List.range 12).map fun d => ((Fin.ofNat 4 X, Fin.ofNat 24 (6 + d)), (Fin.ofNat 4 (X + 1), Fin.ofNat 24 (6 + d)))) ++
  ((List.range 2).flatMap fun X => (List.range 12).map fun d => ((Fin.ofNat 4 X, Fin.ofNat 24 (6 + d)), (Fin.ofNat 4 X, Fin.ofNat 24 (6 + d + 1))))
/-- The 48 diagonal bonds of the seam cell. -/
def diagonalBondList : List (Window × Window) :=
  ((List.range 2).flatMap fun X => (List.range 12).map fun d => ((Fin.ofNat 4 X, Fin.ofNat 24 (6 + d)), (Fin.ofNat 4 (X + 1), Fin.ofNat 24 (6 + d + 1)))) ++
  ((List.range 2).flatMap fun X => (List.range 12).map fun d => ((Fin.ofNat 4 X, Fin.ofNat 24 (6 + d)), (Fin.ofNat 4 (X + 1), Fin.ofNat 24 (6 + d - 1))))
/-- The 12 crossing nearest bonds. -/
def crossingNearestList : List (Window × Window) :=
  (List.range 12).map fun d => ((Fin.ofNat 4 1, Fin.ofNat 24 (6 + d)), (Fin.ofNat 4 2, Fin.ofNat 24 (6 + d)))
/-- The 24 crossing diagonal bonds. -/
def crossingDiagonalList : List (Window × Window) :=
  ((List.range 12).map fun d => ((Fin.ofNat 4 1, Fin.ofNat 24 (6 + d)), (Fin.ofNat 4 2, Fin.ofNat 24 (6 + d + 1)))) ++
  ((List.range 12).map fun d => ((Fin.ofNat 4 1, Fin.ofNat 24 (6 + d)), (Fin.ofNat 4 2, Fin.ofNat 24 (6 + d - 1))))
/-- Local allowance `ℓ_0` for nearest bonds. -/
def nearestAllowance (ε d : ℝ) : ℝ := (3 / 96 : ℝ) * (ε * (30 * 8 + 10 * 192 + 4 * 546 + 4 * 12288 : ℝ) + 12 * d * 18)
/-- Local allowance `ℓ_1` for diagonal bonds. -/
def diagonalAllowance (ε d : ℝ) : ℝ := (3 / 96 : ℝ) * (ε * (28 * 8 + 6 * 192 + 8 * 546 + 6 * 12288 : ℝ) + 12 * d * 20)
/-- Embedding of gate 0 on `Window`. -/
def gateMap0 (q : Fin 2 × Fin 4) : Window := (Fin.ofNat 4 q.1, Fin.ofNat 24 (10 + q.2))
/-- Embedding of gate 1 on `Window`. -/
def gateMap1 (q : Fin 2 × Fin 4) : Window := (Fin.ofNat 4 (2 + q.1), Fin.ofNat 24 (10 + q.2))
/-- Position `m : Fin 48` on strip `k : Fin 2` as a site of `Window`. -/
def stripWindowSite (k : Fin 2) (m : Fin 48) : Window := windowSite k ⟨m.1 / 24, Nat.div_lt_of_lt_mul m.2⟩ (Fin.ofNat 24 m.1)
/-- Action list on sites `[i₀, i₁]` (`i₀ ≤ i₁ < 48`) for a subset `A ⊆ Fin 48` and configurations `x, y : Conf A`. -/
def stripMidActions (i₀ i₁ : ℕ) (h₁ : i₁ < 48) (A : Finset (Fin 48)) (x y : Conf (A : Set (Fin 48))) :
    List (Fin 24 × SiteAction) :=
  List.ofFn fun r : Fin (i₁ + 1 - i₀) =>
    let pos : Fin 48 := ⟨i₀ + r.1, Nat.lt_of_lt_of_le (Nat.add_lt_of_lt_sub' r.2) h₁⟩
    (Fin.ofNat 24 pos.1, if h : pos ∈ A then some (y ⟨pos, h⟩, x ⟨pos, h⟩) else none)
/-- Tensor product of two strip reduced density matrices on `S = image (stripWindowSite 0) A₀ ∪ image (stripWindowSite 1) A₁`. -/
def stripKronOp {A₀ A₁ : Finset (Fin 48)} {S : Finset Window}
    (hS : S = A₀.image (stripWindowSite 0) ∪ A₁.image (stripWindowSite 1))
    (ρ₀ : Op (A₀ : Set (Fin 48))) (ρ₁ : Op (A₁ : Set (Fin 48))) : Op (S : Set Window) := fun x y =>
  ρ₀ (fun m => x ⟨stripWindowSite 0 m.1, hS ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ m.2)⟩)
     (fun m => y ⟨stripWindowSite 0 m.1, hS ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ m.2)⟩) *
  ρ₁ (fun m => x ⟨stripWindowSite 1 m.1, hS ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ m.2)⟩)
     (fun m => y ⟨stripWindowSite 1 m.1, hS ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ m.2)⟩)
/-- A rounded bond evaluation `ref` for bond `(u, v)` (`u ≠ v`) backed by rounded left/right MPS contractions of length
`≤ 60`, pairing error `≤ D^2 u`, and the rounded seam gate `Gtilde`. -/
structure RoundedBondEval {D : ℕ} (Btilde : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ) (p : Fin 24 → Fin D → ℝ)
    (Gtilde : Op (Fin 2 × Fin 4)) (u_res : ℝ) (u v : Window) (ref : ℝ) : Prop where
  ne : u ≠ v
  eval_case :
    match classifyBond u v with
    | .noGate =>
      ∃ (k : Fin 2) (i₀ i₁ : ℕ) (_ : i₀ ≤ i₁) (h₁ : i₁ < 48) (A : Finset (Fin 48))
        (_ : ∀ m ∈ A, i₀ ≤ m.1 ∧ m.1 ≤ i₁) (_ : A.card = 2)
        (hu : ∃ m ∈ A, stripWindowSite k m = u) (hv : ∃ m ∈ A, stripWindowSite k m = v) (ρtilde : Op (A : Set (Fin 48))),
        (∀ x y : Conf (A : Set (Fin 48)), ∃ (L R : List (Fin 24 × SiteAction)) (Xtilde Ztilde : Matrix (Fin D) (Fin D) ℂ),
          L ++ R = stripMidActions i₀ i₁ h₁ A x y ∧ L.length + R.length ≤ 60 ∧
          IsRoundedLeftChain Btilde u_res L (diagonal (fun a => (p (Fin.ofNat 24 i₀) a : ℂ))) Xtilde ∧
          IsRoundedRightChain Btilde u_res R 1 Ztilde ∧ ‖ρtilde x y - (Xtilde * Ztilde).trace‖ ≤ (D : ℝ) ^ 2 * u_res) ∧
        ref = (ρtilde * exchange (⟨Classical.choose hu, (Classical.choose_spec hu).1⟩ : (A : Set (Fin 48)))
          (⟨Classical.choose hv, (Classical.choose_spec hv).1⟩ : (A : Set (Fin 48)))).trace.re
    | cls =>
      ∃ (i₀ j₀ i₁ j₁ : ℕ) (_ : i₀ ≤ j₀) (hj₀ : j₀ < 48) (_ : i₁ ≤ j₁) (hj₁ : j₁ < 48) (A₀ A₁ : Finset (Fin 48))
        (_ : ∀ m ∈ A₀, i₀ ≤ m.1 ∧ m.1 ≤ j₀) (_ : ∀ m ∈ A₁, i₁ ≤ m.1 ∧ m.1 ≤ j₁)
        (_ : (cls = .oneGateBoth ∧ A₀.card = 4 ∧ A₁.card = 4) ∨ (cls = .oneGateOne ∧ A₀.card ≤ 5 ∧ A₁.card ≤ 5) ∨
          (cls = .twoGates ∧ A₀.card = 8 ∧ A₁.card = 8))
        (S : Finset Window) (hS_eq : S = A₀.image (stripWindowSite 0) ∪ A₁.image (stripWindowSite 1))
        (huS : u ∈ S) (hvS : v ∈ S) (hg0 : (inGate0 u || inGate0 v) = true → ∀ q, gateMap0 q ∈ S)
        (hg1 : (inGate1 u || inGate1 v) = true → ∀ q, gateMap1 q ∈ S)
        (ρtilde₀ : Op (A₀ : Set (Fin 48))) (ρtilde₁ : Op (A₁ : Set (Fin 48))),
        (∀ x y : Conf (A₀ : Set (Fin 48)), ∃ (L R : List (Fin 24 × SiteAction)) (Xtilde Ztilde : Matrix (Fin D) (Fin D) ℂ),
          L ++ R = stripMidActions i₀ j₀ hj₀ A₀ x y ∧ L.length + R.length ≤ 60 ∧
          IsRoundedLeftChain Btilde u_res L (diagonal (fun a => (p (Fin.ofNat 24 i₀) a : ℂ))) Xtilde ∧
          IsRoundedRightChain Btilde u_res R 1 Ztilde ∧ ‖ρtilde₀ x y - (Xtilde * Ztilde).trace‖ ≤ (D : ℝ) ^ 2 * u_res) ∧
        (∀ x y : Conf (A₁ : Set (Fin 48)), ∃ (L R : List (Fin 24 × SiteAction)) (Xtilde Ztilde : Matrix (Fin D) (Fin D) ℂ),
          L ++ R = stripMidActions i₁ j₁ hj₁ A₁ x y ∧ L.length + R.length ≤ 60 ∧
          IsRoundedLeftChain Btilde u_res L (diagonal (fun a => (p (Fin.ofNat 24 i₁) a : ℂ))) Xtilde ∧
          IsRoundedRightChain Btilde u_res R 1 Ztilde ∧ ‖ρtilde₁ x y - (Xtilde * Ztilde).trace‖ ≤ (D : ℝ) ^ 2 * u_res) ∧
        let ρtildeS : Op (S : Set Window) := stripKronOp hS_eq ρtilde₀ ρtilde₁
        let Gtilde0 : Op (S : Set Window) := if h : (inGate0 u || inGate0 v) = true then embed (fun q => ⟨gateMap0 q, hg0 h q⟩) Gtilde else 1
        let Gtilde1 : Op (S : Set Window) := if h : (inGate1 u || inGate1 v) = true then embed (fun q => ⟨gateMap1 q, hg1 h q⟩) Gtilde else 1
        let GtildeS : Op (S : Set Window) := Gtilde0 * Gtilde1
        ref = (GtildeS * ρtildeS * GtildeSᴴ * exchange (⟨u, huS⟩ : (S : Set Window)) (⟨v, hvS⟩ : (S : Set Window))).trace.re
/-- Upper-bound-only rounded strip check (no crossing lower-bound margins required; Lean supplies `-3/8` and `-3/4` from exact state positivity). -/
def RoundedStripCheckUpper (D : ℕ) (δ r₀ r₁ : ℝ) : Prop :=
  ∃ (Btilde : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ) (p : Fin 24 → Fin D → ℝ) (Gtilde : Op (Fin 2 × Fin 4))
    (β d u_res : ℝ) (w t : Fin 24 → ℝ) (refN refD : Window × Window → ℝ),
    0 ≤ β ∧ β ≤ 1 / 50 ∧ 0 ≤ d ∧ d ≤ 1 / 50 ∧ 0 ≤ u_res ∧ 60 * stepBudget D β u_res ≤ 1 ∧ 12288 * entryBudget D β u_res ≤ 1 ∧
    (∀ i, frobNorm (∑ s, Btilde i s * (Btilde i s)ᴴ - 1) ≤ β) ∧ frobNorm (Gtildeᴴ * Gtilde - 1) ≤ d ∧
    (∀ i a, 0 ≤ p i a) ∧ (∀ i, ∑ a, p i a = 1) ∧
    (∀ i, 0 ≤ w i ∧ w i ≤ β ∧ frobNorm ((∑ s, Btilde i s * (Btilde i s)ᴴ - 1) * diagonal (fun a => (Real.sqrt (p i a) : ℂ))) ≤ w i) ∧
    (∀ i, 0 ≤ t i ∧ TraceNormLE (∑ s, (Btilde i s)ᴴ * diagonal (fun a => (p i a : ℂ)) * Btilde i s - diagonal (fun a => (p (i + 1) a : ℂ))) (t i)) ∧
    ∑ i, ((1 + β) * (1 + 2 * β) * w i + t i) ≤ δ ∧
    (∀ b ∈ nearestBondList, RoundedBondEval Btilde p Gtilde u_res b.1 b.2 (refN b)) ∧
    (∀ b ∈ diagonalBondList, RoundedBondEval Btilde p Gtilde u_res b.1 b.2 (refD b)) ∧
    let ε := entryBudget D β u_res
    (1 / 24 : ℝ) * (nearestBondList.map refN).sum + nearestAllowance ε d + 66 * δ / 24 ≤ r₀ ∧
    (1 / 24 : ℝ) * (diagonalBondList.map refD).sum + diagonalAllowance ε d + 68 * δ / 24 ≤ r₁
/-- Full rounded strip check (upper ceilings and crossing lower bounds). Lean derives exact normalized tensors, drift, and bond bounds. -/
def RoundedStripCheck (D : ℕ) (δ r₀ r₁ c₀ c₁ : ℝ) : Prop :=
  ∃ (Btilde : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ) (p : Fin 24 → Fin D → ℝ) (Gtilde : Op (Fin 2 × Fin 4))
    (β d u_res : ℝ) (w t : Fin 24 → ℝ) (refN refD : Window × Window → ℝ),
    0 ≤ β ∧ β ≤ 1 / 50 ∧ 0 ≤ d ∧ d ≤ 1 / 50 ∧ 0 ≤ u_res ∧ 60 * stepBudget D β u_res ≤ 1 ∧ 12288 * entryBudget D β u_res ≤ 1 ∧
    (∀ i, frobNorm (∑ s, Btilde i s * (Btilde i s)ᴴ - 1) ≤ β) ∧ frobNorm (Gtildeᴴ * Gtilde - 1) ≤ d ∧
    (∀ i a, 0 ≤ p i a) ∧ (∀ i, ∑ a, p i a = 1) ∧
    (∀ i, 0 ≤ w i ∧ w i ≤ β ∧ frobNorm ((∑ s, Btilde i s * (Btilde i s)ᴴ - 1) * diagonal (fun a => (Real.sqrt (p i a) : ℂ))) ≤ w i) ∧
    (∀ i, 0 ≤ t i ∧ TraceNormLE (∑ s, (Btilde i s)ᴴ * diagonal (fun a => (p i a : ℂ)) * Btilde i s - diagonal (fun a => (p (i + 1) a : ℂ))) (t i)) ∧
    ∑ i, ((1 + β) * (1 + 2 * β) * w i + t i) ≤ δ ∧
    (∀ b ∈ nearestBondList, RoundedBondEval Btilde p Gtilde u_res b.1 b.2 (refN b)) ∧
    (∀ b ∈ diagonalBondList, RoundedBondEval Btilde p Gtilde u_res b.1 b.2 (refD b)) ∧
    let ε := entryBudget D β u_res
    (1 / 24 : ℝ) * (nearestBondList.map refN).sum + nearestAllowance ε d + 66 * δ / 24 ≤ r₀ ∧
    (1 / 24 : ℝ) * (diagonalBondList.map refD).sum + diagonalAllowance ε d + 68 * δ / 24 ≤ r₁ ∧
    c₀ ≤ (1 / 24 : ℝ) * (crossingNearestList.map refN).sum - nearestAllowance ε d - 66 * δ / 24 ∧
    c₁ ≤ (1 / 24 : ℝ) * (crossingDiagonalList.map refD).sum - diagonalAllowance ε d - 68 * δ / 24
/-- External rounded computer check for bond dimension `3072` (implies both rotated and averaged ceilings of Table 2). -/
def RoundedRotatedStrip : Prop :=
  RoundedStripCheck 3072 (2.9884 / 10 ^ 13) (-0.66792131094) 0.40615589532 (-0.16630376) 0.2023337
/-- External rounded computer check for bond dimension `512` (upper ceilings only; crossing bounds `-3/8`, `-3/4` proved in Lean). -/
def RoundedNarrowStrip : Prop :=
  RoundedStripCheckUpper 512 (1 / 10 ^ 11) (-0.664975) 0.396545

/-- `e_0 + e_1 g` bounds the ground state energy per site in the limit of large tori: for every `ε > 0` this energy is at most
`e_0 + e_1 g + ε (1 + g)` for all `g ≥ 0` and all `L ≥ L_0`, where `L_0` does not depend on `g`. -/
def IsEnergyCeiling (e₀ e₁ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ g : ℝ, 0 ≤ g →
    groundEnergy (hamiltonian L g) ≤ (e₀ + e₁ * g + ε * (1 + g)) * (L : ℝ) ^ 2

/-! ### The operator of the `3 × 3` patch, Section 4.2 -/

/-- The eight symmetries of the `3 × 3` patch. -/
def patchSymmetry (e : Bool × Bool × Bool) (c : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  let d := if e.1 then c.swap else c
  (if e.2.1 then d.1.rev else d.1, if e.2.2 then d.2.rev else d.2)

/-- The sum over the eight symmetries of the images of the exchange between the sites with the numbers `a, b`. The site
`(x, y)` has the number `3 x + y`, so the center is `4`. -/
def pairOrbit (a b : ℕ) : Op (Fin 3 × Fin 3) :=
  ∑ e, let s := fun k : ℕ => patchSymmetry e (Fin.ofNat 3 (k / 3), Fin.ofNat 3 k)
    exchange (s a) (s b)

/-- The sum over the eight symmetries of the images of `(S_a · S_b) (S_c · S_d)`. -/
def quadOrbit (a b c d : ℕ) : Op (Fin 3 × Fin 3) :=
  ∑ e, let s := fun k : ℕ => patchSymmetry e (Fin.ofNat 3 (k / 3), Fin.ofNat 3 k)
    exchange (s a) (s b) * exchange (s c) (s d)

/-- The operator `K'` of Section 4.2. On every even torus with `L ≥ 4` the sum of its translates is `H_L(h')` with
`h' = 73/128 + 2842/2^20`. -/
def anchor : Op (Fin 3 × Fin 3) :=
  (1 / 2 ^ 22 : ℂ) • ((736860 : ℂ) • pairOrbit 1 4 + (311716 : ℂ) • pairOrbit 0 1 + (396506 : ℂ) • pairOrbit 0 4 +
      (204352 : ℂ) • pairOrbit 1 5 + (197556 : ℂ) • pairOrbit 0 2 - (197556 : ℂ) • pairOrbit 3 5) +
    (1 / 2 ^ 23 : ℂ) • (-(368528 : ℂ) • (quadOrbit 0 1 2 3 - quadOrbit 0 5 3 4) +
      (536436 : ℂ) • (quadOrbit 0 2 1 3 - quadOrbit 0 4 1 7) + (43622 : ℂ) • (quadOrbit 0 1 2 5 - quadOrbit 0 1 4 7) -
      (368683 : ℂ) • (quadOrbit 0 1 2 4 - quadOrbit 1 3 4 5) + (800252 : ℂ) • (quadOrbit 0 2 1 4 - quadOrbit 1 4 3 5) -
      (658142 : ℂ) • (quadOrbit 0 1 3 5 - quadOrbit 0 2 3 4) - (282974 : ℂ) • (quadOrbit 0 1 3 7 - quadOrbit 0 1 4 6) -
      (628088 : ℂ) • (quadOrbit 0 4 1 6 - quadOrbit 0 5 1 3))

/-- The quadratic form of `K` is nonnegative on the vectors that live on the configurations with `k` up spins. -/
def NonnegOnSector {V : Type*} [Fintype V] [DecidableEq V] (K : Op V) (k : ℕ) : Prop :=
  ∀ v : Conf V → ℂ, (∀ x, v x ≠ 0 → upCount x = k) → 0 ≤ (star v ⬝ᵥ (K *ᵥ v)).re

/-! ### The outer table, Section 5.3 -/

/-- The rates `1/4, 1/2, 1, 2, 4`. -/
def fiveRates : Fin 5 → ℝ := ![1 / 4, 1 / 2, 1, 2, 4]

/-- `∏_a (ω + a)` over the five rates. -/
def ratePoly : ℝ[X] := ∏ a, (X + C (fiveRates a))

/-- The polynomial `G_ab(ω) ∏_c (ω + c)`, with the kernel (3.3). -/
def kernelPoly : Option (Fin 5) → Option (Fin 5) → ℝ[X]
  | none, none => ratePoly
  | none, some a | some a, none => X * ∏ c ∈ univ.erase a, (X + C (fiveRates c))
  | some a, some b => X * (C (fiveRates a / (fiveRates a + fiveRates b)) * ∏ c ∈ univ.erase a, (X + C (fiveRates c)) +
      C (fiveRates b / (fiveRates a + fiveRates b)) * ∏ c ∈ univ.erase b, (X + C (fiveRates c)))

/-- The numbers of an outer certificate with `K` knots, `r` distances from the mirror and `M` intervals of the grid. Angles
are measured in units of `π`. The comments below describe these numbers, and the functions that are made of them, for a table
that satisfies `IsValid` and for angles in the box. -/
structure OuterTable (K r M : ℕ) where
  /-- the knots of the profile -/
  knot : Fin K → ℝ
  /-- the matrices of the profile at the knots; the index `none` is the equal-time index -/
  R : Fin K → Matrix (Option (Fin 5) × Fin r) (Option (Fin 5) × Fin r) ℝ
  /-- the polynomial `w` -/
  w : ℕ × ℕ →₀ ℝ
  /-- the polynomial `b_2` -/
  b₂ : ℕ × ℕ →₀ ℝ
  /-- the polynomial `b_4` -/
  b₄ : ℕ × ℕ →₀ ℝ
  /-- the grid `t_0 < … < t_M` -/
  grid : ℕ → ℝ
  /-- the Bernstein coefficients of the prices `λ_n`, `n = 0, 1, 3, 5`, on the box number `(i, j)`, `i ≤ j < M` -/
  price : ℕ → ℕ → ℕ → Fin 4 → Fin 4 → ℝ

namespace OuterTable
variable {K r M : ℕ} (T : OuterTable K r M)

/-- The profile at the angle `π x`. -/
def profile (x : ℝ) : Matrix (Option (Fin 5) × Fin r) (Option (Fin 5) × Fin r) ℝ := ∑ j, hat T.knot j x • T.R j

/-- The number of the grid interval that contains `x`. -/
def cell (x : ℝ) : ℕ := ((Ico 1 M).filter fun i => T.grid i ≤ x).card

/-- The length of the grid interval `i`. -/
def len (i : ℕ) : ℝ := T.grid (i + 1) - T.grid i

/-- The bicubic polynomial with the Bernstein coefficients of the price `λ_n` on the box `(i, j)`. -/
def tile (n i j : ℕ) (x y : ℝ) : ℝ :=
  ∑ a, ∑ b, T.price n i j a b * cubicBernstein a ((x - T.grid i) / T.len i) * cubicBernstein b ((y - T.grid j) / T.len j)

/-- The price `λ_n`. The table has the boxes with `i ≤ j`, and a box with `i > j` takes the values of the box `(j, i)` with
the two coordinates exchanged. -/
def priceAt (n : ℕ) (k : ℝ × ℝ) : ℝ :=
  let x := |k.1| / Real.pi
  let y := |k.2| / Real.pi
  if T.cell x ≤ T.cell y then T.tile n (T.cell x) (T.cell y) x y else T.tile n (T.cell y) (T.cell x) y x

/-- The outer certificate, in the sense of Section 3.2, with the numbers of the table. -/
def toData : OuterData (Fin 5) r where
  rate := fiveRates
  R θ := T.profile (θ / Real.pi)
  w := cosPolyToReal T.w
  b₂ := cosPolyToReal T.b₂
  b₄ := cosPolyToReal T.b₄
  price := T.priceAt

/-- The linear function that agrees with the profile at both ends of the grid interval `i`. -/
def chord (i : ℕ) (x : ℝ) : Matrix (Option (Fin 5) × Fin r) (Option (Fin 5) × Fin r) ℝ :=
  ((T.grid (i + 1) - x) / T.len i) • T.profile (T.grid i) + ((x - T.grid i) / T.len i) • T.profile (T.grid (i + 1))

/-- The amplitude of `cos(ℓ k)` in (3.5) for the matrix `P`, times `2 ω ∏_a (ω + a)`, as a polynomial in `ω`. -/
def wave (P : Matrix (Option (Fin 5) × Fin r) (Option (Fin 5) × Fin r) ℝ) (l : ℕ) : ℝ[X] :=
  X * ∑ u, ∑ v, if (u.2 : ℕ) + v.2 + 1 = l then C (P u v) * kernelPoly u.1 v.1 else 0

/-- `ω ∏_a (ω + a)` times the part `w + b_2 ω^2 + b_4 ω^4 - Ψ` of (3.6) at the angles `π x, π y`, on the box `(i, j)`. -/
def cleared (i j : ℕ) (x y : ℝ) : ℝ[X] :=
  let k := (Real.pi * x, Real.pi * y)
  X * ratePoly * (C (trigPoly T.w k) + C (trigPoly T.b₂ k) * X ^ 2 + C (trigPoly T.b₄ k) * X ^ 4) -
    C (1 / 2) * ∑ l ∈ range (2 * r), (C (Real.cos (l * k.1)) * wave (T.chord j y) l + C (Real.cos (l * k.2)) * wave (T.chord i x) l)

/-- `ω ∏_a (ω + a)` times the price terms of (3.6), for the Bernstein coefficients `(a, b)` on the box `(i, j)`. -/
def cost (i j : ℕ) (a b : Fin 4) : ℝ[X] :=
  ratePoly * (C (T.price 0 i j a b) + C (T.price 1 i j a b) * X ^ 2 + C (T.price 3 i j a b) * X ^ 4 + C (T.price 5 i j a b) * X ^ 6)

/-- A bound for the fourth derivatives in one angle, divided by `π^4`, of the coefficient of `ω^d` in `cleared`, when the
other angle is `π x`. -/
def slope (x : ℝ) (d : ℕ) : ℝ :=
  let size := fun c : ℕ × ℕ →₀ ℝ => c.sum fun l a => |a| * (l.1 : ℝ) ^ 4
  (X * ratePoly * (C (size T.w) + C (size T.b₂) * X ^ 2 + C (size T.b₄) * X ^ 4)).coeff d +
    1 / 2 * ∑ l ∈ range (2 * r), (l : ℝ) ^ 4 * |(wave (T.profile x) l).coeff d|

/-- The error `(π |I_i|)^4 / 1536` times the bound of the fourth derivative, for the other angle in the interval `j`. -/
def tick (i j d : ℕ) : ℝ := (Real.pi * T.len i) ^ 4 / 1536 * max (T.slope (T.grid j) d) (T.slope (T.grid (j + 1)) d)

/-- The interpolation error in (3.13) of the coefficient of `ω^d` on the box `(i, j)`. -/
def error (i j d : ℕ) : ℝ := min (T.tick i j d + 5 / 3 * T.tick j i d) (5 / 3 * T.tick i j d + T.tick j i d)

/-- An upper bound on the central square for a sum of cosines with the amplitudes `a_i` and the squared degrees `deg_i`. -/
def squareBound {ι : Type} (h : ℝ) (s : Finset ι) (deg a : ι → ℝ) : ℝ :=
  max 0 (∑ i ∈ s, (a i + 5 * h ^ 2 * deg i * max (-a i) 0))

/-- The bound `squareBound` for the trigonometric polynomial with the coefficients `-c`. -/
def polyBound (h : ℝ) (c : ℕ × ℕ →₀ ℝ) : ℝ :=
  squareBound h c.support (fun l => (l.1 : ℝ) ^ 2 + (l.2 : ℝ) ^ 2) (fun l => -c l)

/-- The checks of the outer table. The knots and `h` are points of the grid, and `h` lies below the first knot `j₀`. The
matrices are positive semidefinite, and the polynomials symmetric with few harmonics. `positive` is the list of the control
polynomials (3.13), sixteen for each box outside of the central square, and it says that the coefficients of `λ_0` are
nonnegative. `integral` bounds the inverse-stiffness integral at `g = 0`, which converges for `h > 0` and which the program
computes with interval arithmetic, `charge` the bound (3.9) of the central square up to `g = 1/5000`, and `normal` is the
normalization. -/
structure IsValid (h I : ℝ) (j₀ : Fin K) : Prop where
  knots : StrictMono T.knot ∧ (∀ j, j₀ ≤ j) ∧ h < T.knot j₀ ∧ ∀ j, ∃ i ≤ M, T.grid i = T.knot j
  grid : T.grid 0 = 0 ∧ T.grid M = 1 ∧ (∀ i < M, T.grid i < T.grid (i + 1)) ∧ ∃ i ≤ M, T.grid i = h
  profile : ∀ j, (T.R j).PosSemidef
  symmetric : ∀ l : ℕ × ℕ, T.w l.swap = T.w l ∧ T.b₂ l.swap = T.b₂ l ∧ T.b₄ l.swap = T.b₄ l
  harmonics : (∀ l ∈ T.w.support, l.1 + l.2 ≤ 20) ∧ (∀ l ∈ T.b₂.support, l.1 + l.2 ≤ 6) ∧ ∀ l ∈ T.b₄.support, l.1 + l.2 ≤ 2
  positive : ∀ i j, i ≤ j → j < M → h ≤ T.grid j → ∀ a b, 0 ≤ T.price 0 i j a b ∧ ∀ ω : ℝ, 0 ≤ ω →
    0 ≤ ∑ d ∈ range 12, (bernsteinCoeff (fun x => (T.cleared i j x.1 x.2).coeff d) (T.grid i, T.grid j) (T.len i) (T.len j) a b +
      (T.cost i j a b).coeff d - T.error i j d) * ω ^ d
  integral : 1 / (4 * Real.pi ^ 2) * ∫ k in outerZone h, T.priceAt 0 k / (2 * dispersion 0 k) ≤ I
  charge : ∃ V : ℝ, (∀ m < 5, squareBound h (range (2 * r)) (fun l => (l : ℝ) ^ 2)
        (fun l => ((wave (T.R j₀) l).coeff (m + 2) - (wave (T.R j₀) l).coeff 1 / ratePoly.coeff 0 * ratePoly.coeff (m + 1)) /
          ratePoly.coeff m) ≤ V) ∧
      chargeBound (1 / 5000) h (polyBound h T.w + squareBound h (range (2 * r)) (fun l => (l : ℝ) ^ 2)
        (fun l => (wave (T.R j₀) l).coeff 1 / ratePoly.coeff 0)) (polyBound h T.b₂) (polyBound h T.b₄) V ≤ 3.028 / 10 ^ 6
  normal : 0 < T.toData.s + T.toData.α₀ ∧ T.toData.s + T.toData.α₀ ≤ 1.000002

end OuterTable

/-! ### Operators on a box of the lattice, and the dual witness, Section 5.3 -/

/-- The box `[-20, 21]^2` of the lattice. -/
abbrev Box := (Finset.Icc (-20, -20) (21, 21) : Finset (ℤ × ℤ))

/-- The exchange `S_c · S_d`, if both sites lie in the box, and `0` otherwise. -/
def boxExchange (c d : ℤ × ℤ) : Op Box := if h : c ∈ Box ∧ d ∈ Box then exchange ⟨c, h.1⟩ ⟨d, h.2⟩ else 0

/-- The spin `S_ℓ^z` at the site `ℓ ≥ 0`, if it lies in the box. -/
def boxSpin (l : ℕ × ℕ) : Op Box := if h : ((l.1 : ℤ), (l.2 : ℤ)) ∈ Box then spin 2 ⟨_, h⟩ else 0

/-- The mirror `c ↦ (1 - c_1, c_2)` of the box. -/
def boxMirror (c : Box) : Box :=
  have h := Finset.mem_Icc.1 c.2
  ⟨(1 - c.1.1, c.1.2), Finset.mem_Icc.2 ⟨⟨Int.sub_le_sub_left h.2.1 1, h.1.2⟩, ⟨Int.sub_le_sub_left h.1.1 1, h.2.2⟩⟩⟩

/-- The map `Θ` of Section 2.1 on the box, as in `timeReflection`. -/
def boxReflection (B : Op Box) : Op Box := fun x y =>
  (∏ i, if x i then 1 else -1) * (∏ i, if y i then 1 else -1) *
    conj (B (fun i => !x (boxMirror i)) (fun i => !y (boxMirror i)))

/-- The Pauli word `W`: the product over the sites `c` of the Pauli matrix `W c`, with the identity where `W c = none`. -/
def word (W : Box → Option (Fin 3)) : Op Box := fun x y => ∏ c, (W c).elim (1 : Matrix Bool Bool ℂ) pauli (x c) (y c)

/-- The charge of a residual: the coefficient of the identity plus the absolute values of all others. Every Pauli word has an
expectation between `-1` and `1`. -/
def charge (ρ : (Box → Option (Fin 3)) →₀ ℝ) : ℝ := ρ (fun _ => none) + ∑ W ∈ ρ.support.erase (fun _ => none), |ρ W|

/-- The rectangles `4 × 4`, `2 × 4`, `3 × 3`, `2 × 5` of the patch operators, given by their last site. -/
def patchEnd : Fin 4 → ℤ × ℤ := ![(3, 3), (1, 3), (2, 2), (1, 4)]

/-- The rectangle number `j`. -/
abbrev patch (j : Fin 4) : Finset (ℤ × ℤ) := Finset.Icc (0, 0) (patchEnd j)

/-- A patch operator as an operator on the box. -/
def patchOp (j : Fin 4) (A : Op (patch j)) : Op Box :=
  embed (fun c => ⟨c.1, Finset.mem_Icc.2 ⟨le_trans (by decide) (Finset.mem_Icc.1 c.2).1,
    le_trans (Finset.mem_Icc.1 c.2).2 ((by decide : ∀ i, patchEnd i ≤ (21, 21)) j)⟩⟩) A

/-- An affine dual witness `z_0 + g z_1`: the families of operators, the multipliers and the residuals. -/
structure DualWitness (m : ℕ) where
  /-- squares `Q^* Q` -/
  Q : Fin 2 → Fin m → Op Box
  /-- energy terms `O^* [H, O]` -/
  O : Fin 2 → Fin m → Op Box
  /-- reflection terms `B Θ(B)` -/
  B : Fin 2 → Fin m → Op Box
  /-- stationarity terms `[H, S]` -/
  S : Fin 2 → Op Box
  /-- multipliers of the energy ceiling -/
  μ : Fin 2 → ℝ
  /-- the patch operators -/
  A : ∀ j, Op (patch j)
  /-- the residuals in Pauli words, one for each power of `g` -/
  ρ : Fin 6 → (Box → Option (Fin 3)) →₀ ℝ

/-- The price integral `(2π)^(-2) ∫ λ_n(k) cos(i k_1) cos(j k_2) dk` over the outer zone, minus `(-1)^(i+j)` times the one
with `i = j = 0`. The subtraction uses the conservation law at the momentum `(π, π)`. -/
def OuterTable.priceIntegral {K r M : ℕ} (T : OuterTable K r M) (h : ℝ) (n i j : ℕ) : ℝ :=
  1 / (4 * Real.pi ^ 2) * ((∫ k in outerZone h, T.priceAt n k * (Real.cos (i * k.1) * Real.cos (j * k.2))) -
    (-1) ^ (i + j) * ∫ k in outerZone h, T.priceAt n k)

/-- The support of a Pauli word on the box. -/
def wordSupport (W : Box → Option (Fin 3)) : Finset Box := Finset.univ.filter fun c => W c ≠ none
/-- A pairing of a finite set `S` of sites in `Box`: pairwise disjoint unordered pairs covering `S`. -/
def IsPairing (S : Finset Box) (p : Finset (Sym2 Box)) : Prop :=
  (∀ e ∈ p, ¬ e.IsDiag) ∧ (∀ e₁ ∈ p, ∀ e₂ ∈ p, e₁ ≠ e₂ → ∀ c : Box, c ∈ e₁ → c ∉ e₂) ∧ ∀ c : Box, c ∈ S ↔ ∃ e ∈ p, c ∈ e
/-- A pairing `p` fits `W` if it pairs `wordSupport W` with equal Pauli axes on each pair. -/
def PairingFits (W : Box → Option (Fin 3)) (p : Finset (Sym2 Box)) : Prop :=
  IsPairing (wordSupport W) p ∧ ∀ a b : Box, s(a, b) ∈ p → W a = W b
/-- Action of a lattice symmetry `(t, e₁, e₂, s)` on `ℤ × ℤ`. -/
def latticeSym (t : ℤ × ℤ) (e₁ e₂ : ℤˣ) (s : Bool) (c : ℤ × ℤ) : ℤ × ℤ :=
  let d := if s then c.swap else c; (t.1 + e₁ * d.1, t.2 + e₂ * d.2)
/-- Two pairings in `Box` are equivalent under a lattice symmetry. -/
def PairingEquiv (p q : Finset (Sym2 Box)) : Prop :=
  ∃ (t : ℤ × ℤ) (e₁ e₂ : ℤˣ) (s : Bool),
    (∀ a b : Box, s(a, b) ∈ p → ∃ a' b' : Box, a'.1 = latticeSym t e₁ e₂ s a.1 ∧ b'.1 = latticeSym t e₁ e₂ s b.1 ∧ s(a', b') ∈ q) ∧
    (∀ a' b' : Box, s(a', b') ∈ q → ∃ a b : Box, a'.1 = latticeSym t e₁ e₂ s a.1 ∧ b'.1 = latticeSym t e₁ e₂ s b.1 ∧ s(a, b) ∈ p)
/-- All pairings fitting a Pauli word `W`. -/
def fittingPairings (W : Box → Option (Fin 3)) : Finset (Finset (Sym2 Box)) := by
  classical exact (wordSupport W).sym2.powerset.filter fun p => PairingFits W p
/-- Coefficient of the lattice-symmetry class of `p₀` in the Pauli normal form of `c`. -/
def pauliNormalForm (c : (Box → Option (Fin 3)) →₀ ℂ) (p₀ : Finset (Sym2 Box)) : ℂ := by
  classical exact c.sum fun W z => z * (((fittingPairings W).filter fun p => PairingEquiv p p₀).card : ℂ)
/-- A Pauli word of arbitrary support size is omitted when at least one axis `x, y, z` occurs an odd number of times. -/
def IsOmittedWord (W : Box → Option (Fin 3)) : Prop :=
  ∃ a : Fin 3, Odd (Finset.univ.filter fun c : Box => W c = some a).card
/-- Nearest-neighbor part of `boxHamiltonian g`. -/
def boxH0 : Op Box := ∑ c ∈ Box, (boxExchange c (c + (1, 0)) + boxExchange c (c + (0, 1)))
/-- Diagonal-bond part of `boxHamiltonian g`. -/
def boxH1 : Op Box := ∑ c ∈ Box, (boxExchange c (c + (1, 1)) + boxExchange c (c + (1, -1)))
/-- Nearest-neighbor part of `siteEnergy g`. -/
def siteEnergy0 : Op Box := boxExchange (0, 0) (1, 0) + boxExchange (0, 0) (0, 1)
/-- Diagonal-bond part of `siteEnergy g`. -/
def siteEnergy1 : Op Box := boxExchange (0, 0) (1, 1) + boxExchange (0, 0) (1, -1)
/-- Commutator with `boxH0`. -/
def boxAd0 (B : Op Box) : Op Box := boxH0 * B - B * boxH0
/-- Commutator with `boxH1`. -/
def boxAd1 (B : Op Box) : Op Box := boxH1 * B - B * boxH1
/-- Coefficient of `g^j` in `(boxAd g)^[k] B`. -/
def boxAdCoeff : ℕ → ℕ → Op Box → Op Box
  | 0, 0, B => B | 0, _ + 1, _ => 0
  | k + 1, 0, B => boxAd0 (boxAdCoeff k 0 B)
  | k + 1, j + 1, B => boxAd0 (boxAdCoeff k (j + 1) B) + boxAd1 (boxAdCoeff k j B)
/-- Exact coefficient of `g^d` in `momentOp g n l`. -/
def momentOpCoeff (n : ℕ) (l : ℕ × ℕ) (d : ℕ) : Op Box :=
  ((-1) ^ (l.1 + l.2) : ℂ) • ∑ a ∈ Finset.range (d + 1), (boxAdCoeff (n / 2) a (boxSpin l))ᴴ * boxAdCoeff ((n + 1) / 2) (d - a) (boxSpin (0, 0))
/-- Exact coefficient of `g^d` in `T.target h g`. -/
def OuterTable.targetCoeff {K r M : ℕ} (T : OuterTable K r M) (h : ℝ) (d : Fin 6) : Op Box :=
  -(T.w.sum (fun l a => (a : ℂ) • momentOpCoeff 0 l d) + T.b₂.sum (fun l a => (a : ℂ) • momentOpCoeff 2 l d) +
      T.b₄.sum (fun l a => (a : ℂ) • momentOpCoeff 4 l d)) -
    ∑ n ∈ ({1, 3, 5} : Finset ℕ), ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      ((if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * T.priceIntegral h n i j : ℂ) • momentOpCoeff n (i, j) d
/-- Degree-0 part (in `g`) of slice `s` of `W.dual g`. -/
def DualWitness.dualTerm0 {m : ℕ} (W : DualWitness m) (s : Fin 2) : Op Box :=
  (∑ k, ((W.Q s k)ᴴ * W.Q s k + (W.O s k)ᴴ * boxAd0 (W.O s k) + W.B s k * boxReflection (W.B s k))) +
    boxAd0 (W.S s) + (W.μ s : ℂ) • ((-0.6679209412 : ℂ) • 1 - siteEnergy0)
/-- Degree-1 part (in `g`) of slice `s` of `W.dual g`. -/
def DualWitness.dualTerm1 {m : ℕ} (W : DualWitness m) (s : Fin 2) : Op Box :=
  (∑ k, (W.O s k)ᴴ * boxAd1 (W.O s k)) + boxAd1 (W.S s) + (W.μ s : ℂ) • ((0.4061558609 : ℂ) • 1 - siteEnergy1)
/-- Exact coefficient of `g^d` in `W.dual g`. -/
def DualWitness.dualCoeff {m : ℕ} (W : DualWitness m) (d : Fin 6) : Op Box :=
  match d.1 with | 0 => W.dualTerm0 0 + ∑ j, patchOp j (W.A j) | 1 => W.dualTerm1 0 + W.dualTerm0 1 | 2 => W.dualTerm1 1 | _ => 0
/-- Exact coefficient of `g^d` in the dual defect operator. -/
def DualWitness.defectCoeff {m K r M : ℕ} (W : DualWitness m) (T : OuterTable K r M) (h : ℝ) (d : Fin 6) : Op Box :=
  T.targetCoeff h d - W.dualCoeff d + (W.ρ d).sum (fun V a => (a : ℂ) • word V)
/-- Dual witness validity stated via six finite Pauli normal-form coefficient identities (`d = 0, …, 5`): each exact
coefficient splits into retained Pauli words of at most six sites with vanishing normal form, plus explicitly checkable
omitted words (`IsOmittedWord`, arbitrary support size). Lean proves that this implies the operator identity modulo `nullOps`. -/
structure DualWitness.IsValidNormalForm {m K r M : ℕ} (W : DualWitness m) (T : OuterTable K r M) (h I : ℝ) : Prop where
  inner : ∀ s, SupportedOn {c : Box | c.1 ∈ Finset.Icc (-19, -19) (20, 20)} (W.S s) ∧
    ∀ k, SupportedOn {c : Box | c.1 ∈ Finset.Icc (-19, -19) (20, 20)} (W.O s k)
  left : ∀ s k, SupportedOn {c : Box | c.1.1 ≤ 0} (W.B s k)
  multiplier : (∀ s, 0 ≤ W.μ s) ∧ W.μ 0 ≤ 1.615 ∧ W.μ 1 ≤ 4.962
  patches : ∀ j, (W.A j).IsHermitian ∧ (∀ a, totalSpin a * W.A j = W.A j * totalSpin a) ∧ NonnegOnSector (W.A j) ((patch j).card / 2)
  identity_normalForm : ∀ d : Fin 6, ∃ (c_ret c_omit : (Box → Option (Fin 3)) →₀ ℂ),
    (∀ V ∈ c_ret.support, (wordSupport V).card ≤ 6) ∧ (∀ V ∈ c_omit.support, IsOmittedWord V) ∧
    W.defectCoeff T h d = c_ret.sum (fun V z => z • word V) + c_omit.sum (fun V z => z • word V) ∧ ∀ p₀, pauliNormalForm c_ret p₀ = 0
  residual : charge (W.ρ 0) ≤ -(0.0001242716 + I) ∧ charge (W.ρ 1) ≤ 2.196078 ∧ charge (W.ρ 2) ≤ 28.792174 ∧
    charge (W.ρ 3) ≤ 5.447308 ∧ charge (W.ρ 4) ≤ 1.384304 ∧ charge (W.ρ 5) ≤ 0.134373
/-- External coupled computer check of Section 5.3: outer table (`22` knots, `11` distances, `192` grid intervals, `h = 2^(-17)`,
`I ≤ 0.018905342`) and dual witness passing the six finite Pauli normal-form coefficient identities. -/
def NormalFormCoupledWitness : Prop :=
  ∃ (T : OuterTable 22 11 192) (m : ℕ) (W : DualWitness m),
    T.IsValid (1 / 2 ^ 17) 0.018905342 0 ∧ W.IsValidNormalForm T (1 / 2 ^ 17) 0.018905342

end FiniteData

/-- The lower limit of `m_x^2(g; L)` over the even tori is greater than `c`, and the one of the full order parameter
`m_Néel^2(g; L)` is greater than `3 c`. -/
def NeelOrderAbove (g c : ℝ) : Prop :=
  ∃ c' > c, ∀ᶠ t in Filter.atTop, c' ≤ magnetizationSq (side t) g ∧ 3 * c' ≤ neelSq (side t) g

/-! ## Internal intermediate exact predicates (used by library proofs only; derived from the rounded and normal-form checks) -/
section InternalIntermediate

/-- The product of the `24` tensors of a cell for the spins `s`: up the first column, then up the second one. -/
def cellTensor {D : ℕ} (B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ) (s : Conf (Fin 24)) : Matrix (Fin D) (Fin D) ℂ :=
  (List.ofFn fun i => B i (s i)).prod

/-- Two independent strips on the window. -/
def stripState {D : ℕ} (B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ) (p : Fin D → ℝ) : Op Window := fun s t =>
  ∏ k : Fin 2, (diagonal (fun a => (p a : ℂ)) * cellTensor B (s ∘ windowSite k 0) * cellTensor B (s ∘ windowSite k 1) *
    (cellTensor B (t ∘ windowSite k 1))ᴴ * (cellTensor B (t ∘ windowSite k 0))ᴴ).trace

/-- The product of the two seam gates of the window. -/
def seamGates (G : Op (Fin 2 × Fin 4)) : Op Window :=
  embed (fun q => (Fin.ofNat 4 q.1, Fin.ofNat 24 (10 + q.2))) G *
    embed (fun q => (Fin.ofNat 4 (2 + q.1), Fin.ofNat 24 (10 + q.2))) G

/-- The energy `Re Tr(ρ S_u · S_v)` of the bond between `u = (X, h)` and `v = (X', h')` in the window. -/
def bondEnergy (ρ : Op Window) (X h X' h' : ℕ) : ℝ :=
  (ρ * exchange (Fin.ofNat 4 X, Fin.ofNat 24 h) (Fin.ofNat 4 X', Fin.ofNat 24 h')).trace.re

/-- Exact normalized strip certificate (proved from `RoundedStripCheck` / `RoundedStripCheckUpper` in `Strip/RoundedCert.lean`). -/
def StripCertificate (D : ℕ) (δ r₀ r₁ c₀ c₁ : ℝ) : Prop :=
  ∃ (B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ) (p : Fin 24 → Fin D → ℝ) (ε : Fin 24 → ℝ) (G : Op (Fin 2 × Fin 4)),
    (∀ i, ∑ s, B i s * (B i s)ᴴ = 1) ∧ (∀ i a, 0 ≤ p i a) ∧ (∀ i, ∑ a, p i a = 1) ∧
    (∀ i, TraceNormLE ((∑ s, (B i s)ᴴ * diagonal (fun a => (p i a : ℂ)) * B i s) - diagonal (fun a => (p (i + 1) a : ℂ))) (ε i)) ∧
    ∑ i, ε i ≤ δ ∧ Gᴴ * G = 1 ∧
    let ρ := seamGates G * stripState B (p 0) * (seamGates G)ᴴ
    (1 / 24 : ℝ) * ∑ X ∈ range 2, ∑ h ∈ Ico 6 18, (bondEnergy ρ X h (X + 1) h + bondEnergy ρ X h X (h + 1)) ≤ r₀ ∧
    (1 / 24 : ℝ) * ∑ X ∈ range 2, ∑ h ∈ Ico 6 18,
      (bondEnergy ρ X h (X + 1) (h + 1) + bondEnergy ρ X h (X + 1) (h - 1)) ≤ r₁ ∧
    c₀ ≤ (1 / 24 : ℝ) * ∑ h ∈ Ico 6 18, bondEnergy ρ 1 h 2 h ∧
    c₁ ≤ (1 / 24 : ℝ) * ∑ h ∈ Ico 6 18, (bondEnergy ρ 1 h 2 (h + 1) + bondEnergy ρ 1 h 2 (h - 1))

/-- Exact normalized rotated strip predicate (derived from `RoundedRotatedStrip`). -/
def RotatedStrip : Prop := StripCertificate 3072 (2.9884 / 10 ^ 13) (-0.66792131094) 0.40615589532 (-0.16630376) 0.2023337

/-- Exact normalized averaged strip predicate (derived from `RoundedRotatedStrip`). -/
def AveragedStrip : Prop := StripCertificate 3072 (6 / 10 ^ 11) (-0.6679213) 0.406155896 (-3 / 8) (-3 / 4)

/-- Exact normalized narrow strip predicate (derived from `RoundedNarrowStrip`). -/
def NarrowStrip : Prop := StripCertificate 512 (1 / 10 ^ 11) (-0.664975) 0.396545 (-3 / 8) (-3 / 4)

/-- The Hamiltonian (1.1) of the box: all nearest and diagonal bonds between its sites. -/
def boxHamiltonian (g : ℝ) : Op Box :=
  ∑ c ∈ Box, (boxExchange c (c + (1, 0)) + boxExchange c (c + (0, 1))) +
    (g : ℂ) • ∑ c ∈ Box, (boxExchange c (c + (1, 1)) + boxExchange c (c + (1, -1)))

/-- The sum of the four bonds that belong to the site `0`, the diagonal ones times `g`. -/
def siteEnergy (g : ℝ) : Op Box :=
  boxExchange (0, 0) (1, 0) + boxExchange (0, 0) (0, 1) + (g : ℂ) • (boxExchange (0, 0) (1, 1) + boxExchange (0, 0) (1, -1))

/-- The commutator `[H, B]` with the Hamiltonian of the box. -/
def boxAd (g : ℝ) (B : Op Box) : Op Box := boxHamiltonian g * B - B * boxHamiltonian g

/-- For even `L ≥ 42`, `0 ≤ g ≤ 1/2`, `n ≤ 5` and each harmonic coordinate plus `⌊n/2⌋` at most `20`, the real part of the box expectation equals `momentCoeff` at this harmonic. -/
def momentOp (g : ℝ) (n : ℕ) (l : ℕ × ℕ) : Op Box :=
  ((-1) ^ (l.1 + l.2) : ℂ) • (((boxAd g)^[n / 2] (boxSpin l))ᴴ * (boxAd g)^[(n + 1) / 2] (boxSpin (0, 0)))

/-- Operators whose expectation is zero by symmetry in the ground state of every even torus with `L ≥ 42` and `0 ≤ g ≤ 1/2`. -/
def nullOps : Submodule ℂ (Op Box) := Submodule.span ℂ
  ({X | ∃ A : Op Box, X = A - Aᵀ} ∪ {X | ∃ (a : Fin 3) (A : Op Box), X = totalSpin a * A - A * totalSpin a} ∪
    {X | ∃ (n : ℕ) (b : Op (Fin n)) (φ ψ : Fin n → Box) (t : ℤ × ℤ) (e₁ e₂ : ℤˣ) (s : Bool), Function.Injective φ ∧
      (∀ i, let c := if s then (φ i).1.swap else (φ i).1
        (ψ i).1 = (t.1 + e₁ * c.1, t.2 + e₂ * c.2)) ∧ X = embed φ b - embed ψ b})

/-- The dual operator `z(g)` of a witness. -/
def DualWitness.dual {m : ℕ} (W : DualWitness m) (g : ℝ) : Op Box :=
  ∑ s : Fin 2, (g ^ (s : ℕ) : ℂ) • (∑ k, ((W.Q s k)ᴴ * W.Q s k + (W.O s k)ᴴ * boxAd g (W.O s k) + W.B s k * boxReflection (W.B s k)) +
      boxAd g (W.S s) + (W.μ s : ℂ) • ((-0.6679209412 + 0.4061558609 * g : ℂ) • 1 - siteEnergy g)) +
    ∑ j, patchOp j (W.A j)

/-- For a valid table with its harmonic support bounds, even `L ≥ 42` and `0 ≤ g ≤ 1/2`, the real part of the box expectation gives the linear combination in `boxMean_target`. Along a subsequence on which the moment coefficients converge, its limit is the corresponding linear expression in the limiting coefficients. -/
def OuterTable.target {K r M : ℕ} (T : OuterTable K r M) (h g : ℝ) : Op Box :=
  -(T.w.sum (fun l a => (a : ℂ) • momentOp g 0 l) + T.b₂.sum (fun l a => (a : ℂ) • momentOp g 2 l) +
      T.b₄.sum (fun l a => (a : ℂ) • momentOp g 4 l)) -
    ∑ n ∈ {1, 3, 5}, ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
      ((if i = 0 then 1 else 2) * (if j = 0 then 1 else 2) * T.priceIntegral h n i j : ℂ) • momentOp g n (i, j)

/-- Intermediate operator-form dual witness validity modulo `nullOps` (proved from `DualWitness.IsValidNormalForm`). -/
structure DualWitness.IsValid {m K r M : ℕ} (W : DualWitness m) (T : OuterTable K r M) (h I : ℝ) : Prop where
  inner : ∀ s, SupportedOn {c : Box | c.1 ∈ Finset.Icc (-19, -19) (20, 20)} (W.S s) ∧
    ∀ k, SupportedOn {c : Box | c.1 ∈ Finset.Icc (-19, -19) (20, 20)} (W.O s k)
  left : ∀ s k, SupportedOn {c : Box | c.1.1 ≤ 0} (W.B s k)
  multiplier : (∀ s, 0 ≤ W.μ s) ∧ W.μ 0 ≤ 1.615 ∧ W.μ 1 ≤ 4.962
  patches : ∀ j, (W.A j).IsHermitian ∧ (∀ a, totalSpin a * W.A j = W.A j * totalSpin a) ∧
    NonnegOnSector (W.A j) ((patch j).card / 2)
  identity : ∀ g : ℝ, T.target h g - W.dual g + ∑ d : Fin 6, (W.ρ d).sum (fun V a => ((g ^ (d : ℕ) * a : ℝ) : ℂ) • word V) ∈ nullOps
  residual : charge (W.ρ 0) ≤ -(0.0001242716 + I) ∧ charge (W.ρ 1) ≤ 2.196078 ∧ charge (W.ρ 2) ≤ 28.792174 ∧
    charge (W.ρ 3) ≤ 5.447308 ∧ charge (W.ρ 4) ≤ 1.384304 ∧ charge (W.ρ 5) ≤ 0.134373

/-- Intermediate operator-form coupled witness (proved from `NormalFormCoupledWitness`). -/
def CoupledWitness : Prop :=
  ∃ (T : OuterTable 22 11 192) (m : ℕ) (W : DualWitness m),
    T.IsValid (1 / 2 ^ 17) 0.018905342 0 ∧ W.IsValid T (1 / 2 ^ 17) 0.018905342

end InternalIntermediate

end J1J2NeelLRO
