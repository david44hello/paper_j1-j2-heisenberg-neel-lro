-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import J1J2NeelLRO.Main.T1Coefficient
public import J1J2NeelLRO.Main.T1Domination
public import J1J2NeelLRO.Main.T1Infrared
public import J1J2NeelLRO.Main.T1ReflectionPositivity
public import J1J2NeelLRO.Main.T1Setting
public import J1J2NeelLRO.Main.T1Unique
public import J1J2NeelLRO.Main.T2Bernstein
public import J1J2NeelLRO.Main.T2Finite
public import J1J2NeelLRO.Main.T2Hat
public import J1J2NeelLRO.Main.T2Laplace
public import J1J2NeelLRO.Main.T2Limit
public import J1J2NeelLRO.Main.T2Moments
public import J1J2NeelLRO.Main.T3Anchor
public import J1J2NeelLRO.Main.T3AnchorData
public import J1J2NeelLRO.Main.T3Diagonal
public import J1J2NeelLRO.Main.T3Ground
public import J1J2NeelLRO.Main.T3NearLinear
public import J1J2NeelLRO.Main.T3Strict
public import J1J2NeelLRO.Main.T4Neel
public import J1J2NeelLRO.Strip.RoundedCert
public import J1J2NeelLRO.Witness.NormalForm

/-!
# The main theorems, in the order of the paper

Each theorem is stated here in full, as in `RegistryChallenge.lean`. Its proof has the same name with the ending `_proof` and stands in the
folder `Main`, for the energy ceilings in `Strip/Ceiling.lean` (combined with `Strip/RoundedCert.lean` and `Witness/NormalForm.lean` for
the three theorems that take finite external computer checks). Three finite external computer checks enter as hypotheses:
`RoundedRotatedStrip` and `RoundedNarrowStrip` for the energy ceilings and Theorem 1.3 (3), and `RoundedRotatedStrip` with
`NormalFormCoupledWitness` for Theorem 1.4.
-/

public section

namespace J1J2NeelLRO

/-! ### Theorem 1.1: bond reflection positivity, the infrared bound, and the unique ground state -/

section Theorem1
open Matrix Finset Complex
open scoped ComplexOrder
variable {L : ℕ} [NeZero L] {g : ℝ}

/-- **The setting of Theorem 1.1**, on an even torus of side `L ≥ 4` and for every real `g`. The Hamiltonian is Hermitian. The
map `Θ` is antilinear and multiplicative, keeps adjoints, conjugates traces and turns `S_i^a` into `-S_{θ i}^a`. The mirror
exchanges the two halves of the torus. Without a shift the Hamiltonian `H_L(g; h)` of Section 2.1 is the Hamiltonian (1.1). -/
theorem theorem_1_1_setting (hL : Even L) (h4 : 4 ≤ L) (g : ℝ) (ax : Bool) (n : ZMod L) :
    (hamiltonian L g).IsHermitian ∧
    (∀ B C : Op (Site L), timeReflection ax n (B * C) = timeReflection ax n B * timeReflection ax n C) ∧
    (∀ (z : ℂ) (B C : Op (Site L)), timeReflection ax n (z • B + C) = star z • timeReflection ax n B + timeReflection ax n C) ∧
    (∀ B : Op (Site L), timeReflection ax n Bᴴ = (timeReflection ax n B)ᴴ) ∧
    (∀ B : Op (Site L), (timeReflection ax n B).trace = star B.trace) ∧
    (∀ (a : Fin 3) (i : Site L), timeReflection ax n (spin a i) = -spin a (mirror ax n i)) ∧
    (∀ i : Site L, mirror ax n i ∈ halfTorus ax n ↔ i ∉ halfTorus ax n) ∧
    (∀ a : Fin 3, shiftedHamiltonian g a (0 : Site L → ℝ) = hamiltonian L g) := 
  theorem_1_1_setting_proof hL h4 g ax n

/-- **Theorem 1.1 (1), reflection positivity.** On an even torus of side `L ≥ 4`, for `0 ≤ g ≤ 1/2` and every `β > 0`: for
finitely many operators `B_α` on one half of the torus, at any bond mirror perpendicular to one of the two axes, the matrix
`ω_β(B_α Θ(B_γ))` is positive semidefinite. -/
theorem theorem_1_1_reflection_positivity (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (ax : Bool) (n : ZMod L) {β : ℝ} (hβ : 0 < β) {ι : Type} [Fintype ι] (B : ι → Op (Site L))
    (hB : ∀ α, SupportedOn (halfTorus ax n) (B α)) :
    (Matrix.of fun α γ => gibbsMean β (hamiltonian L g) (B α * timeReflection ax n (B γ))).PosSemidef := 
  theorem_1_1_reflection_positivity_proof hL h4 hg hg' ax n hβ B hB

/-- **Theorem 1.1 (1), Gaussian domination with the dispersion `E_g`,** on an even torus of side `L ≥ 4` and for
`0 ≤ g ≤ 1/2`. For every real field `h`, every spin component `a` and every `β > 0` the partition function
`Z(h) = Tr e^(-β H_L(g; h))` is a positive real number and is at most `Z(0)`. The shift enters through the quadratic form
`(h, D_g h)`, the sum of `J'_ij (h_i - h_j)^2` over the pairs, as in (2.4). The plane waves are eigenvectors of `D_g`, with
the eigenvalues `E_g(k)` of (1.4). The last two parts are the second form of (1.4), and `E_g(k) ≥ (1 - 2g) E_0(k) > 0` for
`g < 1/2` and every momentum `k ≠ 0` of the torus. -/
theorem theorem_1_1_gaussian_domination (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) :
    (∀ (a : Fin 3) (h : Site L → ℝ) (β : ℝ), 0 < β →
      0 < (NormedSpace.exp (-(β : ℂ) • shiftedHamiltonian g a h)).trace ∧
      (NormedSpace.exp (-(β : ℂ) • shiftedHamiltonian g a h)).trace ≤
        (NormedSpace.exp (-(β : ℂ) • hamiltonian L g)).trace) ∧
    (∀ (a : Fin 3) (h : Site L → ℝ),
      shiftedHamiltonian g a h = hamiltonian L g -
        ∑ i, (couplingForm g (fun j => (h j : ℂ)) i * (stag i : ℂ)) • spin a i +
        (1 / 2 * ∑ i, (h i : ℂ) * couplingForm g (fun j => (h j : ℂ)) i) • 1) ∧
    (∀ q i : Site L, couplingForm g (planeWave q) i = (dispersion g (angle q) : ℂ) * planeWave q i) ∧
    (∀ k : ℝ × ℝ, dispersion g k = 2 * (1 - 2 * g) * (2 - Real.cos k.1 - Real.cos k.2) +
      4 * g * (1 - Real.cos k.1) * (1 - Real.cos k.2)) ∧
    (g < 1 / 2 → ∀ q : Site L, q ≠ 0 →
      (1 - 2 * g) * dispersion 0 (angle q) ≤ dispersion g (angle q) ∧ 0 < (1 - 2 * g) * dispersion 0 (angle q)) := 
  theorem_1_1_gaussian_domination_proof hL h4 hg hg'

/-- **Theorem 1.1 (2), the infrared bound at zero temperature,** on an even torus of side `L ≥ 4` and for `0 ≤ g ≤ 1/2`. For
every momentum `k` of the torus with `E_g(k) > 0` the operator `A(k)` has no matrix elements between ground states, and
`2 m_{-1}(k) ≤ 1 / E_g(k)`, where `m_{-1}(k) = ∫ ω^(-1) dμ_k(ω)`. The projection `P_0` is onto all ground states, so the
theorem does not assume that the ground state is unique. -/
theorem theorem_1_1_infrared_bound (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (q : Site L) (hq : 0 < dispersion g (angle q)) :
    groundProj (hamiltonian L g) * fourierMode q * groundProj (hamiltonian L g) = 0 ∧
    2 * spectralIntegral (hamiltonian L g) (fourierMode q) (fun ω => ω⁻¹) ≤ 1 / dispersion g (angle q) := 
  theorem_1_1_infrared_bound_proof hL h4 hg hg' q hq

/-- **Theorem 1.1 (3), the unique ground state on the closed interval `0 ≤ g ≤ 1/2`,** on every even torus of side `L ≥ 4`.
The ground state is unique up to a factor, and it is a spin singlet. Its reduced density matrix on every half torus has full
rank, and reflection positivity is strict: `ω_0(B Θ(B)) > 0` for every operator `B ≠ 0` on the half torus. -/
theorem theorem_1_1_unique_ground_state (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) :
    Module.finrank ℂ (groundSpace (hamiltonian L g)) = 1 ∧
    (∀ ψ ∈ groundSpace (hamiltonian L g), ∀ a : Fin 3, totalSpin a *ᵥ ψ = 0) ∧
    (∀ (ax : Bool) (n : ZMod L), (reduced (halfTorus ax n) (groundProj (hamiltonian L g))).PosDef) ∧
    (∀ (ax : Bool) (n : ZMod L) (B : Op (Site L)), SupportedOn (halfTorus ax n) B → B ≠ 0 →
      0 < groundMean (hamiltonian L g) (B * timeReflection ax n B)) := 
  theorem_1_1_unique_ground_state_proof hL h4 hg hg'

end Theorem1

/-! ### Theorem 1.2: reflection positivity in imaginary time, and the bound on the magnetization -/

section Theorem2
open Matrix Finset Filter
open scoped ComplexOrder
variable {L : ℕ} [NeZero L] {g : ℝ}

/-- **Theorem 1.2 (1).** On an even torus of side `L ≥ 4` and for `0 ≤ g ≤ 1/2` the imaginary time evolution keeps bond
reflection positivity: for every `β > 0`, finitely many sites `u_α` on one half of the torus and times `s_α` in `[0, β]` the
kernel (3.1) is positive semidefinite. In the ground state the matrices (3.4) are positive semidefinite for finitely many
rates `≥ 0`, all numbers `r ≤ L/2` of distances from the mirror, every transverse momentum, and both directions. -/
theorem theorem_1_2_laplace_reflection_positivity (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) :
    (∀ (ax : Bool) (n : ZMod L) (β : ℝ), 0 < β → ∀ {ι : Type} [Fintype ι] (u : ι → Site L) (s : ι → ℝ),
      (∀ α, u α ∈ halfTorus ax n) → (∀ α, s α ∈ Set.Icc 0 β) →
      (Matrix.of fun α γ => timeKernel β g (u α) (mirror ax n (u γ)) (s α) (s γ)).PosSemidef) ∧
    (∀ {κ : Type} [Fintype κ] (rate : κ → ℝ) (r : ℕ) (ax : Bool) (p : ZMod L),
      (∀ a, 0 ≤ rate a) → r ≤ L / 2 → (laplaceMatrix g rate r ax p).PosSemidef) := 
  theorem_1_2_laplace_reflection_positivity_proof hL h4 hg hg'

/-- **Theorem 1.2 (2), the bound (3.7) on a finite torus.** For `0 ≤ g < 1/2`, every outer certificate for a central square of
half side `π h`, `0 < h < 1`, gives a lower bound of `(s + α_0) m_x^2(g; L)` on every even torus with `L ≥ 4` and `L ≥ 2r`. No
momentum near zero is left out. The paper takes rational rates, a piecewise linear profile and `s > 0`; none of this is needed
for the bound. -/
theorem theorem_1_2_finite_torus_bound (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g < 1 / 2)
    {κ : Type} [Fintype κ] {r : ℕ} (hr : 2 * r ≤ L) (D : OuterData κ r) {h : ℝ} (h0 : 0 < h) (h1 : h < 1)
    (hD : D.IsCertificate h) :
    -zoneMean (L := L) (outerZone h) (fun q => D.price 0 (angle q) / (2 * dispersion g (angle q)) +
          (D.price 1 (angle q) * moment g 1 q + D.price 3 (angle q) * moment g 3 q +
            D.price 5 (angle q) * moment g 5 q)) -
        zoneMean (L := L) Set.univ (fun q => realTrigPoly D.w (angle q) * moment g 0 q +
          realTrigPoly D.b₂ (angle q) * moment g 2 q + realTrigPoly D.b₄ (angle q) * moment g 4 q) -
        D.centralCharge L g h ≤
      (D.s + D.α₀) * magnetizationSq L g := 
  theorem_1_2_finite_torus_bound_proof hL h4 hg hg' hr D h0 h1 hD

/-- **Theorem 1.2 (2), the limit `L → ∞`.** Let `0 ≤ g ≤ b < 1/2` and `0 < h < 1`. Take an outer certificate with general real
trigonometric polynomials `w`, `b_2`, `b_4` and prices that are bounded, and continuous outside a closed set of area zero. Let
`W, V_2, V_4, T ≥ 0`, and let `W`, `V_2`, `V_4` bound `ψ_0 - w`, `-b_2`, `-b_4` on the central square, and `T ω` the difference
`Ψ(k, ω) - Ψ(k, 0)` there for every `ω > 0`. (a) The charge `C_L` is at most (3.9) in the limit. (b) Every increasing sequence
of even tori has a subsequence along which all coefficients of the moments `m_0, …, m_5` converge. (c) Along every increasing
sequence for which they converge, the finite bound becomes a bound with the integral over the outer zone and with the limits of
the coefficients (by coordinate-reflection symmetry of `m_0, m_2, m_4`, all sine terms average to zero and each cosine harmonic
`ℓ` pairs with `μ_n(|ℓ_1|, |ℓ_2|)`). No error of the finite size remains. (d) The integrals over the outer zone in (c) converge. -/
theorem theorem_1_2_continuum_limit (hg : 0 ≤ g) {b : ℝ} (hgb : g ≤ b) (hb : b < 1 / 2)
    {κ : Type} [Fintype κ] {r : ℕ} (D : OuterData κ r) {h : ℝ} (h0 : 0 < h) (h1 : h < 1)
    (hD : D.IsCertificate h) (hreg : D.PricesRegular h) {W V₂ V₄ T : ℝ} (hW : 0 ≤ W) (hV₂ : 0 ≤ V₂) (hV₄ : 0 ≤ V₄)
    (hT : 0 ≤ T) (hU : ∀ k ∈ centralSquare h, D.Psi k 0 - realTrigPoly D.w k ≤ W ∧ -realTrigPoly D.b₂ k ≤ V₂ ∧
      -realTrigPoly D.b₄ k ≤ V₄ ∧ ∀ ω : ℝ, 0 < ω → D.Psi k ω - D.Psi k 0 ≤ T * ω) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, D.centralCharge (side t) g h ≤ chargeBound b h W V₂ V₄ T + ε) ∧
    (∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ μ : ℕ → ℕ × ℕ → ℝ, ∀ n ≤ 5, ∀ l,
      Tendsto (fun j => momentCoeff (side (φ (ψ j))) g n l) atTop (nhds (μ n l))) ∧
    (∀ (φ : ℕ → ℕ) (μ : ℕ → ℕ × ℕ → ℝ), StrictMono φ →
      (∀ n ≤ 5, ∀ l, Tendsto (fun j => momentCoeff (side (φ j)) g n l) atTop (nhds (μ n l))) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        -(1 / (4 * Real.pi ^ 2)) * (∫ k in outerZone h, (D.price 0 k / (2 * dispersion g k) +
              (D.price 1 k * momentPoly 1 (μ 1) k + D.price 3 k * momentPoly 3 (μ 3) k +
                D.price 5 k * momentPoly 5 (μ 5) k))) -
            ((D.w.sum fun l a => a.1 * μ 0 (l.1.natAbs, l.2.natAbs)) +
              (D.b₂.sum fun l a => a.1 * μ 2 (l.1.natAbs, l.2.natAbs)) +
              (D.b₄.sum fun l a => a.1 * μ 4 (l.1.natAbs, l.2.natAbs))) -
            chargeBound b h W V₂ V₄ T - ε ≤
          (D.s + D.α₀) * magnetizationSq (side (φ j)) g) ∧
    MeasureTheory.IntegrableOn (fun k => D.price 0 k / (2 * dispersion g k)) (outerZone h) ∧
    ∀ (n : ℕ) (μ : ℕ × ℕ → ℝ), n ∈ ({1, 3, 5} : Finset ℕ) →
      MeasureTheory.IntegrableOn (fun k => D.price n k * momentPoly n μ k) (outerZone h) := 
  theorem_1_2_continuum_limit_proof hg hgb hb D h0 h1 hD hreg hW hV₂ hV₄ hT hU

/-- **Theorem 1.2 (3), the hat averages.** Let `H(θ_q)` be real square matrices, for example (3.4), at finitely many nodes
with weights `p_q ≥ 0`. Let `τ_0 < τ_1 < …` be finitely many knots, at least one, and let `R_j` be positive semidefinite, one
for each knot `τ_j`. The profile `R(θ) = ∑_j φ_j(θ) R_j` is continuous and positive semidefinite for every `θ`, linear between
neighboring knots, and equal to `R_j` at `τ_j`. The pairing of the `R_j` with the averages (3.10) is the pairing of the
profile with the matrices at the nodes. If all `H(θ_q)` are positive semidefinite, so are the averages. There is no division
by the weights. -/
theorem theorem_1_2_hat_profile {K Q : ℕ} {m : Type} [Fintype m] (τ : Fin K → ℝ) (hτ : StrictMono τ)
    (hK : 0 < K) (R : Fin K → Matrix m m ℝ) (hR : ∀ j, (R j).PosSemidef) (θ p : Fin Q → ℝ) (hp : ∀ q, 0 ≤ p q)
    (H : Fin Q → Matrix m m ℝ) :
    Continuous (fun x => ∑ j, hat τ j x • R j) ∧
    (∀ x, (∑ j, hat τ j x • R j).PosSemidef) ∧
    (∀ i, ∑ j, hat τ j (τ i) • R j = R i) ∧
    (∀ (i : ℕ) (hi : i + 1 < K), ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ∑ j, hat τ j ((1 - x) * τ ⟨i, Nat.lt_of_succ_lt hi⟩ + x * τ ⟨i + 1, hi⟩) • R j = (1 - x) • R ⟨i, Nat.lt_of_succ_lt hi⟩ + x • R ⟨i + 1, hi⟩) ∧
    ∑ j, (R j * ∑ q, (p q * hat τ j (θ q)) • H q).trace = ∑ q, p q * ((∑ j, hat τ j (θ q) • R j) * H q).trace ∧
    ((∀ q, (H q).PosSemidef) → ∀ j, (∑ q, (p q * hat τ j (θ q)) • H q).PosSemidef) := 
  theorem_1_2_hat_profile_proof τ hτ hK R hR θ p hp H

/-- **Theorem 1.2 (3), the constants of the cubic interpolation.** The matrix (3.11) turns values at the nodes
`0, 1/4, 3/4, 1` into Bernstein coefficients, the remainder constant is `1/1536` and the Lebesgue constant is `5/3`. Both
maxima over `[0, 1]` are attained. -/
theorem theorem_1_2_interpolation_constants :
    (∀ (y : Fin 4 → ℝ) (x : ℝ), ∑ i, y i * cubicLagrange i x = ∑ i, (bernsteinMatrix *ᵥ y) i * cubicBernstein i x) ∧
    IsGreatest ((fun x : ℝ => |x * (x - 1 / 4) * (x - 3 / 4) * (x - 1)| / 24) '' Set.Icc 0 1) (1 / 1536) ∧
    IsGreatest ((fun x : ℝ => ∑ i, |cubicLagrange i x|) '' Set.Icc 0 1) (5 / 3) := 
  theorem_1_2_interpolation_constants_proof

/-- **Theorem 1.2 (3), the enclosure (3.13) on a box, and the certificate.** Let `F_d`, `d ≤ N`, be functions that are four
times continuously differentiable in each variable on the box with the corner `p` and the sides `a, b > 0`, with fourth
derivatives there of absolute value at most `M_(u,d)`, `M_(v,d)`. With `e_(u,d) = a^4 M_(u,d) / 1536` and
`e_(v,d) = b^4 M_(v,d) / 1536` the bicubic interpolation has an error of at most
`E_d = min(e_u + (5/3) e_v, (5/3) e_u + e_v)`. No mixed derivative is needed. So if the 16 control polynomials with the
coefficients `c_(d,i,j)` of a price in the Bernstein basis are nonnegative for `ω ≥ 0`, the sum of `F_d` and the price is
nonnegative at every point of the box and every `ω ≥ 0`. -/
theorem theorem_1_2_bernstein_certificate {N : ℕ} (F : ℕ → ℝ × ℝ → ℝ) (p : ℝ × ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (Mu Mv : ℕ → ℝ) (hFu : ∀ d ≤ N, ∀ y ∈ Set.Icc p.2 (p.2 + b), ContDiffOn ℝ 4 (fun x => F d (x, y)) (Set.Icc p.1 (p.1 + a)))
    (hFv : ∀ d ≤ N, ∀ x ∈ Set.Icc p.1 (p.1 + a), ContDiffOn ℝ 4 (fun y => F d (x, y)) (Set.Icc p.2 (p.2 + b)))
    (hMu : ∀ d ≤ N, ∀ x ∈ Set.Icc p.1 (p.1 + a), ∀ y ∈ Set.Icc p.2 (p.2 + b),
      |iteratedDerivWithin 4 (fun x => F d (x, y)) (Set.Icc p.1 (p.1 + a)) x| ≤ Mu d)
    (hMv : ∀ d ≤ N, ∀ x ∈ Set.Icc p.1 (p.1 + a), ∀ y ∈ Set.Icc p.2 (p.2 + b),
      |iteratedDerivWithin 4 (fun y => F d (x, y)) (Set.Icc p.2 (p.2 + b)) y| ≤ Mv d) :
    let E : ℕ → ℝ := fun d => min (a ^ 4 * Mu d / 1536 + 5 / 3 * (b ^ 4 * Mv d / 1536))
      (5 / 3 * (a ^ 4 * Mu d / 1536) + b ^ 4 * Mv d / 1536)
    (∀ d ≤ N, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |∑ i, ∑ j, bernsteinCoeff (F d) p a b i j * cubicBernstein i x * cubicBernstein j y - F d (boxPoint p a b x y)| ≤ E d) ∧
    ∀ c : ℕ → Fin 4 → Fin 4 → ℝ,
      (∀ i j, ∀ ω : ℝ, 0 ≤ ω → 0 ≤ ∑ d ∈ range (N + 1), (bernsteinCoeff (F d) p a b i j + c d i j - E d) * ω ^ d) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ ω : ℝ, 0 ≤ ω →
        0 ≤ ∑ d ∈ range (N + 1), (F d (boxPoint p a b x y) +
          ∑ i, ∑ j, c d i j * cubicBernstein i x * cubicBernstein j y) * ω ^ d := 
  theorem_1_2_bernstein_certificate_proof F p ha hb Mu Mv hFu hFv hMu hMv

/-- **Theorem 1.2 (3), the inverse energy (3.14).** For `E` between `a > 0` and `b < 2a`, with the midpoint `c`, the inverse
`1/(2E)` is a polynomial of degree `11` in `c - E` plus a remainder between `0` and `3^(-12) / (2a)`. -/
theorem theorem_1_2_geometric_remainder {a b E : ℝ} (ha : 0 < a) (haE : a ≤ E) (hEb : E ≤ b) (hb : b < 2 * a) :
    let c := (a + b) / 2
    1 / (2 * E) = ∑ n ∈ range 12, (c - E) ^ n / (2 * c ^ (n + 1)) + (c - E) ^ 12 / (2 * c ^ 12 * E) ∧
    0 ≤ (c - E) ^ 12 / (2 * c ^ 12 * E) ∧ (c - E) ^ 12 / (2 * c ^ 12 * E) ≤ (1 / 3) ^ 12 / (2 * a) := 
  theorem_1_2_geometric_remainder_proof ha haE hEb hb

/-- **Theorem 1.2 (3), the integral of the inverse energy.** On a measurable set `S` where the measurable energy `E` lies
between `a > 0` and `b < 2a`, and for a weight `λ` that is integrable and `≥ 0` on `S`, the integral of `λ / (2E)` lies
between the integral of `λ` times the polynomial of (3.14) and this integral plus `3^(-12) / (2a)` times the integral of `λ`.
All these integrals converge. -/
theorem theorem_1_2_inverse_energy_integral {a b : ℝ} (ha : 0 < a) (hb : b < 2 * a) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) (E lam : ℝ × ℝ → ℝ) (hE : Measurable E) (hEab : ∀ k ∈ S, a ≤ E k ∧ E k ≤ b)
    (hlam : ∀ k ∈ S, 0 ≤ lam k) (hint : MeasureTheory.IntegrableOn lam S) :
    let c := (a + b) / 2
    MeasureTheory.IntegrableOn (fun k => lam k / (2 * E k)) S ∧
    MeasureTheory.IntegrableOn (fun k => lam k * ∑ n ∈ range 12, (c - E k) ^ n / (2 * c ^ (n + 1))) S ∧
    ∫ k in S, lam k * ∑ n ∈ range 12, (c - E k) ^ n / (2 * c ^ (n + 1)) ≤ ∫ k in S, lam k / (2 * E k) ∧
    ∫ k in S, lam k / (2 * E k) ≤ (∫ k in S, lam k * ∑ n ∈ range 12, (c - E k) ^ n / (2 * c ^ (n + 1))) +
      (1 / 3) ^ 12 / (2 * a) * ∫ k in S, lam k := 
  theorem_1_2_inverse_energy_integral_proof ha hb hS E lam hE hEab hlam hint

end Theorem2

/-! ### Theorem 1.3 (1) and (2): local Marshall signs in every state of low energy -/

section Theorem3
open Matrix Finset Filter

/-- **Theorem 1.3 (1), with Theorem 4.2.** Let `C` be a connected core of `p ≥ 2` sites and `X` a balanced spin flip on `C`
whose active pairs are at most `d ≥ 1` exchanges of neighbors in `C` apart. (a) On every even torus with `L ≥ 4` into which
`C` fits, that is, whose sites `t + c` are different for different `c`, there is a packing of copies of `C` with distances
greater than `8 (p - 1)` whose density is at least `1 / (4 (9p - 8)^2)`. (b) The bound (4.3) holds in every state, for every
such packing and every `R ≥ 1`, with `τ = 1/256` and `b = (τ/2)^d / (R (R+1) ⋯ (R+d-1))`. (c) There is a constant `K(p, d)`
such that `ω(X̄) ≥ -K δ (1 + |log δ|)^d` in every state, for the average over every such packing of at least this density, and
also for the average over all translates. All averages are in the Marshall gauge, and no symmetry of the state is used. (For
`δ = 0` Lean's `log 0 = 0` makes the right side `0`.) -/
theorem theorem_1_3_near_linear_sign_loss : ∃ K : ℕ → ℕ → ℝ, ∀ (C : Finset (ℤ × ℤ)) (f : Conf C → Conf C) (d : ℕ),
    2 ≤ C.card → IsConnectedCore C → IsBalancedFlip f → 1 ≤ d → (∀ x, ExchangeReach d x (f x)) →
    ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L → Set.InjOn (shift (0 : Site L)) C →
      (∃ T : Finset (Site L), IsPacking C (8 * (C.card - 1)) T ∧ L ^ 2 ≤ 4 * (9 * C.card - 8) ^ 2 * T.card) ∧
      ∀ ρ : Op (Site L), IsState ρ →
        (∀ T : Finset (Site L), T.Nonempty → IsPacking C (8 * (C.card - 1)) T →
          (∀ R : ℕ, 1 ≤ R → ∀ b : ℝ, b = (1 / 512) ^ d / ∏ j ∈ range d, ((R : ℝ) + j) →
            b / 4 * meanOver T ρ (activeOp f) - 16 / 3 * 16 ^ (C.card - 1) * (1 / 4) ^ R -
                8 * (1 / 256) * energyDefect ρ / (T.card / (L : ℝ) ^ 2 * b) ≤
              meanOver T ρ (flipOp f)) ∧
          (L ^ 2 ≤ 4 * (9 * C.card - 8) ^ 2 * T.card →
            -(K C.card d * energyDefect ρ * (1 + |Real.log (energyDefect ρ)|) ^ d) ≤ meanOver T ρ (flipOp f))) ∧
        -(K C.card d * energyDefect ρ * (1 + |Real.log (energyDefect ρ)|) ^ d) ≤ meanOver univ ρ (flipOp f) := 
  theorem_1_3_near_linear_sign_loss_proof

/-- **Theorem 1.3 (2), with Theorem 4.4.** For every nonempty finite set `A` of sites there are `δ_0 > 0`, `h > 0` and `L_0`
such that in every state with `δ ≤ δ_0` on an even torus with `L ≥ L_0`, the reduced density matrix on `A`, in the Marshall
gauge and averaged over all translates, has real part at least `h` in every entry between configurations with the same number
of up spins. No symmetry of the state is used, and it need not be an eigenstate. -/
theorem theorem_1_3_strict_local_signs (A : Finset (ℤ × ℤ)) (hA : A.Nonempty) :
    ∃ δ₀ > 0, ∃ h > 0, ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L → ∀ ρ : Op (Site L), IsState ρ →
      energyDefect ρ ≤ δ₀ → ∀ x y : Conf A, upCount x = upCount y → h ≤ (averagedReduced A ρ x y).re := 
  theorem_1_3_strict_local_signs_proof A hA

/-- **Theorem 1.3 (2), the ground states of `H_L(g)`.** (a) For every nonempty finite set `A` of sites there is an interval
`0 ≤ g ≤ g*`, `g* > 0`, on which the real parts of the entries of the averaged reduced density matrix of every ground state,
between configurations with the same number of up spins, are at least `h > 0`, on all large even tori. (b) For two sites at
distance `2` the interval reaches at least to `10^(-18)`, with `ω(X̄) ≥ 10^(-8)` for the exchange `X` of opposite spins. (c)
At distance `8` it reaches at least to `10^(-70)`, with `ω(X̄) ≥ 10^(-33)`. (d) For the balanced flips on a connected core of
four sites that change some configuration with two spins up it reaches at least to `10^(-112)`, with `ω(X̄) ≥ 10^(-81)`.
(Every flip by a nonempty balanced string of raising and lowering operators at distinct sites of this core changes some configuration with two spins up. This remark is not proved in Lean.) All
matrices and averages are in the Marshall gauge. In (b), (c) and (d) `ω` is the ground state `ω_(0,L,g)`. -/
theorem theorem_1_3_ground_state_signs :
    (∀ A : Finset (ℤ × ℤ), A.Nonempty → ∃ gs > 0, ∃ h > 0, ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L →
      ∀ g : ℝ, 0 ≤ g → g ≤ gs → ∀ ρ : Op (Site L), IsState ρ →
        hamiltonian L g * ρ = (groundEnergy (hamiltonian L g) : ℂ) • ρ →
        ∀ x y : Conf A, upCount x = upCount y → h ≤ (averagedReduced A ρ x y).re) ∧
    (∀ u : ℤ × ℤ, |u.1| + |u.2| = 2 → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L →
      ∀ g : ℝ, 0 ≤ g → g ≤ 1 / 10 ^ 18 → 1 / 10 ^ 8 ≤ meanOver univ (groundState L g) (flipOp (pairFlip u))) ∧
    (∀ u : ℤ × ℤ, |u.1| + |u.2| = 8 → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L →
      ∀ g : ℝ, 0 ≤ g → g ≤ 1 / 10 ^ 70 → 1 / 10 ^ 33 ≤ meanOver univ (groundState L g) (flipOp (pairFlip u))) ∧
    (∀ (C : Finset (ℤ × ℤ)) (f : Conf C → Conf C), C.card = 4 → IsConnectedCore C → IsBalancedFlip f → (∃ x, upCount x = 2 ∧ f x ≠ x) →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L →
        ∀ g : ℝ, 0 ≤ g → g ≤ 1 / 10 ^ 112 → 1 / 10 ^ 81 ≤ meanOver univ (groundState L g) (flipOp f)) := 
  theorem_1_3_ground_state_signs_proof

end Theorem3

/-! ### The energy ceilings of Section 5.1, and Theorem 1.3 (3): ferromagnetic diagonal correlations -/

section Theorem3Diagonal
open Matrix Finset
open scoped ComplexOrder

/-- **The energy ceilings (Table 2 and Section 4.2).** The external rounded strip checks (`RoundedRotatedStrip` for bond
dimension `3072` and `RoundedNarrowStrip` for bond dimension `512`) imply the three upper bounds `e_0 + e_1 g` of the ground
state energy per site in the limit of large tori, for all `g ≥ 0`, in the sense of `IsEnergyCeiling`: up to an error
`ε (1 + g)` on all tori with `L ≥ L_0(ε)`, not only on even ones. External programs supply the rounded tensors,
probabilities, seam gate, drift bounds, and rounded bond evaluations. Lean proves the polar normalization, rounding-error
propagation, universal `-3/8` and `-3/4` crossing bounds for `512`, and the tiling of the torus with patches of strips. -/
theorem theorem_energy_ceilings :
    (RoundedRotatedStrip → IsEnergyCeiling (-0.6679209412) 0.4061558609) ∧
    (RoundedRotatedStrip → IsEnergyCeiling (-0.6679122292) 0.4061696555) ∧
    (RoundedNarrowStrip → IsEnergyCeiling (-0.6649709172) 0.3965521250) :=
  ⟨fun h => theorem_energy_ceilings_proof.1 (rotatedStrip_of_rounded h),
   fun h => theorem_energy_ceilings_proof.2.1 (averagedStrip_of_rounded h),
   fun h => theorem_energy_ceilings_proof.2.2 (narrowStrip_of_rounded h)⟩

/-- **The operator of the `3 × 3` patch.** `K' ≥ -0.531764`. On every even torus with `L ≥ 4` the translates of `K'` add up to
the Hamiltonian with the diagonal coupling `h' = 73/128 + 2842/2^20`. So `-0.531764` is a lower bound of its energy per site.
-/
theorem theorem_3_by_3_anchor :
    (anchor + (0.531764 : ℂ) • 1).PosSemidef ∧
    ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L →
      ∑ t : Site L, embed (fun c : Fin 3 × Fin 3 => (t.1 + (c.1 : ℕ), t.2 + (c.2 : ℕ))) anchor =
        hamiltonian L (73 / 128 + 2842 / 2 ^ 20) := 
  theorem_3_by_3_anchor_proof

/-- **Theorem 1.3 (3).** Two external rounded strip checks enter as hypotheses about finite data: `RoundedNarrowStrip` (bond
dimension `512`, upper bounds only) and `RoundedRotatedStrip` (bond dimension `3072`). Then the correlation
`⟨S_0^x S_(1,1)^x⟩` of the ground state is greater than `1/1500` for all `0 ≤ g ≤ 1/3` and greater than `1/30` for all
`0 ≤ g ≤ 0.1045` on all large even tori, with a margin that does not depend on `L` or `g`. So the strict bounds hold in
every limit of large tori. On `0 ≤ g ≤ 0.10` the excess `δ` of the energy per site over the ground state of the unfrustrated
Hamiltonian is at most `0.2981 g`. -/
theorem theorem_1_3_diagonal_ferromagnetism (h512 : RoundedNarrowStrip) (h3072 : RoundedRotatedStrip) :
    (∃ c > (1 / 1500 : ℝ), ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L → ∀ g : ℝ, 0 ≤ g → g ≤ 1 / 3 →
      c ≤ (groundMean (hamiltonian L g) (spin 0 (0, 0) * spin 0 (1, 1))).re) ∧
    (∃ c > (1 / 30 : ℝ), ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L → ∀ g : ℝ, 0 ≤ g → g ≤ 0.1045 →
      c ≤ (groundMean (hamiltonian L g) (spin 0 (0, 0) * spin 0 (1, 1))).re) ∧
    (∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L → ∀ g : ℝ, 0 ≤ g → g ≤ 0.10 →
      energyDefect (groundState L g) ≤ 0.2981 * g) :=
  theorem_1_3_diagonal_ferromagnetism_proof (narrowStrip_of_rounded h512) (rotatedStrip_of_rounded h3072)

end Theorem3Diagonal

/-! ### Theorem 1.4: Néel long-range order for small frustration -/

section Theorem4
open Filter

/-- **Theorem 1.4.** Two external computer checks enter as hypotheses about finite data: the coupled outer table and
six-coefficient Pauli normal-form dual witness (`NormalFormCoupledWitness`), and the rounded `D = 3072` strip check
(`RoundedRotatedStrip`). Lean proves the polar normalization, rounding-error propagation, Pauli normal-form reduction to
`nullOps` (including omitted words of arbitrary support size), and all continuum and finite-torus arguments leading to the
lower bounds of Table 3: for the rotated rows `0 ≤ g ≤ 54/1000000` (with better bounds for `g ≤ 1/50000`, `1/25000`,
`1/20000`) and for the averaged rows `0 ≤ g ≤ 47/1000000` (with better bounds for `g ≤ 1/50000`, `1/25000`). No assumption
about signs of the ground state enters. -/
theorem theorem_1_4_neel_order (hW : NormalFormCoupledWitness) (h3072 : RoundedRotatedStrip) :
    (∀ g : ℝ, 0 ≤ g →
      (g ≤ 1 / 50000 → NeelOrderAbove g (7.6554 / 10 ^ 5)) ∧ (g ≤ 1 / 25000 → NeelOrderAbove g (3.1841 / 10 ^ 5)) ∧
      (g ≤ 1 / 20000 → NeelOrderAbove g (9.476 / 10 ^ 6)) ∧ (g ≤ 54 / 1000000 → NeelOrderAbove g (5.29 / 10 ^ 7))) ∧
    (∀ g : ℝ, 0 ≤ g →
      (g ≤ 1 / 50000 → NeelOrderAbove g (6.2482 / 10 ^ 5)) ∧ (g ≤ 1 / 25000 → NeelOrderAbove g (1.7769 / 10 ^ 5)) ∧
      (g ≤ 47 / 1000000 → NeelOrderAbove g (2.11 / 10 ^ 6))) :=
  ⟨(theorem_1_4_neel_order_proof (coupledWitness_of_normalForm hW)).1 (rotatedStrip_of_rounded h3072),
   (theorem_1_4_neel_order_proof (coupledWitness_of_normalForm hW)).2 (averagedStrip_of_rounded h3072)⟩

end Theorem4

end J1J2NeelLRO
