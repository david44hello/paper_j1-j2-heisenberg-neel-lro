-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Main.T1Coefficient

/-!
# Theorem 1.1 (3): the unique ground state
-/

public section

open Matrix Finset Complex Filter
open scoped ComplexOrder

namespace J1J2NeelLRO

variable {L : ℕ} [NeZero L] {g : ℝ}

/-- Total spin preserves the ground space because it commutes with the Hamiltonian. -/
private theorem totalSpin_mulVec_mem_groundSpace
    {ψ : Conf (Site L) → ℂ}
    (hψ : ψ ∈ groundSpace (hamiltonian L g)) (a : Fin 3) :
    totalSpin a *ᵥ ψ ∈ groundSpace (hamiltonian L g) := by
  change hamiltonian L g *ᵥ ψ =
    (groundEnergy (hamiltonian L g) : ℂ) • ψ at hψ
  change hamiltonian L g *ᵥ (totalSpin a *ᵥ ψ) =
    (groundEnergy (hamiltonian L g) : ℂ) • (totalSpin a *ᵥ ψ)
  calc
    hamiltonian L g *ᵥ (totalSpin a *ᵥ ψ) =
        (hamiltonian L g * totalSpin a) *ᵥ ψ := by
      simp only [Matrix.mulVec_mulVec]
    _ = (totalSpin a * hamiltonian L g) *ᵥ ψ :=
      congrArg (fun M : Op (Site L) => M *ᵥ ψ)
        (totalSpin_commute_hamiltonian (L := L) a g).symm
    _ = totalSpin a *ᵥ (hamiltonian L g *ᵥ ψ) := by
      simp only [Matrix.mulVec_mulVec]
    _ = (groundEnergy (hamiltonian L g) : ℂ) • (totalSpin a *ᵥ ψ) := by
      rw [hψ, Matrix.mulVec_smul]

/-- A one-dimensional ground space is a singlet by the total-spin commutation relations. -/
private theorem singlet_of_groundSpace_finrank_one
    (h1 : Module.finrank ℂ (groundSpace (hamiltonian L g)) = 1) :
    ∀ ψ ∈ groundSpace (hamiltonian L g), ∀ a : Fin 3,
      totalSpin a *ᵥ ψ = 0 := by
  classical
  intro ψ hψ
  by_cases hψ0 : ψ = 0
  · subst ψ
    intro a
    simp
  have hspan :
      Submodule.span ℂ ({ψ} : Set (Conf (Site L) → ℂ)) =
        groundSpace (hamiltonian L g) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · refine Submodule.span_le.mpr ?_
      intro φ hφ
      rcases Set.mem_singleton_iff.mp hφ with rfl
      exact hψ
    · rw [finrank_span_singleton (K := ℂ) hψ0, h1]
  have heigen : ∀ a : Fin 3, ∃ c : ℂ, totalSpin a *ᵥ ψ = c • ψ := by
    intro a
    have hmem := totalSpin_mulVec_mem_groundSpace hψ a
    rw [← hspan] at hmem
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  choose c hc using heigen
  have hzero : ∀ a : Fin 3, totalSpin (a + 2) *ᵥ ψ = 0 := by
    intro a
    have hv :
        totalSpin a *ᵥ (totalSpin (a + 1) *ᵥ ψ) -
          totalSpin (a + 1) *ᵥ (totalSpin a *ᵥ ψ) = 0 := by
      simp only [hc, Matrix.mulVec_smul, smul_smul]
      rw [mul_comm (c (a + 1)) (c a), sub_self]
    have hm :
        (totalSpin a * totalSpin (a + 1) -
          totalSpin (a + 1) * totalSpin a : Op (Site L)) *ᵥ ψ = 0 := by
      simpa only [Matrix.sub_mulVec, Matrix.mulVec_mulVec] using hv
    rw [totalSpin_commutator (V := Site L) a, Matrix.smul_mulVec] at hm
    exact (smul_eq_zero.mp hm).resolve_left Complex.I_ne_zero
  intro a
  fin_cases a
  · simpa using hzero (1 : Fin 3)
  · simpa using hzero (2 : Fin 3)
  · simpa using hzero (0 : Fin 3)

/-- Boltzmann-weighted reflection pairings of supported operators form a positive matrix. -/
private theorem boltzmann_reflection_trace_posSemidef
    (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    {κ : Type} [Fintype κ] {ax : Bool} {n : ZMod L}
    (M : κ → Op (Site L))
    (hM : ∀ α, SupportedOn (halfTorus ax n) (M α))
    {β : ℝ} (hβ : 0 ≤ β) :
    (Matrix.of fun α γ =>
      (NormedSpace.exp (-(β : ℂ) • hamiltonian L g) *
        (M α * timeReflection ax n (M γ))).trace).PosSemidef := by
  have hcone :
      (fun α γ =>
        NormedSpace.exp (-(β : ℂ) • hamiltonian L g) *
          (M α * timeReflection ax n (M γ))) ∈ reflCone ax n κ := by
    exact reflCone_mul hL
      (exp_hamiltonian_mem_reflCone
        (ax := ax) (n := n) (ι := κ) hL h4 hg hg' hβ)
      (reflCone_single hM)
  exact reflCone_trace_posSemidef hL hcone

/-- Ground-state reflection pairings are nonnegative by the low-temperature limit. -/
private theorem groundMean_mul_timeReflection_nonneg
    (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    {ax : Bool} {n : ZMod L} {B : Op (Site L)}
    (hB : SupportedOn (halfTorus ax n) B) :
    0 ≤ groundMean (hamiltonian L g) (B * timeReflection ax n B) := by
  have hpos :
      ∀ β : ℝ, 0 ≤ β →
        0 ≤ gibbsMean β (hamiltonian L g) (B * timeReflection ax n B) := by
    intro β hβ
    have hpsd :=
      boltzmann_reflection_trace_posSemidef
        (ax := ax) (n := n) hL h4 hg hg'
        (fun _ : Unit => B) (fun _ => hB) hβ
    have hnum :
        0 ≤ (NormedSpace.exp (-(β : ℂ) • hamiltonian L g) *
          (B * timeReflection ax n B)).trace := by
      simpa [Matrix.mulVec, dotProduct] using
        hpsd.2 (Finsupp.single () (1 : ℂ))
    change 0 ≤
      (NormedSpace.exp (-(β : ℂ) • hamiltonian L g) *
        (B * timeReflection ax n B)).trace /
      (NormedSpace.exp (-(β : ℂ) • hamiltonian L g)).trace
    exact div_nonneg hnum
      (le_of_lt (trace_exp_pos (hamiltonian_isHermitian (L := L) g) β))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_gibbsMean (hamiltonian_isHermitian (L := L) g)
      (B * timeReflection ax n B))
    (Filter.eventually_atTop.mpr ⟨0, fun β hβ => hpos β hβ⟩)

/-- The half-system coupling has no diagonal terms. -/
private theorem halfCoupling_diag_zero_for_simplicity
    (h4 : 4 ≤ L) (ax : Bool) (n : ZMod L) (g : ℝ)
    (x : halfTorus ax n) :
    halfCoupling ax n g x x = 0 := by
  letI : Fact (1 < L) := ⟨by omega⟩
  simp [halfCoupling, Prod.ext_iff]

/-- Reversing a displacement preserves the half-system coupling. -/
private theorem halfCoupling_swap_for_simplicity
    (ax : Bool) (n : ZMod L) (g : ℝ)
    (x y : halfTorus ax n) :
    halfCoupling ax n g x y = halfCoupling ax n g y x := by
  let d : Site L :=
    ((y : Site L).1 - (x : Site L).1,
      (y : Site L).2 - (x : Site L).2)
  have hd :
      ((x : Site L).1 - (y : Site L).1,
        (x : Site L).2 - (y : Site L).2) = -d := by
    apply Prod.ext <;> dsimp [d] <;> abel
  have hneg (a b : ZMod L) :
      (-(a, b) : Site L) = (-a, -b) := rfl
  have hneg_eq (w : Site L) : -d = w ↔ d = -w := by
    constructor
    · intro h
      calc
        d = -(-d) := (neg_neg d).symm
        _ = -w := congrArg (fun z : Site L => -z) h
    · intro h
      calc
        -d = -(-w) := congrArg (fun z : Site L => -z) h
        _ = w := neg_neg w
  have hnearest :
      (-d = (1, 0) ∨ -d = (-1, 0) ∨
        -d = (0, 1) ∨ -d = (0, -1)) ↔
      (d = (1, 0) ∨ d = (-1, 0) ∨
        d = (0, 1) ∨ d = (0, -1)) := by
    simp only [hneg_eq]
    simp only [hneg, neg_neg, neg_zero]
    tauto
  have hdiagonal :
      (-d = (1, 1) ∨ -d = (-1, -1) ∨
        -d = (1, -1) ∨ -d = (-1, 1)) ↔
      (d = (1, 1) ∨ d = (-1, -1) ∨
        d = (1, -1) ∨ d = (-1, 1)) := by
    simp only [hneg_eq]
    simp only [hneg, neg_neg, neg_zero]
    tauto
  change
    (if d = (1, 0) ∨ d = (-1, 0) ∨ d = (0, 1) ∨ d = (0, -1) then 1
      else if d = (1, 1) ∨ d = (-1, -1) ∨ d = (1, -1) ∨ d = (-1, 1)
        then g else 0) =
    (if ((x : Site L).1 - (y : Site L).1,
          (x : Site L).2 - (y : Site L).2) = (1, 0) ∨
        ((x : Site L).1 - (y : Site L).1,
          (x : Site L).2 - (y : Site L).2) = (-1, 0) ∨
        ((x : Site L).1 - (y : Site L).1,
          (x : Site L).2 - (y : Site L).2) = (0, 1) ∨
        ((x : Site L).1 - (y : Site L).1,
          (x : Site L).2 - (y : Site L).2) = (0, -1) then 1
      else if
        ((x : Site L).1 - (y : Site L).1,
          (x : Site L).2 - (y : Site L).2) = (1, 1) ∨
        ((x : Site L).1 - (y : Site L).1,
          (x : Site L).2 - (y : Site L).2) = (-1, -1) ∨
        ((x : Site L).1 - (y : Site L).1,
          (x : Site L).2 - (y : Site L).2) = (1, -1) ∨
        ((x : Site L).1 - (y : Site L).1,
          (x : Site L).2 - (y : Site L).2) = (-1, 1) then g else 0)
  simp only [hd, hnearest, hdiagonal]

/-- Each complex squared absolute value has nonnegative real part. -/
private theorem star_mul_re_nonneg_for_simplicity (z : ℂ) :
    0 ≤ (star z * z).re := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

/-- A nonzero complex number has strictly positive squared absolute value. -/
private theorem star_mul_re_pos_for_simplicity
    {z : ℂ} (hz : z ≠ 0) :
    0 < (star z * z).re := by
  have hparts : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra! h
    apply hz
    apply Complex.ext
    · exact h.1
    · exact h.2
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rcases hparts with hr | hi
  · nlinarith [sq_pos_of_ne_zero hr, sq_nonneg z.im]
  · nlinarith [sq_nonneg z.re, sq_pos_of_ne_zero hi]

/-- The usual squared length of a finite complex vector is nonnegative. -/
private theorem dot_self_re_nonneg_for_simplicity
    {ι : Type} [Fintype ι] (v : ι → ℂ) :
    0 ≤ (star v ⬝ᵥ v).re := by
  have hsum : 0 ≤ ∑ i, (star (v i) * v i).re :=
    Finset.sum_nonneg fun i _ => star_mul_re_nonneg_for_simplicity (v i)
  simpa [dotProduct] using hsum

/-- A nonzero finite complex vector has strictly positive squared length. -/
private theorem dot_self_re_pos_for_simplicity
    {ι : Type} [Fintype ι] {v : ι → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ v).re := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have hsum : 0 < ∑ j, (star (v j) * v j).re := by
    apply Finset.sum_pos'
    · intro j _
      exact star_mul_re_nonneg_for_simplicity (v j)
    · exact ⟨i, Finset.mem_univ i, star_mul_re_pos_for_simplicity hi⟩
  simpa [dotProduct] using hsum

/-- The squared Frobenius length of a nonzero matrix is strictly positive. -/
private theorem trace_square_re_pos_for_simplicity
    {ι : Type} [Fintype ι] {C : Matrix ι ι ℂ} (hC : C ≠ 0) :
    0 < (Cᴴ * C).trace.re := by
  classical
  have htrace :
      (Cᴴ * C).trace.re =
        ∑ i, (star (fun j => C j i) ⬝ᵥ (fun j => C j i)).re := by
    simp [Matrix.trace, Matrix.mul_apply, dotProduct]
  rw [htrace]
  apply Finset.sum_pos'
  · intro i _
    exact dot_self_re_nonneg_for_simplicity (fun j => C j i)
  · obtain ⟨i, hi⟩ : ∃ i, (fun j => C j i) ≠ 0 := by
      by_contra! h
      apply hC
      funext j i
      exact congrFun (h i) j
    exact ⟨i, Finset.mem_univ i, dot_self_re_pos_for_simplicity hi⟩

/-- Real scalar multiplication factors out of a vector quadratic form. -/
private theorem dot_real_smul_re_for_simplicity
    {ι : Type} [Fintype ι] (v : ι → ℂ) (a : ℝ) :
    (star v ⬝ᵥ ((a : ℂ) • v)).re = a * (star v ⬝ᵥ v).re := by
  have h :
      star v ⬝ᵥ ((a : ℂ) • v) = (a : ℂ) * (star v ⬝ᵥ v) := by
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  simp [Complex.mul_re]

/-- Real scalar multiplication factors out of a matrix quadratic form. -/
private theorem trace_real_smul_re_for_simplicity
    {ι : Type} [Fintype ι] (C : Matrix ι ι ℂ) (a : ℝ) :
    (Cᴴ * ((a : ℂ) • C)).trace.re = a * (Cᴴ * C).trace.re := by
  rw [Matrix.mul_smul, Matrix.trace_smul]
  change ((a : ℂ) * (Cᴴ * C).trace).re = a * (Cᴴ * C).trace.re
  simp [Complex.mul_re]

/-- The variational principle bounds every real eigenvalue from below. -/
private theorem groundEnergy_le_of_eigenvector_for_simplicity
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {v : ι → ℂ} {e : ℝ}
    (hv : v ≠ 0) (he : H *ᵥ v = (e : ℂ) • v) :
    groundEnergy H ≤ e := by
  have hvar := groundEnergy_le_rayleigh hH v
  rw [he, dot_real_smul_re_for_simplicity] at hvar
  have hpos := dot_self_re_pos_for_simplicity hv
  nlinarith

/-- The coefficient minimum gives simplicity and a positive coefficient ground vector at each mirror. -/
private theorem ground_state_at_reflection
    (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (ax : Bool) (n : ZMod L) :
    Module.finrank ℂ (groundSpace (hamiltonian L g)) = 1 ∧
    ∃ ψ : Conf (Site L) → ℂ,
      ψ ∈ groundSpace (hamiltonian L g) ∧
      (reflectionCoefficient hL ax n ψ).PosDef ∧
      ∀ X : Op (halfTorus ax n), X ≠ 0 →
        0 < (reflectionCoefficient hL ax n ψ * X *
          reflectionCoefficient hL ax n ψ * Xᴴ).trace := by
  classical
  let Φ := reflectionCoefficientEquiv hL ax n
  let J := halfCoupling ax n g
  let K := mirrorCoupling ax n g
  obtain ⟨m, b, level, hb, hl⟩ := exists_layers hL h4 hg hg' ax n
  have hdiag : ∀ x : halfTorus ax n, J x x = 0 := by
    intro x
    exact halfCoupling_diag_zero_for_simplicity h4 ax n g x
  have hsym : ∀ x y : halfTorus ax n, J x y = J y x := by
    intro x y
    exact halfCoupling_swap_for_simplicity ax n g x y
  obtain ⟨e, P, hP, he, hmin, hline, hstrict⟩ :=
    coefficientOp_ground_simplicity hg hg' J hdiag hsym b level hl
  rw [hb] at he hmin hline
  have hΦ (v : Conf (Site L) → ℂ) :
      Φ (hamiltonian L g *ᵥ v) = coefficientOp J K (Φ v) := by
    exact reflectionCoefficient_hamiltonian hL h4 ax n g v
  have hP0 : P ≠ 0 := by
    intro hzero
    have ht := hstrict (1 : Op (halfTorus ax n)) one_ne_zero
    simpa [hzero] using ht
  let ψ : Conf (Site L) → ℂ := Φ.symm P
  have hψimage : Φ ψ = P := Φ.apply_symm_apply P
  have hψ0 : ψ ≠ 0 := by
    intro hzero
    apply hP0
    calc
      P = Φ ψ := hψimage.symm
      _ = 0 := by rw [hzero, map_zero]
  have hψeig :
      hamiltonian L g *ᵥ ψ = (e : ℂ) • ψ := by
    apply Φ.injective
    rw [hΦ, map_smul, hψimage]
    exact he
  have hEupper : groundEnergy (hamiltonian L g) ≤ e :=
    groundEnergy_le_of_eigenvector_for_simplicity
      (hamiltonian_isHermitian (L := L) g) hψ0 hψeig
  obtain ⟨v, hv0, hv⟩ :=
    exists_ground_vector (hamiltonian_isHermitian (L := L) g)
  change hamiltonian L g *ᵥ v =
    (groundEnergy (hamiltonian L g) : ℂ) • v at hv
  have hΦv0 : Φ v ≠ 0 := by
    intro hzero
    apply hv0
    apply Φ.injective
    simpa using hzero
  have hveig :
      coefficientOp J K (Φ v) =
        (groundEnergy (hamiltonian L g) : ℂ) • Φ v := by
    rw [← hΦ v, hv, map_smul]
  have hvar := hmin (Φ v)
  rw [hveig, trace_real_smul_re_for_simplicity] at hvar
  have hnorm := trace_square_re_pos_for_simplicity hΦv0
  have hElower : e ≤ groundEnergy (hamiltonian L g) := by
    nlinarith
  have hE : groundEnergy (hamiltonian L g) = e :=
    le_antisymm hEupper hElower
  have hψmem : ψ ∈ groundSpace (hamiltonian L g) := by
    change hamiltonian L g *ᵥ ψ =
      (groundEnergy (hamiltonian L g) : ℂ) • ψ
    rw [hE]
    exact hψeig
  have hspan :
      groundSpace (hamiltonian L g) =
        Submodule.span ℂ ({ψ} : Set (Conf (Site L) → ℂ)) := by
    apply le_antisymm
    · intro w hw
      change hamiltonian L g *ᵥ w =
        (groundEnergy (hamiltonian L g) : ℂ) • w at hw
      have hweig :
          coefficientOp J K (Φ w) = (e : ℂ) • Φ w := by
        rw [← hΦ w, hw, map_smul, hE]
      obtain ⟨z, hz⟩ := hline (Φ w) hweig
      apply Submodule.mem_span_singleton.mpr
      refine ⟨z, ?_⟩
      apply Φ.injective
      rw [map_smul, hψimage]
      exact hz.symm
    · apply Submodule.span_le.mpr
      intro w hw
      rcases Set.mem_singleton_iff.mp hw with rfl
      exact hψmem
  have h1 : Module.finrank ℂ (groundSpace (hamiltonian L g)) = 1 := by
    rw [hspan]
    exact finrank_span_singleton (K := ℂ) hψ0
  refine ⟨h1, ψ, hψmem, ?_, ?_⟩
  · change (Φ ψ).PosDef
    rw [hψimage]
    exact hP
  · intro X hX
    change 0 < (Φ ψ * X * Φ ψ * Xᴴ).trace
    rw [hψimage]
    exact hstrict X hX

/-- Reflected coefficient matrices preserve the complex inner product in trace form. -/
private theorem reflectionCoefficient_inner_for_simplicity
    (hL : Even L) (ax : Bool) (n : ZMod L)
    (ψ φ : Conf (Site L) → ℂ) :
    ((reflectionCoefficient hL ax n ψ)ᴴ *
      reflectionCoefficient hL ax n φ).trace = star ψ ⬝ᵥ φ := by
  classical
  calc
    ((reflectionCoefficient hL ax n ψ)ᴴ *
        reflectionCoefficient hL ax n φ).trace =
        ∑ t : Conf (halfTorus ax n), ∑ s : Conf (halfTorus ax n),
          star (halfSpinPhase ax n t * ψ (reflectionJoin hL ax n s t)) *
            (halfSpinPhase ax n t * φ (reflectionJoin hL ax n s t)) := by
      simp [Matrix.trace, Matrix.mul_apply, reflectionCoefficient, Complex.star_def]
    _ = ∑ t : Conf (halfTorus ax n), ∑ s : Conf (halfTorus ax n),
          star (ψ (reflectionJoin hL ax n s t)) *
            φ (reflectionJoin hL ax n s t) := by
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro s _
      calc
        star (halfSpinPhase ax n t * ψ (reflectionJoin hL ax n s t)) *
            (halfSpinPhase ax n t * φ (reflectionJoin hL ax n s t)) =
            (star (halfSpinPhase ax n t) * halfSpinPhase ax n t) *
              (star (ψ (reflectionJoin hL ax n s t)) *
                φ (reflectionJoin hL ax n s t)) := by
          simp only [star_mul]
          ring
        _ = _ := by
          rw [halfSpinPhase_star_mul, one_mul]
    _ = ∑ s : Conf (halfTorus ax n), ∑ t : Conf (halfTorus ax n),
          star (ψ (reflectionJoin hL ax n s t)) *
            φ (reflectionJoin hL ax n s t) := by
      rw [Finset.sum_comm]
    _ = star ψ ⬝ᵥ φ := by
      simpa only [dotProduct, Pi.star_apply] using
        (sum_reflectionJoin hL ax n (fun x => star (ψ x) * φ x)).symm

/-- Pairing an operator with a rank-one matrix gives its vector quadratic form. -/
private theorem trace_vecMulVec_mul_for_simplicity
    {ι : Type} [Fintype ι]
    (v : ι → ℂ) (A : Matrix ι ι ℂ) :
    (vecMulVec v (star v) * A).trace = star v ⬝ᵥ (A *ᵥ v) := by
  classical
  change
    (∑ i, ∑ j, (v i * star (v j)) * A j i) =
      ∑ j, star (v j) * (∑ i, A j i * v i)
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A positive coefficient ground vector gives faithful reductions and nonzero reflection pairings. -/
private theorem nondegeneracy_of_positive_reflectionCoefficient
    (hL : Even L) (ax : Bool) (n : ZMod L)
    (h1 : Module.finrank ℂ (groundSpace (hamiltonian L g)) = 1)
    {ψ : Conf (Site L) → ℂ}
    (hψ : ψ ∈ groundSpace (hamiltonian L g))
    (hP : (reflectionCoefficient hL ax n ψ).PosDef)
    (hstrict : ∀ X : Op (halfTorus ax n), X ≠ 0 →
      0 < (reflectionCoefficient hL ax n ψ * X *
        reflectionCoefficient hL ax n ψ * Xᴴ).trace) :
    (reduced (halfTorus ax n) (groundProj (hamiltonian L g))).PosDef ∧
    ∀ B : Op (Site L),
      SupportedOn (halfTorus ax n) B → B ≠ 0 →
      groundMean (hamiltonian L g) (B * timeReflection ax n B) ≠ 0 := by
  classical
  let P : Op (halfTorus ax n) := reflectionCoefficient hL ax n ψ
  have hPH : Pᴴ = P := hP.isHermitian.eq
  have hψ0 : ψ ≠ 0 := by
    intro hz
    have ht := hstrict (1 : Op (halfTorus ax n)) one_ne_zero
    have hcoef0 : reflectionCoefficient hL ax n ψ = 0 := by
      change (reflectionCoefficientEquiv hL ax n) ψ = 0
      rw [hz, map_zero]
    simpa [hcoef0] using ht
  let r : ℝ := (star ψ ⬝ᵥ ψ).re
  have hr : 0 < r := dot_self_re_pos_for_simplicity hψ0
  have hnorm : star ψ ⬝ᵥ ψ = (r : ℂ) := by
    apply Complex.ext
    · rfl
    · change (star ψ ⬝ᵥ ψ).im = 0
      calc
        (star ψ ⬝ᵥ ψ).im =
            ∑ i, (star (ψ i) * ψ i).im := by
          simp [dotProduct]
        _ = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          simp only [Complex.star_def, Complex.mul_im,
            Complex.conj_re, Complex.conj_im]
          ring
  let c : ℝ := (Real.sqrt r)⁻¹
  have hq : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hc : 0 < c := inv_pos.mpr hq
  have hcscale : c * c * r = 1 := by
    calc
      c * c * r = c * c * (Real.sqrt r) ^ 2 := by
        rw [Real.sq_sqrt hr.le]
      _ = 1 := by
        dsimp [c]
        field_simp [ne_of_gt hq] <;> ring
  have hcstar : star (c : ℂ) = (c : ℂ) := by simp
  have hcpos : (0 : ℂ) < (c : ℂ) := by
    exact_mod_cast hc
  have hc0 : (c : ℂ) ≠ 0 := ne_of_gt hcpos
  let η : Conf (Site L) → ℂ := (c : ℂ) • ψ
  have hη : η ∈ groundSpace (hamiltonian L g) :=
    (groundSpace (hamiltonian L g)).smul_mem (c : ℂ) hψ
  have hn : star η ⬝ᵥ η = 1 := by
    change star ((c : ℂ) • ψ) ⬝ᵥ ((c : ℂ) • ψ) = 1
    calc
      star ((c : ℂ) • ψ) ⬝ᵥ ((c : ℂ) • ψ) =
          ((c : ℂ) * (c : ℂ)) * (star ψ ⬝ᵥ ψ) := by
        simp only [dotProduct, Pi.star_apply, Pi.smul_apply,
          smul_eq_mul, star_mul, hcstar]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ((c * c * r : ℝ) : ℂ) := by
        rw [hnorm]
        simp only [Complex.ofReal_mul]
      _ = 1 := by
        rw [hcscale]
        rfl
  have hηcoef :
      reflectionCoefficient hL ax n η = (c : ℂ) • P := by
    exact (reflectionCoefficientEquiv hL ax n).map_smul (c : ℂ) ψ
  have hηP : (reflectionCoefficient hL ax n η).PosDef := by
    rw [hηcoef]
    exact hP.smul hcpos
  have hproj :
      groundProj (hamiltonian L g) = vecMulVec η (star η) :=
    groundProj_eq_vecMulVec
      (hamiltonian_isHermitian (L := L) g) h1 hη hn
  have htrace : (groundProj (hamiltonian L g)).trace = 1 := by
    rw [trace_groundProj (hamiltonian_isHermitian (L := L) g), h1]
    norm_num
  constructor
  · rw [reduced_groundProj_eq_reflectionCoefficient_mul hL ax n h1 hη hn]
    simpa only [hηP.isHermitian.eq] using
      (Matrix.PosDef.conjTranspose_mul_self
        (reflectionCoefficient hL ax n η) hηP.mulVec_injective)
  · intro B hB hB0
    rcases hB with ⟨b, rfl⟩
    have hb : b ≠ 0 := by
      intro hb
      apply hB0
      subst b
      funext x y
      change
        (if ∀ j, j ∉ halfTorus ax n → x j = y j then
          (0 : ℂ) else 0) = 0
      split <;> rfl
    have hnum : (P * b * P * bᴴ).trace ≠ 0 :=
      ne_of_gt (hstrict b hb)
    have hpair :
        (vecMulVec η (star η) *
          (extend (halfTorus ax n) b *
            timeReflection ax n (extend (halfTorus ax n) b))).trace =
          ((c : ℂ) * (c : ℂ)) * (P * b * P * bᴴ).trace := by
      rw [trace_vecMulVec_mul_for_simplicity,
        ← reflectionCoefficient_inner_for_simplicity hL ax n η,
        reflectionCoefficient_extend_mul_timeReflection_extend]
      simp only [hηcoef, Matrix.conjTranspose_smul, hcstar, hPH,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.trace_smul, smul_eq_mul, mul_assoc]
    change
      (groundProj (hamiltonian L g) *
        (extend (halfTorus ax n) b *
          timeReflection ax n (extend (halfTorus ax n) b))).trace /
        (groundProj (hamiltonian L g)).trace ≠ 0
    rw [htrace, div_one, hproj, hpair]
    exact mul_ne_zero (mul_ne_zero hc0 hc0) hnum

/-- Simplicity, faithful half-torus reductions, and nonvanishing reflection pairings. -/
private theorem ground_state_reflection_nondegeneracy
    (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) :
    Module.finrank ℂ (groundSpace (hamiltonian L g)) = 1 ∧
    (∀ (ax : Bool) (n : ZMod L),
      (reduced (halfTorus ax n) (groundProj (hamiltonian L g))).PosDef) ∧
    (∀ (ax : Bool) (n : ZMod L) (B : Op (Site L)),
      SupportedOn (halfTorus ax n) B → B ≠ 0 →
      groundMean (hamiltonian L g) (B * timeReflection ax n B) ≠ 0) := by
  obtain ⟨h1, _⟩ :=
    ground_state_at_reflection hL h4 hg hg' false (0 : ZMod L)
  have hhalves :
      ∀ (ax : Bool) (n : ZMod L),
        (reduced (halfTorus ax n) (groundProj (hamiltonian L g))).PosDef ∧
        ∀ B : Op (Site L),
          SupportedOn (halfTorus ax n) B → B ≠ 0 →
          groundMean (hamiltonian L g) (B * timeReflection ax n B) ≠ 0 := by
    intro ax n
    obtain ⟨_, ψ, hψ, hP, hstrict⟩ :=
      ground_state_at_reflection hL h4 hg hg' ax n
    exact nondegeneracy_of_positive_reflectionCoefficient
      hL ax n h1 hψ hP hstrict
  exact ⟨h1, fun ax n => (hhalves ax n).1,
    fun ax n B => (hhalves ax n).2 B⟩

/-- Simplicity, full-rank half-torus reductions, and strict reflection positivity. -/
private theorem ground_state_reflection_core
    (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) :
    Module.finrank ℂ (groundSpace (hamiltonian L g)) = 1 ∧
    (∀ (ax : Bool) (n : ZMod L),
      (reduced (halfTorus ax n) (groundProj (hamiltonian L g))).PosDef) ∧
    (∀ (ax : Bool) (n : ZMod L) (B : Op (Site L)),
      SupportedOn (halfTorus ax n) B → B ≠ 0 →
      0 < groundMean (hamiltonian L g) (B * timeReflection ax n B)) := by
  obtain ⟨hunique, hfull, hnonzero⟩ :=
    ground_state_reflection_nondegeneracy hL h4 hg hg'
  refine ⟨hunique, hfull, ?_⟩
  intro ax n B hB hB0
  have hnonneg :=
    groundMean_mul_timeReflection_nonneg hL h4 hg hg' hB
  exact lt_of_le_of_ne hnonneg (by
    simpa only [ne_eq, eq_comm] using hnonzero ax n B hB hB0)

/-- The proof of `theorem_1_1_unique_ground_state`, see `MainTheorems.lean`. -/
theorem theorem_1_1_unique_ground_state_proof (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) :
    Module.finrank ℂ (groundSpace (hamiltonian L g)) = 1 ∧
    (∀ ψ ∈ groundSpace (hamiltonian L g), ∀ a : Fin 3, totalSpin a *ᵥ ψ = 0) ∧
    (∀ (ax : Bool) (n : ZMod L), (reduced (halfTorus ax n) (groundProj (hamiltonian L g))).PosDef) ∧
    (∀ (ax : Bool) (n : ZMod L) (B : Op (Site L)), SupportedOn (halfTorus ax n) B → B ≠ 0 →
      0 < groundMean (hamiltonian L g) (B * timeReflection ax n B)) := by
  obtain ⟨hunique, hfull, hstrict⟩ :=
    ground_state_reflection_core hL h4 hg hg'
  exact ⟨hunique, singlet_of_groundSpace_finrank_one hunique, hfull, hstrict⟩

end J1J2NeelLRO
