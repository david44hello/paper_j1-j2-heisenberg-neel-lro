-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Spin.Crossing
public import J1J2NeelLRO.Spin.Ground
public import J1J2NeelLRO.Spin.PauliSimplicity
import all J1J2NeelLRO.Spin.PauliSimplicity

/-!
# Coefficient matrices of a state at a mirror, Section 2.3
-/

@[expose] public section

open Matrix Finset Complex Filter
open scoped ComplexOrder

namespace J1J2NeelLRO

variable {L : ℕ} [NeZero L] {g : ℝ}

/-- Join two half-torus configurations, reflecting and turning over the second one. -/
def reflectionJoin
    (hL : Even L) (ax : Bool) (n : ZMod L)
    (s t : Conf (halfTorus ax n)) : Conf (Site L) :=
  fun i =>
    if hi : i ∈ halfTorus ax n then s ⟨i, hi⟩
    else !t ⟨mirror ax n i,
      (mirror_mem_iff (ax := ax) (n := n) hL i).mpr hi⟩

/-- Restricting a joined configuration to the first half recovers its first argument. -/
theorem reflectionJoin_left
    (hL : Even L) (ax : Bool) (n : ZMod L)
    (s t : Conf (halfTorus ax n)) (i : halfTorus ax n) :
    reflectionJoin hL ax n s t i = s i := by
  simp [reflectionJoin, i.property]

/-- Reflecting and turning over the second half recovers the second argument. -/
theorem reflectionJoin_right
    (hL : Even L) (ax : Bool) (n : ZMod L)
    (s t : Conf (halfTorus ax n)) (i : halfTorus ax n) :
    !(reflectionJoin hL ax n s t (mirror ax n i)) = t i := by
  have hi : mirror ax n (i : Site L) ∉ halfTorus ax n := by
    intro h
    exact ((mirror_mem_iff (ax := ax) (n := n) hL (i : Site L)).mp h)
      i.property
  simp [reflectionJoin, hi, mirror_mirror]

/-- The value on a reflected site is the overturned second half configuration. -/
theorem reflectionJoin_mirror
    (hL : Even L) (ax : Bool) (n : ZMod L)
    (s t : Conf (halfTorus ax n)) (i : halfTorus ax n) :
    reflectionJoin hL ax n s t (mirror ax n i) = !(t i) := by
  have hi : mirror ax n (i : Site L) ∉ halfTorus ax n := by
    intro h
    exact ((mirror_mem_iff (ax := ax) (n := n) hL (i : Site L)).mp h)
      i.property
  simp [reflectionJoin, hi, mirror_mirror]

/-- Every configuration is recovered from its two reflected half-torus restrictions. -/
theorem reflectionJoin_recover
    (hL : Even L) (ax : Bool) (n : ZMod L)
    (x : Conf (Site L)) :
    reflectionJoin hL ax n
      (fun i => x i) (fun i => !x (mirror ax n i)) = x := by
  funext i
  dsimp only [reflectionJoin]
  split_ifs with hi
  · rfl
  · simp only [mirror_mirror, Bool.not_not]

/-- The reflected join identifies full configurations with pairs of half configurations. -/
def reflectionConfigurationEquiv
    (hL : Even L) (ax : Bool) (n : ZMod L) :
    (Conf (halfTorus ax n) × Conf (halfTorus ax n)) ≃ Conf (Site L) where
  toFun p := reflectionJoin hL ax n p.1 p.2
  invFun x := ((fun i => x i), (fun i => !x (mirror ax n i)))
  left_inv p := by
    rcases p with ⟨s, t⟩
    apply Prod.ext
    · funext i
      exact reflectionJoin_left hL ax n s t i
    · funext i
      have hi := reflectionJoin_right hL ax n s t i
      change (!(reflectionJoin hL ax n s t (mirror ax n i))) = t i
      cases hv : reflectionJoin hL ax n s t (mirror ax n i) <;>
        cases hw : t i <;> simp_all
  right_inv x := by
    exact reflectionJoin_recover hL ax n x

/-- A sum over full configurations can be reindexed by the two reflected halves. -/
theorem sum_reflectionJoin
    (hL : Even L) (ax : Bool) (n : ZMod L)
    (f : Conf (Site L) → ℂ) :
    (∑ x : Conf (Site L), f x) =
      ∑ s : Conf (halfTorus ax n), ∑ t : Conf (halfTorus ax n),
        f (reflectionJoin hL ax n s t) := by
  classical
  let e := reflectionConfigurationEquiv hL ax n
  calc
    (∑ x : Conf (Site L), f x) =
        ∑ p : Conf (halfTorus ax n) × Conf (halfTorus ax n), f (e p) := by
      exact (Equiv.sum_comp e f).symm
    _ = ∑ s : Conf (halfTorus ax n), ∑ t : Conf (halfTorus ax n),
        f (reflectionJoin hL ax n s t) := by
      rw [Fintype.sum_prod_type]
      rfl

/-- An extended operator leaves the second reflected half configuration unchanged. -/
theorem extend_reflectionJoin
    (hL : Even L) (ax : Bool) (n : ZMod L)
    (b : Op (halfTorus ax n))
    (s t u v : Conf (halfTorus ax n)) :
    extend (halfTorus ax n) b
        (reflectionJoin hL ax n s t) (reflectionJoin hL ax n u v) =
      if t = v then b s u else 0 := by
  classical
  have hout :
      (∀ j : Site L, j ∉ halfTorus ax n →
        reflectionJoin hL ax n s t j = reflectionJoin hL ax n u v j) ↔
        t = v := by
    constructor
    · intro h
      funext i
      have hi : mirror ax n (i : Site L) ∉ halfTorus ax n := by
        intro hm
        exact ((mirror_mem_iff (ax := ax) (n := n) hL (i : Site L)).mp hm)
          i.property
      have hij := congrArg Bool.not (h (mirror ax n i) hi)
      simpa [reflectionJoin, hi, mirror_mirror] using hij
    · rintro rfl j hj
      simp [reflectionJoin, hj]
  have hs :
      (fun i : halfTorus ax n => reflectionJoin hL ax n s t i) = s := by
    funext i
    exact reflectionJoin_left hL ax n s t i
  have hu :
      (fun i : halfTorus ax n => reflectionJoin hL ax n u v i) = u := by
    funext i
    exact reflectionJoin_left hL ax n u v i
  change
    (if ∀ j : Site L, j ∉ halfTorus ax n →
        reflectionJoin hL ax n s t j = reflectionJoin hL ax n u v j then
      b (fun i => reflectionJoin hL ax n s t i)
        (fun i => reflectionJoin hL ax n u v i)
    else 0) = if t = v then b s u else 0
  by_cases htv : t = v
  · have hleft :
        ∀ j : Site L, j ∉ halfTorus ax n →
          reflectionJoin hL ax n s t j = reflectionJoin hL ax n u v j :=
      hout.mpr htv
    simp only [if_pos hleft, if_pos htv, hs, hu]
  · have hleft :
        ¬ (∀ j : Site L, j ∉ halfTorus ax n →
          reflectionJoin hL ax n s t j = reflectionJoin hL ax n u v j) := by
      intro h
      exact htv (hout.mp h)
    simp only [if_neg hleft, if_neg htv]

/-- Reflection and spin reversal identify half configurations with complementary configurations. -/
def reflectedComplementConfigurationEquiv
    (hL : Even L) (ax : Bool) (n : ZMod L) :
    Conf (halfTorus ax n) ≃ Conf ((halfTorus ax n)ᶜ : Set (Site L)) where
  toFun t i :=
    !t ⟨mirror ax n i,
      (mirror_mem_iff (ax := ax) (n := n) hL (i : Site L)).mpr i.property⟩
  invFun e i :=
    !e ⟨mirror ax n i, by
      intro hm
      exact ((mirror_mem_iff (ax := ax) (n := n) hL (i : Site L)).mp hm)
        i.property⟩
  left_inv t := by
    funext i
    simp only [mirror_mirror, Bool.not_not]
  right_inv e := by
    funext i
    simp only [mirror_mirror, Bool.not_not]

/-- The reflected join is the ordinary join after reindexing the complement. -/
theorem join_reflectedComplementConfigurationEquiv
    (hL : Even L) (ax : Bool) (n : ZMod L)
    (s t : Conf (halfTorus ax n)) :
    join (halfTorus ax n) s (reflectedComplementConfigurationEquiv hL ax n t) =
      reflectionJoin hL ax n s t := by
  rfl

/-- The time-reversal sign of a configuration on one half of the torus. -/
noncomputable def halfSpinPhase
    (ax : Bool) (n : ZMod L) (t : Conf (halfTorus ax n)) : ℂ :=
  ∏ i : halfTorus ax n, if t i then 1 else -1

/-- A time-reversal sign never vanishes. -/
theorem halfSpinPhase_ne_zero
    (ax : Bool) (n : ZMod L) (t : Conf (halfTorus ax n)) :
    halfSpinPhase ax n t ≠ 0 := by
  classical
  unfold halfSpinPhase
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  split <;> norm_num

/-- The time-reversal phase has squared absolute value one. -/
theorem halfSpinPhase_star_mul
    (ax : Bool) (n : ZMod L) (t : Conf (halfTorus ax n)) :
    star (halfSpinPhase ax n t) * halfSpinPhase ax n t = 1 := by
  classical
  have hprod (S : Finset (halfTorus ax n)) :
      star (∏ i ∈ S, (if t i then (1 : ℂ) else -1)) *
        (∏ i ∈ S, (if t i then (1 : ℂ) else -1)) = 1 := by
    induction S using Finset.induction_on with
    | empty =>
        simp
    | @insert i S hi ih =>
        cases ht : t i <;>
          simpa [Finset.prod_insert hi, ht, star_mul] using ih
  simpa only [halfSpinPhase] using hprod Finset.univ

/-- The time-reversal phase is its own multiplicative inverse. -/
theorem halfSpinPhase_mul_self
    (ax : Bool) (n : ZMod L) (t : Conf (halfTorus ax n)) :
    halfSpinPhase ax n t * halfSpinPhase ax n t = 1 := by
  classical
  unfold halfSpinPhase
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i hi
  cases ht : t i <;> norm_num [ht]

/-- The coefficient matrix in the reflected, time-reversed tensor-product basis. -/
noncomputable def reflectionCoefficient
    (hL : Even L) (ax : Bool) (n : ZMod L)
    (ψ : Conf (Site L) → ℂ) : Op (halfTorus ax n) :=
  fun s t => halfSpinPhase ax n t * ψ (reflectionJoin hL ax n s t)

/-- The reflected coefficient representation is a complex-linear equivalence. -/
noncomputable def reflectionCoefficientEquiv
    (hL : Even L) (ax : Bool) (n : ZMod L) :
    (Conf (Site L) → ℂ) ≃ₗ[ℂ] Op (halfTorus ax n) where
  toFun := reflectionCoefficient hL ax n
  invFun C x :=
    (halfSpinPhase ax n (fun i => !x (mirror ax n i)))⁻¹ *
      C (fun i => x i) (fun i => !x (mirror ax n i))
  left_inv ψ := by
    funext x
    change
      (halfSpinPhase ax n (fun i => !x (mirror ax n i)))⁻¹ *
        (halfSpinPhase ax n (fun i => !x (mirror ax n i)) *
          ψ (reflectionJoin hL ax n
            (fun i => x i) (fun i => !x (mirror ax n i)))) = ψ x
    rw [reflectionJoin_recover hL ax n x]
    rw [← mul_assoc,
      inv_mul_cancel₀ (halfSpinPhase_ne_zero ax n _), one_mul]
  right_inv C := by
    funext s t
    let x : Conf (Site L) := reflectionJoin hL ax n s t
    have hs : (fun i : halfTorus ax n => x i) = s := by
      funext i
      exact reflectionJoin_left hL ax n s t i
    have ht :
        (fun i : halfTorus ax n => !x (mirror ax n i)) = t := by
      funext i
      have hi := reflectionJoin_right hL ax n s t i
      change (!(reflectionJoin hL ax n s t (mirror ax n i))) = t i
      cases hv : reflectionJoin hL ax n s t (mirror ax n i) <;>
        cases hw : t i <;> simp_all
    change
      halfSpinPhase ax n t *
        ((halfSpinPhase ax n (fun i => !x (mirror ax n i)))⁻¹ *
          C (fun i => x i) (fun i => !x (mirror ax n i))) = C s t
    rw [hs, ht]
    rw [← mul_assoc,
      mul_inv_cancel₀ (halfSpinPhase_ne_zero ax n t), one_mul]
  map_add' ψ φ := by
    funext s t
    change
      halfSpinPhase ax n t *
          (ψ (reflectionJoin hL ax n s t) +
            φ (reflectionJoin hL ax n s t)) =
        halfSpinPhase ax n t * ψ (reflectionJoin hL ax n s t) +
          halfSpinPhase ax n t * φ (reflectionJoin hL ax n s t)
    exact mul_add _ _ _
  map_smul' c ψ := by
    funext s t
    change
      halfSpinPhase ax n t * (c * ψ (reflectionJoin hL ax n s t)) =
        c * (halfSpinPhase ax n t * ψ (reflectionJoin hL ax n s t))
    exact mul_left_comm _ _ _

/-- An operator on the first half acts on coefficient matrices by left multiplication. -/
theorem reflectionCoefficient_extend
    (hL : Even L) (ax : Bool) (n : ZMod L)
    (b : Op (halfTorus ax n)) (ψ : Conf (Site L) → ℂ) :
    reflectionCoefficient hL ax n (extend (halfTorus ax n) b *ᵥ ψ) =
      b * reflectionCoefficient hL ax n ψ := by
  classical
  funext s t
  change
    halfSpinPhase ax n t *
        (∑ x : Conf (Site L),
          extend (halfTorus ax n) b (reflectionJoin hL ax n s t) x * ψ x) =
      ∑ u : Conf (halfTorus ax n),
        b s u * (halfSpinPhase ax n t * ψ (reflectionJoin hL ax n u t))
  rw [sum_reflectionJoin hL ax n
    (fun x => extend (halfTorus ax n) b (reflectionJoin hL ax n s t) x * ψ x)]
  simp_rw [extend_reflectionJoin]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  ring

/-- The two copies of the half torus parametrize all sites, with the second copy reflected. -/
def reflectionSiteEquiv
    (hL : Even L) (ax : Bool) (n : ZMod L) :
    (halfTorus ax n ⊕ halfTorus ax n) ≃ Site L where
  toFun := Sum.elim (fun i => (i : Site L)) (fun i => mirror ax n i)
  invFun i :=
    if hi : i ∈ halfTorus ax n then Sum.inl ⟨i, hi⟩
    else Sum.inr ⟨mirror ax n i,
      (mirror_mem_iff (ax := ax) (n := n) hL i).mpr hi⟩
  left_inv i := by
    cases i with
    | inl i =>
        simp [i.property]
    | inr i =>
        have hi : mirror ax n (i : Site L) ∉ halfTorus ax n := by
          intro hm
          exact ((mirror_mem_iff (ax := ax) (n := n) hL (i : Site L)).mp hm)
            i.property
        simp [hi, mirror_mirror]
  right_inv i := by
    by_cases hi : i ∈ halfTorus ax n
    · simp [hi]
    · simp [hi, mirror_mirror]

/-- Reflection and overturning exchange the two arguments of a reflected join. -/
theorem reflectionJoin_turn
    (hL : Even L) (ax : Bool) (n : ZMod L)
    (s t : Conf (halfTorus ax n)) :
    (fun i => !(reflectionJoin hL ax n s t (mirror ax n i))) =
      reflectionJoin hL ax n t s := by
  funext i
  by_cases hi : i ∈ halfTorus ax n
  · have hm :
        reflectionJoin hL ax n s t (mirror ax n i) =
          !(t ⟨i, hi⟩) :=
      reflectionJoin_mirror hL ax n s t ⟨i, hi⟩
    rw [hm, Bool.not_not]
    exact (reflectionJoin_left hL ax n t s ⟨i, hi⟩).symm
  · have hm : mirror ax n i ∈ halfTorus ax n :=
      (mirror_mem_iff (ax := ax) (n := n) hL i).mpr hi
    simp [reflectionJoin, hi, hm]

/-- Equal first halves cancel in the product of two full time-reversal phases. -/
theorem reflectionJoin_phase_pair
    (hL : Even L) (ax : Bool) (n : ZMod L)
    (s t v : Conf (halfTorus ax n)) :
    (∏ i : Site L, if reflectionJoin hL ax n s t i then (1 : ℂ) else -1) *
        (∏ i : Site L, if reflectionJoin hL ax n s v i then (1 : ℂ) else -1) =
      halfSpinPhase ax n t * halfSpinPhase ax n v := by
  classical
  let f : Site L → ℂ := fun i =>
    (if reflectionJoin hL ax n s t i then 1 else -1) *
      (if reflectionJoin hL ax n s v i then 1 else -1)
  calc
    _ = ∏ i : Site L, f i := by
      dsimp only [f]
      rw [Finset.prod_mul_distrib]
    _ = ∏ i : halfTorus ax n ⊕ halfTorus ax n,
        f (reflectionSiteEquiv hL ax n i) :=
      (Equiv.prod_comp (reflectionSiteEquiv hL ax n) f).symm
    _ = (∏ i : halfTorus ax n, f i) *
        (∏ i : halfTorus ax n, f (mirror ax n i)) := by
      rw [Fintype.prod_sum_type]
      rfl
    _ = 1 * (halfSpinPhase ax n t * halfSpinPhase ax n v) := by
      congr 1
      · apply Finset.prod_eq_one
        intro i hi
        simp only [f, reflectionJoin_left]
        cases hs : s i <;> norm_num [hs]
      · unfold halfSpinPhase
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i hi
        simp only [f, reflectionJoin_mirror]
        cases ht : t i <;> cases hv : v i <;> norm_num [ht, hv]
    _ = _ := one_mul _

/-- A reflected extended operator acts only on the second reflected half. -/
theorem timeReflection_extend_reflectionJoin
    (hL : Even L) (ax : Bool) (n : ZMod L)
    (b : Op (halfTorus ax n))
    (s t u v : Conf (halfTorus ax n)) :
    timeReflection ax n (extend (halfTorus ax n) b)
        (reflectionJoin hL ax n s t) (reflectionJoin hL ax n u v) =
      if s = u then
        halfSpinPhase ax n t * halfSpinPhase ax n v * star (b t v)
      else 0 := by
  classical
  unfold timeReflection
  rw [reflectionJoin_turn, reflectionJoin_turn, extend_reflectionJoin]
  by_cases hsu : s = u
  · subst u
    simp only [if_pos rfl]
    rw [reflectionJoin_phase_pair]
    rfl
  · simp [hsu]

/-- A reflected operator acts on coefficient matrices by right multiplication by its adjoint. -/
theorem reflectionCoefficient_timeReflection_extend
    (hL : Even L) (ax : Bool) (n : ZMod L)
    (b : Op (halfTorus ax n)) (ψ : Conf (Site L) → ℂ) :
    reflectionCoefficient hL ax n
        (timeReflection ax n (extend (halfTorus ax n) b) *ᵥ ψ) =
      reflectionCoefficient hL ax n ψ * bᴴ := by
  classical
  funext s t
  change
    halfSpinPhase ax n t *
        (∑ x : Conf (Site L),
          timeReflection ax n (extend (halfTorus ax n) b)
            (reflectionJoin hL ax n s t) x * ψ x) =
      ∑ v : Conf (halfTorus ax n),
        (halfSpinPhase ax n v * ψ (reflectionJoin hL ax n s v)) *
          star (b t v)
  rw [sum_reflectionJoin hL ax n
    (fun x => timeReflection ax n (extend (halfTorus ax n) b)
      (reflectionJoin hL ax n s t) x * ψ x)]
  simp_rw [timeReflection_extend_reflectionJoin]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  calc
    halfSpinPhase ax n t *
        ((halfSpinPhase ax n t * halfSpinPhase ax n v * star (b t v)) *
          ψ (reflectionJoin hL ax n s v)) =
        (halfSpinPhase ax n t * halfSpinPhase ax n t) *
          ((halfSpinPhase ax n v * ψ (reflectionJoin hL ax n s v)) *
            star (b t v)) := by
      ring
    _ = _ := by
      rw [halfSpinPhase_mul_self, one_mul]

/-- Products of an extended operator and a reflected operator act by two-sided multiplication. -/
theorem reflectionCoefficient_extend_mul_timeReflection_extend
    (hL : Even L) (ax : Bool) (n : ZMod L)
    (b c : Op (halfTorus ax n)) (ψ : Conf (Site L) → ℂ) :
    reflectionCoefficient hL ax n
        ((extend (halfTorus ax n) b *
          timeReflection ax n (extend (halfTorus ax n) c)) *ᵥ ψ) =
      b * reflectionCoefficient hL ax n ψ * cᴴ := by
  calc
    _ = reflectionCoefficient hL ax n
        (extend (halfTorus ax n) b *ᵥ
          (timeReflection ax n (extend (halfTorus ax n) c) *ᵥ ψ)) := by
      simp only [Matrix.mulVec_mulVec]
    _ = b * (reflectionCoefficient hL ax n ψ * cᴴ) := by
      rw [reflectionCoefficient_extend, reflectionCoefficient_timeReflection_extend]
    _ = _ := by
      rw [Matrix.mul_assoc]

/-- The reduced matrix of a pure state is the Gram matrix of its reflected coefficients. -/
theorem reduced_vecMulVec_eq_reflectionCoefficient_mul
    (hL : Even L) (ax : Bool) (n : ZMod L)
    (ψ : Conf (Site L) → ℂ) :
    reduced (halfTorus ax n) (vecMulVec ψ (star ψ)) =
      reflectionCoefficient hL ax n ψ *
        (reflectionCoefficient hL ax n ψ)ᴴ := by
  classical
  funext s u
  change
    (∑ e : Conf ((halfTorus ax n)ᶜ : Set (Site L)),
      ψ (join (halfTorus ax n) s e) *
        star (ψ (join (halfTorus ax n) u e))) =
      ∑ t : Conf (halfTorus ax n),
        (halfSpinPhase ax n t * ψ (reflectionJoin hL ax n s t)) *
          star (halfSpinPhase ax n t * ψ (reflectionJoin hL ax n u t))
  calc
    _ = ∑ t : Conf (halfTorus ax n),
        ψ (join (halfTorus ax n) s
          (reflectedComplementConfigurationEquiv hL ax n t)) *
        star (ψ (join (halfTorus ax n) u
          (reflectedComplementConfigurationEquiv hL ax n t))) := by
      exact (Equiv.sum_comp
        (reflectedComplementConfigurationEquiv hL ax n)
        (fun e : Conf ((halfTorus ax n)ᶜ : Set (Site L)) =>
          ψ (join (halfTorus ax n) s e) *
            star (ψ (join (halfTorus ax n) u e)))).symm
    _ = ∑ t : Conf (halfTorus ax n),
        ψ (reflectionJoin hL ax n s t) *
          star (ψ (reflectionJoin hL ax n u t)) := by
      simp_rw [join_reflectedComplementConfigurationEquiv]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t ht
      have hp := halfSpinPhase_star_mul ax n t
      calc
        ψ (reflectionJoin hL ax n s t) *
            star (ψ (reflectionJoin hL ax n u t)) =
            (star (halfSpinPhase ax n t) * halfSpinPhase ax n t) *
              (ψ (reflectionJoin hL ax n s t) *
                star (ψ (reflectionJoin hL ax n u t))) := by
          rw [hp, one_mul]
        _ = _ := by
          simp only [star_mul]
          ring

/-- A simple ground projection has the same coefficient Gram formula as its normalized vector. -/
theorem reduced_groundProj_eq_reflectionCoefficient_mul
    (hL : Even L) (ax : Bool) (n : ZMod L)
    (h1 : Module.finrank ℂ (groundSpace (hamiltonian L g)) = 1)
    {ψ : Conf (Site L) → ℂ}
    (hψ : ψ ∈ groundSpace (hamiltonian L g))
    (hn : star ψ ⬝ᵥ ψ = 1) :
    reduced (halfTorus ax n) (groundProj (hamiltonian L g)) =
      reflectionCoefficient hL ax n ψ *
        (reflectionCoefficient hL ax n ψ)ᴴ := by
  rw [groundProj_eq_vecMulVec (hamiltonian_isHermitian (L := L) g) h1 hψ hn]
  exact reduced_vecMulVec_eq_reflectionCoefficient_mul hL ax n ψ

/-- The coupling inside of one half of the torus: `1` for nearest neighbors, `g` for diagonal neighbors. -/
noncomputable def halfCoupling (ax : Bool) (n : ZMod L) (g : ℝ) (x y : halfTorus ax n) : ℝ :=
  let d : Site L := ((y : Site L).1 - (x : Site L).1, (y : Site L).2 - (x : Site L).2)
  if d = (1, 0) ∨ d = (-1, 0) ∨ d = (0, 1) ∨ d = (0, -1) then 1
  else if d = (1, 1) ∨ d = (-1, -1) ∨ d = (1, -1) ∨ d = (-1, 1) then g else 0

/-- The coupling through the two mirrors: `x` couples to the mirror image of `y`. -/
noncomputable def mirrorCoupling (ax : Bool) (n : ZMod L) (g : ℝ) (x y : halfTorus ax n) : ℝ :=
  let z := mirror ax n (y : Site L)
  let d : Site L := (z.1 - (x : Site L).1, z.2 - (x : Site L).2)
  if d = (1, 0) ∨ d = (-1, 0) ∨ d = (0, 1) ∨ d = (0, -1) then 1
  else if d = (1, 1) ∨ d = (-1, -1) ∨ d = (1, -1) ∨ d = (-1, 1) then g else 0

private theorem zmod_one_ne_zero (h4 : 4 ≤ L) : (1 : ZMod L) ≠ 0 := by
  intro h
  have h1 : ((1 : ℕ) : ZMod L) = 0 := by
    rw [Nat.cast_one]
    exact h
  have hv := congrArg ZMod.val h1
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private theorem zmod_neg_one_ne_zero (h4 : 4 ≤ L) : (-1 : ZMod L) ≠ 0 := by
  intro h
  exact zmod_one_ne_zero h4 (neg_eq_zero.mp h)

private theorem zmod_one_ne_neg_one (h4 : 4 ≤ L) : (1 : ZMod L) ≠ -1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod L) = 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.cast_add, Nat.cast_one]
    exact add_eq_zero_iff_eq_neg.mpr h
  have hv := congrArg ZMod.val h2
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private theorem zmod_neg_one_eq_sub_one (h4 : 4 ≤ L) :
    (-1 : ZMod L) = ((L - 1 : ℕ) : ZMod L) := by
  have hsum : ((L - 1 : ℕ) : ZMod L) + ((1 : ℕ) : ZMod L) = 0 := by
    rw [← Nat.cast_add, show L - 1 + 1 = L by omega, ZMod.natCast_self]
  have hsum' : ((L - 1 : ℕ) : ZMod L) + 1 = 0 := by
    simpa using hsum
  exact (eq_neg_of_add_eq_zero_left hsum').symm

/-- Coupling weight as a function of the lattice displacement. -/
private noncomputable def couplingOfDiff (g : ℝ) (d : Site L) : ℝ :=
  if d = (1, 0) ∨ d = (-1, 0) ∨ d = (0, 1) ∨ d = (0, -1) then 1
  else if d = (1, 1) ∨ d = (-1, -1) ∨ d = (1, -1) ∨ d = (-1, 1) then g else 0

/-- Full torus coupling weight between two sites. -/
private noncomputable def fullCoupling (g : ℝ) (i j : Site L) : ℝ :=
  couplingOfDiff g (j.1 - i.1, j.2 - i.2)

private theorem couplingOfDiff_neg_fst (g : ℝ) (a b : ZMod L) :
    couplingOfDiff g (-a, b) = couplingOfDiff g (a, b) := by
  unfold couplingOfDiff
  have h1 :
      ((-a, b) = ((1 : ZMod L), (0 : ZMod L)) ∨ (-a, b) = (-1, 0) ∨
        (-a, b) = (0, 1) ∨ (-a, b) = (0, -1)) ↔
      ((a, b) = ((1 : ZMod L), (0 : ZMod L)) ∨ (a, b) = (-1, 0) ∨
        (a, b) = (0, 1) ∨ (a, b) = (0, -1)) := by
    simp only [Prod.mk.injEq]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · right; left; exact ⟨by rw [← neg_neg a, h1], h2⟩
    · left; exact ⟨by rw [← neg_neg a, h1, neg_neg], h2⟩
    · right; right; left; exact ⟨neg_eq_zero.mp h1, h2⟩
    · right; right; right; exact ⟨neg_eq_zero.mp h1, h2⟩
    · right; left; exact ⟨by rw [h1], h2⟩
    · left; exact ⟨by rw [h1, neg_neg], h2⟩
    · right; right; left; exact ⟨by rw [h1, neg_zero], h2⟩
    · right; right; right; exact ⟨by rw [h1, neg_zero], h2⟩
  have h2 :
      ((-a, b) = ((1 : ZMod L), (1 : ZMod L)) ∨ (-a, b) = (-1, -1) ∨
        (-a, b) = (1, -1) ∨ (-a, b) = (-1, 1)) ↔
      ((a, b) = ((1 : ZMod L), (1 : ZMod L)) ∨ (a, b) = (-1, -1) ∨
        (a, b) = (1, -1) ∨ (a, b) = (-1, 1)) := by
    simp only [Prod.mk.injEq]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · right; right; right; exact ⟨by rw [← neg_neg a, h1], h2⟩
    · right; right; left; exact ⟨by rw [← neg_neg a, h1, neg_neg], h2⟩
    · right; left; exact ⟨by rw [← neg_neg a, h1], h2⟩
    · left; exact ⟨by rw [← neg_neg a, h1, neg_neg], h2⟩
    · right; right; right; exact ⟨by rw [h1], h2⟩
    · right; right; left; exact ⟨by rw [h1, neg_neg], h2⟩
    · right; left; exact ⟨by rw [h1], h2⟩
    · left; exact ⟨by rw [h1, neg_neg], h2⟩
  simp only [h1, h2]

private theorem couplingOfDiff_neg_snd (g : ℝ) (a b : ZMod L) :
    couplingOfDiff g (a, -b) = couplingOfDiff g (a, b) := by
  unfold couplingOfDiff
  have h1 :
      ((a, -b) = ((1 : ZMod L), (0 : ZMod L)) ∨ (a, -b) = (-1, 0) ∨
        (a, -b) = (0, 1) ∨ (a, -b) = (0, -1)) ↔
      ((a, b) = ((1 : ZMod L), (0 : ZMod L)) ∨ (a, b) = (-1, 0) ∨
        (a, b) = (0, 1) ∨ (a, b) = (0, -1)) := by
    simp only [Prod.mk.injEq]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; exact ⟨h1, neg_eq_zero.mp h2⟩
    · right; left; exact ⟨h1, neg_eq_zero.mp h2⟩
    · right; right; right; exact ⟨h1, by rw [← neg_neg b, h2]⟩
    · right; right; left; exact ⟨h1, by rw [← neg_neg b, h2, neg_neg]⟩
    · left; exact ⟨h1, by rw [h2, neg_zero]⟩
    · right; left; exact ⟨h1, by rw [h2, neg_zero]⟩
    · right; right; right; exact ⟨h1, by rw [h2]⟩
    · right; right; left; exact ⟨h1, by rw [h2, neg_neg]⟩
  have h2 :
      ((a, -b) = ((1 : ZMod L), (1 : ZMod L)) ∨ (a, -b) = (-1, -1) ∨
        (a, -b) = (1, -1) ∨ (a, -b) = (-1, 1)) ↔
      ((a, b) = ((1 : ZMod L), (1 : ZMod L)) ∨ (a, b) = (-1, -1) ∨
        (a, b) = (1, -1) ∨ (a, b) = (-1, 1)) := by
    simp only [Prod.mk.injEq]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · right; right; left; exact ⟨h1, by rw [← neg_neg b, h2]⟩
    · right; right; right; exact ⟨h1, by rw [← neg_neg b, h2, neg_neg]⟩
    · left; exact ⟨h1, by rw [← neg_neg b, h2, neg_neg]⟩
    · right; left; exact ⟨h1, by rw [← neg_neg b, h2]⟩
    · right; right; left; exact ⟨h1, by rw [h2]⟩
    · right; right; right; exact ⟨h1, by rw [h2, neg_neg]⟩
    · left; exact ⟨h1, by rw [h2, neg_neg]⟩
    · right; left; exact ⟨h1, by rw [h2]⟩
  simp only [h1, h2]

private theorem couplingOfDiff_swap (g : ℝ) (a b : ZMod L) :
    couplingOfDiff g (b, a) = couplingOfDiff g (a, b) := by
  unfold couplingOfDiff
  have h1 :
      ((b, a) = ((1 : ZMod L), (0 : ZMod L)) ∨ (b, a) = (-1, 0) ∨
        (b, a) = (0, 1) ∨ (b, a) = (0, -1)) ↔
      ((a, b) = ((1 : ZMod L), (0 : ZMod L)) ∨ (a, b) = (-1, 0) ∨
        (a, b) = (0, 1) ∨ (a, b) = (0, -1)) := by
    simp only [Prod.mk.injEq]
    tauto
  have h2 :
      ((b, a) = ((1 : ZMod L), (1 : ZMod L)) ∨ (b, a) = (-1, -1) ∨
        (b, a) = (1, -1) ∨ (b, a) = (-1, 1)) ↔
      ((a, b) = ((1 : ZMod L), (1 : ZMod L)) ∨ (a, b) = (-1, -1) ∨
        (a, b) = (1, -1) ∨ (a, b) = (-1, 1)) := by
    simp only [Prod.mk.injEq]
    tauto
  simp only [h1, h2]

private theorem couplingOfDiff_of_fst_ne_zero (g : ℝ) {dp dt : ZMod L} (hdp : dp ≠ 0) :
    couplingOfDiff g (dp, dt) =
      if dp = -1 ∨ dp = 1 then
        if dt = 0 then 1
        else if dt = 1 ∨ dt = -1 then g
        else 0
      else 0 := by
  unfold couplingOfDiff
  have hnn :
      ((dp, dt) = (1, 0) ∨ (dp, dt) = (-1, 0) ∨ (dp, dt) = (0, 1) ∨ (dp, dt) = (0, -1)) ↔
        ((dp = -1 ∨ dp = 1) ∧ dt = 0) := by
    simp only [Prod.mk.injEq, hdp, false_and, or_false]
    tauto
  have hdg :
      ((dp, dt) = (1, 1) ∨ (dp, dt) = (-1, -1) ∨ (dp, dt) = (1, -1) ∨ (dp, dt) = (-1, 1)) ↔
        ((dp = -1 ∨ dp = 1) ∧ (dt = 1 ∨ dt = -1)) := by
    simp only [Prod.mk.injEq]
    tauto
  simp only [hnn, hdg]
  by_cases hbd : dp = -1 ∨ dp = 1 <;> simp [hbd]

private theorem fullCoupling_symm (g : ℝ) (i j : Site L) :
    fullCoupling g j i = fullCoupling g i j := by
  unfold fullCoupling
  rw [show i.1 - j.1 = -(j.1 - i.1) by ring, show i.2 - j.2 = -(j.2 - i.2) by ring,
    couplingOfDiff_neg_fst, couplingOfDiff_neg_snd]

private theorem fullCoupling_mirror (ax : Bool) (n : ZMod L) (g : ℝ) (i j : Site L) :
    fullCoupling g (mirror ax n i) (mirror ax n j) = fullCoupling g i j := by
  unfold fullCoupling
  cases ax
  · simp only [mirror, Bool.false_eq_true, ↓reduceIte]
    rw [show (2 * n + 1 - j.1) - (2 * n + 1 - i.1) = -(j.1 - i.1) by ring,
      couplingOfDiff_neg_fst]
  · simp only [mirror, ↓reduceIte]
    rw [show (2 * n + 1 - j.2) - (2 * n + 1 - i.2) = -(j.2 - i.2) by ring,
      couplingOfDiff_neg_snd]

private theorem fullCoupling_term_decomp (h4 : 4 ≤ L) (g : ℝ) (i d : Site L) :
    ((fullCoupling g i (i + d) / 2 : ℝ) : ℂ) • exchange i (i + d) =
      (if d = (1, 0) then ((1 / 2 : ℝ) : ℂ) • exchange i (i + d) else 0) +
      (if d = (-1, 0) then ((1 / 2 : ℝ) : ℂ) • exchange i (i + d) else 0) +
      (if d = (0, 1) then ((1 / 2 : ℝ) : ℂ) • exchange i (i + d) else 0) +
      (if d = (0, -1) then ((1 / 2 : ℝ) : ℂ) • exchange i (i + d) else 0) +
      (if d = (1, 1) then ((g / 2 : ℝ) : ℂ) • exchange i (i + d) else 0) +
      (if d = (-1, -1) then ((g / 2 : ℝ) : ℂ) • exchange i (i + d) else 0) +
      (if d = (1, -1) then ((g / 2 : ℝ) : ℂ) • exchange i (i + d) else 0) +
      (if d = (-1, 1) then ((g / 2 : ℝ) : ℂ) • exchange i (i + d) else 0) := by
  have h10 := zmod_one_ne_zero (L := L) h4
  have hm10 := zmod_neg_one_ne_zero (L := L) h4
  have h1m1 := zmod_one_ne_neg_one (L := L) h4
  have hdiff : ((i + d).1 - i.1, (i + d).2 - i.2) = d :=
    Prod.ext (add_sub_cancel_left i.1 d.1) (add_sub_cancel_left i.2 d.2)
  unfold fullCoupling couplingOfDiff
  rw [hdiff]
  by_cases h1 : d = (1, 0)
  · subst h1; simp [h10, hm10, h1m1, h10.symm, hm10.symm, h1m1.symm]
  by_cases h2 : d = (-1, 0)
  · subst h2; simp [h10, hm10, h1m1, h10.symm, hm10.symm, h1m1.symm]
  by_cases h3 : d = (0, 1)
  · subst h3; simp [h10, hm10, h1m1, h10.symm, hm10.symm, h1m1.symm]
  by_cases h4' : d = (0, -1)
  · subst h4'; simp [h10, hm10, h1m1, h10.symm, hm10.symm, h1m1.symm]
  by_cases h5 : d = (1, 1)
  · subst h5; simp [h10, hm10, h1m1, h10.symm, hm10.symm, h1m1.symm]
  by_cases h6 : d = (-1, -1)
  · subst h6; simp [h10, hm10, h1m1, h10.symm, hm10.symm, h1m1.symm]
  by_cases h7 : d = (1, -1)
  · subst h7; simp [h10, hm10, h1m1, h10.symm, hm10.symm, h1m1.symm]
  by_cases h8 : d = (-1, 1)
  · subst h8; simp [h10, hm10, h1m1, h10.symm, hm10.symm, h1m1.symm]
  simp [h1, h2, h3, h4', h5, h6, h7, h8]

/-- For `L ≥ 4`, the Hamiltonian equals the symmetric pair sum with weights `fullCoupling / 2`. -/
private theorem hamiltonian_eq_fullCoupling (h4 : 4 ≤ L) (g : ℝ) :
    hamiltonian L g =
      ∑ i : Site L, ∑ j : Site L, ((fullCoupling g i j / 2 : ℝ) : ℂ) • exchange i j := by
  have hrow (i : Site L) :
      (∑ j : Site L, ((fullCoupling g i j / 2 : ℝ) : ℂ) • exchange i j) =
        ((1 / 2 : ℝ) : ℂ) • exchange i (i + (1, 0)) +
        ((1 / 2 : ℝ) : ℂ) • exchange i (i + (-1, 0)) +
        ((1 / 2 : ℝ) : ℂ) • exchange i (i + (0, 1)) +
        ((1 / 2 : ℝ) : ℂ) • exchange i (i + (0, -1)) +
        ((g / 2 : ℝ) : ℂ) • exchange i (i + (1, 1)) +
        ((g / 2 : ℝ) : ℂ) • exchange i (i + (-1, -1)) +
        ((g / 2 : ℝ) : ℂ) • exchange i (i + (1, -1)) +
        ((g / 2 : ℝ) : ℂ) • exchange i (i + (-1, 1)) := by
    calc
      (∑ j : Site L, ((fullCoupling g i j / 2 : ℝ) : ℂ) • exchange i j) =
          ∑ d : Site L, ((fullCoupling g i (i + d) / 2 : ℝ) : ℂ) • exchange i (i + d) :=
        (Equiv.sum_comp (Equiv.addLeft i)
          (fun j => ((fullCoupling g i j / 2 : ℝ) : ℂ) • exchange i j)).symm
      _ = _ := by
        simp_rw [fullCoupling_term_decomp h4 g i]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hneg (d : Site L) :
      (∑ i : Site L, exchange i (i + (-d))) = ∑ i : Site L, exchange i (i + d) := by
    calc
      (∑ i : Site L, exchange i (i + (-d))) =
          ∑ i : Site L, exchange (i + d) ((i + d) + (-d)) :=
        (Equiv.sum_comp (Equiv.addRight d) (fun i => exchange i (i + (-d)))).symm
      _ = ∑ i : Site L, exchange (i + d) i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [add_neg_cancel_right]
      _ = ∑ i : Site L, exchange i (i + d) := by
        apply Finset.sum_congr rfl
        intro i _
        exact exchange_comm _ _
  have hneg10 : (∑ i : Site L, exchange i (i + (-1, 0))) =
      ∑ i : Site L, exchange i (i + (1, 0)) := by
    simpa using hneg (1, 0)
  have hneg01 : (∑ i : Site L, exchange i (i + (0, -1))) =
      ∑ i : Site L, exchange i (i + (0, 1)) := by
    simpa using hneg (0, 1)
  have hneg11 : (∑ i : Site L, exchange i (i + (-1, -1))) =
      ∑ i : Site L, exchange i (i + (1, 1)) := by
    simpa using hneg (1, 1)
  have hneg1m1 : (∑ i : Site L, exchange i (i + (-1, 1))) =
      ∑ i : Site L, exchange i (i + (1, -1)) := by
    simpa using hneg (1, -1)
  have hhalf1 (A : Op (Site L)) :
      ((1 / 2 : ℝ) : ℂ) • A + ((1 / 2 : ℝ) : ℂ) • A = A := by
    rw [← add_smul]
    have hcoeff : ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = 1 := by
      push_cast; ring
    rw [hcoeff, one_smul]
  have hhalfg (A : Op (Site L)) :
      ((g / 2 : ℝ) : ℂ) • A + ((g / 2 : ℝ) : ℂ) • A = (g : ℂ) • A := by
    rw [← add_smul]
    have hcoeff : ((g / 2 : ℝ) : ℂ) + ((g / 2 : ℝ) : ℂ) = (g : ℂ) := by
      push_cast; ring
    rw [hcoeff]
  symm
  simp_rw [hrow]
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [hneg10, hneg01, hneg11, hneg1m1]
  unfold hamiltonian
  simp only [Finset.sum_add_distrib, smul_add]
  have hreassoc :
      ((1 / 2 : ℝ) : ℂ) • (∑ i : Site L, exchange i (i + (1, 0))) +
      ((1 / 2 : ℝ) : ℂ) • (∑ i : Site L, exchange i (i + (1, 0))) +
      ((1 / 2 : ℝ) : ℂ) • (∑ i : Site L, exchange i (i + (0, 1))) +
      ((1 / 2 : ℝ) : ℂ) • (∑ i : Site L, exchange i (i + (0, 1))) +
      ((g / 2 : ℝ) : ℂ) • (∑ i : Site L, exchange i (i + (1, 1))) +
      ((g / 2 : ℝ) : ℂ) • (∑ i : Site L, exchange i (i + (1, 1))) +
      ((g / 2 : ℝ) : ℂ) • (∑ i : Site L, exchange i (i + (1, -1))) +
      ((g / 2 : ℝ) : ℂ) • (∑ i : Site L, exchange i (i + (1, -1))) =
      (((1 / 2 : ℝ) : ℂ) • (∑ i : Site L, exchange i (i + (1, 0))) +
        ((1 / 2 : ℝ) : ℂ) • (∑ i : Site L, exchange i (i + (1, 0)))) +
      (((1 / 2 : ℝ) : ℂ) • (∑ i : Site L, exchange i (i + (0, 1))) +
        ((1 / 2 : ℝ) : ℂ) • (∑ i : Site L, exchange i (i + (0, 1)))) +
      ((((g / 2 : ℝ) : ℂ) • (∑ i : Site L, exchange i (i + (1, 1))) +
        ((g / 2 : ℝ) : ℂ) • (∑ i : Site L, exchange i (i + (1, 1)))) +
       (((g / 2 : ℝ) : ℂ) • (∑ i : Site L, exchange i (i + (1, -1))) +
        ((g / 2 : ℝ) : ℂ) • (∑ i : Site L, exchange i (i + (1, -1))))) := by
    abel
  rw [hreassoc, hhalf1, hhalf1, hhalfg, hhalfg]

private theorem extend_zero (A : Set (Site L)) [DecidablePred (· ∈ A)] :
    extend A (0 : Op A) = 0 := by
  funext x y
  simp [extend]

private theorem extend_add (A : Set (Site L)) [DecidablePred (· ∈ A)] (b c : Op A) :
    extend A (b + c) = extend A b + extend A c := by
  funext x y
  simp only [extend, Matrix.add_apply]
  split_ifs <;> simp

private theorem extend_smul (A : Set (Site L)) [DecidablePred (· ∈ A)] (z : ℂ) (b : Op A) :
    extend A (z • b) = z • extend A b := by
  funext x y
  simp only [extend, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem extend_sum {ι : Type} (s : Finset ι)
    (A : Set (Site L)) [DecidablePred (· ∈ A)] (f : ι → Op A) :
    extend A (∑ k ∈ s, f k) = ∑ k ∈ s, extend A (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [extend_zero]
  | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, extend_add, ih]

private theorem extend_spin (A : Set (Site L)) [DecidablePred (· ∈ A)]
    (a : Fin 3) (i : A) :
    extend A (spin a i) = spin a (i : Site L) := by
  funext x y
  simp only [extend, spin, siteOp, Matrix.smul_apply, smul_eq_mul]
  have hiff :
      ((∀ j : Site L, j ∉ A → x j = y j) ∧
        (∀ k : A, k ≠ i → x k = y k)) ↔
        (∀ j : Site L, j ≠ (i : Site L) → x j = y j) := by
    constructor
    · rintro ⟨hout, hin⟩ j hj
      by_cases hA : j ∈ A
      · exact hin ⟨j, hA⟩ (fun h => hj (congrArg Subtype.val h))
      · exact hout j hA
    · intro h
      refine ⟨fun j hj => h j (fun heq => hj (heq ▸ i.property)),
        fun k hk => h k (fun heq => hk (Subtype.ext heq))⟩
  by_cases h1 : ∀ j : Site L, j ∉ A → x j = y j
  · by_cases h2 : ∀ k : A, k ≠ i → x k = y k
    · have h3 := hiff.mp ⟨h1, h2⟩
      rw [if_pos h1, if_pos h2, if_pos h3]
    · have h3 : ¬ (∀ j : Site L, j ≠ (i : Site L) → x j = y j) :=
        fun h => h2 (hiff.mpr h).2
      rw [if_pos h1, if_neg h2, if_neg h3]
  · have h3 : ¬ (∀ j : Site L, j ≠ (i : Site L) → x j = y j) :=
      fun h => h1 (hiff.mpr h).1
    rw [if_neg h1, if_neg h3, mul_zero]

private theorem extend_exchange (A : Set (Site L)) [DecidablePred (· ∈ A)] (x y : A) :
    extend A (exchange x y) = exchange (x : Site L) (y : Site L) := by
  unfold exchange
  rw [extend_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← extend_mul, extend_spin, extend_spin]

private theorem extend_halfEnergy (A : Set (Site L)) [DecidablePred (· ∈ A)] (J : A → A → ℝ) :
    extend A (halfEnergy J) =
      ∑ x : A, ∑ y : A, ((J x y / 2 : ℝ) : ℂ) • exchange (x : Site L) (y : Site L) := by
  unfold halfEnergy
  rw [extend_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [extend_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [extend_smul, extend_exchange]

private theorem halfEnergy_isHermitian {V : Type} [Fintype V] [DecidableEq V] (J : V → V → ℝ) :
    (halfEnergy J).IsHermitian := by
  have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → Op V),
      (∑ k ∈ s, f k)ᴴ = ∑ k ∈ s, (f k)ᴴ := by
    intro ι s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk, Matrix.conjTranspose_add, ih]
  unfold Matrix.IsHermitian halfEnergy
  rw [hsum]
  apply Finset.sum_congr rfl
  intro x _
  rw [hsum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Matrix.conjTranspose_smul, (exchange_isHermitian x y).eq,
    Complex.star_def, Complex.conj_ofReal]

private theorem timeReflection_zero (ax : Bool) (n : ZMod L) :
    timeReflection ax n (0 : Op (Site L)) = 0 := by
  have h := timeReflection_smul (L := L) (ax := ax) (n := n) 0 (0 : Op (Site L))
  simpa using h

private theorem timeReflection_sum {ι : Type} (s : Finset ι) (ax : Bool) (n : ZMod L)
    (f : ι → Op (Site L)) :
    timeReflection ax n (∑ k ∈ s, f k) = ∑ k ∈ s, timeReflection ax n (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [timeReflection_zero]
  | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, timeReflection_add, ih]

private theorem timeReflection_exchange (ax : Bool) (n : ZMod L) (i j : Site L) :
    timeReflection ax n (exchange i j) = exchange (mirror ax n i) (mirror ax n j) := by
  unfold exchange
  rw [timeReflection_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [timeReflection_mul, timeReflection_spin, timeReflection_spin, neg_mul_neg]

private theorem sum_mulVec {ι : Type} (s : Finset ι)
    (f : ι → Op (Site L)) (ψ : Conf (Site L) → ℂ) :
    (∑ k ∈ s, f k) *ᵥ ψ = ∑ k ∈ s, f k *ᵥ ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, Matrix.add_mulVec, ih]

private theorem reflectionCoefficient_add
    (hL : Even L) (ax : Bool) (n : ZMod L)
    (ψ φ : Conf (Site L) → ℂ) :
    reflectionCoefficient hL ax n (ψ + φ) =
      reflectionCoefficient hL ax n ψ + reflectionCoefficient hL ax n φ :=
  (reflectionCoefficientEquiv hL ax n).map_add ψ φ

private theorem reflectionCoefficient_smul
    (hL : Even L) (ax : Bool) (n : ZMod L)
    (c : ℂ) (ψ : Conf (Site L) → ℂ) :
    reflectionCoefficient hL ax n (c • ψ) =
      c • reflectionCoefficient hL ax n ψ :=
  (reflectionCoefficientEquiv hL ax n).map_smul c ψ

private theorem reflectionCoefficient_neg
    (hL : Even L) (ax : Bool) (n : ZMod L)
    (ψ : Conf (Site L) → ℂ) :
    reflectionCoefficient hL ax n (-ψ) =
      -reflectionCoefficient hL ax n ψ :=
  (reflectionCoefficientEquiv hL ax n).map_neg ψ

private theorem reflectionCoefficient_sum {ι : Type} (s : Finset ι)
    (hL : Even L) (ax : Bool) (n : ZMod L)
    (f : ι → Conf (Site L) → ℂ) :
    reflectionCoefficient hL ax n (∑ k ∈ s, f k) =
      ∑ k ∈ s, reflectionCoefficient hL ax n (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa [reflectionCoefficientEquiv] using (reflectionCoefficientEquiv hL ax n).map_zero
  | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, reflectionCoefficient_add, ih]

private theorem sum_reflectionSite_pair
    (hL : Even L) (ax : Bool) (n : ZMod L)
    (F : Site L → Site L → Op (Site L)) :
    (∑ i : Site L, ∑ j : Site L, F i j) =
      (∑ x : halfTorus ax n, ∑ y : halfTorus ax n, F x y) +
      (∑ x : halfTorus ax n, ∑ y : halfTorus ax n, F (mirror ax n x) (mirror ax n y)) +
      (∑ x : halfTorus ax n, ∑ y : halfTorus ax n, F x (mirror ax n y)) +
      (∑ x : halfTorus ax n, ∑ y : halfTorus ax n, F (mirror ax n x) y) := by
  classical
  let e := reflectionSiteEquiv hL ax n
  have h1 (G : Site L → Op (Site L)) :
      (∑ i : Site L, G i) =
        (∑ x : halfTorus ax n, G x) +
          (∑ x : halfTorus ax n, G (mirror ax n x)) := by
    calc
      (∑ i : Site L, G i) = ∑ p : halfTorus ax n ⊕ halfTorus ax n, G (e p) :=
        (Equiv.sum_comp e G).symm
      _ = (∑ x : halfTorus ax n, G x) +
            (∑ x : halfTorus ax n, G (mirror ax n x)) := by
        rw [Fintype.sum_sum_type]
        rfl
  rw [h1]
  simp_rw [h1, Finset.sum_add_distrib]
  abel

private theorem exchange_mirror_eq
    (ax : Bool) (n : ZMod L) (x y : halfTorus ax n) :
    exchange (x : Site L) (mirror ax n y) =
      -(∑ a : Fin 3, extend (halfTorus ax n) (spin a x) *
        timeReflection ax n (extend (halfTorus ax n) (spin a y))) := by
  unfold exchange
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [extend_spin, extend_spin, timeReflection_spin, mul_neg, neg_neg]

private theorem reflectionCoefficient_exchange_mirror
    (hL : Even L) (ax : Bool) (n : ZMod L) (x y : halfTorus ax n)
    (ψ : Conf (Site L) → ℂ) :
    reflectionCoefficient hL ax n (exchange (x : Site L) (mirror ax n y) *ᵥ ψ) =
      -(∑ a : Fin 3, spin a x * reflectionCoefficient hL ax n ψ * spin a y) := by
  rw [exchange_mirror_eq, Matrix.neg_mulVec, reflectionCoefficient_neg,
    sum_mulVec, reflectionCoefficient_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [reflectionCoefficient_extend_mul_timeReflection_extend,
    (spin_isHermitian a y).eq]

/-- **The Hamiltonian on coefficient matrices, (2.7).** A bond inside of the half acts from the left, a bond inside of the other half from the right, and for
a bond through a mirror `S_x · S_(θ y) = -∑_a S_x^a Θ(S_y^a)`. For `L ≥ 4` the half torus has at least two columns, and every pair of sites has at most one bond. -/
theorem reflectionCoefficient_hamiltonian (hL : Even L) (h4 : 4 ≤ L) (ax : Bool) (n : ZMod L) (g : ℝ) (ψ : Conf (Site L) → ℂ) :
    reflectionCoefficient hL ax n (hamiltonian L g *ᵥ ψ) =
      coefficientOp (halfCoupling ax n g) (mirrorCoupling ax n g) (reflectionCoefficient hL ax n ψ) := by
  have hTerm1 :
      (∑ x : halfTorus ax n, ∑ y : halfTorus ax n,
        ((fullCoupling g (x : Site L) (y : Site L) / 2 : ℝ) : ℂ) •
          exchange (x : Site L) (y : Site L)) =
      extend (halfTorus ax n) (halfEnergy (halfCoupling ax n g)) := by
    rw [extend_halfEnergy]
    rfl
  have hTerm2 :
      (∑ x : halfTorus ax n, ∑ y : halfTorus ax n,
        ((fullCoupling g (mirror ax n x) (mirror ax n y) / 2 : ℝ) : ℂ) •
          exchange (mirror ax n x) (mirror ax n y)) =
      timeReflection ax n (extend (halfTorus ax n) (halfEnergy (halfCoupling ax n g))) := by
    rw [extend_halfEnergy, timeReflection_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [timeReflection_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [timeReflection_smul, Complex.star_def, Complex.conj_ofReal,
      timeReflection_exchange, fullCoupling_mirror]
    rfl
  have hTerm34 :
      (∑ x : halfTorus ax n, ∑ y : halfTorus ax n,
        ((fullCoupling g (x : Site L) (mirror ax n y) / 2 : ℝ) : ℂ) •
          exchange (x : Site L) (mirror ax n y)) +
      (∑ x : halfTorus ax n, ∑ y : halfTorus ax n,
        ((fullCoupling g (mirror ax n x) (y : Site L) / 2 : ℝ) : ℂ) •
          exchange (mirror ax n x) (y : Site L)) =
      ∑ x : halfTorus ax n, ∑ y : halfTorus ax n,
        (mirrorCoupling ax n g x y : ℂ) • exchange (x : Site L) (mirror ax n y) := by
    have hswap :
        (∑ x : halfTorus ax n, ∑ y : halfTorus ax n,
          ((fullCoupling g (mirror ax n x) (y : Site L) / 2 : ℝ) : ℂ) •
            exchange (mirror ax n x) (y : Site L)) =
        ∑ x : halfTorus ax n, ∑ y : halfTorus ax n,
          ((fullCoupling g (x : Site L) (mirror ax n y) / 2 : ℝ) : ℂ) •
            exchange (x : Site L) (mirror ax n y) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [fullCoupling_symm, exchange_comm]
    rw [hswap, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rw [← add_smul]
    have hcoeff :
        ((fullCoupling g (x : Site L) (mirror ax n y) / 2 : ℝ) : ℂ) +
          ((fullCoupling g (x : Site L) (mirror ax n y) / 2 : ℝ) : ℂ) =
        (mirrorCoupling ax n g x y : ℂ) := by
      change ((mirrorCoupling ax n g x y / 2 : ℝ) : ℂ) +
        ((mirrorCoupling ax n g x y / 2 : ℝ) : ℂ) = (mirrorCoupling ax n g x y : ℂ)
      push_cast
      ring
    rw [hcoeff]
  have hH :
      hamiltonian L g =
        extend (halfTorus ax n) (halfEnergy (halfCoupling ax n g)) +
        timeReflection ax n (extend (halfTorus ax n) (halfEnergy (halfCoupling ax n g))) +
        ∑ x : halfTorus ax n, ∑ y : halfTorus ax n,
          (mirrorCoupling ax n g x y : ℂ) • exchange (x : Site L) (mirror ax n y) := by
    rw [hamiltonian_eq_fullCoupling h4 g, sum_reflectionSite_pair hL ax n, add_assoc,
      hTerm1, hTerm2, hTerm34]
  rw [hH, Matrix.add_mulVec, Matrix.add_mulVec,
    reflectionCoefficient_add, reflectionCoefficient_add,
    reflectionCoefficient_extend,
    reflectionCoefficient_timeReflection_extend,
    (halfEnergy_isHermitian (halfCoupling ax n g)).eq]
  unfold coefficientOp
  rw [sub_eq_add_neg]
  congr 1
  rw [sum_mulVec, reflectionCoefficient_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [sum_mulVec, reflectionCoefficient_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rw [Matrix.smul_mulVec, reflectionCoefficient_smul,
    reflectionCoefficient_exchange_mirror, smul_neg]

/-- The coordinate perpendicular to the mirror. -/
private def perpCoord (ax : Bool) (i : Site L) : ZMod L :=
  if ax then i.2 else i.1

/-- The coordinate parallel to the mirror. -/
private def transCoord (ax : Bool) (i : Site L) : ZMod L :=
  if ax then i.1 else i.2

/-- The distance of a site from the first boundary column or row. -/
private def layerPos (ax : Bool) (n : ZMod L) (i : Site L) : ℕ :=
  (perpCoord ax i - (n + 1)).val

private theorem site_ext_ax (ax : Bool) {i j : Site L}
    (hp : perpCoord ax i = perpCoord ax j)
    (ht : transCoord ax i = transCoord ax j) : i = j := by
  cases ax
  · exact Prod.ext hp ht
  · exact Prod.ext ht hp

private theorem perpCoord_eq_of_layerPos_eq (ax : Bool) (n : ZMod L) {i j : Site L}
    (h : layerPos ax n i = layerPos ax n j) :
    perpCoord ax i = perpCoord ax j := by
  have hsub : perpCoord ax i - (n + 1) = perpCoord ax j - (n + 1) := by
    rw [← ZMod.natCast_zmod_val (perpCoord ax i - (n + 1)),
      ← ZMod.natCast_zmod_val (perpCoord ax j - (n + 1))]
    exact congrArg (fun k : ℕ => (k : ZMod L)) h
  calc
    perpCoord ax i = (perpCoord ax i - (n + 1)) + (n + 1) := by ring
    _ = (perpCoord ax j - (n + 1)) + (n + 1) := by rw [hsub]
    _ = perpCoord ax j := by ring

private theorem perpCoord_mirror (ax : Bool) (n : ZMod L) (i : Site L) :
    perpCoord ax (mirror ax n i) = 2 * n + 1 - perpCoord ax i := by
  cases ax <;> rfl

private theorem transCoord_mirror (ax : Bool) (n : ZMod L) (i : Site L) :
    transCoord ax (mirror ax n i) = transCoord ax i := by
  cases ax <;> rfl

private theorem perpDiff_mirror (ax : Bool) (n : ZMod L) (x y : Site L) :
    perpCoord ax (mirror ax n y) - perpCoord ax x =
      -(((layerPos ax n x + layerPos ax n y + 1 : ℕ) : ZMod L)) := by
  rw [perpCoord_mirror]
  have hx : ((layerPos ax n x : ℕ) : ZMod L) = perpCoord ax x - (n + 1) :=
    ZMod.natCast_zmod_val _
  have hy : ((layerPos ax n y : ℕ) : ZMod L) = perpCoord ax y - (n + 1) :=
    ZMod.natCast_zmod_val _
  push_cast
  rw [hx, hy]
  ring

private theorem perpDiff_mirror_ne_zero (hL : Even L) (h4 : 4 ≤ L) (ax : Bool) (n : ZMod L)
    (x y : halfTorus ax n) :
    perpCoord ax (mirror ax n (y : Site L)) - perpCoord ax (x : Site L) ≠ 0 := by
  rw [perpDiff_mirror, neg_ne_zero]
  intro h
  have hx : layerPos ax n (x : Site L) < L / 2 := x.property
  have hy : layerPos ax n (y : Site L) < L / 2 := y.property
  rcases hL with ⟨k, hk⟩
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private theorem perpDiff_mirror_eq_neg_one_iff (hL : Even L) (h4 : 4 ≤ L) (ax : Bool) (n : ZMod L)
    (x y : halfTorus ax n) :
    perpCoord ax (mirror ax n (y : Site L)) - perpCoord ax (x : Site L) = -1 ↔
      layerPos ax n (x : Site L) = 0 ∧ layerPos ax n (y : Site L) = 0 := by
  rw [perpDiff_mirror, neg_inj]
  have hx : layerPos ax n (x : Site L) < L / 2 := x.property
  have hy : layerPos ax n (y : Site L) < L / 2 := y.property
  rcases hL with ⟨k, hk⟩
  constructor
  · intro h
    have h' : ((layerPos ax n (x : Site L) + layerPos ax n (y : Site L) + 1 : ℕ) : ZMod L) =
        ((1 : ℕ) : ZMod L) := by
      simpa using h
    have hv := congrArg ZMod.val h'
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · rintro ⟨hx0, hy0⟩
    simp [hx0, hy0]

private theorem perpDiff_mirror_eq_one_iff (hL : Even L) (h4 : 4 ≤ L) (ax : Bool) (n : ZMod L)
    (x y : halfTorus ax n) :
    perpCoord ax (mirror ax n (y : Site L)) - perpCoord ax (x : Site L) = 1 ↔
      layerPos ax n (x : Site L) = L / 2 - 1 ∧ layerPos ax n (y : Site L) = L / 2 - 1 := by
  rw [perpDiff_mirror]
  have hx : layerPos ax n (x : Site L) < L / 2 := x.property
  have hy : layerPos ax n (y : Site L) < L / 2 := y.property
  rcases hL with ⟨k, hk⟩
  have hneg1 := zmod_neg_one_eq_sub_one (L := L) h4
  constructor
  · intro h
    have h' : ((layerPos ax n (x : Site L) + layerPos ax n (y : Site L) + 1 : ℕ) : ZMod L) =
        ((L - 1 : ℕ) : ZMod L) := by
      rw [← hneg1]
      exact neg_eq_iff_eq_neg.mp h
    have hv := congrArg ZMod.val h'
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · rintro ⟨hx1, hy1⟩
    have hs : layerPos ax n (x : Site L) + layerPos ax n (y : Site L) + 1 = L - 1 := by omega
    rw [hs, ← hneg1, neg_neg]

private theorem halfCoupling_eq_couplingOfDiff (ax : Bool) (n : ZMod L) (g : ℝ)
    (x y : halfTorus ax n) :
    halfCoupling ax n g x y =
      couplingOfDiff g
        (perpCoord ax (y : Site L) - perpCoord ax (x : Site L),
         transCoord ax (y : Site L) - transCoord ax (x : Site L)) := by
  cases ax
  · rfl
  · exact couplingOfDiff_swap g _ _

private theorem mirrorCoupling_eq_couplingOfDiff (ax : Bool) (n : ZMod L) (g : ℝ)
    (x y : halfTorus ax n) :
    mirrorCoupling ax n g x y =
      couplingOfDiff g
        (perpCoord ax (mirror ax n (y : Site L)) - perpCoord ax (x : Site L),
         transCoord ax (y : Site L) - transCoord ax (x : Site L)) := by
  cases ax
  · rfl
  · exact couplingOfDiff_swap g _ _

/-- Explicit boundary form of the mirror coupling on the two boundary columns or rows. -/
private theorem mirrorCoupling_eq_formula (hL : Even L) (h4 : 4 ≤ L) (ax : Bool) (n : ZMod L)
    (g : ℝ) (x y : halfTorus ax n) :
    mirrorCoupling ax n g x y =
      if (layerPos ax n (x : Site L) = 0 ∧ layerPos ax n (y : Site L) = 0) ∨
          (layerPos ax n (x : Site L) = L / 2 - 1 ∧ layerPos ax n (y : Site L) = L / 2 - 1) then
        if transCoord ax (y : Site L) = transCoord ax (x : Site L) then 1
        else if transCoord ax (y : Site L) = transCoord ax (x : Site L) + 1 ∨
            transCoord ax (y : Site L) = transCoord ax (x : Site L) - 1 then g
        else 0
      else 0 := by
  rw [mirrorCoupling_eq_couplingOfDiff,
    couplingOfDiff_of_fst_ne_zero g (perpDiff_mirror_ne_zero hL h4 ax n x y)]
  have hdt0 : transCoord ax (y : Site L) - transCoord ax (x : Site L) = 0 ↔
      transCoord ax (y : Site L) = transCoord ax (x : Site L) := sub_eq_zero
  have hdt1 : transCoord ax (y : Site L) - transCoord ax (x : Site L) = 1 ↔
      transCoord ax (y : Site L) = transCoord ax (x : Site L) + 1 := by
    constructor <;> intro h
    · calc
        transCoord ax (y : Site L) =
            (transCoord ax (y : Site L) - transCoord ax (x : Site L)) +
              transCoord ax (x : Site L) := by ring
        _ = 1 + transCoord ax (x : Site L) := by rw [h]
        _ = transCoord ax (x : Site L) + 1 := by ring
    · rw [h]; ring
  have hdtm1 : transCoord ax (y : Site L) - transCoord ax (x : Site L) = -1 ↔
      transCoord ax (y : Site L) = transCoord ax (x : Site L) - 1 := by
    constructor <;> intro h
    · calc
        transCoord ax (y : Site L) =
            (transCoord ax (y : Site L) - transCoord ax (x : Site L)) +
              transCoord ax (x : Site L) := by ring
        _ = -1 + transCoord ax (x : Site L) := by rw [h]
        _ = transCoord ax (x : Site L) - 1 := by ring
    · rw [h]; ring
  simp only [perpDiff_mirror_eq_neg_one_iff hL h4 ax n x y,
    perpDiff_mirror_eq_one_iff hL h4 ax n x y, hdt0, hdt1, hdtm1]

/-- Explicit rank-one Gram factorization of `1 + g (T + T⁻¹)` on `ZMod L` for `0 ≤ g ≤ 1/2`. -/
private theorem single_side_channel_sum (h4 : 4 ≤ L) {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (u v : ZMod L) :
    (∑ k : ZMod L,
      (if u = k then Real.sqrt (1 - 2 * g) else 0) *
        (if v = k then Real.sqrt (1 - 2 * g) else 0)) +
    (∑ k : ZMod L,
      (if u = k ∨ u = k + 1 then Real.sqrt g else 0) *
        (if v = k ∨ v = k + 1 then Real.sqrt g else 0)) =
      if v = u then 1 else if v = u + 1 ∨ v = u - 1 then g else 0 := by
  have hm10 := zmod_neg_one_ne_zero (L := L) h4
  have h1m1 := zmod_one_ne_neg_one (L := L) h4
  have hu_ne : u ≠ u - 1 := by
    intro h
    apply hm10
    calc
      (-1 : ZMod L) = (u - 1) - u := by ring
      _ = u - u := by rw [← h]
      _ = 0 := by ring
  have h1 :
      (∑ k : ZMod L,
        (if u = k then Real.sqrt (1 - 2 * g) else 0) *
          (if v = k then Real.sqrt (1 - 2 * g) else 0)) =
      if v = u then 1 - 2 * g else 0 := by
    have hterm (k : ZMod L) :
        (if u = k then Real.sqrt (1 - 2 * g) else 0) *
          (if v = k then Real.sqrt (1 - 2 * g) else 0) =
        if k = u then (if v = u then 1 - 2 * g else 0) else 0 := by
      by_cases hku : k = u
      · subst hku
        by_cases hvu : v = k
        · simp [hvu, Real.mul_self_sqrt (by linarith : 0 ≤ 1 - 2 * g)]
        · simp [hvu]
      · have huk : u ≠ k := Ne.symm hku
        simp [hku, huk]
    simp_rw [hterm]
    simp [Finset.sum_ite_eq']
  have h2 :
      (∑ k : ZMod L,
        (if u = k ∨ u = k + 1 then Real.sqrt g else 0) *
          (if v = k ∨ v = k + 1 then Real.sqrt g else 0)) =
      (if v = u ∨ v = u + 1 then g else 0) +
        (if v = u - 1 ∨ v = u then g else 0) := by
    have hterm (k : ZMod L) :
        (if u = k ∨ u = k + 1 then Real.sqrt g else 0) *
          (if v = k ∨ v = k + 1 then Real.sqrt g else 0) =
        (if k = u then (if v = u ∨ v = u + 1 then g else 0) else 0) +
          (if k = u - 1 then (if v = u - 1 ∨ v = u then g else 0) else 0) := by
      by_cases hku : k = u
      · subst hku
        rw [if_pos rfl, if_neg hu_ne, add_zero]
        have hl : k = k ∨ k = k + 1 := Or.inl rfl
        rw [if_pos hl]
        by_cases hv : v = k ∨ v = k + 1
        · simp [hv, Real.mul_self_sqrt hg]
        · simp [hv]
      · by_cases hku1 : k = u - 1
        · subst hku1
          have hadd : u - 1 + 1 = u := sub_add_cancel u 1
          rw [if_neg hku, if_pos rfl, zero_add]
          have hl : u = u - 1 ∨ u = u - 1 + 1 := Or.inr hadd.symm
          rw [if_pos hl, hadd]
          by_cases hv : v = u - 1 ∨ v = u
          · simp [hv, Real.mul_self_sqrt hg]
          · simp [hv]
        · have huk : u ≠ k := Ne.symm hku
          have huk1 : u ≠ k + 1 := by
            intro heq
            apply hku1
            rw [heq]
            ring
          simp [hku, hku1, huk, huk1]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  rw [h1, h2]
  by_cases hv0 : v = u
  · subst hv0
    rw [if_pos rfl, if_pos (Or.inl rfl), if_pos (Or.inr rfl), if_pos rfl]
    ring
  · by_cases hv1 : v = u + 1
    · have hv2 : v ≠ u - 1 := by
        intro h
        apply h1m1
        calc
          (1 : ZMod L) = (u + 1) - u := by ring
          _ = v - u := by rw [← hv1]
          _ = (u - 1) - u := by rw [h]
          _ = -1 := by ring
      have hne1 : ¬ (v = u - 1 ∨ v = u) := not_or.mpr ⟨hv2, hv0⟩
      rw [if_neg hv0, if_pos (Or.inr hv1), if_neg hne1, if_neg hv0, if_pos (Or.inl hv1)]
      ring
    · by_cases hv2 : v = u - 1
      · have hne1 : ¬ (v = u ∨ v = u + 1) := not_or.mpr ⟨hv0, hv1⟩
        rw [if_neg hv0, if_neg hne1, if_pos (Or.inl hv2), if_neg hv0, if_pos (Or.inr hv2)]
        ring
      · have hne1 : ¬ (v = u ∨ v = u + 1) := not_or.mpr ⟨hv0, hv1⟩
        have hne2 : ¬ (v = u - 1 ∨ v = u) := not_or.mpr ⟨hv2, hv0⟩
        have hne3 : ¬ (v = u + 1 ∨ v = u - 1) := not_or.mpr ⟨hv1, hv2⟩
        rw [if_neg hv0, if_neg hne1, if_neg hne2, if_neg hv0, if_neg hne3]
        ring

/-- Boundary channel vectors realizing the mirror coupling as a Gram matrix. -/
private noncomputable def boundaryChannelRaw
    (ax : Bool) (n : ZMod L) (g : ℝ)
    (p : Bool × Bool × ZMod L) (x : halfTorus ax n) : ℝ :=
  if layerPos ax n (x : Site L) = (if p.1 then L / 2 - 1 else 0) then
    if p.2.1 then
      if transCoord ax (x : Site L) = p.2.2 ∨ transCoord ax (x : Site L) = p.2.2 + 1 then
        Real.sqrt g
      else 0
    else
      if transCoord ax (x : Site L) = p.2.2 then Real.sqrt (1 - 2 * g) else 0
  else 0

private theorem boundaryChannelRaw_side_sum (h4 : 4 ≤ L) {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (ax : Bool) (n : ZMod L) (side : Bool) (x y : halfTorus ax n) :
    (∑ q : Bool × ZMod L,
      boundaryChannelRaw ax n g (side, q) x * boundaryChannelRaw ax n g (side, q) y) =
      if layerPos ax n (x : Site L) = (if side then L / 2 - 1 else 0) ∧
          layerPos ax n (y : Site L) = (if side then L / 2 - 1 else 0) then
        if transCoord ax (y : Site L) = transCoord ax (x : Site L) then 1
        else if transCoord ax (y : Site L) = transCoord ax (x : Site L) + 1 ∨
            transCoord ax (y : Site L) = transCoord ax (x : Site L) - 1 then g
        else 0
      else 0 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  by_cases hxy :
      layerPos ax n (x : Site L) = (if side then L / 2 - 1 else 0) ∧
        layerPos ax n (y : Site L) = (if side then L / 2 - 1 else 0)
  · rcases hxy with ⟨hx, hy⟩
    rw [if_pos ⟨hx, hy⟩]
    have htrue :
        (∑ k : ZMod L,
          boundaryChannelRaw ax n g (side, true, k) x *
            boundaryChannelRaw ax n g (side, true, k) y) =
        ∑ k : ZMod L,
          (if transCoord ax (x : Site L) = k ∨ transCoord ax (x : Site L) = k + 1 then
            Real.sqrt g else 0) *
          (if transCoord ax (y : Site L) = k ∨ transCoord ax (y : Site L) = k + 1 then
            Real.sqrt g else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      simp [boundaryChannelRaw, hx, hy]
    have hfalse :
        (∑ k : ZMod L,
          boundaryChannelRaw ax n g (side, false, k) x *
            boundaryChannelRaw ax n g (side, false, k) y) =
        ∑ k : ZMod L,
          (if transCoord ax (x : Site L) = k then Real.sqrt (1 - 2 * g) else 0) *
            (if transCoord ax (y : Site L) = k then Real.sqrt (1 - 2 * g) else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      simp [boundaryChannelRaw, hx, hy]
    rw [htrue, hfalse]
    have hss := single_side_channel_sum h4 hg hg'
      (transCoord ax (x : Site L)) (transCoord ax (y : Site L))
    linarith
  · rw [if_neg hxy]
    have hzero : ∀ (kind : Bool) (k : ZMod L),
        boundaryChannelRaw ax n g (side, kind, k) x *
          boundaryChannelRaw ax n g (side, kind, k) y = 0 := by
      intro kind k
      by_cases hx : layerPos ax n (x : Site L) = (if side then L / 2 - 1 else 0)
      · have hy : layerPos ax n (y : Site L) ≠ (if side then L / 2 - 1 else 0) :=
          fun hy => hxy ⟨hx, hy⟩
        simp [boundaryChannelRaw, hy]
      · simp [boundaryChannelRaw, hx]
    simp [hzero]

/-- The coupling through the mirrors is `1 + g (T + T⁻¹)` on each of the two boundary columns, a positive semidefinite matrix for `0 ≤ g ≤ 1/2`, so it is a Gram
matrix. The layers are the distances from the first boundary column: in the first layer the Gram matrix has the diagonal `1` and other entries `0` or `g`; a site of a later
layer has the coupling `1` with its neighbor in the layer before, which couples to the other sites of its own or later layers with `0` or `g`. (A site of the last column is in the first layer
as well: choose the layer `0` for both boundary columns, or use the distance from the first column; both work.) -/
theorem exists_layers (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) (ax : Bool) (n : ZMod L) :
    ∃ (m : ℕ) (b : Fin m → halfTorus ax n → ℝ) (level : halfTorus ax n → ℕ), PauliGround.crossing b = mirrorCoupling ax n g ∧
      PauliGround.layered g level (halfCoupling ax n g) b := by
  classical
  have hL2 : 2 * (L / 2) = L := by
    rcases hL with ⟨k, hk⟩
    omega
  have hbd_ne : (0 : ℕ) ≠ L / 2 - 1 := by omega
  let m : ℕ := Fintype.card (Bool × Bool × ZMod L)
  let e : (Bool × Bool × ZMod L) ≃ Fin m := Fintype.equivFin (Bool × Bool × ZMod L)
  let b : Fin m → halfTorus ax n → ℝ := fun i => boundaryChannelRaw ax n g (e.symm i)
  let level : halfTorus ax n → ℕ := fun x => layerPos ax n (x : Site L)
  have hcross : PauliGround.crossing b = mirrorCoupling ax n g := by
    funext x y
    unfold PauliGround.crossing
    change (∑ i : Fin m,
        boundaryChannelRaw ax n g (e.symm i) x *
          boundaryChannelRaw ax n g (e.symm i) y) = mirrorCoupling ax n g x y
    rw [Equiv.sum_comp e.symm
      (fun p => boundaryChannelRaw ax n g p x * boundaryChannelRaw ax n g p y),
      Fintype.sum_prod_type, Fintype.sum_bool,
      boundaryChannelRaw_side_sum h4 hg hg' ax n true x y,
      boundaryChannelRaw_side_sum h4 hg hg' ax n false x y,
      mirrorCoupling_eq_formula hL h4 ax n g x y]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : layerPos ax n (x : Site L) = 0 ∧ layerPos ax n (y : Site L) = 0
    · have h1 : ¬ (layerPos ax n (x : Site L) = L / 2 - 1 ∧
          layerPos ax n (y : Site L) = L / 2 - 1) := by
        intro h
        exact hbd_ne (h0.1.symm.trans h.1)
      rw [if_neg h1, if_pos h0, if_pos (Or.inl h0), zero_add]
    · by_cases h1 : layerPos ax n (x : Site L) = L / 2 - 1 ∧
          layerPos ax n (y : Site L) = L / 2 - 1
      · rw [if_pos h1, if_neg h0, if_pos (Or.inr h1), add_zero]
      · rw [if_neg h1, if_neg h0, if_neg (not_or.mpr ⟨h0, h1⟩), add_zero]
  refine ⟨m, b, level, hcross, ?_, ?_⟩
  · intro x hx0
    rw [hcross]
    refine ⟨?_, ?_⟩
    · rw [mirrorCoupling_eq_formula hL h4 ax n g x x]
      simp only [level] at hx0
      rw [if_pos (Or.inl ⟨hx0, hx0⟩), if_pos rfl]
    · intro y hyx
      rw [mirrorCoupling_eq_formula hL h4 ax n g x y]
      simp only [level] at hx0
      by_cases hy0 : layerPos ax n (y : Site L) = 0
      · have htne : transCoord ax (y : Site L) ≠ transCoord ax (x : Site L) := by
          intro ht
          apply hyx
          apply Subtype.ext
          exact site_ext_ax ax
            (perpCoord_eq_of_layerPos_eq ax n (hy0.trans hx0.symm)) ht
        rw [if_pos (Or.inl ⟨hx0, hy0⟩), if_neg htne]
        split_ifs <;> simp
      · have hnot :
            ¬ ((layerPos ax n (x : Site L) = 0 ∧ layerPos ax n (y : Site L) = 0) ∨
              (layerPos ax n (x : Site L) = L / 2 - 1 ∧ layerPos ax n (y : Site L) = L / 2 - 1)) := by
          rintro (⟨_, hy⟩ | ⟨hx1, _⟩)
          · exact hy0 hy
          · exact hbd_ne (hx0.symm.trans hx1)
        rw [if_neg hnot]
        exact Or.inl rfl
  · intro x hxpos
    simp only [level] at hxpos
    let zSite : Site L :=
      if ax then ((x : Site L).1, (x : Site L).2 - 1)
      else ((x : Site L).1 - 1, (x : Site L).2)
    have hz_perp : perpCoord ax zSite = perpCoord ax (x : Site L) - 1 := by
      cases ax <;> rfl
    have hz_trans : transCoord ax zSite = transCoord ax (x : Site L) := by
      cases ax <;> rfl
    have hx_lt : layerPos ax n (x : Site L) < L / 2 := x.property
    have hzp : layerPos ax n zSite = layerPos ax n (x : Site L) - 1 := by
      change (perpCoord ax zSite - (n + 1)).val = layerPos ax n (x : Site L) - 1
      rw [hz_perp]
      have hval : ((layerPos ax n (x : Site L) : ℕ) : ZMod L) =
          perpCoord ax (x : Site L) - (n + 1) :=
        ZMod.natCast_zmod_val _
      have h1' : ((layerPos ax n (x : Site L) - 1 : ℕ) : ZMod L) + ((1 : ℕ) : ZMod L) =
          perpCoord ax (x : Site L) - (n + 1) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hxpos, hval]
      have h1 : ((layerPos ax n (x : Site L) - 1 : ℕ) : ZMod L) + 1 =
          perpCoord ax (x : Site L) - (n + 1) := by
        simpa using h1'
      have hcast : perpCoord ax (x : Site L) - 1 - (n + 1) =
          ((layerPos ax n (x : Site L) - 1 : ℕ) : ZMod L) := by
        calc
          perpCoord ax (x : Site L) - 1 - (n + 1) =
              (perpCoord ax (x : Site L) - (n + 1)) - 1 := by ring
          _ = (((layerPos ax n (x : Site L) - 1 : ℕ) : ZMod L) + 1) - 1 := by rw [← h1]
          _ = ((layerPos ax n (x : Site L) - 1 : ℕ) : ZMod L) := by ring
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hzmem : zSite ∈ halfTorus ax n := by
      change layerPos ax n zSite < L / 2
      omega
    let z : halfTorus ax n := ⟨zSite, hzmem⟩
    refine ⟨z, ?_, ?_, ?_⟩
    · change layerPos ax n zSite < layerPos ax n (x : Site L)
      omega
    · rw [halfCoupling_eq_couplingOfDiff]
      change couplingOfDiff g
        (perpCoord ax (x : Site L) - perpCoord ax zSite,
         transCoord ax (x : Site L) - transCoord ax zSite) = 1
      rw [hz_perp, hz_trans,
        show perpCoord ax (x : Site L) - (perpCoord ax (x : Site L) - 1) = 1 by ring,
        sub_self]
      simp [couplingOfDiff]
    · intro y hxy hne
      simp only [level] at hxy
      have hy_lt : layerPos ax n (y : Site L) < L / 2 := y.property
      have hdiff_perp :
          perpCoord ax (y : Site L) - perpCoord ax zSite =
            ((layerPos ax n (y : Site L) - layerPos ax n zSite : ℕ) : ZMod L) := by
        have hyval : ((layerPos ax n (y : Site L) : ℕ) : ZMod L) =
            perpCoord ax (y : Site L) - (n + 1) :=
          ZMod.natCast_zmod_val _
        have hzval : ((layerPos ax n zSite : ℕ) : ZMod L) = perpCoord ax zSite - (n + 1) :=
          ZMod.natCast_zmod_val _
        have hle : layerPos ax n zSite ≤ layerPos ax n (y : Site L) := by omega
        have hsub :
            ((layerPos ax n (y : Site L) - layerPos ax n zSite : ℕ) : ZMod L) +
              (perpCoord ax zSite - (n + 1)) = perpCoord ax (y : Site L) - (n + 1) := by
          rw [← hzval, ← Nat.cast_add, Nat.sub_add_cancel hle, hyval]
        calc
          perpCoord ax (y : Site L) - perpCoord ax zSite =
              (perpCoord ax (y : Site L) - (n + 1)) - (perpCoord ax zSite - (n + 1)) := by ring
          _ = (((layerPos ax n (y : Site L) - layerPos ax n zSite : ℕ) : ZMod L) +
                (perpCoord ax zSite - (n + 1))) - (perpCoord ax zSite - (n + 1)) := by rw [← hsub]
          _ = ((layerPos ax n (y : Site L) - layerPos ax n zSite : ℕ) : ZMod L) := by ring
      have hdp0 : perpCoord ax (y : Site L) - perpCoord ax zSite ≠ 0 := by
        rw [hdiff_perp]
        intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
        omega
      have hdpm1 : perpCoord ax (y : Site L) - perpCoord ax zSite ≠ -1 := by
        rw [hdiff_perp]
        intro h
        rw [zmod_neg_one_eq_sub_one (L := L) h4] at h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
        omega
      rw [halfCoupling_eq_couplingOfDiff]
      change couplingOfDiff g
          (perpCoord ax (y : Site L) - perpCoord ax zSite,
           transCoord ax (y : Site L) - transCoord ax zSite) = 0 ∨
        couplingOfDiff g
          (perpCoord ax (y : Site L) - perpCoord ax zSite,
           transCoord ax (y : Site L) - transCoord ax zSite) = g
      rw [couplingOfDiff_of_fst_ne_zero g hdp0]
      by_cases hdp1 : perpCoord ax (y : Site L) - perpCoord ax zSite = 1
      · have hdt0 : transCoord ax (y : Site L) - transCoord ax zSite ≠ 0 := by
          intro h0
          apply hne
          apply Subtype.ext
          apply site_ext_ax ax
          · calc
              perpCoord ax (y : Site L) =
                  (perpCoord ax (y : Site L) - perpCoord ax zSite) + perpCoord ax zSite := by ring
              _ = 1 + (perpCoord ax (x : Site L) - 1) := by rw [hdp1, hz_perp]
              _ = perpCoord ax (x : Site L) := by ring
          · calc
              transCoord ax (y : Site L) =
                  (transCoord ax (y : Site L) - transCoord ax zSite) + transCoord ax zSite := by ring
              _ = 0 + transCoord ax (x : Site L) := by rw [h0, hz_trans]
              _ = transCoord ax (x : Site L) := by ring
        rw [if_pos (Or.inr hdp1), if_neg hdt0]
        split_ifs <;> simp
      · have hnot :
            ¬ (perpCoord ax (y : Site L) - perpCoord ax zSite = -1 ∨
              perpCoord ax (y : Site L) - perpCoord ax zSite = 1) := by
          rintro (h | h)
          · exact hdpm1 h
          · exact hdp1 h
        rw [if_neg hnot]
        exact Or.inl rfl

end J1J2NeelLRO
