-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Spin.Reflection

/-!
# The Hamiltonian at a mirror: its Boltzmann factors lie in the reflection cone
-/

public section

open Matrix Finset Complex Filter
open scoped ComplexOrder

namespace J1J2NeelLRO

variable {L : ℕ} [NeZero L] {ax : Bool} {n : ZMod L} {ι : Type}

/-- The field that is `h₁` on the half torus and the mirror image of `h₂` on the other half. -/
def glue (ax : Bool) (n : ZMod L) (h₁ h₂ : Site L → ℝ) (i : Site L) : ℝ :=
  if i ∈ halfTorus ax n then h₁ i else h₂ (mirror ax n i)

/-- The coupling of the two boundary columns: `K = 1 - g (T + T⁻¹)`, (2.2). -/
def crossingKernel (g : ℝ) (x y : ZMod L) : ℝ :=
  (if y = x then 1 else 0) - g * ((if y = x + 1 then 1 else 0) + (if y = x - 1 then 1 else 0))

/-- Scalar multiplication preserves support on the half torus. -/
private theorem crossing_supportedOn_smul {B : Op (Site L)} (c : ℂ)
    (hB : SupportedOn (halfTorus ax n) B) :
    SupportedOn (halfTorus ax n) (c • B) := by
  classical
  obtain ⟨b, hb⟩ := hB
  refine ⟨c • b, ?_⟩
  rw [hb]
  ext x y
  by_cases hxy : ∀ j : Site L, j ∉ halfTorus ax n → x j = y j <;>
    simp [extend, hxy]

/-- Differences preserve support on the half torus. -/
private theorem crossing_supportedOn_sub {B C : Op (Site L)}
    (hB : SupportedOn (halfTorus ax n) B)
    (hC : SupportedOn (halfTorus ax n) C) :
    SupportedOn (halfTorus ax n) (B - C) := by
  classical
  obtain ⟨b, hb⟩ := hB
  obtain ⟨c, hc⟩ := hC
  refine ⟨b - c, ?_⟩
  rw [hb, hc]
  ext x y
  change extend (halfTorus ax n) b x y -
      extend (halfTorus ax n) c x y =
    extend (halfTorus ax n) (b - c) x y
  unfold extend
  split_ifs <;> simp

/-- Time reflection preserves differences. -/
private theorem crossing_timeReflection_sub (B C : Op (Site L)) :
    timeReflection ax n (B - C) =
      timeReflection ax n B - timeReflection ax n C := by
  have hneg : timeReflection ax n (-C) = -timeReflection ax n C := by
    simpa only [neg_one_smul, star_neg, star_one] using
      (timeReflection_smul (ax := ax) (n := n) (-1 : ℂ) C)
  simp only [sub_eq_add_neg, timeReflection_add, hneg]

/-- A shifted spin at a site of the half torus is supported on that half. -/
theorem shiftedSpin_supportedOn_half (a : Fin 3) (h : Site L → ℝ) (b : Fin 3)
    {i : Site L} (hi : i ∈ halfTorus ax n) :
    SupportedOn (halfTorus ax n) (shiftedSpin a h b i) := by
  classical
  unfold shiftedSpin
  apply crossing_supportedOn_sub
  · exact crossing_supportedOn_smul _ (spin_supportedOn hi b)
  · exact crossing_supportedOn_smul _ ⟨1, (extend_one (halfTorus ax n)).symm⟩

/-- Time reflection transports a shifted staggered spin and reflects its field. -/
theorem timeReflection_shiftedSpin (hL : Even L) (a : Fin 3) (h : Site L → ℝ)
    (b : Fin 3) (i : Site L) :
    timeReflection ax n (shiftedSpin a h b i) =
      shiftedSpin a (fun j => h (mirror ax n j)) b (mirror ax n i) := by
  unfold shiftedSpin
  rw [crossing_timeReflection_sub, timeReflection_stag_spin hL,
    timeReflection_smul, timeReflection_one]
  simp only [mirror_mirror]
  split_ifs <;> simp

/-- The crossing interaction is a sum of diagonal and nearest-neighbor-difference generators. -/
theorem crossingKernel_sum_factorization (g : ℝ)
    (M : ZMod L → ι → Op (Site L)) (α γ : ι) :
    (∑ x : ZMod L, ∑ y : ZMod L,
      (crossingKernel g x y : ℂ) •
        (M x α * timeReflection ax n (M y γ))) =
      ((1 - 2 * g : ℝ) : ℂ) •
          (∑ x : ZMod L, M x α * timeReflection ax n (M x γ)) +
        (g : ℂ) •
          (∑ x : ZMod L, (M x α - M (x + 1) α) *
            timeReflection ax n (M x γ - M (x + 1) γ)) := by
  classical
  have hk (x y : ZMod L) :
      (crossingKernel g x y : ℂ) =
        (if y = x then (1 : ℂ) else 0) -
          (g : ℂ) * ((if y = x + 1 then (1 : ℂ) else 0) +
            (if y = x - 1 then (1 : ℂ) else 0)) := by
    unfold crossingKernel
    split_ifs <;> simp
  have hrow (x : ZMod L) :
      (∑ y : ZMod L, (crossingKernel g x y : ℂ) •
        (M x α * timeReflection ax n (M y γ))) =
        M x α * timeReflection ax n (M x γ) -
          (g : ℂ) •
            (M x α * timeReflection ax n (M (x + 1) γ) +
              M x α * timeReflection ax n (M (x - 1) γ)) := by
    simp only [hk, sub_smul, mul_smul, add_smul, ite_smul,
      one_smul, zero_smul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.smul_sum]
    simp
  have hdiag :
      (∑ x : ZMod L, M (x + 1) α *
        timeReflection ax n (M (x + 1) γ)) =
        ∑ x : ZMod L, M x α * timeReflection ax n (M x γ) := by
    refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_univ _
    · intro x hx y hy hxy
      exact add_right_cancel hxy
    · intro y hy
      exact ⟨y - 1, Finset.mem_univ _, sub_add_cancel y 1⟩
    · intro x hx
      rfl
  have hback :
      (∑ x : ZMod L, M (x + 1) α * timeReflection ax n (M x γ)) =
        ∑ x : ZMod L, M x α * timeReflection ax n (M (x - 1) γ) := by
    refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_univ _
    · intro x hx y hy hxy
      exact add_right_cancel hxy
    · intro y hy
      exact ⟨y - 1, Finset.mem_univ _, sub_add_cancel y 1⟩
    · intro x hx
      simp only [add_sub_cancel_right]
  have hgrad :
      (∑ x : ZMod L, (M x α - M (x + 1) α) *
        timeReflection ax n (M x γ - M (x + 1) γ)) =
        (2 : ℂ) •
            (∑ x : ZMod L, M x α * timeReflection ax n (M x γ)) -
          ((∑ x : ZMod L, M x α * timeReflection ax n (M (x + 1) γ)) +
            ∑ x : ZMod L, M x α * timeReflection ax n (M (x - 1) γ)) := by
    simp only [crossing_timeReflection_sub, sub_mul, mul_sub,
      Finset.sum_sub_distrib]
    rw [hdiag, hback]
    module
  calc
    _ = (∑ x : ZMod L, M x α * timeReflection ax n (M x γ)) -
        (g : ℂ) •
          ((∑ x : ZMod L, M x α * timeReflection ax n (M (x + 1) γ)) +
            ∑ x : ZMod L, M x α * timeReflection ax n (M (x - 1) γ)) := by
      simp only [hrow, Finset.sum_sub_distrib, ← Finset.smul_sum,
        Finset.sum_add_distrib]
    _ = _ := by
      rw [hgrad]
      push_cast
      module

/-- The crossing interaction of any one-sided operator family belongs to the reflection cone. -/
theorem crossingKernel_mem_reflCone {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    {M : ZMod L → ι → Op (Site L)}
    (hM : ∀ x α, SupportedOn (halfTorus ax n) (M x α)) :
    (fun α γ => ∑ x : ZMod L, ∑ y : ZMod L,
      (crossingKernel g x y : ℂ) •
        (M x α * timeReflection ax n (M y γ))) ∈ reflCone ax n ι := by
  classical
  have hdiag :
      (fun α γ => ∑ x : ZMod L,
        M x α * timeReflection ax n (M x γ)) ∈ reflCone ax n ι := by
    refine reflCone_sum (Finset.univ : Finset (ZMod L)) ?_
    intro x hx
    exact reflCone_single (hM x)
  have hgrad :
      (fun α γ => ∑ x : ZMod L,
        (M x α - M (x + 1) α) *
          timeReflection ax n (M x γ - M (x + 1) γ)) ∈ reflCone ax n ι := by
    refine reflCone_sum (Finset.univ : Finset (ZMod L)) ?_
    intro x hx
    exact reflCone_single (fun α =>
      crossing_supportedOn_sub (hM x α) (hM (x + 1) α))
  have hnonneg : 0 ≤ 1 - 2 * g := by
    linarith
  simpa only [crossingKernel_sum_factorization] using
    (reflCone_add (reflCone_smul hdiag hnonneg) (reflCone_smul hgrad hg))

/-- The zero operator is supported on the half torus. -/
private theorem crossing_supportedOn_zero :
    SupportedOn (halfTorus ax n) (0 : Op (Site L)) := by
  classical
  refine ⟨0, ?_⟩
  ext x y
  simp [extend]

/-- Sums preserve support on the half torus. -/
private theorem crossing_supportedOn_add {B C : Op (Site L)}
    (hB : SupportedOn (halfTorus ax n) B)
    (hC : SupportedOn (halfTorus ax n) C) :
    SupportedOn (halfTorus ax n) (B + C) := by
  simpa only [neg_one_smul, sub_neg_eq_add] using
    (crossing_supportedOn_sub hB (crossing_supportedOn_smul (-1 : ℂ) hC))

/-- Products preserve support on the half torus. -/
private theorem crossing_supportedOn_mul {B C : Op (Site L)}
    (hB : SupportedOn (halfTorus ax n) B)
    (hC : SupportedOn (halfTorus ax n) C) :
    SupportedOn (halfTorus ax n) (B * C) := by
  classical
  obtain ⟨b, hb⟩ := hB
  obtain ⟨c, hc⟩ := hC
  refine ⟨b * c, ?_⟩
  rw [hb, hc, extend_mul]

/-- Squares preserve support on the half torus. -/
private theorem crossing_supportedOn_sq {B : Op (Site L)}
    (hB : SupportedOn (halfTorus ax n) B) :
    SupportedOn (halfTorus ax n) (B ^ 2) := by
  simpa only [pow_two] using crossing_supportedOn_mul hB hB

/-- Finite sums preserve support on the half torus. -/
private theorem crossing_supportedOn_sum {κ : Type*} (s : Finset κ)
    (B : κ → Op (Site L))
    (hB : ∀ k ∈ s, SupportedOn (halfTorus ax n) (B k)) :
    SupportedOn (halfTorus ax n) (∑ k ∈ s, B k) := by
  classical
  revert hB
  refine Finset.induction_on s ?_ ?_
  · intro hB
    simpa only [Finset.sum_empty] using
      (crossing_supportedOn_zero (ax := ax) (n := n))
  · intro k s hks ih hB
    rw [Finset.sum_insert hks]
    exact crossing_supportedOn_add
      (hB k (Finset.mem_insert_self _ _))
      (ih (fun j hj => hB j (Finset.mem_insert_of_mem hj)))

/-- A shifted spin restricted to the chosen half, and zero on the other half. -/
private noncomputable def crossingHalfSpin (ax : Bool) (n : ZMod L)
    (a : Fin 3) (h : Site L → ℝ) (b : Fin 3) (i : Site L) : Op (Site L) :=
  if i ∈ halfTorus ax n then shiftedSpin a h b i else 0

/-- Every restricted shifted spin is supported on the chosen half. -/
private theorem crossingHalfSpin_supportedOn (a : Fin 3) (h : Site L → ℝ)
    (b : Fin 3) (i : Site L) :
    SupportedOn (halfTorus ax n) (crossingHalfSpin ax n a h b i) := by
  classical
  by_cases hi : i ∈ halfTorus ax n
  · simpa only [crossingHalfSpin, if_pos hi] using
      (shiftedSpin_supportedOn_half (ax := ax) (n := n) a h b hi)
  · simpa only [crossingHalfSpin, if_neg hi] using
      (crossing_supportedOn_zero (ax := ax) (n := n))

/-- The one-sided quadratic energy includes the squares of the crossing endpoints. -/
private noncomputable def crossingOneSided (ax : Bool) (n : ZMod L)
    (g : ℝ) (a : Fin 3) (h : Site L → ℝ) : Op (Site L) :=
  (-(1 / 2 : ℂ)) • ∑ i : Site L, ∑ b : Fin 3,
      ((crossingHalfSpin ax n a h b i -
          crossingHalfSpin ax n a h b (i + (1, 0))) ^ 2 +
        (crossingHalfSpin ax n a h b i -
          crossingHalfSpin ax n a h b (i + (0, 1))) ^ 2) +
    (g / 2 : ℂ) • ∑ i : Site L, ∑ b : Fin 3,
      ((crossingHalfSpin ax n a h b i -
          crossingHalfSpin ax n a h b (i + (1, 1))) ^ 2 +
        (crossingHalfSpin ax n a h b i -
          crossingHalfSpin ax n a h b (i + (1, -1))) ^ 2) +
    (3 / 4 * (L : ℂ) ^ 2 * (1 - g)) • 1

/-- The one-sided quadratic energy is supported on the chosen half. -/
private theorem crossingOneSided_supportedOn (g : ℝ) (a : Fin 3)
    (h : Site L → ℝ) :
    SupportedOn (halfTorus ax n) (crossingOneSided ax n g a h) := by
  classical
  have hsquare (i j : Site L) (b : Fin 3) :
      SupportedOn (halfTorus ax n)
        ((crossingHalfSpin ax n a h b i -
          crossingHalfSpin ax n a h b j) ^ 2) :=
    crossing_supportedOn_sq
      (crossing_supportedOn_sub
        (crossingHalfSpin_supportedOn a h b i)
        (crossingHalfSpin_supportedOn a h b j))
  have hbonds (d e : Site L) :
      SupportedOn (halfTorus ax n)
        (∑ i : Site L, ∑ b : Fin 3,
          ((crossingHalfSpin ax n a h b i -
              crossingHalfSpin ax n a h b (i + d)) ^ 2 +
            (crossingHalfSpin ax n a h b i -
              crossingHalfSpin ax n a h b (i + e)) ^ 2)) := by
    refine crossing_supportedOn_sum (Finset.univ : Finset (Site L)) _ ?_
    intro i hi
    refine crossing_supportedOn_sum (Finset.univ : Finset (Fin 3)) _ ?_
    intro b hb
    exact crossing_supportedOn_add
      (hsquare i (i + d) b) (hsquare i (i + e) b)
  unfold crossingOneSided
  refine crossing_supportedOn_add
    (crossing_supportedOn_add
      (crossing_supportedOn_smul _ (hbonds (1, 0) (0, 1)))
      (crossing_supportedOn_smul _ (hbonds (1, 1) (1, -1)))) ?_
  exact crossing_supportedOn_smul _
    ⟨1, (extend_one (halfTorus ax n)).symm⟩

/-- The two boundary columns, parametrized by their transverse coordinate. -/
private def crossingBoundarySite (ax : Bool) (n : ZMod L)
    (side : Bool) (x : ZMod L) : Site L :=
  let t : ZMod L := if side then n + ((L / 2 : ℕ) : ZMod L) else n + 1
  if ax then (x, t) else (t, x)

/-- The interaction across both interfaces, summed over the three spin axes. -/
private noncomputable def crossingBoundaryInteraction (ax : Bool) (n : ZMod L)
    (g : ℝ) (a : Fin 3) (h₁ h₂ : Site L → ℝ) : Op (Site L) :=
  ∑ side : Bool, ∑ b : Fin 3, ∑ x : ZMod L, ∑ y : ZMod L,
    (crossingKernel g x y : ℂ) •
      (crossingHalfSpin ax n a h₁ b (crossingBoundarySite ax n side x) *
        timeReflection ax n
          (crossingHalfSpin ax n a h₂ b (crossingBoundarySite ax n side y)))

/-- Both boundary interactions belong to the cone by the crossing-kernel factorization. -/
private theorem crossingBoundaryInteraction_mem_reflCone {g : ℝ}
    (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) (a : Fin 3)
    (h : ι → Site L → ℝ) :
    (fun α γ => crossingBoundaryInteraction ax n g a (h α) (h γ)) ∈
      reflCone ax n ι := by
  classical
  unfold crossingBoundaryInteraction
  refine reflCone_sum (Finset.univ : Finset Bool) ?_
  intro side hside
  refine reflCone_sum (Finset.univ : Finset (Fin 3)) ?_
  intro b hb
  exact crossingKernel_mem_reflCone (ax := ax) (n := n) hg hg'
    (M := fun x α =>
      crossingHalfSpin ax n a (h α) b (crossingBoundarySite ax n side x))
    (fun x α =>
      crossingHalfSpin_supportedOn a (h α) b (crossingBoundarySite ax n side x))

/-- Time reflection preserves zero. -/
private theorem crossing_timeReflection_zero :
    timeReflection ax n (0 : Op (Site L)) = 0 := by
  ext x y
  simp [timeReflection]

/-- Time reflection preserves finite sums. -/
private theorem crossing_timeReflection_sum {κ : Type*} (s : Finset κ)
    (B : κ → Op (Site L)) :
    timeReflection ax n (∑ k ∈ s, B k) =
      ∑ k ∈ s, timeReflection ax n (B k) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty, crossing_timeReflection_zero]
  · intro k s hks ih
    simp only [Finset.sum_insert hks, timeReflection_add, ih]

/-- Time reflection preserves squares. -/
private theorem crossing_timeReflection_sq (B : Op (Site L)) :
    timeReflection ax n (B ^ 2) = (timeReflection ax n B) ^ 2 := by
  simp only [pow_two, timeReflection_mul]

/-- A glued shifted spin is the sum of its two reflected half-spin contributions. -/
private theorem crossing_glue_shiftedSpin (hL : Even L) (a : Fin 3)
    (h₁ h₂ : Site L → ℝ) (b : Fin 3) (i : Site L) :
    shiftedSpin a (glue ax n h₁ h₂) b i =
      crossingHalfSpin ax n a h₁ b i +
        timeReflection ax n
          (crossingHalfSpin ax n a h₂ b (mirror ax n i)) := by
  classical
  by_cases hi : i ∈ halfTorus ax n
  · have hmi : mirror ax n i ∉ halfTorus ax n := by
      intro hmem
      exact ((mirror_mem_iff (ax := ax) (n := n) hL i).mp hmem) hi
    simp only [crossingHalfSpin, if_pos hi, if_neg hmi,
      crossing_timeReflection_zero, add_zero]
    simp only [shiftedSpin, glue, if_pos hi]
  · have hmi : mirror ax n i ∈ halfTorus ax n :=
      (mirror_mem_iff (ax := ax) (n := n) hL i).mpr hi
    simp only [crossingHalfSpin, if_neg hi, if_pos hmi, zero_add]
    rw [timeReflection_shiftedSpin hL]
    simp only [mirror_mirror, shiftedSpin, glue, if_neg hi]

/-- The linear action of the spatial reflection on a displacement. -/
private def crossingReflectDirection (ax : Bool) (d : Site L) : Site L :=
  if ax then (d.1, -d.2) else (-d.1, d.2)

/-- Reflection sends a translated site to a translated reflected site. -/
private theorem crossing_mirror_add (i d : Site L) :
    mirror ax n (i + d) =
      mirror ax n i + crossingReflectDirection ax d := by
  cases ax <;> apply Prod.ext <;>
    simp [mirror, crossingReflectDirection] <;> ring

/-- The sum of the squared differences in one bond direction. -/
private noncomputable def crossingBondSquares
    (F : Fin 3 → Site L → Op (Site L)) (d : Site L) : Op (Site L) :=
  ∑ i : Site L, ∑ b : Fin 3, (F b i - F b (i + d)) ^ 2

/-- Reversing a difference does not change its square. -/
private theorem crossing_sub_sq_comm (B C : Op (Site L)) :
    (B - C) ^ 2 = (C - B) ^ 2 := by
  noncomm_ring

/-- Reversing all bonds leaves their sum of squared differences unchanged. -/
private theorem crossingBondSquares_neg
    (F : Fin 3 → Site L → Op (Site L)) (d : Site L) :
    crossingBondSquares F (-d) = crossingBondSquares F d := by
  classical
  unfold crossingBondSquares
  refine Finset.sum_bij (fun i _ => i - d) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_univ _
  · intro i hi j hj hij
    have hh := congrArg (fun z : Site L => z + d) hij
    simpa only [sub_add_cancel] using hh
  · intro j hj
    exact ⟨j + d, Finset.mem_univ _, add_sub_cancel_right j d⟩
  · intro i hi
    simp only [← sub_eq_add_neg, sub_add_cancel]
    apply Finset.sum_congr rfl
    intro b hb
    exact crossing_sub_sq_comm _ _

/-- Reflecting a bond sum reflects its displacement. -/
private theorem crossingBondSquares_reflect
    (F : Fin 3 → Site L → Op (Site L)) (d : Site L) :
    crossingBondSquares
        (fun b i => timeReflection ax n (F b (mirror ax n i))) d =
      timeReflection ax n
        (crossingBondSquares F (crossingReflectDirection ax d)) := by
  classical
  simp only [crossingBondSquares, crossing_timeReflection_sum,
    crossing_timeReflection_sq, crossing_timeReflection_sub]
  refine Finset.sum_bij (fun i _ => mirror ax n i) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_univ _
  · intro i hi j hj hij
    have hh := congrArg (mirror ax n) hij
    simpa only [mirror_mirror] using hh
  · intro j hj
    exact ⟨mirror ax n j, Finset.mem_univ _, mirror_mirror j⟩
  · intro i hi
    simp only [crossing_mirror_add]

/-- The quadratic bond energy without its scalar constant. -/
private noncomputable def crossingBondEnergy (g : ℝ)
    (F : Fin 3 → Site L → Op (Site L)) : Op (Site L) :=
  (-(1 / 2 : ℂ)) •
      (crossingBondSquares F (1, 0) + crossingBondSquares F (0, 1)) +
    (g / 2 : ℂ) •
      (crossingBondSquares F (1, 1) + crossingBondSquares F (1, -1))

/-- The quadratic bond energy is covariant under time reflection. -/
private theorem crossingBondEnergy_timeReflection (g : ℝ)
    (F : Fin 3 → Site L → Op (Site L)) :
    crossingBondEnergy g
        (fun b i => timeReflection ax n (F b (mirror ax n i))) =
      timeReflection ax n (crossingBondEnergy g F) := by
  have hnn :
      crossingBondSquares F (crossingReflectDirection ax (1, 0)) +
          crossingBondSquares F (crossingReflectDirection ax (0, 1)) =
        crossingBondSquares F (1, 0) + crossingBondSquares F (0, 1) := by
    cases ax
    · simpa [crossingReflectDirection] using
        congrArg (fun B : Op (Site L) => B + crossingBondSquares F (0, 1))
          (crossingBondSquares_neg F (1, 0))
    · simpa [crossingReflectDirection] using
        congrArg (fun B : Op (Site L) => crossingBondSquares F (1, 0) + B)
          (crossingBondSquares_neg F (0, 1))
  have hdiag :
      crossingBondSquares F (crossingReflectDirection ax (1, 1)) +
          crossingBondSquares F (crossingReflectDirection ax (1, -1)) =
        crossingBondSquares F (1, 1) + crossingBondSquares F (1, -1) := by
    cases ax
    · simpa [crossingReflectDirection, add_comm] using
        congrArg₂ (fun B C : Op (Site L) => B + C)
          (crossingBondSquares_neg F (1, -1))
          (crossingBondSquares_neg F (1, 1))
    · simp [crossingReflectDirection, add_comm]
  simp only [crossingBondEnergy, crossingBondSquares_reflect]
  rw [← timeReflection_add, ← timeReflection_add, hnn, hdiag]
  symm
  rw [timeReflection_add, timeReflection_smul, timeReflection_smul]
  simp

/-- The mixed bond form of two families supported on opposite reflected halves. -/
private noncomputable def crossingBondMixed
    (F G : Fin 3 → Site L → Op (Site L)) (d : Site L) : Op (Site L) :=
  ∑ i : Site L, ∑ b : Fin 3,
    (F b i - F b (i + d)) *
      timeReflection ax n
        (G b (mirror ax n i) - G b (mirror ax n (i + d)))

/-- The square of a sum of commuting operators has the usual mixed term. -/
private theorem crossing_sq_add_of_commute (B C : Op (Site L))
    (hBC : B * C = C * B) :
    (B + C) ^ 2 = B ^ 2 + C ^ 2 + (2 : ℂ) • (B * C) := by
  simp only [pow_two, add_mul, mul_add]
  rw [← hBC]
  module

/-- A bond square splits into the two half-square sums and their mixed form. -/
private theorem crossingBondSquares_split (hL : Even L)
    (F G : Fin 3 → Site L → Op (Site L))
    (hF : ∀ b i, SupportedOn (halfTorus ax n) (F b i))
    (hG : ∀ b i, SupportedOn (halfTorus ax n) (G b i))
    (d : Site L) :
    crossingBondSquares
        (fun b i => F b i + timeReflection ax n (G b (mirror ax n i))) d =
      crossingBondSquares F d +
        crossingBondSquares
          (fun b i => timeReflection ax n (G b (mirror ax n i))) d +
        (2 : ℂ) • crossingBondMixed (ax := ax) (n := n) F G d := by
  classical
  have hlocal (i : Site L) (b : Fin 3) :
      (F b i + timeReflection ax n (G b (mirror ax n i)) -
          (F b (i + d) + timeReflection ax n (G b (mirror ax n (i + d))))) ^ 2 =
        (F b i - F b (i + d)) ^ 2 +
          (timeReflection ax n (G b (mirror ax n i)) -
            timeReflection ax n (G b (mirror ax n (i + d)))) ^ 2 +
          (2 : ℂ) •
            ((F b i - F b (i + d)) *
              timeReflection ax n
                (G b (mirror ax n i) - G b (mirror ax n (i + d)))) := by
    have hcomm :=
      commute_timeReflection hL
        (crossing_supportedOn_sub (hF b i) (hF b (i + d)))
        (crossing_supportedOn_sub
          (hG b (mirror ax n i)) (hG b (mirror ax n (i + d))))
    calc
      _ = ((F b i - F b (i + d)) +
          timeReflection ax n
            (G b (mirror ax n i) - G b (mirror ax n (i + d)))) ^ 2 := by
        congr 1
        rw [crossing_timeReflection_sub]
        abel
      _ = _ := by
        simpa only [crossing_timeReflection_sub] using
          (crossing_sq_add_of_commute
            (F b i - F b (i + d))
            (timeReflection ax n
              (G b (mirror ax n i) - G b (mirror ax n (i + d)))) hcomm)
  simp only [crossingBondSquares, crossingBondMixed, hlocal,
    Finset.sum_add_distrib, Finset.smul_sum]

/-- The incidence coefficients of the two orientations of a reflected bond. -/
private def crossingStepKernel (ax : Bool) (n : ZMod L)
    (d i j : Site L) : ℂ :=
  (if j = mirror ax n (i + d) then 1 else 0) +
    (if j = mirror ax n (i - d) then 1 else 0)

/-- Two coordinates of the half with the sum `2 n` belong to the last column of the half. -/
private theorem half_coord_last (hL : Even L) (h4 : 4 ≤ L) {n u v : ZMod L} (hu : (u - (n + 1)).val < L / 2)
    (hv : (v - (n + 1)).val < L / 2) :
    v = 2 * n + 1 - (u + 1) ↔ u = n + ((L / 2 : ℕ) : ZMod L) ∧ v = n + ((L / 2 : ℕ) : ZMod L) := by
  obtain ⟨m, hm⟩ := hL
  have hm2 : L / 2 = m := by omega
  have hmm : ((m : ℕ) : ZMod L) + (m : ℕ) = 0 := by
    rw [← Nat.cast_add, ← hm, ZMod.natCast_self]
  rw [hm2] at hu hv ⊢
  have hlast : ∀ w : ZMod L, (w - (n + 1)).val = m - 1 → w = n + (m : ZMod L) := by
    intro w hw
    have h1 : ((m - 1 : ℕ) : ZMod L) = w - (n + 1) := by rw [← hw, ZMod.natCast_zmod_val]
    have h2 : (m : ZMod L) = ((m - 1 : ℕ) : ZMod L) + 1 := by
      rw [← Nat.cast_succ]; congr 1; omega
    rw [h2, h1]; ring
  constructor
  · intro h
    have h0 : (((u - (n + 1)).val + (v - (n + 1)).val + 2 : ℕ) : ZMod L) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h]
      ring
    rw [ZMod.natCast_eq_zero_iff] at h0
    have h3 := Nat.le_of_dvd (by omega) h0
    exact ⟨hlast u (by omega), hlast v (by omega)⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    linear_combination hmm

/-- Two coordinates of the half with the sum `2 n + 2` belong to the first column of the half. -/
private theorem half_coord_first (h4 : 4 ≤ L) {n u v : ZMod L} (hu : (u - (n + 1)).val < L / 2)
    (hv : (v - (n + 1)).val < L / 2) :
    v = 2 * n + 1 - (u - 1) ↔ u = n + 1 ∧ v = n + 1 := by
  constructor
  · intro h
    have h0 : (((u - (n + 1)).val + (v - (n + 1)).val : ℕ) : ZMod L) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h]
      ring
    rw [ZMod.natCast_eq_zero_iff] at h0
    have h3 := Nat.eq_zero_of_dvd_of_lt h0 (by omega)
    have hz : ∀ w : ZMod L, (w - (n + 1)).val = 0 → w = n + 1 := fun w hw =>
      sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hw)
    exact ⟨hz u (by omega), hz v (by omega)⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]; ring

/-- Two coordinates of the half never have the sum `2 n + 1`. -/
private theorem half_coord_ne (hL : Even L) (h4 : 4 ≤ L) {n u v : ZMod L} (hu : (u - (n + 1)).val < L / 2)
    (hv : (v - (n + 1)).val < L / 2) : v ≠ 2 * n + 1 - u := by
  intro h
  have h0 : (((u - (n + 1)).val + (v - (n + 1)).val + 1 : ℕ) : ZMod L) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h]
    ring
  rw [ZMod.natCast_eq_zero_iff] at h0
  have h3 := Nat.le_of_dvd (by omega) h0
  omega

/-- The two sums over the columns pick the coordinates of the sites. -/
private theorem sum_boundary_sites (ax : Bool) (n : ZMod L) (f : ZMod L → ZMod L → ℂ) (i j : Site L) (side : Bool) :
    (∑ x : ZMod L, ∑ y : ZMod L,
      if i = crossingBoundarySite ax n side x ∧ j = crossingBoundarySite ax n side y then f x y else 0) =
      if (if ax then i.2 else i.1) = (if side then n + ((L / 2 : ℕ) : ZMod L) else n + 1) ∧
          (if ax then j.2 else j.1) = (if side then n + ((L / 2 : ℕ) : ZMod L) else n + 1) then
        f (if ax then i.1 else i.2) (if ax then j.1 else j.2) else 0 := by
  rw [Finset.sum_eq_single (if ax then i.1 else i.2), Finset.sum_eq_single (if ax then j.1 else j.2)]
  · refine if_congr ?_ rfl rfl
    cases ax <;> simp [crossingBoundarySite, Prod.ext_iff]
  · intro y _ hy
    rw [if_neg]
    rintro ⟨-, h⟩
    apply hy
    cases ax <;> simp [crossingBoundarySite, Prod.ext_iff] at h ⊢ <;> simp [h]
  · simp
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [if_neg]
    rintro ⟨h, -⟩
    apply hx
    cases ax <;> simp [crossingBoundarySite, Prod.ext_iff] at h ⊢ <;> simp [h]
  · simp

/-- On the chosen half, reflected bond incidences give the two boundary kernels. -/
private theorem crossing_boundary_kernel_identity
    (hL : Even L) (h4 : 4 ≤ L) (g : ℝ) {i j : Site L}
    (hi : i ∈ halfTorus ax n) (hj : j ∈ halfTorus ax n) :
    crossingStepKernel ax n (1, 0) i j +
        crossingStepKernel ax n (0, 1) i j -
      (g : ℂ) *
        (crossingStepKernel ax n (1, 1) i j +
          crossingStepKernel ax n (1, -1) i j) =
      ∑ side : Bool, ∑ x : ZMod L, ∑ y : ZMod L,
        if i = crossingBoundarySite ax n side x ∧
            j = crossingBoundarySite ax n side y then
          (crossingKernel g x y : ℂ)
        else 0 := by
  have hgen : ∀ (u v x y : ZMod L), (u - (n + 1)).val < L / 2 → (v - (n + 1)).val < L / 2 →
      ((if v = 2 * n + 1 - (u + 1) ∧ y = x then (1 : ℂ) else 0) + (if v = 2 * n + 1 - (u - 1) ∧ y = x then 1 else 0)) -
        (g : ℂ) * (((if v = 2 * n + 1 - (u + 1) ∧ y = x + 1 then (1 : ℂ) else 0) +
            (if v = 2 * n + 1 - (u - 1) ∧ y = x - 1 then 1 else 0)) +
          ((if v = 2 * n + 1 - (u + 1) ∧ y = x - 1 then (1 : ℂ) else 0) +
            (if v = 2 * n + 1 - (u - 1) ∧ y = x + 1 then 1 else 0))) =
        (if u = n + ((L / 2 : ℕ) : ZMod L) ∧ v = n + ((L / 2 : ℕ) : ZMod L) then (crossingKernel g x y : ℂ) else 0) +
          (if u = n + 1 ∧ v = n + 1 then (crossingKernel g x y : ℂ) else 0) := by
    intro u v x y hu hv
    simp only [half_coord_last hL h4 hu hv, half_coord_first h4 hu hv, ite_and]
    have hk : (crossingKernel g x y : ℂ) = (if y = x then (1 : ℂ) else 0) -
        (g : ℂ) * ((if y = x + 1 then (1 : ℂ) else 0) + (if y = x - 1 then (1 : ℂ) else 0)) := by
      simp only [crossingKernel, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add, apply_ite Complex.ofReal,
        Complex.ofReal_one, Complex.ofReal_zero]
    rw [hk]
    generalize (if y = x then (1 : ℂ) else 0) = c₀
    generalize (if y = x + 1 then (1 : ℂ) else 0) = c₁
    generalize (if y = x - 1 then (1 : ℂ) else 0) = c₂
    split_ifs <;> ring
  simp only [Fintype.sum_bool, sum_boundary_sites]
  cases ax
  · have hi' : (i.1 - (n + 1)).val < L / 2 := by simpa [halfTorus] using hi
    have hj' : (j.1 - (n + 1)).val < L / 2 := by simpa [halfTorus] using hj
    have h := hgen i.1 j.1 i.2 j.2 hi' hj'
    have hz := half_coord_ne hL h4 hi' hj'
    simp only [crossingStepKernel, mirror, Bool.false_eq_true, if_false, if_true, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, add_zero, sub_zero, hz, false_and, sub_neg_eq_add, ← sub_eq_add_neg]
    exact h
  · have hi' : (i.2 - (n + 1)).val < L / 2 := by simpa [halfTorus] using hi
    have hj' : (j.2 - (n + 1)).val < L / 2 := by simpa [halfTorus] using hj
    have h := hgen i.2 j.2 i.1 j.1 hi' hj'
    have hz := half_coord_ne hL h4 hi' hj'
    simp only [crossingStepKernel, mirror, if_true, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, add_zero, sub_zero, hz, and_false, sub_neg_eq_add, ← sub_eq_add_neg, if_false, zero_add, Bool.false_eq_true]
    simp only [and_comm] at h ⊢
    linear_combination h

/-- Only bonds across the two interfaces contribute to the mixed bond form. -/
private theorem crossingBondMixed_boundary_identity
    (hL : Even L) (h4 : 4 ≤ L) (g : ℝ)
    (F G : Fin 3 → Site L → Op (Site L))
    (hF : ∀ b i, i ∉ halfTorus ax n → F b i = 0)
    (hG : ∀ b i, i ∉ halfTorus ax n → G b i = 0) :
    -(crossingBondMixed (ax := ax) (n := n) F G (1, 0) +
        crossingBondMixed (ax := ax) (n := n) F G (0, 1)) +
      (g : ℂ) •
        (crossingBondMixed (ax := ax) (n := n) F G (1, 1) +
          crossingBondMixed (ax := ax) (n := n) F G (1, -1)) =
      ∑ side : Bool, ∑ b : Fin 3, ∑ x : ZMod L, ∑ y : ZMod L,
        (crossingKernel g x y : ℂ) •
          (F b (crossingBoundarySite ax n side x) *
            timeReflection ax n (G b (crossingBoundarySite ax n side y))) := by
  classical
  let P (b : Fin 3) (i j : Site L) : Op (Site L) :=
    F b i * timeReflection ax n (G b j)
  let K (i j : Site L) : ℂ :=
    crossingStepKernel ax n (1, 0) i j +
        crossingStepKernel ax n (0, 1) i j -
      (g : ℂ) *
        (crossingStepKernel ax n (1, 1) i j +
          crossingStepKernel ax n (1, -1) i j)
  let R (i j : Site L) : ℂ :=
    ∑ side : Bool, ∑ x : ZMod L, ∑ y : ZMod L,
      if i = crossingBoundarySite ax n side x ∧
          j = crossingBoundarySite ax n side y then
        (crossingKernel g x y : ℂ)
      else 0
  have hdiag (b : Fin 3) (i : Site L) :
      F b i * timeReflection ax n (G b (mirror ax n i)) = 0 := by
    by_cases hi : i ∈ halfTorus ax n
    · have hmi : mirror ax n i ∉ halfTorus ax n := by
        intro hm
        exact ((mirror_mem_iff (ax := ax) (n := n) hL i).mp hm) hi
      rw [hG b _ hmi, crossing_timeReflection_zero, mul_zero]
    · rw [hF b i hi, zero_mul]
  have hlocal (d i : Site L) (b : Fin 3) :
      (F b i - F b (i + d)) *
          timeReflection ax n
            (G b (mirror ax n i) - G b (mirror ax n (i + d))) =
        -(P b i (mirror ax n (i + d)) +
          P b (i + d) (mirror ax n i)) := by
    rw [crossing_timeReflection_sub, sub_mul, mul_sub, mul_sub,
      hdiag b i, hdiag b (i + d)]
    dsimp only [P]
    abel
  have hstep (d : Site L) :
      crossingBondMixed (ax := ax) (n := n) F G d =
        -(∑ b : Fin 3, ∑ i : Site L, ∑ j : Site L,
          crossingStepKernel ax n d i j • P b i j) := by
    have hback (b : Fin 3) :
        (∑ i : Site L, P b (i + d) (mirror ax n i)) =
          ∑ i : Site L, P b i (mirror ax n (i - d)) := by
      refine Finset.sum_bij (fun i _ => i + d) ?_ ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_univ _
      · intro i hi j hj hij
        exact add_right_cancel hij
      · intro j hj
        exact ⟨j - d, Finset.mem_univ _, sub_add_cancel j d⟩
      · intro i hi
        simp only [add_sub_cancel_right]
    have hrow (b : Fin 3) (i : Site L) :
        (∑ j : Site L, crossingStepKernel ax n d i j • P b i j) =
          P b i (mirror ax n (i + d)) +
            P b i (mirror ax n (i - d)) := by
      simp [crossingStepKernel, add_smul, Finset.sum_add_distrib]
    calc
      _ = -(∑ i : Site L, ∑ b : Fin 3,
          (P b i (mirror ax n (i + d)) +
            P b (i + d) (mirror ax n i))) := by
        simp only [crossingBondMixed, hlocal, Finset.sum_neg_distrib]
      _ = -(∑ b : Fin 3, ∑ i : Site L,
          (P b i (mirror ax n (i + d)) +
            P b (i + d) (mirror ax n i))) := by
        rw [Finset.sum_comm]
      _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro b hb
        simp only [hrow, Finset.sum_add_distrib, hback b]
  have hcoeff (b : Fin 3) (i j : Site L) :
      K i j • P b i j = R i j • P b i j := by
    by_cases hi : i ∈ halfTorus ax n
    · by_cases hj : j ∈ halfTorus ax n
      · exact congrArg (fun c : ℂ => c • P b i j)
          (crossing_boundary_kernel_identity
            (ax := ax) (n := n) hL h4 g hi hj)
      · simp only [P, hG b j hj, crossing_timeReflection_zero,
          mul_zero, smul_zero]
    · simp only [P, hF b i hi, zero_mul, smul_zero]
  have hfull :
      -(crossingBondMixed (ax := ax) (n := n) F G (1, 0) +
          crossingBondMixed (ax := ax) (n := n) F G (0, 1)) +
        (g : ℂ) •
          (crossingBondMixed (ax := ax) (n := n) F G (1, 1) +
            crossingBondMixed (ax := ax) (n := n) F G (1, -1)) =
        ∑ b : Fin 3, ∑ i : Site L, ∑ j : Site L, K i j • P b i j := by
    dsimp only [K]
    simp only [hstep, sub_smul, add_smul, mul_smul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum]
    module
  have hswap
      (Q : Site L → Site L → Bool → ZMod L → ZMod L → Op (Site L)) :
      (∑ i : Site L, ∑ j : Site L, ∑ side : Bool,
        ∑ x : ZMod L, ∑ y : ZMod L, Q i j side x y) =
        ∑ side : Bool, ∑ x : ZMod L, ∑ y : ZMod L,
          ∑ i : Site L, ∑ j : Site L, Q i j side x y := by
    calc
      _ = ∑ i : Site L, ∑ side : Bool, ∑ x : ZMod L,
          ∑ y : ZMod L, ∑ j : Site L, Q i j side x y := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro side hs
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.sum_comm]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro side hs
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.sum_comm]
  calc
    _ = ∑ b : Fin 3, ∑ i : Site L, ∑ j : Site L,
        K i j • P b i j := hfull
    _ = ∑ b : Fin 3, ∑ i : Site L, ∑ j : Site L,
        R i j • P b i j := by
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact hcoeff b i j
    _ = ∑ b : Fin 3, ∑ side : Bool, ∑ x : ZMod L, ∑ y : ZMod L,
        (crossingKernel g x y : ℂ) •
          P b (crossingBoundarySite ax n side x)
            (crossingBoundarySite ax n side y) := by
      apply Finset.sum_congr rfl
      intro b hb
      calc
        _ = ∑ i : Site L, ∑ j : Site L, ∑ side : Bool,
            ∑ x : ZMod L, ∑ y : ZMod L,
              if i = crossingBoundarySite ax n side x ∧
                  j = crossingBoundarySite ax n side y then
                (crossingKernel g x y : ℂ) • P b i j
              else 0 := by
          simp only [R, Finset.sum_smul, ite_smul, zero_smul]
        _ = ∑ side : Bool, ∑ x : ZMod L, ∑ y : ZMod L,
            ∑ i : Site L, ∑ j : Site L,
              if i = crossingBoundarySite ax n side x ∧
                  j = crossingBoundarySite ax n side y then
                (crossingKernel g x y : ℂ) • P b i j
              else 0 := hswap _
        _ = _ := by
          simp [ite_and]
    _ = _ := by
      rw [Finset.sum_comm]

/-- Splitting the bond squares into the two halves leaves the explicit boundary interaction. -/
private theorem neg_shiftedHamiltonian_boundary_identity
    (hL : Even L) (h4 : 4 ≤ L) (g : ℝ) (a : Fin 3)
    (h₁ h₂ : Site L → ℝ) :
    -shiftedHamiltonian g a (glue ax n h₁ h₂) =
      crossingOneSided ax n g a h₁ +
        timeReflection ax n (crossingOneSided ax n g a h₂) +
        crossingBoundaryInteraction ax n g a h₁ h₂ := by
  classical
  let F : Fin 3 → Site L → Op (Site L) :=
    fun b i => crossingHalfSpin ax n a h₁ b i
  let G : Fin 3 → Site L → Op (Site L) :=
    fun b i => crossingHalfSpin ax n a h₂ b i
  have hF : ∀ b i, SupportedOn (halfTorus ax n) (F b i) := by
    intro b i
    exact crossingHalfSpin_supportedOn a h₁ b i
  have hG : ∀ b i, SupportedOn (halfTorus ax n) (G b i) := by
    intro b i
    exact crossingHalfSpin_supportedOn a h₂ b i
  have hFzero : ∀ b i, i ∉ halfTorus ax n → F b i = 0 := by
    intro b i hi
    simp only [F, crossingHalfSpin, if_neg hi]
  have hGzero : ∀ b i, i ∉ halfTorus ax n → G b i = 0 := by
    intro b i hi
    simp only [G, crossingHalfSpin, if_neg hi]
  have hgeo :
      -(crossingBondMixed (ax := ax) (n := n) F G (1, 0) +
          crossingBondMixed (ax := ax) (n := n) F G (0, 1)) +
        (g : ℂ) •
          (crossingBondMixed (ax := ax) (n := n) F G (1, 1) +
            crossingBondMixed (ax := ax) (n := n) F G (1, -1)) =
        crossingBoundaryInteraction ax n g a h₁ h₂ := by
    exact crossingBondMixed_boundary_identity hL h4 g F G hFzero hGzero
  have hsplit :
      crossingBondEnergy g
          (fun b i => F b i + timeReflection ax n (G b (mirror ax n i))) =
        crossingBondEnergy g F +
          crossingBondEnergy g
            (fun b i => timeReflection ax n (G b (mirror ax n i))) +
          (-(crossingBondMixed (ax := ax) (n := n) F G (1, 0) +
              crossingBondMixed (ax := ax) (n := n) F G (0, 1)) +
            (g : ℂ) •
              (crossingBondMixed (ax := ax) (n := n) F G (1, 1) +
                crossingBondMixed (ax := ax) (n := n) F G (1, -1))) := by
    simp only [crossingBondEnergy, crossingBondSquares_split hL F G hF hG]
    module
  have he :
      crossingBondEnergy g
          (fun b i => F b i + timeReflection ax n (G b (mirror ax n i))) =
        crossingBondEnergy g F +
          timeReflection ax n (crossingBondEnergy g G) +
          crossingBoundaryInteraction ax n g a h₁ h₂ := by
    simpa only [crossingBondEnergy_timeReflection, hgeo] using hsplit
  have hS :
      (fun b i => shiftedSpin a (glue ax n h₁ h₂) b i) =
        (fun b i => F b i + timeReflection ax n (G b (mirror ax n i))) := by
    funext b i
    exact crossing_glue_shiftedSpin hL a h₁ h₂ b i
  have hHamiltonian (k : Site L → ℝ) :
      -shiftedHamiltonian g a k =
        crossingBondEnergy g (fun b i => shiftedSpin a k b i) +
          (3 / 2 * (L : ℂ) ^ 2 * (1 - g)) • (1 : Op (Site L)) := by
    unfold shiftedHamiltonian crossingBondEnergy crossingBondSquares
    simp only [Finset.sum_add_distrib]
    module
  have hside (k : Site L → ℝ) :
      crossingOneSided ax n g a k =
        crossingBondEnergy g (fun b i => crossingHalfSpin ax n a k b i) +
          (3 / 4 * (L : ℂ) ^ 2 * (1 - g)) • (1 : Op (Site L)) := by
    simp only [crossingOneSided, crossingBondEnergy, crossingBondSquares,
      Finset.sum_add_distrib]
  have hc :
      timeReflection ax n
          ((3 / 4 * (L : ℂ) ^ 2 * (1 - g)) • (1 : Op (Site L))) =
        (3 / 4 * (L : ℂ) ^ 2 * (1 - g)) • (1 : Op (Site L)) := by
    rw [timeReflection_smul, timeReflection_one]
    simp
  have hsideR :
      timeReflection ax n (crossingOneSided ax n g a h₂) =
        timeReflection ax n (crossingBondEnergy g G) +
          (3 / 4 * (L : ℂ) ^ 2 * (1 - g)) • (1 : Op (Site L)) := by
    rw [hside h₂, timeReflection_add, hc]
  rw [hHamiltonian, hS, he, hside h₁, hsideR]
  dsimp only [F, G]
  module

/-- For `0 ≤ g ≤ 1/2`, the shifted Hamiltonian with glued fields is one-sided terms plus a member of the cone. -/
theorem neg_shiftedHamiltonian_decomposition (hL : Even L) (h4 : 4 ≤ L) {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (a : Fin 3) (h : ι → Site L → ℝ) :
    ∃ A : ι → Op (Site L), (∀ α, SupportedOn (halfTorus ax n) (A α)) ∧ ∃ Y ∈ reflCone ax n ι,
      ∀ α γ, -shiftedHamiltonian g a (glue ax n (h α) (h γ)) = A α + timeReflection ax n (A γ) + Y α γ := by
  refine ⟨(fun α => crossingOneSided ax n g a (h α)), ?_,
    (fun α γ => crossingBoundaryInteraction ax n g a (h α) (h γ)), ?_, ?_⟩
  · intro α
    exact crossingOneSided_supportedOn g a (h α)
  · exact crossingBoundaryInteraction_mem_reflCone hg hg' a h
  · intro α γ
    exact neg_shiftedHamiltonian_boundary_identity hL h4 g a (h α) (h γ)

/-- **The main lemma.** The Boltzmann factors of the glued fields lie in the cone. -/
theorem exp_shiftedHamiltonian_mem_reflCone (hL : Even L) (h4 : 4 ≤ L) {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    [Finite ι] (a : Fin 3) (h : ι → Site L → ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    (fun α γ => NormedSpace.exp (-(β : ℂ) • shiftedHamiltonian g a (glue ax n (h α) (h γ)))) ∈ reflCone ax n ι := by
  classical
  obtain ⟨A, hA, Y, hY, hdecomp⟩ :=
    neg_shiftedHamiltonian_decomposition (ax := ax) (n := n) hL h4 hg hg' a h
  have hAβ :
      ∀ α, SupportedOn (halfTorus ax n) ((β : ℂ) • A α) := by
    intro α
    obtain ⟨b, hb⟩ := hA α
    refine ⟨(β : ℂ) • b, ?_⟩
    rw [hb]
    ext x y
    by_cases hxy : ∀ j : Site L, j ∉ halfTorus ax n → x j = y j <;>
      simp [extend, hxy]
  have hscale (α γ : ι) :
      -(β : ℂ) • shiftedHamiltonian g a (glue ax n (h α) (h γ)) =
        (β : ℂ) • A α + timeReflection ax n ((β : ℂ) • A γ) +
          (β : ℂ) • Y α γ := by
    calc
      -(β : ℂ) • shiftedHamiltonian g a (glue ax n (h α) (h γ)) =
          (β : ℂ) • (-shiftedHamiltonian g a (glue ax n (h α) (h γ))) := by
        simp only [smul_neg, neg_smul]
      _ = (β : ℂ) • (A α + timeReflection ax n (A γ) + Y α γ) := by
        rw [hdecomp α γ]
      _ = (β : ℂ) • A α + timeReflection ax n ((β : ℂ) • A γ) +
          (β : ℂ) • Y α γ := by
        rw [timeReflection_smul]
        simp [smul_add]
  simpa only [hscale] using
    (reflCone_exp_oneSided hL hAβ (reflCone_smul hY hβ))

/-- The complex staggered sign has square one. -/
private theorem stag_complex_mul_self (i : Site L) :
    (stag i : ℂ) * (stag i : ℂ) = 1 := by
  have hs : stag i * stag i = (1 : ℝ) := by
    unfold stag
    rw [← pow_two, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [← Complex.ofReal_mul, hs, Complex.ofReal_one]

/-- The zero-field square on a bond expands into a constant and the exchange. -/
private theorem shiftedSpin_zero_bond (a : Fin 3) (i j : Site L) (hij : i ≠ j) :
    (∑ b : Fin 3,
      (shiftedSpin a (0 : Site L → ℝ) b i -
        shiftedSpin a (0 : Site L → ℝ) b j) ^ 2) =
      (3 / 2 : ℂ) • (1 : Op (Site L)) -
        (2 * (stag i : ℂ) * (stag j : ℂ)) • exchange i j := by
  classical
  have hb (b : Fin 3) :
      (shiftedSpin a (0 : Site L → ℝ) b i -
        shiftedSpin a (0 : Site L → ℝ) b j) ^ 2 =
        (1 / 2 : ℂ) • (1 : Op (Site L)) -
          (2 * (stag i : ℂ) * (stag j : ℂ)) •
            (spin b i * spin b j) := by
    have hcomm : spin b j * spin b i = spin b i * spin b j :=
      (spin_commute hij b b).symm
    simp only [shiftedSpin, Pi.zero_apply, Complex.ofReal_zero, ite_self,
      zero_smul, sub_zero]
    rw [pow_two, sub_mul, mul_sub, mul_sub]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [spin_sq, spin_sq, hcomm,
      stag_complex_mul_self i, stag_complex_mul_self j]
    simp only [one_smul, smul_smul]
    module
  have hc : (∑ _b : Fin 3, (1 / 2 : ℂ)) = (3 / 2 : ℂ) := by
    norm_num
  calc
    _ = (∑ _b : Fin 3, (1 / 2 : ℂ)) • (1 : Op (Site L)) -
        (2 * (stag i : ℂ) * (stag j : ℂ)) •
          (∑ b : Fin 3, spin b i * spin b j) := by
      simp only [hb, Finset.sum_sub_distrib, Finset.sum_smul, Finset.smul_sum]
    _ = _ := by
      simp only [hc, exchange]

/-- For even side length, the zero-field shifted Hamiltonian is the original Hamiltonian. -/
theorem shiftedHamiltonian_zero (hL : Even L) (h4 : 4 ≤ L) (g : ℝ) (a : Fin 3) :
    shiftedHamiltonian g a (0 : Site L → ℝ) = hamiltonian L g := by
  classical
  haveI : Fact (1 < L) := ⟨by omega⟩
  have hsx (i : Site L) :
      stag (i + (1, 0)) = -stag i := by
    have hm : mirror false i.1 i = i + (1, 0) := by
      apply Prod.ext <;> simp [mirror] <;> ring
    simpa only [hm] using
      (stag_mirror (ax := false) (n := i.1) hL i)
  have hsy (i : Site L) :
      stag (i + (0, 1)) = -stag i := by
    have hm : mirror true i.2 i = i + (0, 1) := by
      apply Prod.ext <;> simp [mirror] <;> ring
    simpa only [hm] using
      (stag_mirror (ax := true) (n := i.2) hL i)
  have hsmy (i : Site L) :
      stag (i + (0, -1)) = -stag i := by
    have he : (i + (0, -1)) + (0, 1) = i := by
      apply Prod.ext <;> simp <;> ring
    have hh := hsy (i + (0, -1))
    rw [he] at hh
    linarith
  have hsd₁ (i : Site L) :
      stag (i + (1, 1)) = stag i := by
    have he : i + (1, 1) = (i + (1, 0)) + (0, 1) := by
      apply Prod.ext <;> simp <;> ring
    rw [he, hsy, hsx, neg_neg]
  have hsd₂ (i : Site L) :
      stag (i + (1, -1)) = stag i := by
    have he : i + (1, -1) = (i + (1, 0)) + (0, -1) := by
      apply Prod.ext <;> simp <;> ring
    rw [he, hsmy, hsx, neg_neg]
  have hne₁ (i : Site L) (t : ZMod L) :
      i ≠ i + (1, t) := by
    intro hi
    have hcoord : i.1 = i.1 + 1 := congrArg Prod.fst hi
    have hzero : (0 : ZMod L) = 1 :=
      add_left_cancel ((add_zero i.1).trans hcoord)
    exact zero_ne_one hzero
  have hne₂ (i : Site L) :
      i ≠ i + (0, 1) := by
    intro hi
    have hcoord : i.2 = i.2 + 1 := congrArg Prod.snd hi
    have hzero : (0 : ZMod L) = 1 :=
      add_left_cancel ((add_zero i.2).trans hcoord)
    exact zero_ne_one hzero
  have hneg (i j : Site L) (hij : i ≠ j) (hs : stag j = -stag i) :
      (∑ b : Fin 3,
        (shiftedSpin a (0 : Site L → ℝ) b i -
          shiftedSpin a (0 : Site L → ℝ) b j) ^ 2) =
        (3 / 2 : ℂ) • (1 : Op (Site L)) + (2 : ℂ) • exchange i j := by
    have hs' : (stag i : ℂ) * (stag j : ℂ) = -1 := by
      rw [hs, Complex.ofReal_neg, mul_neg, stag_complex_mul_self i]
    simpa only [mul_assoc, hs', mul_neg_one, neg_smul, sub_neg_eq_add] using
      (shiftedSpin_zero_bond a i j hij)
  have hpos (i j : Site L) (hij : i ≠ j) (hs : stag j = stag i) :
      (∑ b : Fin 3,
        (shiftedSpin a (0 : Site L → ℝ) b i -
          shiftedSpin a (0 : Site L → ℝ) b j) ^ 2) =
        (3 / 2 : ℂ) • (1 : Op (Site L)) - (2 : ℂ) • exchange i j := by
    have hs' : (stag i : ℂ) * (stag j : ℂ) = 1 := by
      rw [hs, stag_complex_mul_self i]
    simpa only [mul_assoc, hs', mul_one] using
      (shiftedSpin_zero_bond a i j hij)
  have hx (i : Site L) :
      (∑ b : Fin 3,
        (shiftedSpin a (0 : Site L → ℝ) b i -
          shiftedSpin a (0 : Site L → ℝ) b (i + (1, 0))) ^ 2) =
        (3 / 2 : ℂ) • (1 : Op (Site L)) +
          (2 : ℂ) • exchange i (i + (1, 0)) :=
    hneg i (i + (1, 0)) (hne₁ i 0) (hsx i)
  have hy (i : Site L) :
      (∑ b : Fin 3,
        (shiftedSpin a (0 : Site L → ℝ) b i -
          shiftedSpin a (0 : Site L → ℝ) b (i + (0, 1))) ^ 2) =
        (3 / 2 : ℂ) • (1 : Op (Site L)) +
          (2 : ℂ) • exchange i (i + (0, 1)) :=
    hneg i (i + (0, 1)) (hne₂ i) (hsy i)
  have hd₁ (i : Site L) :
      (∑ b : Fin 3,
        (shiftedSpin a (0 : Site L → ℝ) b i -
          shiftedSpin a (0 : Site L → ℝ) b (i + (1, 1))) ^ 2) =
        (3 / 2 : ℂ) • (1 : Op (Site L)) -
          (2 : ℂ) • exchange i (i + (1, 1)) :=
    hpos i (i + (1, 1)) (hne₁ i 1) (hsd₁ i)
  have hd₂ (i : Site L) :
      (∑ b : Fin 3,
        (shiftedSpin a (0 : Site L → ℝ) b i -
          shiftedSpin a (0 : Site L → ℝ) b (i + (1, -1))) ^ 2) =
        (3 / 2 : ℂ) • (1 : Op (Site L)) -
          (2 : ℂ) • exchange i (i + (1, -1)) :=
    hpos i (i + (1, -1)) (hne₁ i (-1)) (hsd₂ i)
  have hcard : (Fintype.card (Site L) : ℂ) = (L : ℂ) ^ 2 := by
    simp [Site, pow_two]
  have hconst :
      (∑ _i : Site L, (3 / 2 : ℂ) • (1 : Op (Site L))) =
        ((3 / 2 : ℂ) * (L : ℂ) ^ 2) • (1 : Op (Site L)) := by
    rw [← Finset.sum_smul]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hcard]
    congr 1
    ring
  unfold shiftedHamiltonian hamiltonian
  simp only [Finset.sum_add_distrib, hx, hy, hd₁, hd₂,
    Finset.sum_sub_distrib, hconst]
  simp only [← Finset.smul_sum]
  module

theorem exp_hamiltonian_mem_reflCone (hL : Even L) (h4 : 4 ≤ L) {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    [Finite ι] {β : ℝ} (hβ : 0 ≤ β) :
    (fun _ _ => NormedSpace.exp (-(β : ℂ) • hamiltonian L g)) ∈ reflCone ax n ι := by
  have hglue : glue ax n (0 : Site L → ℝ) 0 = 0 := by
    funext i
    simp [glue]
  simpa only [hglue, shiftedHamiltonian_zero hL h4 g (0 : Fin 3)] using
    (exp_shiftedHamiltonian_mem_reflCone (ax := ax) (n := n)
      hL h4 hg hg' (0 : Fin 3) (fun _ : ι => (0 : Site L → ℝ)) hβ)

end J1J2NeelLRO
