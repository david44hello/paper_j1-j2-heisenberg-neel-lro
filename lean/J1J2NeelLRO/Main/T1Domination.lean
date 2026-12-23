-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Spin.Crossing
public import J1J2NeelLRO.Spin.Ground
import all J1J2NeelLRO.Spin.Crossing

/-!
# Theorem 1.1 (1): Gaussian domination
-/

public section

open Matrix Finset Complex
open scoped ComplexOrder

namespace J1J2NeelLRO

variable {L : ℕ} [NeZero L] {g : ℝ}

/-- The dispersion splits into the unfrustrated contribution and a nonnegative correction. -/
theorem dispersion_decomposition (g : ℝ) (k : ℝ × ℝ) :
    dispersion g k =
      2 * (1 - 2 * g) * (2 - Real.cos k.1 - Real.cos k.2) +
        4 * g * (1 - Real.cos k.1) * (1 - Real.cos k.2) := by
  unfold dispersion
  ring

/-- For nonnegative frustration, the dispersion dominates the rescaled unfrustrated dispersion. -/
theorem dispersion_lower_bound (hg : 0 ≤ g) (k : ℝ × ℝ) :
    (1 - 2 * g) * dispersion 0 k ≤ dispersion g k := by
  have h₁ : 0 ≤ 1 - Real.cos k.1 :=
    sub_nonneg.mpr (Real.cos_le_one k.1)
  have h₂ : 0 ≤ 1 - Real.cos k.2 :=
    sub_nonneg.mpr (Real.cos_le_one k.2)
  have hnonneg :
      0 ≤ 4 * g * (1 - Real.cos k.1) * (1 - Real.cos k.2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hg) h₁) h₂
  have hz : dispersion 0 k = 2 * (2 - Real.cos k.1 - Real.cos k.2) := by
    simp [dispersion]
  rw [dispersion_decomposition g k, hz]
  nlinarith only [hnonneg]

/-- The cosine of a nonzero momentum number is strictly smaller than one. -/
private theorem cos_lt_one_of_ne_zero {z : ZMod L} (hz : z ≠ 0) :
    Real.cos (2 * Real.pi * z.valMinAbs / L) < 1 := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hmem := z.valMinAbs_mem_Ioc
  have hv : z.valMinAbs ≠ 0 := by rwa [Ne, ZMod.valMinAbs_eq_zero]
  have h1 : -(L : ℝ) < z.valMinAbs * 2 := by exact_mod_cast hmem.1
  have h2 : (z.valMinAbs : ℝ) * 2 ≤ L := by exact_mod_cast hmem.2
  have hpi := Real.pi_pos
  have h1' := mul_lt_mul_of_pos_left h1 hpi
  have h2' := mul_le_mul_of_nonneg_left h2 hpi.le
  have h3 := mul_pos hpi hL
  refine lt_of_le_of_ne (Real.cos_le_one _) fun h => ?_
  rw [Real.cos_eq_one_iff_of_lt_of_lt] at h
  · have h0 : (z.valMinAbs : ℝ) = 0 := by
      rcases div_eq_zero_iff.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · linarith
        · exact h
      · linarith
    exact hv (by exact_mod_cast h0)
  · rw [lt_div_iff₀ hL]; linarith
  · rw [div_lt_iff₀ hL]; linarith

/-- A nonzero momentum has a coordinate whose cosine is strictly smaller than one. -/
private theorem cos_angle_lt_one_of_ne_zero {q : Site L} (hq : q ≠ 0) :
    Real.cos (angle q).1 < 1 ∨ Real.cos (angle q).2 < 1 := by
  by_cases h : q.1 = 0
  · exact Or.inr (cos_lt_one_of_ne_zero fun h' => hq (Prod.ext h h'))
  · exact Or.inl (cos_lt_one_of_ne_zero h)

/-- The unfrustrated dispersion is strictly positive away from zero momentum. -/
theorem dispersion_zero_angle_pos {q : Site L} (hq : q ≠ 0) :
    0 < dispersion 0 (angle q) := by
  have h₁ := Real.cos_le_one (angle q).1
  have h₂ := Real.cos_le_one (angle q).2
  rcases cos_angle_lt_one_of_ne_zero hq with h | h
  · unfold dispersion
    nlinarith
  · unfold dispersion
    nlinarith

/-- Subtracting a constant field does not change a difference of shifted spins. -/
private theorem shiftedSpin_const_sub (a : Fin 3) (c : ℝ) (b : Fin 3)
    (i j : Site L) :
    shiftedSpin a (fun _ => c) b i - shiftedSpin a (fun _ => c) b j =
      (stag i : ℂ) • spin b i - (stag j : ℂ) • spin b j := by
  classical
  by_cases hba : b = a <;> simp [shiftedSpin, hba]

/-- A constant field leaves the shifted Hamiltonian equal to the original Hamiltonian. -/
theorem shiftedHamiltonian_const (hL : Even L) (h4 : 4 ≤ L) (g : ℝ) (a : Fin 3) (c : ℝ) :
    shiftedHamiltonian g a (fun _ => c) = hamiltonian L g := by
  calc
    shiftedHamiltonian g a (fun _ => c) =
        shiftedHamiltonian g a (fun _ => (0 : ℝ)) := by
      simp only [shiftedHamiltonian, shiftedSpin_const_sub]
    _ = hamiltonian L g := shiftedHamiltonian_zero hL h4 g a

/-- Partition functions of glued fields form a positive semidefinite matrix. -/
theorem glued_partition_posSemidef {ι : Type} [Fintype ι]
    (ax : Bool) (n : ZMod L) (hL : Even L) (h4 : 4 ≤ L)
    (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (a : Fin 3) (h : ι → Site L → ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    (Matrix.of fun α γ =>
      (NormedSpace.exp
        (-(β : ℂ) • shiftedHamiltonian g a (glue ax n (h α) (h γ)))).trace).PosSemidef := by
  apply reflCone_trace_posSemidef hL
  exact exp_shiftedHamiltonian_mem_reflCone hL h4 hg hg' a h hβ

/-- The shifted Hamiltonian is Hermitian for every real field. -/
theorem shiftedHamiltonian_isHermitian (g : ℝ) (a : Fin 3) (h : Site L → ℝ) :
    (shiftedHamiltonian g a h).IsHermitian := by
  have hs : ∀ b i, (shiftedSpin a h b i)ᴴ = shiftedSpin a h b i := by
    intro b i
    unfold shiftedSpin
    split_ifs <;> simp [conjTranspose_sub, conjTranspose_smul, (spin_isHermitian b i).eq]
  unfold Matrix.IsHermitian shiftedHamiltonian
  simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_sum, conjTranspose_add,
    conjTranspose_pow, hs, conjTranspose_one]
  congr 2 <;> simp

/-! ### Nearest pairs and mirrors -/

/-- The site `j` is one of the four nearest neighbors of `i`. -/
private def Near (i j : Site L) : Prop :=
  j = i + (1, 0) ∨ j = i - (1, 0) ∨ j = i + (0, 1) ∨ j = i - (0, 1)

omit [NeZero L] in
private theorem Near.symm {i j : Site L} (h : Near i j) : Near j i := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [Near]

omit [NeZero L] in
private theorem Near.mirror (ax : Bool) (n : ZMod L) {i j : Site L} (h : Near i j) :
    Near (mirror ax n i) (mirror ax n j) := by
  cases ax
  · rcases h with rfl | rfl | rfl | rfl
    · right; left; ext <;> simp [J1J2NeelLRO.mirror]; ring
    · left; ext <;> simp [J1J2NeelLRO.mirror]; ring
    · right; right; left; ext <;> simp [J1J2NeelLRO.mirror]
    · right; right; right; ext <;> simp [J1J2NeelLRO.mirror]
  · rcases h with rfl | rfl | rfl | rfl
    · left; ext <;> simp [J1J2NeelLRO.mirror]
    · right; left; ext <;> simp [J1J2NeelLRO.mirror]
    · right; right; right; ext <;> simp [J1J2NeelLRO.mirror]; ring
    · right; right; left; ext <;> simp [J1J2NeelLRO.mirror]; ring

private theorem near_mirror_iff (ax : Bool) (n : ZMod L) (i j : Site L) :
    Near (mirror ax n i) (mirror ax n j) ↔ Near i j :=
  ⟨fun h => by simpa only [mirror_mirror] using h.mirror ax n, fun h => h.mirror ax n⟩

omit [NeZero L] in
private theorem val_one_of_four_le (h4 : 4 ≤ L) : (1 : ZMod L).val = 1 := by
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]

/-- A step to the right that leaves the half ends at the mirror image. -/
private theorem cross_succ (hL : Even L) (h4 : 4 ≤ L) {x n : ZMod L}
    (hx : (x - (n + 1)).val < L / 2) (hx' : ¬ (x + 1 - (n + 1)).val < L / 2) :
    x + 1 = 2 * n + 1 - x := by
  obtain ⟨t, ht⟩ : ∃ t, t = x - (n + 1) := ⟨_, rfl⟩
  have h1 : x + 1 - (n + 1) = t + 1 := by rw [ht]; ring
  rw [h1] at hx'
  rw [← ht] at hx
  have hone := val_one_of_four_le h4
  have hval : (t + 1).val = t.val + 1 := by
    rw [ZMod.val_add_of_lt (by omega), hone]
  have hhalf : t.val + 1 = L / 2 := by omega
  have h2 : (2 : ZMod L) * (t + 1) = 0 := by
    have h3 : ((2 * (t.val + 1) : ℕ) : ZMod L) = 0 := by
      rw [hhalf, Nat.two_mul_div_two_of_even hL, ZMod.natCast_self]
    simpa using h3
  linear_combination h2 - 2 * ht

/-- A step to the left that leaves the half ends at the mirror image. -/
private theorem cross_pred (h4 : 4 ≤ L) {x n : ZMod L}
    (hx : (x - (n + 1)).val < L / 2) (hx' : ¬ (x - 1 - (n + 1)).val < L / 2) :
    x - 1 = 2 * n + 1 - x := by
  obtain ⟨t, ht⟩ : ∃ t, t = x - (n + 1) := ⟨_, rfl⟩
  have h1 : x - 1 - (n + 1) = t - 1 := by rw [ht]; ring
  rw [h1] at hx'
  rw [← ht] at hx
  have hone := val_one_of_four_le h4
  have h0 : t = 0 := by
    by_contra hne
    have hpos : t.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
    have hval : (t - 1).val = t.val - 1 := by
      rw [ZMod.val_sub (by omega), hone]
    omega
  linear_combination 2 * h0 - 2 * ht

/-- A nearest pair that crosses the mirror consists of mirror images. -/
private theorem Near.eq_mirror (hL : Even L) (h4 : 4 ≤ L) {ax : Bool} {n : ZMod L} {i j : Site L}
    (hN : Near i j) (hi : i ∈ halfTorus ax n) (hj : j ∉ halfTorus ax n) : j = J1J2NeelLRO.mirror ax n i := by
  cases ax
  · simp only [halfTorus, Set.mem_ofPred_eq, Bool.false_eq_true, ite_false] at hi hj
    rcases hN with rfl | rfl | rfl | rfl
    · exact Prod.ext (by simpa [J1J2NeelLRO.mirror] using cross_succ hL h4 hi hj)
        (by simp [J1J2NeelLRO.mirror])
    · exact Prod.ext (by simpa [J1J2NeelLRO.mirror] using cross_pred h4 hi hj)
        (by simp [J1J2NeelLRO.mirror])
    · exact absurd (by simpa using hi) hj
    · exact absurd (by simpa using hi) hj
  · simp only [halfTorus, Set.mem_ofPred_eq, ite_true] at hi hj
    rcases hN with rfl | rfl | rfl | rfl
    · exact absurd (by simpa using hi) hj
    · exact absurd (by simpa using hi) hj
    · exact Prod.ext (by simp [J1J2NeelLRO.mirror])
        (by simpa [J1J2NeelLRO.mirror] using cross_succ hL h4 hi hj)
    · exact Prod.ext (by simp [J1J2NeelLRO.mirror])
        (by simpa [J1J2NeelLRO.mirror] using cross_pred h4 hi hj)

/-- Every nearest pair is separated by some mirror. -/
private theorem Near.exists_separating (h4 : 4 ≤ L) {i j : Site L} (hN : Near i j) :
    ∃ ax n, (i ∈ halfTorus ax n ∧ j ∉ halfTorus ax n) ∨ (j ∈ halfTorus ax n ∧ i ∉ halfTorus ax n) := by
  have hone := val_one_of_four_le h4
  have hin : ∀ x : ZMod L, (x - (x - 1 + 1)).val < L / 2 := by
    intro x
    rw [show x - (x - 1 + 1) = 0 by ring, ZMod.val_zero]
    omega
  have hout : ∀ x : ZMod L, ¬ (x - 1 - (x - 1 + 1)).val < L / 2 := by
    intro x
    have h1 : (1 : ZMod L) ≠ 0 := by
      intro h
      rw [h, ZMod.val_zero] at hone
      omega
    rw [show x - 1 - (x - 1 + 1) = -1 by ring, ZMod.neg_val, ite_eq_right h1, hone]
    omega
  have hleft : ∀ i : Site L, i ∈ halfTorus false (i.1 - 1) ∧ i - (1, 0) ∉ halfTorus false (i.1 - 1) := by
    intro i
    exact ⟨by simpa only [halfTorus, Set.mem_ofPred_eq, Bool.false_eq_true, ite_false] using hin i.1,
      by simpa only [halfTorus, Set.mem_ofPred_eq, Bool.false_eq_true, ite_false, Prod.fst_sub] using hout i.1⟩
  have hdown : ∀ i : Site L, i ∈ halfTorus true (i.2 - 1) ∧ i - (0, 1) ∉ halfTorus true (i.2 - 1) := by
    intro i
    exact ⟨by simpa only [halfTorus, Set.mem_ofPred_eq, ite_true] using hin i.2,
      by simpa only [halfTorus, Set.mem_ofPred_eq, ite_true, Prod.snd_sub] using hout i.2⟩
  rcases hN with rfl | rfl | rfl | rfl
  · refine ⟨false, (i + (1, 0)).1 - 1, Or.inr ?_⟩
    have h := hleft (i + (1, 0))
    rwa [show i + (1, 0) - (1, 0) = i from add_sub_cancel_right i _] at h
  · exact ⟨false, i.1 - 1, Or.inl (hleft i)⟩
  · refine ⟨true, (i + (0, 1)).2 - 1, Or.inr ?_⟩
    have h := hdown (i + (0, 1))
    rwa [show i + (0, 1) - (0, 1) = i from add_sub_cancel_right i _] at h
  · exact ⟨true, i.2 - 1, Or.inl (hdown i)⟩

open Classical in
/-- The number of ordered nearest pairs on which the field takes two different values. -/
private noncomputable def unequalPairs (f : Site L → ℝ) : ℕ :=
  ∑ p : Site L × Site L, if Near p.1 p.2 ∧ f p.1 ≠ f p.2 then 1 else 0

/-- If the field differs across the mirror, then its two symmetrizations together have fewer unequal pairs than twice
the field itself. -/
private theorem unequalPairs_glue_lt (hL : Even L) (h4 : 4 ≤ L) (ax : Bool) (n : ZMod L) (f : Site L → ℝ)
    {i₀ j₀ : Site L} (hN : Near i₀ j₀) (hi : i₀ ∈ halfTorus ax n) (hj : j₀ ∉ halfTorus ax n) (hf : f i₀ ≠ f j₀) :
    unequalPairs (glue ax n f f) + unequalPairs (glue ax n (f ∘ mirror ax n) (f ∘ mirror ax n)) <
      2 * unequalPairs f := by
  classical
  have hre : unequalPairs f = ∑ p : Site L × Site L,
      if Near p.1 p.2 ∧ f (mirror ax n p.1) ≠ f (mirror ax n p.2) then 1 else 0 := by
    unfold unequalPairs
    let e : Site L ≃ Site L := ⟨mirror ax n, mirror ax n, mirror_mirror, mirror_mirror⟩
    refine Fintype.sum_equiv (Equiv.prodCongr e e) _ _ fun p => ?_
    simp [e, near_mirror_iff, mirror_mirror]
  have hcross : ∀ i j, Near i j → i ∈ halfTorus ax n → j ∉ halfTorus ax n →
      glue ax n f f i = glue ax n f f j ∧
        glue ax n (f ∘ mirror ax n) (f ∘ mirror ax n) i = glue ax n (f ∘ mirror ax n) (f ∘ mirror ax n) j := by
    intro i j hN hi hj
    obtain rfl := hN.eq_mirror hL h4 hi hj
    simp [glue, hi, hj, mirror_mirror]
  have htwo : 2 * unequalPairs f = ∑ p : Site L × Site L,
      ((if Near p.1 p.2 ∧ f p.1 ≠ f p.2 then 1 else 0) +
        if Near p.1 p.2 ∧ f (mirror ax n p.1) ≠ f (mirror ax n p.2) then 1 else 0) := by
    rw [sum_add_distrib, ← hre, two_mul]
    rfl
  rw [htwo]
  unfold unequalPairs
  rw [← sum_add_distrib]
  refine Finset.sum_lt_sum (fun p _ => ?_) ⟨(i₀, j₀), mem_univ _, ?_⟩
  · obtain ⟨i, j⟩ := p
    by_cases hN : Near i j
    · by_cases hi : i ∈ halfTorus ax n <;> by_cases hj : j ∈ halfTorus ax n
      · simp [glue, hi, hj]
      · have h := hcross i j hN hi hj
        simp [h.1, h.2]
      · have h := hcross j i hN.symm hj hi
        simp [h.1, h.2]
      · simp only [glue, hi, hj, ite_false, Function.comp_apply, mirror_mirror]
        exact (add_comm _ _).le
    · simp [hN]
  · have h := hcross i₀ j₀ hN hi hj
    simp [h.1, h.2, hN, hf]

/-- A field without unequal nearest pairs is constant. -/
private theorem eq_const_of_near {f : Site L → ℝ} (hf : ∀ i j, Near i j → f i = f j) (i : Site L) : f i = f 0 := by
  have h1 : ∀ (m : ℕ) (y : ZMod L), f ((m : ZMod L), y) = f (0, y) := by
    intro m y
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← ih]
      exact (hf _ _ (Or.inl (by simp))).symm
  have h2 : ∀ m : ℕ, f (0, (m : ZMod L)) = f 0 := by
    intro m
    induction m with
    | zero => simp [← Prod.mk_zero_zero]
    | succ m ih =>
      rw [← ih]
      exact (hf _ _ (Or.inr (Or.inr (Or.inl (by simp))))).symm
  have h3 := h1 i.1.val i.2
  have h4 := h2 i.2.val
  rw [ZMod.natCast_zmod_val] at h3 h4
  exact h3.trans h4

/-- Gluing a field to its mirror image gives the field back. -/
private theorem glue_comp_mirror_right (ax : Bool) (n : ZMod L) (f : Site L → ℝ) :
    glue ax n f (f ∘ mirror ax n) = f := by
  funext i
  simp [glue, mirror_mirror]

omit [NeZero L] in
private theorem glue_comp_mirror_left (ax : Bool) (n : ZMod L) (f : Site L → ℝ) :
    glue ax n (f ∘ mirror ax n) f = f ∘ mirror ax n := by
  funext i
  simp [glue]

omit [NeZero L] in
/-- Both symmetrizations of a field are the field composed with a map of the sites. -/
private theorem glue_self (ax : Bool) (n : ZMod L) (f : Site L → ℝ) :
    ∃ ρ : Site L → Site L, ∀ σ : Site L → Site L, glue ax n (f ∘ σ) (f ∘ σ) = f ∘ (σ ∘ ρ) := by
  refine ⟨fun i => if i ∈ halfTorus ax n then i else mirror ax n i, fun σ => ?_⟩
  funext i
  simp only [glue, Function.comp_apply]
  split_ifs <;> rfl

/-- The partition function, as a real number. -/
private noncomputable def partitionRe (g : ℝ) (a : Fin 3) (β : ℝ) (f : Site L → ℝ) : ℝ :=
  (NormedSpace.exp (-(β : ℂ) • shiftedHamiltonian g a f)).trace.re

private theorem partitionRe_spec (g : ℝ) (a : Fin 3) (β : ℝ) (f : Site L → ℝ) :
    0 < partitionRe g a β f ∧
      (NormedSpace.exp (-(β : ℂ) • shiftedHamiltonian g a f)).trace = (partitionRe g a β f : ℂ) := by
  have h := Complex.lt_def.mp (trace_exp_pos (shiftedHamiltonian_isHermitian g a f) β)
  exact ⟨h.1, Complex.ext rfl (by simpa using h.2.symm)⟩

/-- The mirror estimate `Z(h)² ≤ Z(h^L) Z(h^R)`. -/
private theorem partitionRe_sq_le (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (a : Fin 3) {β : ℝ} (hβ : 0 ≤ β) (ax : Bool) (n : ZMod L) (f : Site L → ℝ) :
    partitionRe g a β f ^ 2 ≤ partitionRe g a β (glue ax n f f) *
      partitionRe g a β (glue ax n (f ∘ mirror ax n) (f ∘ mirror ax n)) := by
  have hP := glued_partition_posSemidef ax n hL h4 hg hg' a ![f, f ∘ mirror ax n] hβ
  have hsym := hP.isHermitian.apply 0 1
  have hdet := hP.det_nonneg
  rw [det_fin_two] at hdet
  simp only [of_apply, cons_val_zero, cons_val_one, glue_comp_mirror_right, glue_comp_mirror_left,
    (partitionRe_spec g a β _).2] at hsym hdet
  have hsym' : partitionRe g a β (f ∘ mirror ax n) = partitionRe g a β f := by
    simpa using hsym
  rw [hsym'] at hdet
  have h : (0 : ℝ) ≤ partitionRe g a β (glue ax n f f) *
      partitionRe g a β (glue ax n (f ∘ mirror ax n) (f ∘ mirror ax n)) -
        partitionRe g a β f * partitionRe g a β f := by
    exact_mod_cast hdet
  nlinarith only [h]

/-- The partition function with a field is positive and at most the one without a field. -/
private theorem gaussian_partition_bound
    (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (a : Fin 3) (h : Site L → ℝ) (β : ℝ) (hβ : 0 < β) :
    0 < (NormedSpace.exp (-(β : ℂ) • shiftedHamiltonian g a h)).trace ∧
      (NormedSpace.exp (-(β : ℂ) • shiftedHamiltonian g a h)).trace ≤
        (NormedSpace.exp (-(β : ℂ) • hamiltonian L g)).trace := by
  classical
  refine ⟨trace_exp_pos (shiftedHamiltonian_isHermitian g a h) β, ?_⟩
  obtain ⟨σ₀, hσ₀⟩ := Finite.exists_max fun σ : Site L → Site L => partitionRe g a β (h ∘ σ)
  obtain ⟨σ, hσ, hmin⟩ := Finset.exists_min_image
    (univ.filter fun σ : Site L → Site L => partitionRe g a β (h ∘ σ) = partitionRe g a β (h ∘ σ₀))
    (fun σ => unequalPairs (h ∘ σ)) ⟨σ₀, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hσ hmin
  have hsep : ∀ ax n i j, Near i j → i ∈ halfTorus ax n → j ∉ halfTorus ax n → (h ∘ σ) i = (h ∘ σ) j := by
    intro ax n i j hN hi hj
    by_contra hne
    have hlt := unequalPairs_glue_lt hL h4 ax n (h ∘ σ) hN hi hj hne
    have hsq := partitionRe_sq_le hL h4 hg hg' a hβ.le ax n (h ∘ σ)
    obtain ⟨ρ, hρ⟩ := glue_self ax n h
    rw [Function.comp_assoc, hρ, hρ] at hlt hsq
    have hM := (partitionRe_spec g a β (h ∘ σ₀)).1
    have hl := hσ₀ (σ ∘ ρ)
    have hr := hσ₀ ((σ ∘ mirror ax n) ∘ ρ)
    have hl0 := (partitionRe_spec g a β (h ∘ (σ ∘ ρ))).1
    have hr0 := (partitionRe_spec g a β (h ∘ ((σ ∘ mirror ax n) ∘ ρ))).1
    rw [hσ] at hsq
    have hl' : partitionRe g a β (h ∘ (σ ∘ ρ)) = partitionRe g a β (h ∘ σ₀) :=
      le_antisymm hl (by nlinarith)
    have hr' : partitionRe g a β (h ∘ ((σ ∘ mirror ax n) ∘ ρ)) = partitionRe g a β (h ∘ σ₀) :=
      le_antisymm hr (by nlinarith)
    have h1 := hmin _ hl'
    have h2 := hmin _ hr'
    omega
  have hnear : ∀ i j, Near i j → (h ∘ σ) i = (h ∘ σ) j := by
    intro i j hN
    obtain ⟨ax, n, ⟨hi, hj⟩ | ⟨hj, hi⟩⟩ := hN.exists_separating h4
    · exact hsep ax n i j hN hi hj
    · exact (hsep ax n j i hN.symm hj hi).symm
  have hconst : h ∘ σ = fun _ => (h ∘ σ) 0 := funext (eq_const_of_near hnear)
  have hle : partitionRe g a β h ≤ partitionRe g a β (h ∘ σ) := by
    rw [hσ]
    exact hσ₀ id
  calc (NormedSpace.exp (-(β : ℂ) • shiftedHamiltonian g a h)).trace
      = (partitionRe g a β h : ℂ) := (partitionRe_spec g a β h).2
    _ ≤ (partitionRe g a β (h ∘ σ) : ℂ) := by exact_mod_cast hle
    _ = (NormedSpace.exp (-(β : ℂ) • shiftedHamiltonian g a (h ∘ σ))).trace :=
        (partitionRe_spec g a β (h ∘ σ)).2.symm
    _ = (NormedSpace.exp (-(β : ℂ) • hamiltonian L g)).trace := by
        rw [hconst, shiftedHamiltonian_const hL h4]

/-! ### The expansion of the squares -/

/-- The second difference of a field in the direction `e`. -/
private noncomputable def secondDiff (e : Site L) (f : Site L → ℂ) (i : Site L) : ℂ :=
  2 * f i - f (i + e) - f (i - e)

/-- Summation by parts on the torus. -/
private theorem sum_diff_smul_diff {M : Type*} [AddCommGroup M] [Module ℂ M] (f : Site L → ℂ) (X : Site L → M)
    (e : Site L) :
    ∑ i, (f i - f (i + e)) • (X i - X (i + e)) = ∑ i, secondDiff e f i • X i := by
  have h : ∑ i, (f i - f (i + e)) • X (i + e) = ∑ i, (f (i - e) - f i) • X i :=
    Fintype.sum_equiv (Equiv.addRight e) _ _ fun i => by simp
  simp only [smul_sub, Finset.sum_sub_distrib]
  rw [h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_smul]
  congr 1
  unfold secondDiff
  ring

/-- One pair: the squares with a field, expanded in the field. -/
private theorem sum_shiftedSpin_sq (a : Fin 3) (h : Site L → ℝ) (i j : Site L) :
    ∑ b, (shiftedSpin a h b i - shiftedSpin a h b j) ^ 2 =
      ∑ b, (shiftedSpin a 0 b i - shiftedSpin a 0 b j) ^ 2 -
        (2 : ℂ) • (((h i : ℂ) - h j) • ((stag i : ℂ) • spin a i - (stag j : ℂ) • spin a j)) +
        (((h i : ℂ) - h j) * ((h i : ℂ) - h j)) • 1 := by
  have key : ∀ b, (shiftedSpin a h b i - shiftedSpin a h b j) ^ 2 =
      (shiftedSpin a 0 b i - shiftedSpin a 0 b j) ^ 2 +
        if b = a then -((2 : ℂ) • (((h i : ℂ) - h j) • ((stag i : ℂ) • spin a i - (stag j : ℂ) • spin a j))) +
          (((h i : ℂ) - h j) * ((h i : ℂ) - h j)) • 1 else 0 := by
    intro b
    by_cases hb : b = a
    · subst hb
      have h0 : shiftedSpin b 0 b i - shiftedSpin b 0 b j = (stag i : ℂ) • spin b i - (stag j : ℂ) • spin b j := by
        simp [shiftedSpin]
      have h1 : shiftedSpin b h b i - shiftedSpin b h b j =
          ((stag i : ℂ) • spin b i - (stag j : ℂ) • spin b j) - ((h i : ℂ) - h j) • 1 := by
        simp only [shiftedSpin, ite_true, sub_smul]
        abel
      rw [h0, h1, ite_eq_left rfl]
      generalize (stag i : ℂ) • spin b i - (stag j : ℂ) • spin b j = D
      generalize (h i : ℂ) - h j = c
      rw [sq, sq, sub_mul, mul_sub, mul_sub]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
      module
    · simp [shiftedSpin, hb]
  simp only [key, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  abel

/-- The squares of all pairs in the direction `e`. -/
private noncomputable def pairSquares (a : Fin 3) (h : Site L → ℝ) (e : Site L) : Op (Site L) :=
  ∑ i, ∑ b, (shiftedSpin a h b i - shiftedSpin a h b (i + e)) ^ 2

private theorem pairSquares_expansion (a : Fin 3) (h : Site L → ℝ) (e : Site L) :
    pairSquares a h e = pairSquares a 0 e -
      (2 : ℂ) • ∑ i, secondDiff e (fun j => (h j : ℂ)) i • ((stag i : ℂ) • spin a i) +
        (∑ i, secondDiff e (fun j => (h j : ℂ)) i * (h i : ℂ)) • 1 := by
  have h1 := sum_diff_smul_diff (fun j => (h j : ℂ)) (fun i => (stag i : ℂ) • spin a i) e
  have h2 := sum_diff_smul_diff (fun j => (h j : ℂ)) (fun j => (h j : ℂ)) e
  simp only [smul_eq_mul] at h2
  rw [← h1, ← h2]
  unfold pairSquares
  simp only [sum_shiftedSpin_sq a h, sum_add_distrib, sum_sub_distrib, Finset.smul_sum, Finset.sum_smul]

private theorem shiftedHamiltonian_eq_pairSquares (g : ℝ) (a : Fin 3) (h : Site L → ℝ) :
    shiftedHamiltonian g a h =
      (1 / 2 : ℂ) • (pairSquares a h (1, 0) + pairSquares a h (0, 1)) -
        (g / 2 : ℂ) • (pairSquares a h (1, 1) + pairSquares a h (1, -1)) -
        (3 / 2 * (L : ℂ) ^ 2 * (1 - g)) • 1 := by
  simp only [shiftedHamiltonian, pairSquares, sum_add_distrib]

omit [NeZero L] in
private theorem couplingForm_eq_secondDiff (g : ℝ) (f : Site L → ℂ) (i : Site L) :
    couplingForm g f i = secondDiff (1, 0) f i + secondDiff (0, 1) f i -
      g * (secondDiff (1, 1) f i + secondDiff (1, -1) f i) := by
  unfold couplingForm secondDiff
  ring

/-- The expansion (2.4) of the shifted Hamiltonian in the field. -/
private theorem shiftedHamiltonian_expansion
    (hL : Even L) (h4 : 4 ≤ L) (g : ℝ) (a : Fin 3) (h : Site L → ℝ) :
    shiftedHamiltonian g a h = hamiltonian L g -
      ∑ i, (couplingForm g (fun j => (h j : ℂ)) i * (stag i : ℂ)) • spin a i +
      (1 / 2 * ∑ i, (h i : ℂ) * couplingForm g (fun j => (h j : ℂ)) i) • 1 := by
  have h1 : ∑ i, (couplingForm g (fun j => (h j : ℂ)) i * (stag i : ℂ)) • spin a i =
      ∑ i, secondDiff (1, 0) (fun j => (h j : ℂ)) i • ((stag i : ℂ) • spin a i) +
        ∑ i, secondDiff (0, 1) (fun j => (h j : ℂ)) i • ((stag i : ℂ) • spin a i) -
        (g : ℂ) • (∑ i, secondDiff (1, 1) (fun j => (h j : ℂ)) i • ((stag i : ℂ) • spin a i) +
          ∑ i, secondDiff (1, -1) (fun j => (h j : ℂ)) i • ((stag i : ℂ) • spin a i)) := by
    rw [← sum_add_distrib, ← sum_add_distrib, Finset.smul_sum, ← sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [couplingForm_eq_secondDiff]
    module
  have h2 : ∑ i, (h i : ℂ) * couplingForm g (fun j => (h j : ℂ)) i =
      ∑ i, secondDiff (1, 0) (fun j => (h j : ℂ)) i * (h i : ℂ) +
        ∑ i, secondDiff (0, 1) (fun j => (h j : ℂ)) i * (h i : ℂ) -
        (g : ℂ) * (∑ i, secondDiff (1, 1) (fun j => (h j : ℂ)) i * (h i : ℂ) +
          ∑ i, secondDiff (1, -1) (fun j => (h j : ℂ)) i * (h i : ℂ)) := by
    rw [← sum_add_distrib, ← sum_add_distrib, Finset.mul_sum, ← sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [couplingForm_eq_secondDiff]
    ring
  rw [h1, h2, ← shiftedHamiltonian_zero hL h4 g a, shiftedHamiltonian_eq_pairSquares g a h,
    shiftedHamiltonian_eq_pairSquares g a 0, pairSquares_expansion a h (1, 0), pairSquares_expansion a h (0, 1),
    pairSquares_expansion a h (1, 1), pairSquares_expansion a h (1, -1)]
  module

/-! ### Plane waves -/

/-- One factor of a plane wave: the character of `ZMod L` with the momentum number `z`. -/
private noncomputable def wave (z x : ZMod L) : ℂ :=
  Complex.exp (I * (((2 * Real.pi * z.valMinAbs / L : ℝ) : ℂ) * (x.val : ℂ)))

/-- The value of the character does not depend on the integer that represents the residue. -/
private theorem wave_intCast (z : ZMod L) (m : ℤ) :
    wave z (m : ZMod L) = Complex.exp (I * (((2 * Real.pi * z.valMinAbs / L : ℝ) : ℂ) * (m : ℂ))) := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  obtain ⟨t, ht⟩ : (L : ℤ) ∣ m - ((m : ZMod L).val : ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp
  have hm : (m : ℂ) = ((m : ZMod L).val : ℂ) + L * t := by
    have h : m = ((m : ZMod L).val : ℤ) + L * t := by linarith
    exact_mod_cast h
  unfold wave
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(z.valMinAbs * t), ?_⟩
  rw [hm]
  push_cast
  field_simp
  ring

private theorem wave_add (z x y : ZMod L) : wave z (x + y) = wave z x * wave z y := by
  have h := wave_intCast z ((x.val : ℤ) + (y.val : ℤ))
  have hc : (((x.val : ℤ) + (y.val : ℤ) : ℤ) : ZMod L) = x + y := by simp
  rw [hc] at h
  rw [h, wave, wave, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The two steps along one axis add up to twice the cosine. -/
private theorem wave_one_add_wave_neg_one (z : ZMod L) :
    wave z 1 + wave z (-1) = 2 * (Real.cos (2 * Real.pi * z.valMinAbs / L) : ℂ) := by
  have h1 := wave_intCast z 1
  have h2 := wave_intCast z (-1)
  rw [Int.cast_one] at h1
  rw [Int.cast_neg, Int.cast_one] at h2
  rw [h1, h2, Complex.ofReal_cos, Complex.two_cos]
  congr 2 <;> push_cast <;> ring

omit [NeZero L] in
private theorem planeWave_eq_wave (q i : Site L) : planeWave q i = wave q.1 i.1 * wave q.2 i.2 := by
  unfold planeWave wave angle
  rw [← Complex.exp_add, ← mul_add]

/-- The plane waves are eigenvectors of `D_g`, with the eigenvalues `E_g(k)`. -/
private theorem couplingForm_planeWave (g : ℝ) (q i : Site L) :
    couplingForm g (planeWave q) i =
      (dispersion g (angle q) : ℂ) * planeWave q i := by
  have h1 := wave_one_add_wave_neg_one q.1
  have h2 := wave_one_add_wave_neg_one q.2
  have hd : (dispersion g (angle q) : ℂ) =
      2 * (2 - (Real.cos (2 * Real.pi * q.1.valMinAbs / L) : ℂ) - (Real.cos (2 * Real.pi * q.2.valMinAbs / L) : ℂ)) -
        4 * g * (1 - (Real.cos (2 * Real.pi * q.1.valMinAbs / L) : ℂ) *
          (Real.cos (2 * Real.pi * q.2.valMinAbs / L) : ℂ)) := by
    unfold dispersion angle
    push_cast
    ring
  rw [hd]
  unfold couplingForm
  simp only [planeWave_eq_wave, sub_eq_add_neg, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, neg_zero,
    neg_neg, add_zero, wave_add]
  generalize (Real.cos (2 * Real.pi * q.1.valMinAbs / L) : ℂ) = c₁ at *
  generalize (Real.cos (2 * Real.pi * q.2.valMinAbs / L) : ℂ) = c₂ at *
  linear_combination (wave q.1 i.1 * wave q.2 i.2 * (-1 + g * (wave q.2 1 + wave q.2 (-1)))) * h1 +
    (wave q.1 i.1 * wave q.2 i.2 * (-1 + 2 * g * c₁)) * h2

/-- The proof of `theorem_1_1_gaussian_domination`, see `MainTheorems.lean`. -/
theorem theorem_1_1_gaussian_domination_proof (hL : Even L) (h4 : 4 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) :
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
      (1 - 2 * g) * dispersion 0 (angle q) ≤ dispersion g (angle q) ∧ 0 < (1 - 2 * g) * dispersion 0 (angle q)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a h β hβ
    exact gaussian_partition_bound hL h4 hg hg' a h β hβ
  · intro a h
    exact shiftedHamiltonian_expansion hL h4 g a h
  · intro q i
    exact couplingForm_planeWave g q i
  · intro k
    exact dispersion_decomposition g k
  · intro hstrict q hq
    refine ⟨dispersion_lower_bound hg (angle q), ?_⟩
    exact mul_pos (by linarith) (dispersion_zero_angle_pos hq)

end J1J2NeelLRO
