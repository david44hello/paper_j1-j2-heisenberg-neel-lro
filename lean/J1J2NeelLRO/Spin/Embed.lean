-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Defs
public import J1J2NeelLRO.Spin.Algebra
import all J1J2NeelLRO.Spin.Algebra

/-!
# Operators on some of the sites, as operators on all sites
-/

public section

open Matrix Finset Complex
open scoped ComplexOrder MatrixOrder

namespace J1J2NeelLRO

variable {A B V : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V]
variable {φ : A → V} {ψ : B → V}

/-- Agreement on the image and its complement determines a configuration. -/
private theorem embed_conf_ext (φ : A → V) {x y : Conf V}
    (hout : ∀ j, (∀ a, j ≠ φ a) → x j = y j)
    (hin : x ∘ φ = y ∘ φ) : x = y := by
  classical
  funext j
  by_cases hj : ∃ a, φ a = j
  · obtain ⟨a, rfl⟩ := hj
    exact congrFun hin a
  · exact hout j (fun a ha => hj ⟨a, ha.symm⟩)

/-- Fill the image of a site map from a smaller configuration. -/
private noncomputable def embedFill (φ : A → V) (e : Conf V) (s : Conf A) : Conf V := by
  classical
  exact fun j => if h : ∃ a, φ a = j then s (Classical.choose h) else e j

private theorem embedFill_apply (hφ : Function.Injective φ) (e : Conf V)
    (s : Conf A) (a : A) : embedFill φ e s (φ a) = s a := by
  classical
  unfold embedFill
  rw [dif_pos (show ∃ a' : A, φ a' = φ a from ⟨a, rfl⟩)]
  exact congrArg s (hφ (Classical.choose_spec
    (show ∃ a' : A, φ a' = φ a from ⟨a, rfl⟩)))

private theorem embedFill_comp (hφ : Function.Injective φ) (e : Conf V)
    (s : Conf A) : embedFill φ e s ∘ φ = s := by
  funext a
  exact embedFill_apply hφ e s a

private theorem embedFill_outside (φ : A → V) (e : Conf V) (s : Conf A)
    {j : V} (hj : ∀ a, j ≠ φ a) : embedFill φ e s j = e j := by
  classical
  have hn : ¬ ∃ a, φ a = j := by
    rintro ⟨a, ha⟩
    exact hj a ha.symm
  simp only [embedFill, dif_neg hn]

theorem embed_one (φ : A → V) : embed φ (1 : Op A) = 1 := by
  classical
  ext x y
  by_cases ho : ∀ j, (∀ a, j ≠ φ a) → x j = y j
  · have hiff : x ∘ φ = y ∘ φ ↔ x = y := by
      constructor
      · exact fun h => embed_conf_ext φ ho h
      · exact fun h => congrArg (fun z : Conf V => z ∘ φ) h
    simp only [embed, if_pos ho, Matrix.one_apply, hiff]
  · have hxy : x ≠ y := by
      intro hxy
      apply ho
      intro j hj
      exact congrFun hxy j
    simp only [embed, if_neg ho, Matrix.one_apply, if_neg hxy]

theorem embed_mul (hφ : Function.Injective φ) (b c : Op A) : embed φ b * embed φ c = embed φ (b * c) := by
  classical
  ext x y
  change (∑ z : Conf V, embed φ b x z * embed φ c z y) =
    (if ∀ j, (∀ a, j ≠ φ a) → x j = y j
      then (b * c) (x ∘ φ) (y ∘ φ) else 0)
  by_cases hxy : ∀ j, (∀ a, j ≠ φ a) → x j = y j
  · rw [if_pos hxy, Matrix.mul_apply]
    have hfilter :
        (∑ z : Conf V, embed φ b x z * embed φ c z y) =
          ∑ z ∈ (Finset.univ.filter
            (fun z : Conf V => ∀ j, (∀ a, j ≠ φ a) → x j = z j)),
            embed φ b x z * embed φ c z y := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro z hz hznot
      have hxz : ¬ (∀ j, (∀ a, j ≠ φ a) → x j = z j) := by
        intro hxz
        apply hznot
        exact Finset.mem_filter.mpr ⟨hz, hxz⟩
      simp only [embed, if_neg hxz, zero_mul]
    rw [hfilter]
    refine Finset.sum_bij (fun z _ => z ∘ φ) ?_ ?_ ?_ ?_
    · intro z hz
      exact Finset.mem_univ _
    · intro z hz w hw hzw
      have hz' := (Finset.mem_filter.mp hz).2
      have hw' := (Finset.mem_filter.mp hw).2
      exact embed_conf_ext φ
        (fun j hj => (hz' j hj).symm.trans (hw' j hj)) hzw
    · intro s hs
      refine ⟨embedFill φ x s, ?_, embedFill_comp hφ x s⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro j hj
      exact (embedFill_outside φ x s hj).symm
    · intro z hz
      have hxz := (Finset.mem_filter.mp hz).2
      have hzy : ∀ j, (∀ a, j ≠ φ a) → z j = y j := by
        intro j hj
        exact (hxz j hj).symm.trans (hxy j hj)
      simp only [embed, if_pos hxz, if_pos hzy]
  · rw [if_neg hxy]
    apply Finset.sum_eq_zero
    intro z hz
    by_cases hxz : ∀ j, (∀ a, j ≠ φ a) → x j = z j
    · have hzy : ¬ (∀ j, (∀ a, j ≠ φ a) → z j = y j) := by
        intro hzy
        apply hxy
        intro j hj
        exact (hxz j hj).trans (hzy j hj)
      simp only [embed, if_neg hzy, mul_zero]
    · simp only [embed, if_neg hxz, zero_mul]

theorem embed_add (φ : A → V) (b c : Op A) : embed φ (b + c) = embed φ b + embed φ c := by
  classical
  ext x y
  by_cases h : ∀ j, (∀ a, j ≠ φ a) → x j = y j
  · simp only [Matrix.add_apply, embed, if_pos h]
  · simp only [Matrix.add_apply, embed, if_neg h, add_zero]

theorem embed_sub (φ : A → V) (b c : Op A) : embed φ (b - c) = embed φ b - embed φ c := by
  classical
  ext x y
  by_cases h : ∀ j, (∀ a, j ≠ φ a) → x j = y j
  · simp only [Matrix.sub_apply, embed, if_pos h]
  · simp only [Matrix.sub_apply, embed, if_neg h, sub_self]

theorem embed_smul (φ : A → V) (z : ℂ) (b : Op A) : embed φ (z • b) = z • embed φ b := by
  classical
  ext x y
  by_cases h : ∀ j, (∀ a, j ≠ φ a) → x j = y j <;>
    simp [embed, h]

theorem embed_sum {κ : Type*} (φ : A → V) (s : Finset κ) (b : κ → Op A) : embed φ (∑ k ∈ s, b k) = ∑ k ∈ s, embed φ (b k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      ext x y
      simp [embed]
  | @insert k s hk ih =>
      simp only [Finset.sum_insert hk, embed_add, ih]

theorem embed_conjTranspose (φ : A → V) (b : Op A) : (embed φ b)ᴴ = embed φ bᴴ := by
  classical
  ext x y
  have hs :
      (∀ j, (∀ a, j ≠ φ a) → y j = x j) ↔
        (∀ j, (∀ a, j ≠ φ a) → x j = y j) := by
    constructor
    · intro h j hj
      exact (h j hj).symm
    · intro h j hj
      exact (h j hj).symm
  by_cases h : ∀ j, (∀ a, j ≠ φ a) → x j = y j
  · have h' : ∀ j, (∀ a, j ≠ φ a) → y j = x j := hs.mpr h
    simp only [Matrix.conjTranspose_apply, embed, if_pos h', if_pos h]
  · have h' : ¬ (∀ j, (∀ a, j ≠ φ a) → y j = x j) := by
      intro hr
      exact h (hs.mp hr)
    simp only [Matrix.conjTranspose_apply, embed, if_neg h', if_neg h,
      map_zero, star_zero]

theorem embed_transpose (φ : A → V) (b : Op A) : (embed φ b)ᵀ = embed φ bᵀ := by
  classical
  ext x y
  have hs :
      (∀ j, (∀ a, j ≠ φ a) → y j = x j) ↔
        (∀ j, (∀ a, j ≠ φ a) → x j = y j) := by
    constructor
    · intro h j hj
      exact (h j hj).symm
    · intro h j hj
      exact (h j hj).symm
  by_cases h : ∀ j, (∀ a, j ≠ φ a) → x j = y j <;>
    simp [Matrix.transpose_apply, embed, hs, h]

/-- Embedding a single-site operator only changes the name of its site. -/
private theorem embed_siteOp (hφ : Function.Injective φ) (i : A)
    (m : Matrix Bool Bool ℂ) : embed φ (siteOp i m) = siteOp (φ i) m := by
  classical
  ext x y
  simp only [embed, siteOp, Function.comp_apply]
  by_cases h : ∀ j, j ≠ φ i → x j = y j
  · have ho : ∀ j, (∀ a, j ≠ φ a) → x j = y j := by
      intro j hj
      exact h j (hj i)
    have hi : ∀ j, j ≠ i → x (φ j) = y (φ j) := by
      intro j hj
      apply h (φ j)
      intro heq
      exact hj (hφ heq)
    simp only [if_pos ho, if_pos hi, if_pos h]
  · rw [if_neg h]
    by_cases ho : ∀ j, (∀ a, j ≠ φ a) → x j = y j
    · rw [if_pos ho]
      have hi : ¬ (∀ j, j ≠ i → x (φ j) = y (φ j)) := by
        intro hi
        apply h
        intro j hj
        by_cases hr : ∃ k, φ k = j
        · obtain ⟨k, rfl⟩ := hr
          apply hi k
          intro hk
          exact hj (congrArg φ hk)
        · exact ho j (fun k hk => hr ⟨k, hk.symm⟩)
      rw [if_neg hi]
    · rw [if_neg ho]

theorem embed_spin (hφ : Function.Injective φ) (a : Fin 3) (i : A) : embed φ (spin a i) = spin a (φ i) := by
  simp only [spin, embed_smul, embed_siteOp hφ]

theorem embed_exchange (hφ : Function.Injective φ) (i j : A) : embed φ (exchange i j) = exchange (φ i) (φ j) := by
  classical
  unfold exchange
  rw [embed_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← embed_mul hφ, embed_spin hφ, embed_spin hφ]

theorem embed_embed (hφ : Function.Injective φ) {χ : B → A} (hχ : Function.Injective χ) (b : Op B) :
    embed φ (embed χ b) = embed (φ ∘ χ) b := by
  classical
  ext x y
  have hiff :
      ((∀ j, (∀ a, j ≠ φ a) → x j = y j) ∧
        (∀ a, (∀ k, a ≠ χ k) → x (φ a) = y (φ a))) ↔
      (∀ j, (∀ k, j ≠ φ (χ k)) → x j = y j) := by
    constructor
    · rintro ⟨ho, hi⟩ j hj
      by_cases hr : ∃ a, φ a = j
      · obtain ⟨a, rfl⟩ := hr
        apply hi a
        intro k hak
        exact hj k (congrArg φ hak)
      · exact ho j (fun a hja => hr ⟨a, hja.symm⟩)
    · intro hc
      constructor
      · intro j hj
        exact hc j (fun k => hj (χ k))
      · intro a ha
        apply hc (φ a)
        intro k heq
        exact ha k (hφ heq)
  simp only [embed, Function.comp_def]
  by_cases ho : ∀ j, (∀ a, j ≠ φ a) → x j = y j
  · by_cases hi : ∀ a, (∀ k, a ≠ χ k) → x (φ a) = y (φ a)
    · have hc := hiff.mp ⟨ho, hi⟩
      simp only [if_pos ho, if_pos hi, if_pos hc]
    · have hc : ¬ (∀ j, (∀ k, j ≠ φ (χ k)) → x j = y j) := by
        intro hc
        exact hi (hiff.mpr hc).2
      simp only [if_pos ho, if_neg hi, if_neg hc]
  · have hc : ¬ (∀ j, (∀ k, j ≠ φ (χ k)) → x j = y j) := by
      intro hc
      exact ho (hiff.mpr hc).1
    simp only [if_neg ho, if_neg hc]

/-- For disjoint images, each matrix entry of a product has at most one contributing configuration. -/
private theorem embed_disjoint_mul_apply (hφ : Function.Injective φ)
    (h : ∀ a k, φ a ≠ ψ k) (b : Op A) (c : Op B) (x y : Conf V) :
    (embed φ b * embed ψ c) x y =
      if ∀ j, (∀ a, j ≠ φ a) → (∀ k, j ≠ ψ k) → x j = y j
      then b (x ∘ φ) (y ∘ φ) * c (x ∘ ψ) (y ∘ ψ)
      else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases hout : ∀ j, (∀ a, j ≠ φ a) → (∀ k, j ≠ ψ k) → x j = y j
  · rw [if_pos hout]
    let z : Conf V := embedFill φ x (y ∘ φ)
    have hzφ : z ∘ φ = y ∘ φ := embedFill_comp hφ x (y ∘ φ)
    have hxz : ∀ j, (∀ a, j ≠ φ a) → x j = z j := by
      intro j hj
      exact (embedFill_outside φ x (y ∘ φ) hj).symm
    have hzψ : z ∘ ψ = x ∘ ψ := by
      funext k
      exact embedFill_outside φ x (y ∘ φ)
        (fun a heq => h a k heq.symm)
    have hzy : ∀ j, (∀ k, j ≠ ψ k) → z j = y j := by
      intro j hj
      by_cases hjφ : ∃ a, φ a = j
      · obtain ⟨a, rfl⟩ := hjφ
        exact congrFun hzφ a
      · have hjout : ∀ a, j ≠ φ a := by
          intro a ha
          exact hjφ ⟨a, ha.symm⟩
        exact (embedFill_outside φ x (y ∘ φ) hjout).trans
          (hout j hjout hj)
    rw [Finset.sum_eq_single z]
    · simp only [embed, if_pos hxz, if_pos hzy, hzφ, hzψ]
    · intro w hw hwz
      by_cases hxw : ∀ j, (∀ a, j ≠ φ a) → x j = w j
      · by_cases hwy : ∀ j, (∀ k, j ≠ ψ k) → w j = y j
        · exfalso
          apply hwz
          apply embed_conf_ext φ
          · intro j hj
            exact (hxw j hj).symm.trans (hxz j hj)
          · funext a
            exact (hwy (φ a) (fun k => h a k)).trans
              (congrFun hzφ a).symm
        · simp only [embed, if_neg hwy, mul_zero]
      · simp only [embed, if_neg hxw, zero_mul]
    · intro hz
      exact (hz (Finset.mem_univ z)).elim
  · rw [if_neg hout]
    apply Finset.sum_eq_zero
    intro z hz
    by_cases hxz : ∀ j, (∀ a, j ≠ φ a) → x j = z j
    · have hzy : ¬ (∀ j, (∀ k, j ≠ ψ k) → z j = y j) := by
        intro hzy
        apply hout
        intro j hjφ hjψ
        exact (hxz j hjφ).trans (hzy j hjψ)
      simp only [embed, if_neg hzy, mul_zero]
    · simp only [embed, if_neg hxz, zero_mul]

/-- Operators on disjoint sets of sites commute. -/
theorem embed_commute (hφ : Function.Injective φ) (hψ : Function.Injective ψ) (h : ∀ a b, φ a ≠ ψ b) (b : Op A) (c : Op B) :
    embed φ b * embed ψ c = embed ψ c * embed φ b := by
  classical
  ext x y
  rw [embed_disjoint_mul_apply hφ h,
    embed_disjoint_mul_apply hψ (fun k a => (h a k).symm)]
  have hc :
      (∀ j, (∀ a, j ≠ φ a) → (∀ k, j ≠ ψ k) → x j = y j) ↔
        (∀ j, (∀ k, j ≠ ψ k) → (∀ a, j ≠ φ a) → x j = y j) := by
    constructor <;> intro hh j hj hk <;> exact hh j hk hj
  by_cases hxy : ∀ j, (∀ a, j ≠ φ a) → (∀ k, j ≠ ψ k) → x j = y j
  · have hyx := hc.mp hxy
    simp only [if_pos hxy, if_pos hyx, mul_comm]
  · have hyx : ¬ (∀ j, (∀ k, j ≠ ψ k) → (∀ a, j ≠ φ a) → x j = y j) := by
      intro hh
      exact hxy (hc.mpr hh)
    simp only [if_neg hxy, if_neg hyx]

theorem embed_commute_spin (hφ : Function.Injective φ) (b : Op A) {i : V} (hi : ∀ a, φ a ≠ i) (a : Fin 3) :
    embed φ b * spin a i = spin a i * embed φ b := by
  classical
  have hB : SupportedOn (Set.range φ) (embed φ b) := by
    refine ⟨(fun u v =>
      b (fun a => u ⟨φ a, ⟨a, rfl⟩⟩)
        (fun a => v ⟨φ a, ⟨a, rfl⟩⟩)), ?_⟩
    ext x y
    have hc :
        (∀ j, (∀ a, j ≠ φ a) → x j = y j) ↔
          (∀ j, j ∉ Set.range φ → x j = y j) := by
      constructor
      · intro h j hj
        apply h j
        intro a hja
        exact hj ⟨a, hja.symm⟩
      · intro h j hj
        apply h j
        rintro ⟨a, ha⟩
        exact hj a ha.symm
    simp only [embed, extend, hc, Function.comp_def]
  have hnot : i ∉ Set.range φ := by
    rintro ⟨j, hj⟩
    exact hi j hj
  exact hB.commute_spin hnot a

theorem embed_posSemidef (hφ : Function.Injective φ) {b : Op A} (hb : b.PosSemidef) : (embed φ b).PosSemidef := by
  classical
  obtain ⟨d, hd⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.nonneg
  rw [hd, Matrix.star_eq_conjTranspose, ← embed_mul hφ, ← embed_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The entries of the matrix implementing a site permutation. -/
private theorem embed_permOp_entry (π : Equiv.Perm V) (x y : Conf V) :
    permOp π x y = if y = x ∘ π then 1 else 0 := by
  rfl

/-- Left multiplication by a site permutation permutes the row configuration. -/
private theorem embed_permOp_mul_apply (π : Equiv.Perm V) (M : Op V)
    (x y : Conf V) : (permOp π * M) x y = M (x ∘ π) y := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ π)]
  · simp [embed_permOp_entry]
  · intro z hz hzne
    simp [embed_permOp_entry, hzne]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

/-- Right multiplication by the adjoint permutation permutes the column configuration. -/
private theorem embed_mul_permOp_conjTranspose_apply (π : Equiv.Perm V) (M : Op V)
    (x y : Conf V) : (M * (permOp π)ᴴ) x y = M x (y ∘ π) := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ π)]
  · simp [Matrix.conjTranspose_apply, embed_permOp_entry]
  · intro z hz hzne
    simp [Matrix.conjTranspose_apply, embed_permOp_entry, hzne]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

theorem permOp_embed (π : Equiv.Perm V) (hφ : Function.Injective φ) (b : Op A) :
    permOp π * embed φ b * (permOp π)ᴴ = embed (π ∘ φ) b := by
  classical
  ext x y
  rw [embed_mul_permOp_conjTranspose_apply, embed_permOp_mul_apply]
  have hc :
      (∀ j, (∀ a, j ≠ φ a) → (x ∘ π) j = (y ∘ π) j) ↔
        (∀ j, (∀ a, j ≠ (π ∘ φ) a) → x j = y j) := by
    constructor
    · intro hh j hj
      have hj' : ∀ a, π.symm j ≠ φ a := by
        intro a ha
        apply hj a
        simpa only [Function.comp_apply, π.apply_symm_apply] using congrArg π ha
      simpa only [Function.comp_apply, π.apply_symm_apply] using hh (π.symm j) hj'
    · intro hh j hj
      apply hh (π j)
      intro a ha
      exact hj a (π.injective ha)
  simp only [embed]
  simp only [hc, Function.comp_assoc]

theorem extend_eq_embed (S : Set V) [DecidablePred (· ∈ S)] (b : Op S) : extend S b = embed Subtype.val b := by
  classical
  ext x y
  have hc :
      (∀ j, (∀ a : S, j ≠ (a : V)) → x j = y j) ↔
        (∀ j, j ∉ S → x j = y j) := by
    constructor
    · intro h j hj
      apply h j
      intro a hja
      apply hj
      rw [hja]
      exact a.property
    · intro h j hj
      apply h j
      intro hjS
      exact hj ⟨j, hjS⟩ rfl
  simp only [extend, embed, hc, Function.comp_def]

/-- The copy `t + C` of an operator on `C` is an embedded operator. -/
theorem place_eq_embed {L : ℕ} [NeZero L] {C : Finset (ℤ × ℤ)} (b : Op C) (t : Site L) :
    place b t = embed (fun c : C => shift t c) b := by
  classical
  ext x y
  have hc (j : Site L) :
      (∀ c ∈ C, j ≠ shift t c) ↔ (∀ c : C, j ≠ shift t c) := by
    constructor
    · intro h c
      exact h c c.property
    · intro h c hc
      exact h ⟨c, hc⟩
  simp only [place, embed, hc, Function.comp_def]

end J1J2NeelLRO
