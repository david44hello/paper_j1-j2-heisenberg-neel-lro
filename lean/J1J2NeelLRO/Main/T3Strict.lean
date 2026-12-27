-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Signs.Populated
public import J1J2NeelLRO.Signs.Reach

/-!
# Theorem 1.3 (2): strict local signs in every state of low energy
-/

public section

open Matrix Finset Filter
open scoped ComplexOrder

namespace J1J2NeelLRO

/-- The lattice square `[a_1, a_1 + w) × [a_2, a_2 + w)`. -/
private def square (a : ℤ × ℤ) (w : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico a.1 (a.1 + w) ×ˢ Finset.Ico a.2 (a.2 + w)

private theorem Ico_int_eq_image (x : ℤ) (w : ℕ) :
    Finset.Ico x (x + (w : ℤ)) = (Finset.range w).image (fun k : ℕ => x + (k : ℤ)) := by
  ext z
  simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨(z - x).toNat, ?_, ?_⟩ <;> omega
  · rintro ⟨k, hk, rfl⟩
    omega

private theorem card_Ico_int (x : ℤ) (w : ℕ) : (Finset.Ico x (x + (w : ℤ))).card = w := by
  rw [Ico_int_eq_image, Finset.card_image_of_injective]
  · exact Finset.card_range w
  · intro i j hij
    dsimp only at hij
    omega

/-- A square of side `w` has `w^2` sites. -/
private theorem card_square (a : ℤ × ℤ) (w : ℕ) : (square a w).card = w ^ 2 := by
  unfold square
  rw [Finset.card_product, card_Ico_int, card_Ico_int, sq]

private theorem square_nonempty (a : ℤ × ℤ) {w : ℕ} (hw : 1 ≤ w) : (square a w).Nonempty := by
  refine ⟨a, ?_⟩
  simp only [square, Finset.mem_product, Finset.mem_Ico]
  omega

private theorem adjacent_symm {c d : ℤ × ℤ} (h : Adjacent c d) : Adjacent d c := by
  unfold Adjacent at *
  rw [abs_sub_comm d.1 c.1, abs_sub_comm d.2 c.2]
  exact h

private theorem reflTransGen_symm {α : Type*} {r : α → α → Prop} (hs : ∀ x y, r x y → r y x)
    {x y : α} (h : Relation.ReflTransGen r x y) : Relation.ReflTransGen r y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hs _ _ hbc) ih

private theorem square_reach_horiz (a : ℤ × ℤ) {w : ℕ} (ha : a ∈ square a w) :
    ∀ k : ℕ, (hk : k < w) →
      Relation.ReflTransGen (fun u v : square a w => Adjacent u v) ⟨a, ha⟩
        ⟨(a.1 + (k : ℤ), a.2), by simp only [square, Finset.mem_product, Finset.mem_Ico]; omega⟩ := by
  intro k
  induction k with
  | zero =>
    intro hk
    have heq :
        (⟨(a.1 + ((0 : ℕ) : ℤ), a.2),
            by simp only [square, Finset.mem_product, Finset.mem_Ico]; omega⟩ : square a w) =
          ⟨a, ha⟩ := by
      apply Subtype.ext
      apply Prod.ext <;> simp
    rw [heq]
  | succ k ih =>
    intro hk
    have hk' : k < w := by omega
    refine Relation.ReflTransGen.tail (ih hk') ?_
    unfold Adjacent
    dsimp only
    push_cast
    rw [sub_self, show a.1 + (k : ℤ) - (a.1 + ((k : ℤ) + 1)) = -1 by ring]
    simp

private theorem square_reach_vert (a : ℤ × ℤ) {w k : ℕ} (hk : k < w) :
    ∀ l : ℕ, (hl : l < w) →
      Relation.ReflTransGen (fun u v : square a w => Adjacent u v)
        ⟨(a.1 + (k : ℤ), a.2), by simp only [square, Finset.mem_product, Finset.mem_Ico]; omega⟩
        ⟨(a.1 + (k : ℤ), a.2 + (l : ℤ)),
          by simp only [square, Finset.mem_product, Finset.mem_Ico]; omega⟩ := by
  intro l
  induction l with
  | zero =>
    intro hl
    have heq :
        (⟨(a.1 + (k : ℤ), a.2 + ((0 : ℕ) : ℤ)),
            by simp only [square, Finset.mem_product, Finset.mem_Ico]; omega⟩ : square a w) =
          ⟨(a.1 + (k : ℤ), a.2),
            by simp only [square, Finset.mem_product, Finset.mem_Ico]; omega⟩ := by
      apply Subtype.ext
      apply Prod.ext <;> simp
    rw [heq]
  | succ l ih =>
    intro hl
    have hl' : l < w := by omega
    refine Relation.ReflTransGen.tail (ih hl') ?_
    unfold Adjacent
    dsimp only
    push_cast
    rw [sub_self, show a.2 + (l : ℤ) - (a.2 + ((l : ℤ) + 1)) = -1 by ring]
    simp

/-- A nonempty square is a connected core. -/
private theorem square_isConnectedCore (a : ℤ × ℤ) {w : ℕ} (hw : 1 ≤ w) :
    IsConnectedCore (square a w) := by
  have ha : a ∈ square a w := by
    simp only [square, Finset.mem_product, Finset.mem_Ico]
    omega
  have hfrom : ∀ c : square a w,
      Relation.ReflTransGen (fun u v : square a w => Adjacent u v) ⟨a, ha⟩ c := by
    intro ⟨c, hc⟩
    have hc' := hc
    simp only [square, Finset.mem_product, Finset.mem_Ico] at hc'
    set k := (c.1 - a.1).toNat
    set l := (c.2 - a.2).toNat
    have hk : k < w := by omega
    have hl : l < w := by omega
    have hpath := (square_reach_horiz a ha k hk).trans (square_reach_vert a hk l hl)
    have heq :
        (⟨(a.1 + (k : ℤ), a.2 + (l : ℤ)),
            by simp only [square, Finset.mem_product, Finset.mem_Ico]; omega⟩ : square a w) =
          ⟨c, hc⟩ := by
      apply Subtype.ext
      apply Prod.ext <;> (dsimp; omega)
    rwa [heq] at hpath
  intro c d
  exact (reflTransGen_symm (fun _ _ h => adjacent_symm h) (hfrom c)).trans (hfrom d)

/-- A square of side at most `L` injects into the torus of side `L`. -/
private theorem square_injOn_shift {L : ℕ} [NeZero L] (a : ℤ × ℤ) {w : ℕ} (hwL : w ≤ L) :
    Set.InjOn (shift (0 : Site L)) (square a w) := by
  intro c hc d hd hcd
  simp only [Finset.mem_coe, square, Finset.mem_product, Finset.mem_Ico] at hc hd
  simp only [shift, Prod.mk.injEq] at hcd
  have hc1 : (c.1 : ZMod L) = (d.1 : ZMod L) := add_left_cancel hcd.1
  have hc2 : (c.2 : ZMod L) = (d.2 : ZMod L) := add_left_cancel hcd.2
  have hcoord : ∀ x y a₀ : ℤ, a₀ ≤ x → x < a₀ + w → a₀ ≤ y → y < a₀ + w →
      (x : ZMod L) = (y : ZMod L) → x = y := by
    intro x y a₀ hx1 hx2 hy1 hy2 hxy
    set nx := (x - a₀).toNat
    set ny := (y - a₀).toNat
    have hnx : nx < L := by omega
    have hny : ny < L := by omega
    have hx_eq : x = a₀ + (nx : ℤ) := by omega
    have hy_eq : y = a₀ + (ny : ℤ) := by omega
    rw [hx_eq, hy_eq] at hxy
    push_cast at hxy
    have hcast : (nx : ZMod L) = (ny : ZMod L) := add_left_cancel hxy
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hnx, Nat.mod_eq_of_lt hny] at hval
    omega
  exact Prod.ext (hcoord c.1 d.1 a.1 hc.1.1 hc.1.2 hd.1.1 hd.1.2 hc1)
    (hcoord c.2 d.2 a.2 hc.2.1 hc.2.2 hd.2.1 hd.2.2 hc2)

/-- Every nonempty finite set `A` lies in a square of side `w` with `w (w - 1) ≥ 16 |A|`. -/
private theorem exists_square_superset (A : Finset (ℤ × ℤ)) (hA : A.Nonempty) :
    ∃ (a : ℤ × ℤ) (w : ℕ), A ⊆ square a w ∧ 16 * A.card ≤ w * (w - 1) ∧ 1 ≤ w := by
  set a₁ := (A.image Prod.fst).min' (hA.image Prod.fst)
  set b₁ := (A.image Prod.fst).max' (hA.image Prod.fst)
  set a₂ := (A.image Prod.snd).min' (hA.image Prod.snd)
  set b₂ := (A.image Prod.snd).max' (hA.image Prod.snd)
  set s₁ := (b₁ - a₁ + 1).toNat
  set s₂ := (b₂ - a₂ + 1).toNat
  set w := max (max s₁ s₂) (16 * A.card + 2)
  have hs₁ : s₁ ≤ w := le_trans (le_max_left _ _) (le_max_left _ _)
  have hs₂ : s₂ ≤ w := le_trans (le_max_right _ _) (le_max_left _ _)
  have hw_big : 16 * A.card + 2 ≤ w := le_max_right _ _
  refine ⟨(a₁, a₂), w, ?_, ?_, ?_⟩
  · intro p hp
    have hp1_min : a₁ ≤ p.1 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst hp)
    have hp1_max : p.1 ≤ b₁ := Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.fst hp)
    have hp2_min : a₂ ≤ p.2 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.snd hp)
    have hp2_max : p.2 ≤ b₂ := Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.snd hp)
    simp only [square, Finset.mem_product, Finset.mem_Ico]
    omega
  · have hw1 : 16 * A.card ≤ w := by omega
    have hw2 : 1 ≤ w - 1 := by omega
    calc 16 * A.card = 16 * A.card * 1 := (Nat.mul_one _).symm
      _ ≤ w * (w - 1) := Nat.mul_le_mul hw1 hw2
  · omega

private theorem upCount_le_card {C : Finset (ℤ × ℤ)} (u : Conf C) : upCount u ≤ C.card := by
  calc upCount u ≤ (univ : Finset C).card := Finset.card_filter_le _ _
    _ = C.card := by rw [Finset.card_univ, Fintype.card_coe]

/-- Any pattern on `A ⊆ C` extends to a configuration on `C` with prescribed up-spin count `k`
whenever `|A| ≤ k ≤ |C| - |A|`. -/
private theorem exists_ext_upCount {A C : Finset (ℤ × ℤ)} (hAC : A ⊆ C) (x : Conf A) {k : ℕ}
    (hk1 : A.card ≤ k) (hk2 : A.card ≤ C.card - k) (hk3 : k ≤ C.card) :
    ∃ v : Conf C, (∀ a : A, v ⟨a.1, hAC a.2⟩ = x a) ∧ upCount v = k := by
  have hx_le : upCount x ≤ A.card := upCount_le_card x
  have hdisjCA : Disjoint (C \ A) A := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_sdiff.mp hp1).2 hp2
  have hsdiff : (C \ A).card + A.card = C.card := by
    rw [← Finset.card_union_of_disjoint hdisjCA, Finset.sdiff_union_of_subset hAC]
  have hr_le : k - upCount x ≤ (C \ A).card := by omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hr_le
  let v : Conf C := fun c => if hc : c.1 ∈ A then x ⟨c.1, hc⟩ else decide (c.1 ∈ S)
  refine ⟨v, fun a => by simp [v, a.2], ?_⟩
  let Av : Finset (ℤ × ℤ) := (univ.filter fun c : C => v c = true).image Subtype.val
  let Ax : Finset (ℤ × ℤ) := (univ.filter fun a : A => x a = true).image Subtype.val
  have hAv : Av.card = upCount v := Finset.card_image_of_injective _ Subtype.val_injective
  have hAx : Ax.card = upCount x := Finset.card_image_of_injective _ Subtype.val_injective
  have hdisj : Disjoint Ax S := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hpA : p ∈ A := by
      simp only [Ax, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp1
      rcases hp1 with ⟨a, _, rfl⟩
      exact a.2
    exact (Finset.mem_sdiff.mp (hS_sub hp2)).2 hpA
  have hunion : Av = Ax ∪ S := by
    ext p
    simp only [Av, Ax, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨c, hcC⟩, hvc, rfl⟩
      by_cases hcA : c ∈ A
      · left
        refine ⟨⟨c, hcA⟩, ?_, rfl⟩
        simpa [v, hcA] using hvc
      · right
        simpa [v, hcA] using hvc
    · rintro (⟨⟨a, haA⟩, hxa, rfl⟩ | hpS)
      · refine ⟨⟨a, hAC haA⟩, ?_, rfl⟩
        simpa [v, haA] using hxa
      · have hpCA := Finset.mem_sdiff.mp (hS_sub hpS)
        refine ⟨⟨p, hpCA.1⟩, ?_, rfl⟩
        simp [v, hpCA.2, hpS]
  rw [← hAv, hunion, Finset.card_union_of_disjoint hdisj, hAx, hS_card]
  omega

private theorem re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem trace_sum {n ι : Type*} [Fintype n] (s : Finset ι) (F : ι → Matrix n n ℂ) :
    (∑ i ∈ s, F i).trace = ∑ i ∈ s, (F i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply]
  exact Finset.sum_comm

private theorem trace_conjTranspose_eq {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    Aᴴ.trace = star A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.conjTranspose_apply, Complex.star_def,
    map_sum]

private theorem gauge_add {L : ℕ} [NeZero L] (B₁ B₂ : Op (Site L)) :
    gauge (B₁ + B₂) = gauge B₁ + gauge B₂ := by
  ext x y
  simp [gauge, mul_add]

private theorem gauge_sum {L : ℕ} [NeZero L] {ι : Type*} (s : Finset ι) (F : ι → Op (Site L)) :
    gauge (∑ i ∈ s, F i) = ∑ i ∈ s, gauge (F i) := by
  ext x y
  simp [gauge, Matrix.sum_apply, Finset.mul_sum]

private theorem gauge_conjTranspose {L : ℕ} [NeZero L] (B : Op (Site L)) :
    (gauge B)ᴴ = gauge Bᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, gauge, Complex.star_def, map_mul, Complex.conj_ofReal,
    Complex.ofReal_mul]
  ring

private theorem place_add {L : ℕ} [NeZero L] {C : Finset (ℤ × ℤ)} (b₁ b₂ : Op C) (t : Site L) :
    place (b₁ + b₂) t = place b₁ t + place b₂ t := by
  ext x y
  simp only [place, Matrix.add_apply]
  split_ifs <;> simp

private theorem place_conjTranspose {L : ℕ} [NeZero L] {C : Finset (ℤ × ℤ)} (b : Op C)
    (t : Site L) : (place b t)ᴴ = place bᴴ t := by
  ext x y
  simp only [Matrix.conjTranspose_apply, place]
  have hiff : (∀ j, (∀ c ∈ C, j ≠ shift t c) → y j = x j) ↔
      (∀ j, (∀ c ∈ C, j ≠ shift t c) → x j = y j) := by
    constructor <;> intro h j hj <;> exact (h j hj).symm
  by_cases h : ∀ j, (∀ c ∈ C, j ≠ shift t c) → x j = y j
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun hy => h (hiff.mp hy)), if_neg h, star_zero]

private theorem meanOver_add {L : ℕ} [NeZero L] {C : Finset (ℤ × ℤ)} (T : Finset (Site L))
    (ρ : Op (Site L)) (b₁ b₂ : Op C) :
    meanOver T ρ (b₁ + b₂) = meanOver T ρ b₁ + meanOver T ρ b₂ := by
  unfold meanOver
  simp only [place_add, gauge_add, mul_add, Matrix.trace_add, Complex.add_re,
    Finset.sum_add_distrib]

/-- The real part of the averaged reduced density matrix entry `(x, y)` is the translate average
of the single-entry operator `|y⟩⟨x|`. -/
private theorem averagedReduced_re_eq_meanOver {L : ℕ} [NeZero L] (A : Finset (ℤ × ℤ))
    (ρ : Op (Site L)) (x y : Conf A) :
    (averagedReduced A ρ x y).re = meanOver univ ρ (Matrix.single y x 1) := by
  unfold averagedReduced meanOver
  have hcard : ((univ : Finset (Site L)).card : ℝ) = (L : ℝ) ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card, Nat.cast_mul, sq]
  rw [hcard]
  have hcoeff : (1 / (L : ℂ) ^ 2) = (((1 / (L : ℝ) ^ 2 : ℝ)) : ℂ) := by
    push_cast
    rfl
  rw [hcoeff, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, re_sum]

/-- For a state `ρ`, the real part of the averaged reduced density matrix is symmetric. -/
private theorem meanOver_single_symm {L : ℕ} [NeZero L] (A : Finset (ℤ × ℤ)) {ρ : Op (Site L)}
    (hρ : IsState ρ) (x y : Conf A) :
    meanOver univ ρ (Matrix.single x y 1) = meanOver univ ρ (Matrix.single y x 1) := by
  unfold meanOver
  have hsum_eq :
      (∑ t ∈ (univ : Finset (Site L)), (ρ * gauge (place (Matrix.single x y 1) t)).trace.re) =
        ∑ t ∈ (univ : Finset (Site L)), (ρ * gauge (place (Matrix.single y x 1) t)).trace.re := by
    refine Finset.sum_congr rfl fun t _ => ?_
    have hsingle : (Matrix.single y x (1 : ℂ))ᴴ = Matrix.single x y (1 : ℂ) := by
      ext u v
      rw [Matrix.conjTranspose_apply, Matrix.single_apply, Matrix.single_apply]
      by_cases h1 : u = x <;> by_cases h2 : v = y
      · rw [h1, h2]
        simp
      · simp [h1, h2, Ne.symm h2]
      · simp [h1, h2, Ne.symm h1]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    have hB : (gauge (place (Matrix.single y x 1) t))ᴴ = gauge (place (Matrix.single x y 1) t) := by
      rw [gauge_conjTranspose, place_conjTranspose, hsingle]
    have hρH : ρᴴ = ρ := hρ.1.isHermitian
    have htr : (ρ * gauge (place (Matrix.single x y 1) t)).trace =
        star (ρ * gauge (place (Matrix.single y x 1) t)).trace := by
      rw [← trace_conjTranspose_eq, Matrix.conjTranspose_mul, hρH, hB,
        Matrix.trace_mul_comm]
    rw [htr, Complex.star_def, Complex.conj_re]
  rw [hsum_eq]

private theorem swap_balanced {A : Finset (ℤ × ℤ)} {x y : Conf A} (hxy : upCount x = upCount y) :
    IsBalancedFlip (Equiv.swap x y) := by
  refine ⟨fun z => Equiv.swap_apply_self x y z, fun z => ?_⟩
  by_cases hzx : z = x
  · rw [hzx, Equiv.swap_apply_left]
    exact hxy.symm
  · by_cases hzy : z = y
    · rw [hzy, Equiv.swap_apply_right]
      exact hxy
    · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]

private theorem flipOp_swap {A : Finset (ℤ × ℤ)} {x y : Conf A} (hxy : x ≠ y) :
    flipOp (Equiv.swap x y) = Matrix.single x y 1 + Matrix.single y x 1 := by
  ext u v
  simp only [flipOp, Matrix.add_apply, Matrix.single_apply]
  by_cases hux : u = x
  · rw [hux, Equiv.swap_apply_left]
    by_cases hvy : v = y
    · rw [hvy]
      simp [hxy, hxy.symm]
    · simp [hxy, hxy.symm, hvy, Ne.symm hvy]
  · by_cases huy : u = y
    · rw [huy, Equiv.swap_apply_right]
      by_cases hvx : v = x
      · rw [hvx]
        simp [hxy, hxy.symm]
      · simp [hxy, hxy.symm, hvx, Ne.symm hvx]
    · rw [Equiv.swap_apply_of_ne_of_ne hux huy]
      have hneq : ¬ (v = u ∧ u ≠ v) := by
        rintro ⟨rfl, h⟩
        exact h rfl
      simp [hneq, hux, huy, Ne.symm hux, Ne.symm huy]

private theorem activeOp_swap {A : Finset (ℤ × ℤ)} {x y : Conf A} (hxy : x ≠ y) :
    activeOp (Equiv.swap x y) = Matrix.single x x 1 + Matrix.single y y 1 := by
  ext u v
  simp only [activeOp, Matrix.add_apply, Matrix.single_apply]
  by_cases hux : u = x
  · rw [hux, Equiv.swap_apply_left]
    by_cases hvx : v = x
    · rw [hvx]
      simp [hxy, hxy.symm]
    · simp [hxy, hxy.symm, hvx, Ne.symm hvx]
  · by_cases huy : u = y
    · rw [huy, Equiv.swap_apply_right]
      by_cases hvy : v = y
      · rw [hvy]
        simp [hxy, hxy.symm]
      · simp [hxy, hxy.symm, hvy, Ne.symm hvy]
    · rw [Equiv.swap_apply_of_ne_of_ne hux huy]
      simp [hux, huy, Ne.symm hux, Ne.symm huy]

/-- The mean probability of a configuration `x` equals the translate average of `|x⟩⟨x|`. -/
private theorem meanProb_eq_meanOver_single {L : ℕ} [NeZero L] {D : Finset (ℤ × ℤ)}
    (hD0 : D.Nonempty) (hD : Set.InjOn (shift (0 : Site L)) D) (ρ : Op (Site L)) (x : Conf D) :
    meanProb D ρ x = meanOver univ ρ (Matrix.single x x 1) := by
  obtain ⟨d₀, hd₀⟩ := hD0
  let y : Conf D := fun d => !x d
  have hyx : y ≠ x := by
    intro h
    have h0 := congrFun h ⟨d₀, hd₀⟩
    dsimp only [y] at h0
    cases hx0 : x ⟨d₀, hd₀⟩ <;> simp [hx0] at h0
  let f : Conf D → Conf D := fun z => if z = x then y else z
  have hact : activeOp f = Matrix.single x x 1 := by
    ext u v
    simp only [activeOp, Matrix.single_apply, f]
    by_cases hux : u = x
    · rw [hux]
      by_cases hvx : v = x
      · rw [hvx]
        simp [hyx]
      · simp [hvx, Ne.symm hvx]
    · simp [hux, Ne.symm hux]
  have hsum : (∑ z : Conf D, if f z ≠ z then meanProb D ρ z else 0) = meanProb D ρ x := by
    have hite : ∀ z : Conf D, (if f z ≠ z then meanProb D ρ z else 0) =
        if z = x then meanProb D ρ z else 0 := by
      intro z
      by_cases hzx : z = x
      · simp [f, hzx, hyx]
      · simp [f, hzx]
    simp_rw [hite]
    simp
  rw [← hsum, ← meanOver_activeOp_eq hD f ρ, hact]

private theorem place_single_diag_apply {L : ℕ} [NeZero L] {A : Finset (ℤ × ℤ)} (x : Conf A)
    (t : Site L) (p q : Conf (Site L)) :
    place (Matrix.single x x 1) t p q =
      if p = q ∧ (fun a : A => p (shift t a)) = x then 1 else 0 := by
  unfold place
  by_cases hpq : p = q ∧ (fun a : A => p (shift t a)) = x
  · rcases hpq with ⟨rfl, hx⟩
    simp [Matrix.single_apply, hx]
  · rw [if_neg hpq]
    split_ifs with hout
    · rw [Matrix.single_apply]
      split_ifs with hxy
      · exfalso
        apply hpq
        have hp_eq : (fun a : A => p (shift t a)) = x := by simp [hxy.1]
        have hq_eq : (fun a : A => q (shift t a)) = x := by simp [hxy.2]
        refine ⟨funext fun j => ?_, hp_eq⟩
        by_cases hj : ∃ a ∈ A, j = shift t a
        · rcases hj with ⟨a, ha, rfl⟩
          exact (congrFun hp_eq ⟨a, ha⟩).trans (congrFun hq_eq ⟨a, ha⟩).symm
        · exact hout j (fun a ha h => hj ⟨a, ha, h⟩)
      · rfl
    · rfl

private theorem place_single_eq_sum {L : ℕ} [NeZero L] {A C : Finset (ℤ × ℤ)} (hAC : A ⊆ C)
    (x : Conf A) (t : Site L) :
    place (Matrix.single x x 1) t =
      ∑ w ∈ univ.filter (fun w : Conf C => (fun a : A => w ⟨a.1, hAC a.2⟩) = x),
        place (Matrix.single w w 1) t := by
  ext p q
  rw [place_single_diag_apply, Matrix.sum_apply]
  simp only [place_single_diag_apply]
  by_cases hpq : p = q
  · subst hpq
    simp
  · simp [hpq]

/-- The mean probability of a pattern on `A ⊆ C` is at least the mean probability of any
extension of it to `C`. -/
private theorem meanProb_le_of_subset {L : ℕ} [NeZero L] {A C : Finset (ℤ × ℤ)} (hA0 : A.Nonempty)
    (hAC : A ⊆ C) (hC : Set.InjOn (shift (0 : Site L)) C) {ρ : Op (Site L)} (hρ : IsState ρ)
    {x : Conf A} {v : Conf C} (hv : ∀ a : A, v ⟨a.1, hAC a.2⟩ = x a) :
    meanProb C ρ v ≤ meanProb A ρ x := by
  have hC0 : C.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hA0
    exact ⟨a₀, hAC ha₀⟩
  have hA : Set.InjOn (shift (0 : Site L)) A := hC.mono (Finset.coe_subset.mpr hAC)
  set S := (univ : Finset (Conf C)).filter (fun w : Conf C => (fun a : A => w ⟨a.1, hAC a.2⟩) = x)
  have hsum : meanProb A ρ x = ∑ w ∈ S, meanProb C ρ w := by
    rw [meanProb_eq_meanOver_single hA0 hA ρ x]
    simp_rw [meanProb_eq_meanOver_single hC0 hC ρ]
    unfold meanOver
    have hinner : ∀ t : Site L,
        (ρ * gauge (place (Matrix.single x x 1) t)).trace.re =
          ∑ w ∈ S, (ρ * gauge (place (Matrix.single w w 1) t)).trace.re := by
      intro t
      rw [place_single_eq_sum hAC, gauge_sum, Finset.mul_sum, trace_sum, re_sum]
    simp_rw [hinner]
    rw [Finset.sum_comm, Finset.mul_sum]
  rw [hsum]
  have hvS : v ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact funext hv
  exact Finset.single_le_sum (fun w _ => meanProb_nonneg hC hρ w) hvS

private theorem one_add_mul_le_pow {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ n : ℕ, 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_add_mul_le_pow hδ n
    have hsq : 0 ≤ (n : ℝ) * δ ^ 2 := by positivity
    push_cast
    calc 1 + ((n : ℝ) + 1) * δ
        ≤ (1 + (n : ℝ) * δ) * (1 + δ) := by nlinarith
      _ ≤ (1 + δ) ^ n * (1 + δ) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 + δ) ^ (n + 1) := (pow_succ _ _).symm

/-- Any polynomial in `n` is dominated by a constant multiple of `r^n` for `r > 1`. -/
private theorem exists_pow_le_mul_exp (k : ℕ) :
    ∀ {r : ℝ}, 1 < r → ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, (n : ℝ) ^ k ≤ K * r ^ n := by
  induction k with
  | zero =>
    intro r hr
    refine ⟨1, one_pos, fun n => ?_⟩
    simp [one_le_pow₀ hr.le]
  | succ k ih =>
    intro r hr
    set s := √r
    have hs1 : 1 < s := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one hr
    have hss : s * s = r := Real.mul_self_sqrt (by linarith)
    obtain ⟨K₁, hK₁, h1⟩ := ih hs1
    refine ⟨K₁ / (s - 1), div_pos hK₁ (sub_pos.mpr hs1), fun n => ?_⟩
    have hn_le : (n : ℝ) ≤ s ^ n / (s - 1) := by
      have hb := one_add_mul_le_pow (sub_nonneg.mpr hs1.le) n
      rw [show 1 + (s - 1) = s by ring] at hb
      rw [le_div_iff₀ (sub_pos.mpr hs1)]
      linarith
    have hpow : s ^ n * s ^ n = r ^ n := by rw [← mul_pow, hss]
    calc (n : ℝ) ^ (k + 1) = (n : ℝ) ^ k * n := pow_succ _ _
      _ ≤ (K₁ * s ^ n) * (s ^ n / (s - 1)) :=
        mul_le_mul (h1 n) hn_le (Nat.cast_nonneg n) (by positivity)
      _ = K₁ / (s - 1) * (s ^ n * s ^ n) := by ring
      _ = K₁ / (s - 1) * r ^ n := by rw [hpow]

private theorem prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  suffices h : 0 ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i from h.2
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact ⟨mul_nonneg hfa hs.1, mul_le_mul hga hs.2 hs.1 (le_trans hfa hga)⟩

/-- Choosing `R` sufficiently large makes the exponentially decaying cluster error `4 · 16^(p-1) 4^(-R)`
smaller than `b(R)^3 M / 256`, since `b(R)` decays only polynomially in `R`. -/
private theorem exists_large_R (p d : ℕ) (hd : 1 ≤ d) {M : ℝ} (hM : 0 < M) :
    ∃ R : ℕ, 2 * p ≤ R ∧
      0 < (1 / 128 : ℝ) ^ d / ∏ j ∈ range d, ((R : ℝ) + j) ∧
      (1 / 128 : ℝ) ^ d / ∏ j ∈ range d, ((R : ℝ) + j) ≤ 1 ∧
      4 * (16 : ℝ) ^ (p - 1) * (1 / 4 : ℝ) ^ R ≤
        ((1 / 128 : ℝ) ^ d / ∏ j ∈ range d, ((R : ℝ) + j)) ^ 3 * M / 256 := by
  set A₁ : ℝ := 4 * (16 : ℝ) ^ (p - 1)
  set B₁ : ℝ := (1 / 256 : ℝ) ^ (3 * d) * M / 256
  have hA₁ : 0 < A₁ := by positivity
  have hB₁ : 0 < B₁ := by positivity
  set C₀ : ℝ := B₁ / A₁
  have hC₀ : 0 < C₀ := div_pos hB₁ hA₁
  obtain ⟨K, hK, hpow⟩ := exists_pow_le_mul_exp (3 * d) (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨R₁, hR₁⟩ := exists_nat_gt (K / C₀)
  set R : ℕ := max (max (2 * p) d) R₁
  have hRp : 2 * p ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  have hRd : d ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  have hRR₁ : R₁ ≤ R := le_max_right _ _
  have hR1 : 1 ≤ R := le_trans hd hRd
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  set P : ℝ := ∏ j ∈ range d, ((R : ℝ) + j)
  set b : ℝ := (1 / 128 : ℝ) ^ d / P
  have hP_ge1 : 1 ≤ P := by
    calc (1 : ℝ) = ∏ _j ∈ range d, (1 : ℝ) := by simp
      _ ≤ ∏ j ∈ range d, ((R : ℝ) + j) := by
        refine prod_le_prod_nonneg (range d) (fun _ _ => zero_le_one) fun j _ => ?_
        have hR' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
        have hj' : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
  have hP_pos : 0 < P := by linarith
  have hb_pos : 0 < b := div_pos (by positivity) hP_pos
  have hb_le1 : b ≤ 1 := by
    rw [div_le_one hP_pos]
    exact le_trans (pow_le_one₀ (by norm_num) (by norm_num)) hP_ge1
  have hP_le : P ≤ (2 * (R : ℝ)) ^ d := by
    calc P = ∏ j ∈ range d, ((R : ℝ) + j) := rfl
      _ ≤ ∏ _j ∈ range d, (2 * (R : ℝ)) := by
        refine prod_le_prod_nonneg (range d)
          (fun j _ => add_nonneg (Nat.cast_nonneg R) (Nat.cast_nonneg j)) fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hjR : (j : ℝ) ≤ (R : ℝ) := by exact_mod_cast (le_trans hj.le hRd)
        linarith
      _ = (2 * (R : ℝ)) ^ d := by simp
  have hb_lower : (1 / 256 : ℝ) ^ d / (R : ℝ) ^ d ≤ b := by
    calc (1 / 256 : ℝ) ^ d / (R : ℝ) ^ d
        = (1 / 128 : ℝ) ^ d / (2 * (R : ℝ)) ^ d := by
          rw [mul_pow, ← div_div, show (1 / 256 : ℝ) = (1 / 128 : ℝ) / 2 by norm_num, div_pow]
      _ ≤ (1 / 128 : ℝ) ^ d / P := div_le_div_of_nonneg_left (by positivity) hP_pos hP_le
  have hb3_lower : (1 / 256 : ℝ) ^ (3 * d) / (R : ℝ) ^ (3 * d) ≤ b ^ 3 := by
    have h0 : 0 ≤ (1 / 256 : ℝ) ^ d / (R : ℝ) ^ d := by positivity
    have hsq := mul_le_mul hb_lower hb_lower h0 hb_pos.le
    have hcube := mul_le_mul hsq hb_lower h0 (by positivity)
    calc (1 / 256 : ℝ) ^ (3 * d) / (R : ℝ) ^ (3 * d)
        = ((1 / 256 : ℝ) ^ d / (R : ℝ) ^ d) * ((1 / 256 : ℝ) ^ d / (R : ℝ) ^ d) *
            ((1 / 256 : ℝ) ^ d / (R : ℝ) ^ d) := by
          have h3 : 3 * d = d + d + d := by omega
          rw [h3, pow_add, pow_add, pow_add, pow_add]
          ring
      _ ≤ b * b * b := hcube
      _ = b ^ 3 := by ring
  have hratio : (R : ℝ) ^ (3 * d) / (4 : ℝ) ^ R ≤ C₀ := by
    have h2R : (R : ℝ) ≤ (2 : ℝ) ^ R := by
      have hb := one_add_mul_le_pow (by norm_num : (0 : ℝ) ≤ 1) R
      norm_num at hb
      linarith
    have hR₁R : (R₁ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hRR₁
    have hKC : K ≤ C₀ * (2 : ℝ) ^ R := by
      have hlt : K / C₀ < (2 : ℝ) ^ R := by linarith
      rw [mul_comm]
      exact ((div_lt_iff₀ hC₀).mp hlt).le
    have h4 : (4 : ℝ) ^ R = (2 : ℝ) ^ R * (2 : ℝ) ^ R := by
      rw [← mul_pow]
      norm_num
    rw [h4, div_le_iff₀ (by positivity)]
    calc (R : ℝ) ^ (3 * d) ≤ K * (2 : ℝ) ^ R := hpow R
      _ ≤ (C₀ * (2 : ℝ) ^ R) * (2 : ℝ) ^ R :=
        mul_le_mul_of_nonneg_right hKC (by positivity)
      _ = C₀ * ((2 : ℝ) ^ R * (2 : ℝ) ^ R) := by ring
  have h1 : (R : ℝ) ^ (3 * d) ≤ B₁ / A₁ * (4 : ℝ) ^ R :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ R)).mp hratio
  have h2 : A₁ * (R : ℝ) ^ (3 * d) ≤ B₁ * (4 : ℝ) ^ R := by
    have hmul := mul_le_mul_of_nonneg_right h1 hA₁.le
    have hsimp : B₁ / A₁ * (4 : ℝ) ^ R * A₁ = B₁ * (4 : ℝ) ^ R := by
      rw [mul_right_comm, div_mul_cancel₀ _ hA₁.ne']
    rw [hsimp] at hmul
    rw [mul_comm]
    exact hmul
  have hE1 : A₁ * (1 / 4 : ℝ) ^ R ≤ b ^ 3 * M / 256 := by
    have hstep1 : A₁ * (1 / 4 : ℝ) ^ R ≤ B₁ / (R : ℝ) ^ (3 * d) := by
      rw [_root_.one_div_pow, mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ R),
        div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < (R : ℝ) ^ (3 * d))]
      exact h2
    have hstep2 : B₁ / (R : ℝ) ^ (3 * d) = (1 / 256 : ℝ) ^ (3 * d) / (R : ℝ) ^ (3 * d) * M / 256 := by
      dsimp only [B₁]
      ring
    have hstep3 : (1 / 256 : ℝ) ^ (3 * d) / (R : ℝ) ^ (3 * d) * M / 256 ≤ b ^ 3 * M / 256 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb3_lower hM.le) (by norm_num)
    linarith
  exact ⟨R, hRp, hb_pos, hb_le1, hE1⟩

/-- The proof of `theorem_1_3_strict_local_signs`, see `MainTheorems.lean`. -/
theorem theorem_1_3_strict_local_signs_proof (A : Finset (ℤ × ℤ)) (hA : A.Nonempty) :
    ∃ δ₀ > 0, ∃ h > 0, ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L → ∀ ρ : Op (Site L), IsState ρ →
      energyDefect ρ ≤ δ₀ → ∀ x y : Conf A, upCount x = upCount y → h ≤ (averagedReduced A ρ x y).re := by
  obtain ⟨a, w, hAC, hw_quad, hw1⟩ := exists_square_superset A hA
  set C := square a w
  have hC_card : C.card = w ^ 2 := card_square a w
  have hC0 : C.Nonempty := square_nonempty a hw1
  have hconn : IsConnectedCore C := square_isConnectedCore a hw1
  set q := A.card
  have hq : 1 ≤ q := hA.card_pos
  set p := w ^ 2
  set d := p * (p - 1) / 2 + 1
  have hd : 1 ≤ d := Nat.le_add_left 1 _
  have hd' : C.card * (C.card - 1) / 2 ≤ d := by
    rw [hC_card]
    exact Nat.le_succ _
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw1
  set M : ℝ := (q : ℝ) / ((w : ℝ) ^ 2 * (2 : ℝ) ^ (w ^ 2))
  have hM : 0 < M := by positivity
  obtain ⟨R, hRp, hb_pos, hb_le1, hE1⟩ := exists_large_R p d hd hM
  set b : ℝ := (1 / 128 : ℝ) ^ d / ∏ j ∈ range d, ((R : ℝ) + j)
  have hR : 2 * C.card ≤ R := by
    rw [hC_card]
    exact hRp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have : 1 ≤ p := Nat.one_le_pow 2 w hw1
    exact Nat.cast_pos.mpr (by omega)
  set denom : ℝ := ((p : ℝ) + 2 * (R : ℝ)) ^ 2
  have hdenom_pos : 0 < denom := by positivity
  set δ₀ : ℝ := min (1 / 2 : ℝ) (b ^ 3 * M / 256 * (2 * b) / denom)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  set h : ℝ := b ^ 3 * M / 256
  have hh_pos : 0 < h := by positivity
  set L₀ : ℕ := max 4 (w + 1)
  refine ⟨δ₀, hδ₀_pos, h, hh_pos, L₀, ?_⟩
  intro L _ hL hLL₀ ρ hρ hδ x y hxy_up
  have h4 : 4 ≤ L := le_trans (le_max_left 4 (w + 1)) hLL₀
  have hwL : w < L := by
    have hw1L : w + 1 ≤ L := le_trans (le_max_right 4 (w + 1)) hLL₀
    omega
  have hC_inj : Set.InjOn (shift (0 : Site L)) C := square_injOn_shift a hwL.le
  have hA_inj : Set.InjOn (shift (0 : Site L)) A := hC_inj.mono (Finset.coe_subset.mpr hAC)
  have hδ_half : energyDefect ρ ≤ 1 / 2 := le_trans hδ (min_le_left _ _)
  have hE1' : 4 * (16 : ℝ) ^ (C.card - 1) * (1 / 4 : ℝ) ^ R ≤ b ^ 3 * M / 256 := by
    rw [hC_card]
    exact hE1
  have hE2 : (C.card + 2 * R : ℝ) ^ 2 * energyDefect ρ / (2 * b) ≤ b ^ 3 * M / 256 := by
    have hδ_bound : energyDefect ρ ≤ b ^ 3 * M / 256 * (2 * b) / denom :=
      le_trans hδ (min_le_right _ _)
    have hC_cast : (C.card + 2 * R : ℝ) ^ 2 = denom := by
      dsimp only [denom]
      rw [hC_card]
    rw [hC_cast, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * b)]
    have hmul := mul_le_mul_of_nonneg_right hδ_bound hdenom_pos.le
    rw [div_mul_cancel₀ _ hdenom_pos.ne'] at hmul
    rw [mul_comm]
    exact hmul
  have hb3_le_b : b ^ 3 ≤ b := by
    have hb2 : b ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have herr : 4 * (16 : ℝ) ^ (C.card - 1) * (1 / 4 : ℝ) ^ R +
      (C.card + 2 * R : ℝ) ^ 2 * energyDefect ρ / (2 * b) ≤ b * M / 4 := by
    have hbm : b ^ 3 * M ≤ b * M := mul_le_mul_of_nonneg_right hb3_le_b hM.le
    have hbm_nonneg : 0 ≤ b * M := mul_nonneg hb_pos.le hM.le
    linarith
  obtain ⟨u, hu1, hu2, huM⟩ := exists_populated hL h4 hq hw_quad hwL a hρ hδ_half
  have hdiag : ∀ z : Conf A, b ^ 2 * M / 64 ≤ meanProb A ρ z := by
    intro z
    have hu_le : upCount u ≤ C.card := upCount_le_card u
    have hu2' : A.card ≤ C.card - upCount u := by
      rw [hC_card]
      exact hu2
    obtain ⟨v, hv_ext, hv_up⟩ := exists_ext_upCount hAC z hu1 hu2' hu_le
    have hv_prob : b ^ 2 * M / 64 ≤ meanProb C ρ v :=
      meanProb_lower hL h4 hC0 hC_inj hconn hρ hd hd' hR (rfl : b = _) hM huM hv_up.symm herr
    exact le_trans hv_prob (meanProb_le_of_subset hA hAC hC_inj hρ hv_ext)
  by_cases hxy : x = y
  · subst hxy
    rw [averagedReduced_re_eq_meanOver]
    have hx : b ^ 2 * M / 64 ≤ meanOver univ ρ (Matrix.single x x 1) := by
      rw [← meanProb_eq_meanOver_single hA hA_inj ρ x]
      exact hdiag x
    have hb32 : b ^ 3 * M ≤ b ^ 2 * M := by
      have : b ^ 3 ≤ b ^ 2 := by nlinarith [sq_nonneg b]
      exact mul_le_mul_of_nonneg_right this hM.le
    have hb2m_nonneg : 0 ≤ b ^ 2 * M := mul_nonneg (sq_nonneg b) hM.le
    dsimp only [h]
    linarith
  · let fA : Conf A → Conf A := ⇑(Equiv.swap x y)
    let fC : Conf C → Conf C := extendFlip hAC fA
    have hfA : IsBalancedFlip fA := swap_balanced hxy_up
    have hfC : IsBalancedFlip fC := extendFlip_balanced hAC hfA
    have hreach : ∀ z : Conf C, ExchangeReach d z (fC z) := fun z =>
      (exchangeReach_of_upCount hconn (hfC.2 z).symm).mono hd'
    have hsb := sign_bound_univ hL h4 hC0 hC_inj hconn hfC hd hreach hρ hR (rfl : b = _)
    have hext := meanOver_extendFlip hAC hC_inj fA univ ρ
    have hext1 : meanOver univ ρ (flipOp fC) = meanOver univ ρ (flipOp fA) := hext.1
    have hext2 : meanOver univ ρ (activeOp fC) = meanOver univ ρ (activeOp fA) := hext.2
    have hflip : flipOp fA = Matrix.single x y 1 + Matrix.single y x 1 := flipOp_swap hxy
    have hact : activeOp fA = Matrix.single x x 1 + Matrix.single y y 1 := activeOp_swap hxy
    rw [hext1, hext2, hflip, hact, meanOver_add, meanOver_add, meanOver_single_symm A hρ x y,
      ← averagedReduced_re_eq_meanOver A ρ x y] at hsb
    have hxy_sum : b ^ 2 * M / 32 ≤
        meanOver univ ρ (Matrix.single x x 1) + meanOver univ ρ (Matrix.single y y 1) := by
      have hx : b ^ 2 * M / 64 ≤ meanOver univ ρ (Matrix.single x x 1) := by
        rw [← meanProb_eq_meanOver_single hA hA_inj ρ x]
        exact hdiag x
      have hy : b ^ 2 * M / 64 ≤ meanOver univ ρ (Matrix.single y y 1) := by
        rw [← meanProb_eq_meanOver_single hA hA_inj ρ y]
        exact hdiag y
      linarith
    have hmain : b ^ 3 * M / 64 ≤
        b / 2 * (meanOver univ ρ (Matrix.single x x 1) + meanOver univ ρ (Matrix.single y y 1)) := by
      have hmul := mul_le_mul_of_nonneg_left hxy_sum (by positivity : (0 : ℝ) ≤ b / 2)
      have hring : b / 2 * (b ^ 2 * M / 32) = b ^ 3 * M / 64 := by ring
      linarith
    dsimp only [h]
    linarith

end J1J2NeelLRO
