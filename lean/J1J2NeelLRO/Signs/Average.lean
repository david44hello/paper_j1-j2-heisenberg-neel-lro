-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Signs.Torus
public import J1J2NeelLRO.Signs.Packing
public import J1J2NeelLRO.Signs.Reach
public import J1J2NeelLRO.Spin.Embed
public import J1J2NeelLRO.Strip.Exchange

/-!
# The averages over all translates
-/

public section

open Matrix Finset
open scoped ComplexOrder

namespace J1J2NeelLRO

variable {L : ℕ} [NeZero L] {A C : Finset (ℤ × ℤ)}

/-- A flip of `A` as a flip of the larger core `C`. -/
def extendFlip (h : A ⊆ C) (f : Conf A → Conf A) (x : Conf C) : Conf C := fun c =>
  if hc : c.1 ∈ A then f (fun a => x ⟨a.1, h a.2⟩) ⟨c.1, hc⟩ else x c

/-- The restriction of an extended flip is the original flip. -/
private theorem extendFlip_restrict (h : A ⊆ C) (f : Conf A → Conf A) (x : Conf C) :
    (fun a : A => extendFlip h f x ⟨a.1, h a.2⟩) =
      f (fun a => x ⟨a.1, h a.2⟩) := by
  funext a
  simp [extendFlip, a.2]

/-- Extension preserves the involution property. -/
private theorem extendFlip_involutive (h : A ⊆ C) {f : Conf A → Conf A}
    (hf : Function.Involutive f) : Function.Involutive (extendFlip h f) := by
  intro x
  funext c
  change
    (if hc : c.1 ∈ A then
      f (fun a : A => extendFlip h f x ⟨a.1, h a.2⟩) ⟨c.1, hc⟩
    else extendFlip h f x c) = x c
  split_ifs with hc
  · rw [extendFlip_restrict h f x]
    exact congrFun (hf (fun a : A => x ⟨a.1, h a.2⟩)) ⟨c.1, hc⟩
  · simp [extendFlip, hc]

/-- The number of up spins splits into the spins inside a subcore and those outside it. -/
private theorem upCount_split (h : A ⊆ C) (x : Conf C) :
    upCount x =
      upCount (fun a : A => x ⟨a.1, h a.2⟩) +
        ((univ : Finset C).filter fun c => c.1 ∉ A ∧ x c = true).card := by
  classical
  let I : Finset C := univ.filter fun c => c.1 ∈ A ∧ x c = true
  let O : Finset C := univ.filter fun c => c.1 ∉ A ∧ x c = true
  have hI : I.card = upCount (fun a : A => x ⟨a.1, h a.2⟩) := by
    unfold upCount
    refine Finset.card_bij
      (fun c hc => (⟨c.1, (Finset.mem_filter.mp hc).2.1⟩ : A)) ?_ ?_ ?_
    · intro c hc
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2.2⟩
    · intro c hc d hd hcd
      apply Subtype.ext
      exact congrArg (fun a : A => (a : ℤ × ℤ)) hcd
    · intro a ha
      refine ⟨⟨a.1, h a.2⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, a.2, (Finset.mem_filter.mp ha).2⟩
      · rfl
  have hdis : Disjoint I O := by
    apply Finset.disjoint_left.mpr
    intro c hcI hcO
    exact (Finset.mem_filter.mp hcO).2.1 (Finset.mem_filter.mp hcI).2.1
  have hunion : (univ.filter fun c : C => x c = true) = I ∪ O := by
    ext c
    simp only [I, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    tauto
  change (univ.filter fun c : C => x c = true).card =
    upCount (fun a : A => x ⟨a.1, h a.2⟩) + O.card
  rw [hunion, Finset.card_union_of_disjoint hdis, hI]

theorem extendFlip_balanced (h : A ⊆ C) {f : Conf A → Conf A} (hf : IsBalancedFlip f) : IsBalancedFlip (extendFlip h f) := by
  classical
  refine ⟨extendFlip_involutive h hf.1, ?_⟩
  intro x
  have houtside :
      ((univ : Finset C).filter fun c =>
        c.1 ∉ A ∧ extendFlip h f x c = true) =
      ((univ : Finset C).filter fun c => c.1 ∉ A ∧ x c = true) := by
    apply Finset.ext
    intro c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hc : c.1 ∈ A
    · simp only [hc, not_true_eq_false, false_and]
    · simp only [extendFlip, dif_neg hc]
  rw [upCount_split h (extendFlip h f x), extendFlip_restrict, hf.2, houtside]
  exact (upCount_split h x).symm

/-- Equality of configurations splits into equality on a subcore and its complement. -/
private theorem conf_eq_iff_subcore (h : A ⊆ C) (x y : Conf C) :
    x = y ↔
      (∀ c : C, c.1 ∉ A → x c = y c) ∧
        (fun a : A => x ⟨a.1, h a.2⟩) =
          (fun a : A => y ⟨a.1, h a.2⟩) := by
  constructor
  · intro hxy
    subst y
    exact ⟨by intro c hc; rfl, rfl⟩
  · rintro ⟨hout, hin⟩
    funext c
    by_cases hc : c.1 ∈ A
    · exact congrFun hin ⟨c.1, hc⟩
    · exact hout c hc

/-- An extended flip changes only the subcore on which the original flip acts. -/
private theorem eq_extendFlip_iff (h : A ⊆ C) (f : Conf A → Conf A)
    (x y : Conf C) :
    y = extendFlip h f x ↔
      (∀ c : C, c.1 ∉ A → x c = y c) ∧
        (fun a : A => y ⟨a.1, h a.2⟩) =
          f (fun a : A => x ⟨a.1, h a.2⟩) := by
  constructor
  · intro hxy
    subst y
    constructor
    · intro c hc
      simp only [extendFlip, dif_neg hc]
    · exact extendFlip_restrict h f x
  · rintro ⟨hout, hin⟩
    funext c
    by_cases hc : c.1 ∈ A
    · simpa only [extendFlip, dif_pos hc] using congrFun hin ⟨c.1, hc⟩
    · simpa only [extendFlip, dif_neg hc] using (hout c hc).symm

/-- The extended flip is active exactly when its restriction is active. -/
private theorem extendFlip_eq_self_iff (h : A ⊆ C) (f : Conf A → Conf A)
    (x : Conf C) :
    extendFlip h f x = x ↔
      f (fun a : A => x ⟨a.1, h a.2⟩) =
        (fun a : A => x ⟨a.1, h a.2⟩) := by
  constructor
  · intro hx
    have hr := congrArg
      (fun z : Conf C => fun a : A => z ⟨a.1, h a.2⟩) hx
    simpa only [extendFlip_restrict] using hr
  · intro hx
    funext c
    by_cases hc : c.1 ∈ A
    · simpa only [extendFlip, dif_pos hc] using congrFun hx ⟨c.1, hc⟩
    · simp only [extendFlip, dif_neg hc]

/-- The operator of an extended flip is the original operator times the identity. -/
private theorem flipOp_extendFlip_eq (h : A ⊆ C) (f : Conf A → Conf A) :
    flipOp (extendFlip h f) =
      (fun x y : Conf C =>
        if ∀ c : C, c.1 ∉ A → x c = y c then
          flipOp f (fun a : A => x ⟨a.1, h a.2⟩)
            (fun a : A => y ⟨a.1, h a.2⟩)
        else 0) := by
  classical
  funext x y
  simp only [flipOp, ne_eq, eq_extendFlip_iff h f x y,
    conf_eq_iff_subcore h x y]
  split_ifs <;> first | rfl | tauto

/-- The activity projection of an extended flip is extended by the identity. -/
private theorem activeOp_extendFlip_eq (h : A ⊆ C) (f : Conf A → Conf A) :
    activeOp (extendFlip h f) =
      (fun x y : Conf C =>
        if ∀ c : C, c.1 ∉ A → x c = y c then
          activeOp f (fun a : A => x ⟨a.1, h a.2⟩)
            (fun a : A => y ⟨a.1, h a.2⟩)
        else 0) := by
  classical
  funext x y
  simp only [activeOp, ne_eq, extendFlip_eq_self_iff h f x,
    conf_eq_iff_subcore h x y]
  split_ifs <;> first | rfl | tauto

/-- Injectivity of placement does not depend on the translation. -/
private theorem shift_injOn_at
    (hC : Set.InjOn (shift (0 : Site L)) C) (t : Site L) :
    Set.InjOn (shift t) C := by
  intro c hc d hd hcd
  apply hC hc hd
  apply Prod.ext
  · have he : (c.1 : ZMod L) = (d.1 : ZMod L) :=
      add_left_cancel (congrArg (fun z : Site L => z.1) hcd)
    simpa [shift] using he
  · have he : (c.2 : ZMod L) = (d.2 : ZMod L) :=
      add_left_cancel (congrArg (fun z : Site L => z.2) hcd)
    simpa [shift] using he

/-- Extending an operator inside a core does not change its placement. -/
private theorem place_extend_subcore (h : A ⊆ C)
    (hC : Set.InjOn (shift (0 : Site L)) C) (b : Op A) (t : Site L) :
    place
      (fun x y : Conf C =>
        if ∀ c : C, c.1 ∉ A → x c = y c then
          b (fun a : A => x ⟨a.1, h a.2⟩)
            (fun a : A => y ⟨a.1, h a.2⟩)
        else 0) t = place b t := by
  classical
  funext x y
  have hiff :
      ((∀ j : Site L, (∀ c ∈ C, j ≠ shift t c) → x j = y j) ∧
        (∀ c : C, c.1 ∉ A → x (shift t c) = y (shift t c))) ↔
      (∀ j : Site L, (∀ a ∈ A, j ≠ shift t a) → x j = y j) := by
    constructor
    · rintro ⟨hout, hin⟩ j hj
      by_cases hjC : ∃ c : C, shift t c = j
      · obtain ⟨c, rfl⟩ := hjC
        apply hin c
        intro hc
        exact hj c.1 hc rfl
      · apply hout j
        intro c hc hjc
        exact hjC ⟨⟨c, hc⟩, hjc.symm⟩
    · intro hout
      constructor
      · intro j hj
        apply hout j
        intro a ha
        exact hj a (h ha)
      · intro c hc
        apply hout (shift t c)
        intro a ha he
        have hca : c.1 = a :=
          shift_injOn_at hC t c.2 (h ha) he
        exact hc (hca.symm ▸ ha)
  simp only [place]
  by_cases houtC :
      ∀ j : Site L, (∀ c ∈ C, j ≠ shift t c) → x j = y j
  · by_cases hin :
        ∀ c : C, c.1 ∉ A → x (shift t c) = y (shift t c)
    · have houtA := hiff.mp ⟨houtC, hin⟩
      simp only [if_pos houtC, if_pos hin, if_pos houtA]
    · have houtA :
          ¬ (∀ j : Site L, (∀ a ∈ A, j ≠ shift t a) → x j = y j) := by
        intro hh
        exact hin (hiff.mpr hh).2
      simp only [if_pos houtC, if_neg hin, if_neg houtA]
  · have houtA :
        ¬ (∀ j : Site L, (∀ a ∈ A, j ≠ shift t a) → x j = y j) := by
      intro hh
      exact houtC (hiff.mpr hh).1
    simp only [if_neg houtC, if_neg houtA]

theorem meanOver_extendFlip (h : A ⊆ C) (hC : Set.InjOn (shift (0 : Site L)) C) (f : Conf A → Conf A) (T : Finset (Site L)) (ρ : Op (Site L)) :
    meanOver T ρ (flipOp (extendFlip h f)) = meanOver T ρ (flipOp f) ∧ meanOver T ρ (activeOp (extendFlip h f)) = meanOver T ρ (activeOp f) := by
  have hflip (t : Site L) :
      place (flipOp (extendFlip h f)) t = place (flipOp f) t := by
    rw [flipOp_extendFlip_eq h f]
    exact place_extend_subcore h hC (flipOp f) t
  have hactive (t : Site L) :
      place (activeOp (extendFlip h f)) t = place (activeOp f) t := by
    rw [activeOp_extendFlip_eq h f]
    exact place_extend_subcore h hC (activeOp f) t
  constructor
  · simp only [meanOver, hflip]
  · simp only [meanOver, hactive]

/-- The separated-bound parameter is positive when the cutoff is positive. -/
private theorem separated_parameter_pos {d R : ℕ} (hR : 1 ≤ R) :
    0 < (1 / 128 : ℝ) ^ d / ∏ j ∈ range d, ((R : ℝ) + j) := by
  apply div_pos (pow_pos (by norm_num) _)
  apply Finset.prod_pos
  intro j hj
  have hRpos : 0 < (R : ℝ) := by
    exact_mod_cast (show 0 < R by omega)
  exact add_pos_of_pos_of_nonneg hRpos (Nat.cast_nonneg j)

/-- The separated-bound parameter is at most one. -/
private theorem separated_parameter_le_one {d R : ℕ} (hR : 1 ≤ R) :
    (1 / 128 : ℝ) ^ d / ∏ j ∈ range d, ((R : ℝ) + j) ≤ 1 := by
  have hRreal : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hprod_aux (s : Finset ℕ) :
      (1 : ℝ) ≤ ∏ j ∈ s, ((R : ℝ) + j) := by
    induction s using Finset.induction_on with
    | empty =>
        simp
    | @insert j s hjs ih =>
        rw [Finset.prod_insert hjs]
        have hj : (1 : ℝ) ≤ (R : ℝ) + j := by
          linarith [Nat.cast_nonneg (α := ℝ) j]
        nlinarith [mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr ih)]
  have hprod := hprod_aux (range d)
  have hprodpos : (0 : ℝ) < ∏ j ∈ range d, ((R : ℝ) + j) := by
    linarith
  have hpow : (1 / 128 : ℝ) ^ d ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  apply (div_le_iff₀ hprodpos).2
  simpa only [one_mul] using hpow.trans hprod

/-- A lower bound on the packing density gives an upper bound on its energy error. -/
private theorem packing_error_le {N t q b δ : ℝ}
    (hN : 0 < N) (ht : 0 < t) (hb : 0 < b) (hδ : 0 ≤ δ)
    (hpack : N ≤ 4 * q ^ 2 * t) :
    8 * (1 / 64) * δ / (t / N * b) ≤ q ^ 2 * δ / (2 * b) := by
  have hratio : N / t ≤ 4 * q ^ 2 := (div_le_iff₀ ht).2 hpack
  have hnonneg : 0 ≤ δ / (8 * b) := by positivity
  calc
    8 * (1 / 64) * δ / (t / N * b) =
        (N / t) * (δ / (8 * b)) := by
      field_simp [ne_of_gt hN, ne_of_gt ht, ne_of_gt hb] <;> ring
    _ ≤ (4 * q ^ 2) * (δ / (8 * b)) :=
      mul_le_mul_of_nonneg_right hratio hnonneg
    _ = q ^ 2 * δ / (2 * b) := by
      field_simp [ne_of_gt hb] <;> ring

/-- **The separated bound for the average over all translates**: average `sign_bound_separated` over the shifts of a packing with the distance `2 R`. -/
theorem sign_bound_univ (hL : Even L) (h4 : 4 ≤ L) (hC0 : C.Nonempty) (hC : Set.InjOn (shift (0 : Site L)) C) (hconn : IsConnectedCore C) {f : Conf C → Conf C}
    (hf : IsBalancedFlip f) {d : ℕ} (hd : 1 ≤ d) (hreach : ∀ x, ExchangeReach d x (f x)) {ρ : Op (Site L)} (hρ : IsState ρ) {R : ℕ} (hR : 2 * C.card ≤ R) {b : ℝ}
    (hb : b = (1 / 128) ^ d / ∏ j ∈ range d, ((R : ℝ) + j)) :
    b / 2 * meanOver univ ρ (activeOp f) - 4 * 16 ^ (C.card - 1) * (1 / 4) ^ R - (C.card + 2 * R : ℝ) ^ 2 * energyDefect ρ / (2 * b) ≤
      meanOver univ ρ (flipOp f) := by
  classical
  obtain ⟨T, hT, hpack, hcard⟩ :=
    exists_packing (L := L) hC0 hconn (2 * R)
  have hLpos : 0 < (L : ℝ) := by
    exact_mod_cast (show 0 < L by omega)
  have hR1 : 1 ≤ R := by
    have hp : 0 < C.card := Finset.card_pos.mpr hC0
    omega
  have hbpos : 0 < b := by
    rw [hb]
    exact separated_parameter_pos hR1
  have hTpos : 0 < (T.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr hT)
  have hcard' :
      (L : ℝ) ^ 2 ≤
        4 * (C.card + 2 * R : ℝ) ^ 2 * (T.card : ℝ) := by
    exact_mod_cast hcard
  have herr :
      8 * (1 / 64) * energyDefect ρ / (T.card / (L : ℝ) ^ 2 * b) ≤
        (C.card + 2 * R : ℝ) ^ 2 * energyDefect ρ / (2 * b) := by
    exact packing_error_le (by positivity) hTpos hbpos
      (energyDefect_nonneg hρ) hcard'
  have hshift (s : Site L) :
      b / 2 * meanOver (T.map (Equiv.addRight s).toEmbedding) ρ (activeOp f) -
          4 * 16 ^ (C.card - 1) * (1 / 4) ^ R -
          (C.card + 2 * R : ℝ) ^ 2 * energyDefect ρ / (2 * b) ≤
        meanOver (T.map (Equiv.addRight s).toEmbedding) ρ (flipOp f) := by
    have hTs : (T.map (Equiv.addRight s).toEmbedding).Nonempty := by
      obtain ⟨t, ht⟩ := hT
      exact ⟨(Equiv.addRight s) t, Finset.mem_map.mpr ⟨t, ht, rfl⟩⟩
    have hs := sign_bound_separated hL h4 hC0 hC hconn hf hd hreach hρ
      hTs hR (hpack.translate s) hb
    simp only [Finset.card_map] at hs
    linarith only [hs, herr]
  have hsum := Finset.sum_le_sum (s := (univ : Finset (Site L)))
    (fun s _ => hshift s)
  have hcardSite : (Fintype.card (Site L) : ℝ) = (L : ℝ) ^ 2 := by
    simp [Site, pow_two]
  calc
    b / 2 * meanOver univ ρ (activeOp f) -
        4 * 16 ^ (C.card - 1) * (1 / 4) ^ R -
        (C.card + 2 * R : ℝ) ^ 2 * energyDefect ρ / (2 * b) =
      (1 / (L : ℝ) ^ 2) * ∑ s : Site L,
        (b / 2 * meanOver (T.map (Equiv.addRight s).toEmbedding) ρ (activeOp f) -
          4 * 16 ^ (C.card - 1) * (1 / 4) ^ R -
          (C.card + 2 * R : ℝ) ^ 2 * energyDefect ρ / (2 * b)) := by
      rw [meanOver_univ_eq hT ρ (activeOp f)]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardSite]
      field_simp [ne_of_gt hLpos, ne_of_gt hbpos] <;> ring
    _ ≤ (1 / (L : ℝ) ^ 2) * ∑ s : Site L,
        meanOver (T.map (Equiv.addRight s).toEmbedding) ρ (flipOp f) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = meanOver univ ρ (flipOp f) :=
      (meanOver_univ_eq hT ρ (flipOp f)).symm

/-- The mean probability of the configuration `x` on the copies of `C`. -/
noncomputable def meanProb (C : Finset (ℤ × ℤ)) (ρ : Op (Site L)) (x : Conf C) : ℝ := meanOver univ ρ (Matrix.single x x 1)

/-- Placement of a diagonal operator is diagonal on the full configuration space. -/
private theorem place_diagonal (d : Conf C → ℂ) (t : Site L) :
    place (Matrix.diagonal d) t =
      Matrix.diagonal (fun x : Conf (Site L) => d (fun c => x (shift t c))) := by
  classical
  funext x y
  by_cases hxy : x = y
  · subst y
    simp [place]
  · by_cases hout :
        ∀ j : Site L, (∀ c ∈ C, j ≠ shift t c) → x j = y j
    · have hr :
          (fun c : C => x (shift t c)) ≠
            (fun c : C => y (shift t c)) := by
        intro he
        apply hxy
        funext j
        by_cases hj : ∃ c : C, shift t c = j
        · obtain ⟨c, hc⟩ := hj
          rw [← hc]
          exact congrFun he c
        · apply hout j
          intro c hc hjc
          exact hj ⟨⟨c, hc⟩, hjc.symm⟩
      simp only [place, if_pos hout, Matrix.diagonal_apply, if_neg hr,
        if_neg hxy]
    · rw [place, if_neg hout, Matrix.diagonal_apply, if_neg hxy]

theorem meanProb_nonneg (hC : Set.InjOn (shift (0 : Site L)) C) {ρ : Op (Site L)} (hρ : IsState ρ) (x : Conf C) : 0 ≤ meanProb C ρ x := by
  classical
  have hx :
      Matrix.single x x (1 : ℂ) =
        Matrix.diagonal (fun y : Conf C => if x = y then (1 : ℂ) else 0) := by
    funext a b
    by_cases hab : a = b
    · subst b
      simp [Matrix.single_apply, Matrix.diagonal_apply]
    · by_cases hxa : x = a
      · subst x
        simp [Matrix.single_apply, Matrix.diagonal_apply, hab]
      · simp [Matrix.single_apply, Matrix.diagonal_apply, hab, hxa]
  unfold meanProb meanOver
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro t ht
  rw [trace_mul_gauge, hx, place_diagonal]
  have hd :
      (Matrix.diagonal (fun y : Conf (Site L) =>
        if x = (fun c : C => y (shift t c)) then (1 : ℂ) else 0)).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro y
    dsimp only
    split_ifs <;> norm_num
  have hm := trace_mul_mono
    (ρ := gauge ρ)
    (A := (0 : Op (Site L)))
    (B := Matrix.diagonal (fun y : Conf (Site L) =>
      if x = (fun c : C => y (shift t c)) then (1 : ℂ) else 0))
    (gauge_isState hρ).1 (by simpa using hd)
  simpa using hm

/-- Placement preserves the identity operator. -/
private theorem place_one (t : Site L) : place (1 : Op C) t = 1 := by
  classical
  funext x y
  by_cases hxy : x = y
  · subst y
    simp [place]
  · by_cases hout :
        ∀ j : Site L, (∀ c ∈ C, j ≠ shift t c) → x j = y j
    · have hr :
          (fun c : C => x (shift t c)) ≠
            (fun c : C => y (shift t c)) := by
        intro he
        apply hxy
        funext j
        by_cases hj : ∃ c : C, shift t c = j
        · obtain ⟨c, hc⟩ := hj
          rw [← hc]
          exact congrFun he c
        · apply hout j
          intro c hc hjc
          exact hj ⟨⟨c, hc⟩, hjc.symm⟩
      simp [place, hout, Matrix.one_apply, hr, hxy]
    · rw [place, if_neg hout, Matrix.one_apply, if_neg hxy]

/-- The Marshall gauge fixes the identity. -/
private theorem gauge_one : gauge (1 : Op (Site L)) = 1 := by
  have hh := gauge_mul (gauge (1 : Op (Site L))) (1 : Op (Site L))
  simpa only [mul_one, gauge_gauge, one_mul] using hh.symm

/-- The mean of the zero observable vanishes. -/
private theorem meanOver_zero (T : Finset (Site L)) (ρ : Op (Site L)) :
    meanOver T ρ (0 : Op C) = 0 := by
  have hp : ∀ t : Site L, place (0 : Op C) t = 0 := by
    intro t
    funext x y
    simp [place]
  have hg : gauge (0 : Op (Site L)) = 0 := by
    funext x y
    simp [gauge]
  simp [meanOver, hp, hg]

/-- The mean is additive in the local observable. -/
private theorem meanOver_add (T : Finset (Site L)) (ρ : Op (Site L))
    (B D : Op C) :
    meanOver T ρ (B + D) = meanOver T ρ B + meanOver T ρ D := by
  have hp : ∀ t : Site L, place (B + D) t = place B t + place D t := by
    intro t
    funext x y
    simp only [place, Matrix.add_apply]
    split <;> simp_all
  have hg : ∀ X Y : Op (Site L), gauge (X + Y) = gauge X + gauge Y := by
    intro X Y
    funext x y
    simp [gauge, mul_add]
  simp only [meanOver, hp, hg, Matrix.mul_add, Matrix.trace_add,
    Complex.add_re, Finset.sum_add_distrib, mul_add]

/-- The mean commutes with finite sums of local observables. -/
private theorem meanOver_finset_sum {ι : Type*} (s : Finset ι)
    (B : ι → Op C) (T : Finset (Site L)) (ρ : Op (Site L)) :
    meanOver T ρ (∑ i ∈ s, B i) = ∑ i ∈ s, meanOver T ρ (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [meanOver_zero]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, meanOver_add, ih, Finset.sum_insert hi]

/-- A state assigns mean one to the identity on every nonempty set of translates. -/
private theorem meanOver_one {T : Finset (Site L)} (hT : T.Nonempty)
    {ρ : Op (Site L)} (hρ : IsState ρ) :
    meanOver T ρ (1 : Op C) = 1 := by
  have hcardpos : 0 < (T.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr hT)
  have hcard : (T.card : ℝ) ≠ 0 := ne_of_gt hcardpos
  simp [meanOver, place_one, gauge_one, hρ.2, hcard]

/-- The diagonal matrix units sum to the identity. -/
private theorem one_eq_sum_single :
    (1 : Op C) = ∑ x : Conf C, Matrix.single x x (1 : ℂ) := by
  classical
  funext u v
  simp only [Matrix.sum_apply]
  rw [Finset.sum_eq_single u]
  · by_cases huv : u = v
    · subst v
      simp [Matrix.one_apply, Matrix.single]
    · simp [Matrix.one_apply, Matrix.single, huv, Ne.symm huv]
  · intro j hj hju
    simp [Matrix.single, hju, Ne.symm hju]
  · simp

theorem sum_meanProb (hC : Set.InjOn (shift (0 : Site L)) C) {ρ : Op (Site L)} (hρ : IsState ρ) : ∑ x, meanProb C ρ x = 1 := by
  classical
  calc
    ∑ x, meanProb C ρ x =
        meanOver univ ρ (∑ x : Conf C, Matrix.single x x (1 : ℂ)) := by
      simpa only [meanProb] using
        (meanOver_finset_sum (univ : Finset (Conf C))
          (fun x => Matrix.single x x (1 : ℂ)) univ ρ).symm
    _ = meanOver univ ρ (1 : Op C) := by
      rw [← one_eq_sum_single (C := C)]
    _ = 1 := meanOver_one Finset.univ_nonempty hρ

/-- The activity projection is the sum of the active diagonal matrix units. -/
private theorem activeOp_eq_sum_single (f : Conf C → Conf C) :
    activeOp f =
      ∑ x : Conf C, if f x ≠ x then Matrix.single x x (1 : ℂ) else 0 := by
  classical
  funext u v
  simp only [Matrix.sum_apply]
  rw [Finset.sum_eq_single u]
  · by_cases huv : u = v
    · subst v
      by_cases ha : f u ≠ u <;> simp [activeOp, ha, Matrix.single]
    · by_cases ha : f u ≠ u <;>
        simp [activeOp, ha, huv, Ne.symm huv, Matrix.single]
  · intro j hj hju
    by_cases ha : f j ≠ j <;>
      simp [ha, Matrix.single, hju, Ne.symm hju]
  · simp

theorem meanOver_activeOp_eq (hC : Set.InjOn (shift (0 : Site L)) C) (f : Conf C → Conf C) (ρ : Op (Site L)) :
    meanOver univ ρ (activeOp f) = ∑ x, if f x ≠ x then meanProb C ρ x else 0 := by
  classical
  rw [activeOp_eq_sum_single, meanOver_finset_sum]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hfx : f x ≠ x
  · simp [hfx, meanProb]
  · simp [hfx, meanOver_zero]

/-- The flip that exchanges the two configurations `u` and `v` and keeps all others. -/
def pairExchange (u v : Conf C) : Conf C → Conf C := Equiv.swap u v

theorem pairExchange_balanced {u v : Conf C} (h : upCount u = upCount v) : IsBalancedFlip (pairExchange u v) := by
  classical
  constructor
  · intro x
    simp [pairExchange]
  · intro x
    by_cases hxu : x = u
    · subst x
      simpa [pairExchange] using h.symm
    · by_cases hxv : x = v
      · subst x
        simpa [pairExchange] using h
      · simp [pairExchange, Equiv.swap_apply_def, hxu, hxv]

/-- A transposition of distinct configurations is active precisely at its two endpoints. -/
private theorem activeOp_pairExchange {u v : Conf C} (huv : u ≠ v) :
    activeOp (pairExchange u v) =
      Matrix.single u u (1 : ℂ) + Matrix.single v v (1 : ℂ) := by
  classical
  funext x y
  by_cases hxu : x = u
  · subst x
    simp [activeOp, pairExchange, Matrix.single, huv, Ne.symm huv, eq_comm]
  · by_cases hxv : x = v
    · subst x
      simp [activeOp, pairExchange, Matrix.single, huv, Ne.symm huv, eq_comm]
    · simp [activeOp, pairExchange, Equiv.swap_apply_def, Matrix.single,
        hxu, hxv, Ne.symm hxu, Ne.symm hxv, eq_comm]

private theorem meanOver_smul_real (T : Finset (Site L)) (ρ : Op (Site L)) (c : ℝ) (B : Op C) :
    meanOver T ρ ((c : ℂ) • B) = c * meanOver T ρ B := by
  have h : ∀ t, (ρ * gauge (place ((c : ℂ) • B) t)).trace.re = c * (ρ * gauge (place B t)).trace.re := by
    intro t
    rw [trace_mul_gauge, trace_mul_gauge, place_eq_embed, place_eq_embed, embed_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
  simp only [meanOver, h, ← Finset.mul_sum]
  ring

private theorem meanOver_nonneg_of_posSemidef (hC : Set.InjOn (shift (0 : Site L)) C) (T : Finset (Site L)) {ρ : Op (Site L)} (hρ : IsState ρ) {B : Op C}
    (hB : B.PosSemidef) : 0 ≤ meanOver T ρ B := by
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => ?_)
  have hinj : Function.Injective fun c : C => shift t (c : ℤ × ℤ) := by
    intro c d h
    refine Subtype.ext (hC c.2 d.2 ?_)
    simp only [shift, Prod.mk.injEq, add_right_inj] at h ⊢
    exact h
  rw [trace_mul_gauge, place_eq_embed]
  exact (Complex.nonneg_iff.mp (trace_mul_nonneg (gauge_isState hρ).1 (embed_posSemidef hinj hB))).1

/-- Positivity of the `2 × 2` block of the averaged density matrix: `2 Re σ(u, v) ≤ 2 √(p_u p_v)`. -/
theorem meanOver_pairExchange_le (hC : Set.InjOn (shift (0 : Site L)) C) {ρ : Op (Site L)} (hρ : IsState ρ) {u v : Conf C} (huv : u ≠ v) :
    meanOver univ ρ (flipOp (pairExchange u v)) ≤ 2 * √(meanProb C ρ u * meanProb C ρ v) := by
  classical
  set F := meanOver univ ρ (flipOp (pairExchange u v)) with hF
  have hquad : ∀ x : ℝ, 0 ≤ meanProb C ρ u * (x * x) + (-F) * x + meanProb C ρ v := by
    intro x
    set w : Conf C → ℂ := fun z => if z = u then (x : ℂ) else if z = v then -1 else 0 with hw
    have h1 := meanOver_nonneg_of_posSemidef hC univ hρ (Matrix.posSemidef_vecMulVec_self_star w)
    have h2 : Matrix.vecMulVec w (star w) = ((x * x : ℝ) : ℂ) • Matrix.single u u 1 + (((-x : ℝ) : ℂ) • flipOp (pairExchange u v) + Matrix.single v v 1) := by
      ext a b
      have hvu : v ≠ u := Ne.symm huv
      simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, flipOp, pairExchange, hw]
      by_cases hau : a = u
      · subst hau
        by_cases hbu : b = a
        · subst hbu; simp [huv, hvu]
        · by_cases hbv : b = v
          · subst hbv; simp [huv, hvu]
          · simp [hbu, hbv, Ne.symm hbu, Ne.symm hbv, hvu]
      · by_cases hav : a = v
        · subst hav
          by_cases hbu : b = u
          · subst hbu; simp [huv, hvu]
          · by_cases hbv : b = a
            · subst hbv; simp [huv, hvu]
            · simp [hbu, hbv, Ne.symm hbu, Ne.symm hbv, huv, hvu]
        · have hsw : Equiv.swap u v a = a := Equiv.swap_apply_of_ne_of_ne hau hav
          have hne : ¬ (b = a ∧ a ≠ b) := fun h => h.2 h.1.symm
          simp [hau, hav, Ne.symm hau, Ne.symm hav, hsw, hne]
    rw [h2, meanOver_add, meanOver_add, meanOver_smul_real, meanOver_smul_real] at h1
    have h3 : meanProb C ρ u = meanOver univ ρ (Matrix.single u u 1) := rfl
    have h4 : meanProb C ρ v = meanOver univ ρ (Matrix.single v v 1) := rfl
    rw [h3, h4]
    linarith
  have hdisc := discrim_le_zero hquad
  rw [discrim] at hdisc
  have h5 : (F / 2) ^ 2 ≤ meanProb C ρ u * meanProb C ρ v := by nlinarith
  have h6 := (le_abs_self _).trans (Real.abs_le_sqrt h5)
  linarith

/-- **From one likely configuration to all of its sector.** If `p_u ≥ M > 0` and the error terms are at most `b M / 4`, then `p_v ≥ b^2 M / 64` for every `v` with the same number of up spins. -/
theorem meanProb_lower (hL : Even L) (h4 : 4 ≤ L) (hC0 : C.Nonempty) (hC : Set.InjOn (shift (0 : Site L)) C) (hconn : IsConnectedCore C) {ρ : Op (Site L)} (hρ : IsState ρ)
    {d R : ℕ} (hd : 1 ≤ d) (hd' : C.card * (C.card - 1) / 2 ≤ d) (hR : 2 * C.card ≤ R) {b M : ℝ} (hb : b = (1 / 128) ^ d / ∏ j ∈ range d, ((R : ℝ) + j)) (hM : 0 < M) {u v : Conf C}
    (hu : M ≤ meanProb C ρ u) (huv : upCount u = upCount v)
    (herr : 4 * 16 ^ (C.card - 1) * (1 / 4) ^ R + (C.card + 2 * R : ℝ) ^ 2 * energyDefect ρ / (2 * b) ≤ b * M / 4) : b ^ 2 * M / 64 ≤ meanProb C ρ v := by
  classical
  have hR1 : 1 ≤ R := by
    have hp : 0 < C.card := Finset.card_pos.mpr hC0
    omega
  have hbpos : 0 < b := by
    rw [hb]
    exact separated_parameter_pos hR1
  have hble : b ≤ 1 := by
    rw [hb]
    exact separated_parameter_le_one hR1
  have hpu0 : 0 ≤ meanProb C ρ u := meanProb_nonneg hC hρ u
  have hpv0 : 0 ≤ meanProb C ρ v := meanProb_nonneg hC hρ v
  have hpu : 0 < meanProb C ρ u := lt_of_lt_of_le hM hu
  by_cases heq : u = v
  · subst v
    have hb2 : b ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg hbpos.le (sub_nonneg.mpr hble)]
    have hfac : b ^ 2 / 64 ≤ 1 := by
      nlinarith
    calc
      b ^ 2 * M / 64 = (b ^ 2 / 64) * M := by ring
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right hfac hM.le
      _ = M := one_mul M
      _ ≤ meanProb C ρ u := hu
  · have hbal : IsBalancedFlip (pairExchange u v) :=
      pairExchange_balanced huv
    have hreach : ∀ x, ExchangeReach d x (pairExchange u v x) := by
      intro x
      exact ExchangeReach.mono hd'
        (exchangeReach_of_upCount hconn (hbal.2 x).symm)
    have hsign := sign_bound_univ hL h4 hC0 hC hconn hbal hd
      hreach hρ hR hb
    have hactive :
        meanOver univ ρ (activeOp (pairExchange u v)) =
          meanProb C ρ u + meanProb C ρ v := by
      rw [activeOp_pairExchange heq, meanOver_add]
      rfl
    rw [hactive] at hsign
    have hscaled :=
      mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ b / 4)
    have hpvscaled :
        0 ≤ b / 2 * meanProb C ρ v :=
      mul_nonneg (by positivity) hpv0
    have hstep :
        b / 4 * meanProb C ρ u ≤
          meanOver univ ρ (flipOp (pairExchange u v)) := by
      linarith only [hsign, herr, hscaled, hpvscaled]
    have hsqrt :
        b / 4 * meanProb C ρ u ≤
          2 * √(meanProb C ρ u * meanProb C ρ v) :=
      hstep.trans (meanOver_pairExchange_le hC hρ heq)
    have hleft0 : 0 ≤ b / 4 * meanProb C ρ u :=
      mul_nonneg (by positivity) hpu0
    have hsq := mul_self_le_mul_self hleft0 hsqrt
    have hsqrt_sq := Real.sq_sqrt (mul_nonneg hpu0 hpv0)
    have hprob :
        b ^ 2 * meanProb C ρ u / 64 ≤ meanProb C ρ v := by
      apply (mul_le_mul_iff_right₀ hpu).mp
      nlinarith only [hsq, hsqrt_sq]
    calc
      b ^ 2 * M / 64 ≤ b ^ 2 * meanProb C ρ u / 64 := by
        nlinarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg b)]
      _ ≤ meanProb C ρ v := hprob

end J1J2NeelLRO
