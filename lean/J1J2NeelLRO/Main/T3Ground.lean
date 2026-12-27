-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import all J1J2NeelLRO.Signs.Average
public import J1J2NeelLRO.Main.T3Strict
public import J1J2NeelLRO.Signs.Singlet

/-!
# Theorem 1.3 (2): the ground states of the frustrated model
-/

public section

open Matrix Finset Filter

namespace J1J2NeelLRO

/-- Reindexing the sites of a configuration preserves its number of up spins. -/
private theorem upCount_comp_equiv
    {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (x : Conf W) :
    upCount (x ∘ e) = upCount x := by
  classical
  unfold upCount
  refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
  · intro i hi
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply] using hi
  · intro i hi j hj hij
    exact e.injective hij
  · intro j hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply, Equiv.apply_symm_apply] using hj

/-- Exchanging two sites is a balanced flip of the configurations. -/
private theorem siteSwap_balanced
    {C : Finset (ℤ × ℤ)} (a b : C) :
    IsBalancedFlip (fun x : Conf C => x ∘ Equiv.swap a b) := by
  classical
  constructor
  · intro x
    funext c
    change x (Equiv.swap a b (Equiv.swap a b c)) = x c
    simp
  · intro x
    exact upCount_comp_equiv (Equiv.swap a b) x

/-- An integer coordinate changing by at most one per step spans fewer than the number of sites. -/
private theorem connectedCore_coordinate_span
    {C : Finset (ℤ × ℤ)} (hconn : IsConnectedCore C)
    (f : (ℤ × ℤ) → ℤ)
    (hstep : ∀ a b : ℤ × ℤ, Adjacent a b → f b ≤ f a + 1)
    {c d : ℤ × ℤ} (hc : c ∈ C) (hd : d ∈ C) :
    |f c - f d| < (C.card : ℤ) := by
  classical
  have hcover :
      ∀ (a b : C) (k : ℤ), f a ≤ k → k ≤ f b →
        ∃ e : C, f e = k := by
    intro a b
    have hpath := hconn a b
    induction hpath with
    | refl =>
        intro k hak hka
        exact ⟨a, le_antisymm hak hka⟩
    | @tail b e hab hbe ih =>
        intro k hak hke
        by_cases hkb : k ≤ f b
        · exact ih k hak hkb
        · have hbk : f b < k := lt_of_not_ge hkb
          have hbe' : f e ≤ f b + 1 := hstep b e hbe
          refine ⟨e, ?_⟩
          omega
  have hordered :
      ∀ a b : C, f a ≤ f b → f b - f a < (C.card : ℤ) := by
    intro a b hab
    have hsub : Finset.Icc (f a) (f b) ⊆ C.image f := by
      intro k hk
      obtain ⟨hak, hkb⟩ := Finset.mem_Icc.mp hk
      obtain ⟨e, he⟩ := hcover a b k hak hkb
      exact Finset.mem_image.mpr ⟨(e : ℤ × ℤ), e.property, he⟩
    have hcard : (Finset.Icc (f a) (f b)).card ≤ C.card :=
      le_trans (Finset.card_le_card hsub) Finset.card_image_le
    rw [Int.card_Icc] at hcard
    omega
  rcases le_total (f c) (f d) with hcd | hdc
  · have hspan : f d - f c < (C.card : ℤ) :=
      hordered ⟨c, hc⟩ ⟨d, hd⟩ hcd
    rw [abs_of_nonpos (sub_nonpos.mpr hcd)]
    omega
  · have hspan : f c - f d < (C.card : ℤ) :=
      hordered ⟨d, hd⟩ ⟨c, hc⟩ hdc
    rw [abs_of_nonneg (sub_nonneg.mpr hdc)]
    exact hspan

/-- Congruent integers whose difference is smaller than the modulus are equal. -/
private theorem int_eq_of_zmod_eq_of_abs_sub_lt
    {L : ℕ} [NeZero L] {a b : ℤ}
    (hab : (a : ZMod L) = (b : ZMod L))
    (hspan : |a - b| < (L : ℤ)) :
    a = b := by
  have hLpos : (0 : ℤ) < (L : ℤ) :=
    lt_of_le_of_lt (abs_nonneg (a - b)) hspan
  have hdiv : (L : ℤ) ∣ b - a :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub a b L).mp hab
  obtain ⟨k, hk⟩ := hdiv
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hspan
  have hkzero : k = 0 := by
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hkneg | hkpos
    · have hkneg' : k ≤ -1 := by omega
      have hmul := mul_le_mul_of_nonneg_left hkneg' hLpos.le
      nlinarith only [hmul, hk, hlo, hhi]
    · have hkpos' : 1 ≤ k := by omega
      have hmul := mul_le_mul_of_nonneg_left hkpos' hLpos.le
      nlinarith only [hmul, hk, hlo, hhi]
  rw [hkzero, mul_zero] at hk
  omega

/-- A connected core with at most half the torus side has no identifications modulo the side. -/
private theorem connectedCore_shift_injOn
    {C : Finset (ℤ × ℤ)} (hconn : IsConnectedCore C)
    {L : ℕ} [NeZero L] (hsize : 2 * C.card ≤ L) :
    Set.InjOn (shift (0 : Site L)) C := by
  classical
  intro c hc d hd hcd
  have hcardL : (C.card : ℤ) ≤ (L : ℤ) := by
    exact_mod_cast (show C.card ≤ L by omega)
  have hfstspan : |c.1 - d.1| < (C.card : ℤ) := by
    refine connectedCore_coordinate_span hconn (fun z => z.1) ?_ hc hd
    intro a b hab
    change |a.1 - b.1| + |a.2 - b.2| = 1 at hab
    have hcoord : |a.1 - b.1| ≤ 1 := by
      linarith [abs_nonneg (a.2 - b.2)]
    have hlower := (abs_le.mp hcoord).1
    change b.1 ≤ a.1 + 1
    omega
  have hsndspan : |c.2 - d.2| < (C.card : ℤ) := by
    refine connectedCore_coordinate_span hconn (fun z => z.2) ?_ hc hd
    intro a b hab
    change |a.1 - b.1| + |a.2 - b.2| = 1 at hab
    have hcoord : |a.2 - b.2| ≤ 1 := by
      linarith [abs_nonneg (a.1 - b.1)]
    have hlower := (abs_le.mp hcoord).1
    change b.2 ≤ a.2 + 1
    omega
  have hfstcast : (c.1 : ZMod L) = (d.1 : ZMod L) := by
    simpa [shift] using congrArg Prod.fst hcd
  have hsndcast : (c.2 : ZMod L) = (d.2 : ZMod L) := by
    simpa [shift] using congrArg Prod.snd hcd
  have hfst : c.1 = d.1 :=
    int_eq_of_zmod_eq_of_abs_sub_lt hfstcast (hfstspan.trans_le hcardL)
  have hsnd : c.2 = d.2 :=
    int_eq_of_zmod_eq_of_abs_sub_lt hsndcast (hsndspan.trans_le hcardL)
  exact Prod.ext hfst hsnd

/-- An extended flip uses the flipped restriction on its support and the original spin elsewhere. -/
private theorem extendFlip_apply
    {A C : Finset (ℤ × ℤ)} (h : A ⊆ C)
    (f : Conf A → Conf A) (x : Conf C) (c : C) :
    extendFlip h f x c =
      if hc : c.1 ∈ A then
        f (fun a => x ⟨a.1, h a.2⟩) ⟨c.1, hc⟩
      else x c := by
  rfl

/-- Extending a two-site exchange to a containing core exchanges the same two sites. -/
private theorem extendFlip_pairFlip_eq_siteSwap
    {P : Finset (ℤ × ℤ)} {u : ℤ × ℤ}
    (h0 : (0, 0) ∈ P) (h1 : u ∈ P)
    (hsub : ({(0, 0), u} : Finset (ℤ × ℤ)) ⊆ P) :
    extendFlip hsub (pairFlip u) =
      (fun x : Conf P => x ∘ Equiv.swap ⟨(0, 0), h0⟩ ⟨u, h1⟩) := by
  classical
  funext x c
  by_cases hc0 : c.1 = (0, 0)
  · have hc : c = ⟨(0, 0), h0⟩ := Subtype.ext hc0
    subst c
    simp [extendFlip_apply, pairFlip, Function.comp_apply]
  · by_cases hc1 : c.1 = u
    · have hc : c = ⟨u, h1⟩ := Subtype.ext hc1
      subst c
      simp [extendFlip_apply, pairFlip, Function.comp_apply]
    · have hcA : c.1 ∉ ({(0, 0), u} : Finset (ℤ × ℤ)) := by
        simp [hc0, hc1]
      have hswap :
          Equiv.swap (⟨(0, 0), h0⟩ : P) ⟨u, h1⟩ c = c := by
        apply Equiv.swap_apply_of_ne_of_ne
        · intro heq
          exact hc0 (congrArg Subtype.val heq)
        · intro heq
          exact hc1 (congrArg Subtype.val heq)
      simp [extendFlip_apply, hcA, Function.comp_apply, hswap]

/-- The coefficient in the separated sign bound is positive and at most one. -/
private theorem signCoefficient_bounds (d R : ℕ) (hR : 1 ≤ R) :
    0 < (1 / 128 : ℝ) ^ d / ∏ j ∈ range d, ((R : ℝ) + j) ∧
      (1 / 128 : ℝ) ^ d / ∏ j ∈ range d, ((R : ℝ) + j) ≤ 1 := by
  have hRreal : (1 : ℝ) ≤ R := by
    exact_mod_cast hR
  have hden :
      ∀ n : ℕ, (1 : ℝ) ≤ ∏ j ∈ range n, ((R : ℝ) + j) := by
    intro n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        rw [Finset.prod_range_succ]
        have hfactor : (1 : ℝ) ≤ (R : ℝ) + n := by
          have hn : (0 : ℝ) ≤ n := by positivity
          linarith
        simpa only [one_mul] using
          (mul_le_mul ih hfactor (by norm_num : (0 : ℝ) ≤ 1)
            (le_trans (by norm_num : (0 : ℝ) ≤ 1) ih))
  have hpow : ∀ n : ℕ, (1 / 128 : ℝ) ^ n ≤ 1 := by
    intro n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        rw [pow_succ]
        calc
          (1 / 128 : ℝ) ^ n * (1 / 128) ≤ 1 * (1 / 128) :=
            mul_le_mul_of_nonneg_right ih (by norm_num)
          _ ≤ 1 := by norm_num
  have hdenpos :
      0 < ∏ j ∈ range d, ((R : ℝ) + j) :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (hden d)
  constructor
  · exact div_pos (by positivity) hdenpos
  · apply (div_le_iff₀ hdenpos).2
    simpa only [one_mul] using (hpow d).trans (hden d)

set_option maxRecDepth 4096 in
/-- Exactly six configurations of four sites have two up spins. -/
private theorem card_fourSite_middle
    {C : Finset (ℤ × ℤ)} (hp : C.card = 4) :
    (univ.filter (fun x : Conf C => upCount x = 2)).card = 6 := by
  have hfinite :
      (univ.filter (fun x : Conf (Fin 4) => upCount x = 2)).card = 6 := by
    decide
  classical
  have hc : Fintype.card C = Fintype.card (Fin 4) := by
    simpa using hp
  let e : C ≃ Fin 4 := Fintype.equivOfCardEq hc
  calc
    (univ.filter (fun x : Conf C => upCount x = 2)).card =
        (univ.filter (fun x : Conf (Fin 4) => upCount x = 2)).card := by
      refine Finset.card_bij (fun x _ => x ∘ e.symm) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        simpa only [upCount_comp_equiv] using hx
      · intro x hx y hy hxy
        funext c
        have h := congrFun hxy (e c)
        simpa only [Function.comp_apply, Equiv.symm_apply_apply] using h
      · intro y hy
        refine ⟨y ∘ e, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          simpa only [upCount_comp_equiv] using hy
        · funext c
          simp only [Function.comp_apply, Equiv.apply_symm_apply]
    _ = 6 := hfinite

/-- A middle-sector mass of at least one fifth gives a configuration of mass at least one thirtieth. -/
private theorem exists_fourSite_likely
    {C : Finset (ℤ × ℤ)} (hp : C.card = 4) (p : Conf C → ℝ)
    (hsum : 1 / 5 ≤ ∑ x : Conf C, if upCount x = 2 then p x else 0) :
    ∃ x : Conf C, upCount x = 2 ∧ 1 / 30 ≤ p x := by
  classical
  let S : Finset (Conf C) := univ.filter (fun x => upCount x = 2)
  have hcard : S.card = 6 := card_fourSite_middle hp
  have hS : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; norm_num)
  have hsumS : 1 / 5 ≤ ∑ x ∈ S, p x := by
    simpa only [S, Finset.sum_filter] using hsum
  by_contra hnone
  have hsmall : ∀ x ∈ S, p x < 1 / 30 := by
    intro x hx
    have hxmid : upCount x = 2 := (Finset.mem_filter.mp hx).2
    exact lt_of_not_ge (fun hge => hnone ⟨x, hxmid, hge⟩)
  have hlt :
      (∑ x ∈ S, p x) < ∑ _x ∈ S, (1 / 30 : ℝ) := by
    apply Finset.sum_lt_sum
    · intro x hx
      exact (hsmall x hx).le
    · obtain ⟨x, hx⟩ := hS
      exact ⟨x, hx, hsmall x hx⟩
  have hconst : (∑ _x ∈ S, (1 / 30 : ℝ)) = 1 / 5 := by
    simp only [Finset.sum_const, nsmul_eq_mul, hcard]
    norm_num
  rw [hconst] at hlt
  exact (not_lt_of_ge hsumS) hlt

/-- Two sites at the distance `m`: with `b = (1/128)^m / (R (R+1) ⋯ (R+m-1))` and `R ≥ 2 (m + 1)` the mean of the exchange is at least `b/6` minus the errors, for `δ ≤ 5 g/4`. -/
theorem pairFlip_mean_lower {m R : ℕ} (hm : 1 ≤ m) (hR : 2 * (m + 1) ≤ R) {b : ℝ} (hb : b = (1 / 128) ^ m / ∏ j ∈ range m, ((R : ℝ) + j)) {u : ℤ × ℤ} (hu : |u.1| + |u.2| = m)
    {L : ℕ} [NeZero L] (hL : Even L) (hL' : 2 * m + 4 ≤ L) {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) :
    b / 6 - 4 * 16 ^ m * (1 / 4) ^ R - (m + 1 + 2 * R : ℝ) ^ 2 * (5 / 4 * g) / (2 * b) ≤ meanOver univ (groundState L g) (flipOp (pairFlip u)) := by
  classical
  obtain ⟨P, h0, h1, hp, hconn, hpath⟩ := exists_path_core hm hu
  have hfour : 4 ≤ L := by omega
  have hP0 : P.Nonempty := ⟨(0, 0), h0⟩
  have hPinj : Set.InjOn (shift (0 : Site L)) P :=
    connectedCore_shift_injOn hconn (by omega)
  have hu0 : u ≠ (0, 0) := by
    intro heq
    have hz : (m : ℤ) = 0 := by
      simpa [heq] using hu.symm
    omega
  have huT : shift (0 : Site L) (0, 0) ≠ shift 0 u := by
    intro heq
    exact hu0 (hPinj h0 h1 heq).symm
  have hsub : ({(0, 0), u} : Finset (ℤ × ℤ)) ⊆ P := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact h0
    · exact h1
  let f : Conf P → Conf P :=
    fun x => x ∘ Equiv.swap ⟨(0, 0), h0⟩ ⟨u, h1⟩
  have hf : IsBalancedFlip f :=
    siteSwap_balanced ⟨(0, 0), h0⟩ ⟨u, h1⟩
  have hreach : ∀ x : Conf P, ExchangeReach m x (f x) := hpath
  have hext : extendFlip hsub (pairFlip u) = f :=
    extendFlip_pairFlip_eq_siteSwap h0 h1 hsub
  have hρ : IsState (groundState L g) := groundState_isState L g
  have hbpos : 0 < b := by
    rw [hb]
    exact (signCoefficient_bounds m R (by omega)).1
  have hsign :=
    sign_bound_univ hL hfour hP0 hPinj hconn hf hm hreach hρ
      (by omega : 2 * P.card ≤ R) hb
  have hmeans :=
    meanOver_extendFlip hsub hPinj (pairFlip u) univ (groundState L g)
  rw [hext] at hmeans
  rw [hmeans.1, hmeans.2] at hsign
  simp only [hp, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hsign
  have hactive :=
    meanOver_pairFlip_active hL hfour hg hg' huT
  have hbase :
      b / 6 ≤ b / 2 * meanOver univ (groundState L g) (activeOp (pairFlip u)) := by
    have hmul :=
      mul_le_mul_of_nonneg_left hactive (show 0 ≤ b / 2 by positivity)
    nlinarith only [hmul]
  have henergy : energyDefect (groundState L g) ≤ 5 / 4 * g :=
    energyDefect_groundState_le hfour hg hρ (groundState_eigen L g)
  have hEerr :
      (m + 1 + 2 * R : ℝ) ^ 2 * energyDefect (groundState L g) / (2 * b) ≤
        (m + 1 + 2 * R : ℝ) ^ 2 * (5 / 4 * g) / (2 * b) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left henergy (sq_nonneg _)) (by positivity)
  linarith only [hsign, hbase, hEerr]

/-- Four sites: with `d = 6`, `M = 1/30`, and errors of at most `b^3 / 15360` the mean of the flip is at least `b^3 / 7680`. -/
theorem fourSite_mean_lower {R : ℕ} (hR : 8 ≤ R) {b : ℝ} (hb : b = (1 / 128) ^ 6 / ∏ j ∈ range 6, ((R : ℝ) + j)) {C : Finset (ℤ × ℤ)} {f : Conf C → Conf C} (hp : C.card = 4)
    (hconn : IsConnectedCore C) (hf : IsBalancedFlip f) (hmid : ∃ x, upCount x = 2 ∧ f x ≠ x) {L : ℕ} [NeZero L] (hL : Even L) (hL' : 8 ≤ L) {g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1 / 2)
    (herr : 4 * 16 ^ 3 * (1 / 4) ^ R + (4 + 2 * R : ℝ) ^ 2 * (5 / 4 * g) / (2 * b) ≤ b ^ 3 / 7680) :
    b ^ 3 / 7680 ≤ meanOver univ (groundState L g) (flipOp f) := by
  classical
  have hfour : 4 ≤ L := by omega
  have hC0 : C.Nonempty := Finset.card_pos.mp (by omega)
  have hCinj : Set.InjOn (shift (0 : Site L)) C :=
    connectedCore_shift_injOn hconn (by omega)
  have hρ : IsState (groundState L g) := groundState_isState L g
  have hbounds : 0 < b ∧ b ≤ 1 := by
    rw [hb]
    exact signCoefficient_bounds 6 R (by omega)
  obtain ⟨hbpos, hbone⟩ := hbounds
  have hbnonneg : 0 ≤ b := hbpos.le
  have hbSq : b ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hbnonneg (sub_nonneg.mpr hbone)]
  have hbCube : b ^ 3 ≤ b := by
    nlinarith [mul_nonneg hbnonneg (sub_nonneg.mpr hbSq)]
  have henergy : energyDefect (groundState L g) ≤ 5 / 4 * g :=
    energyDefect_groundState_le hfour hg hρ (groundState_eigen L g)
  have hEerr :
      (4 + 2 * R : ℝ) ^ 2 * energyDefect (groundState L g) / (2 * b) ≤
        (4 + 2 * R : ℝ) ^ 2 * (5 / 4 * g) / (2 * b) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left henergy (sq_nonneg _)) (by positivity)
  have herror :
      4 * 16 ^ 3 * (1 / 4) ^ R +
          (4 + 2 * R : ℝ) ^ 2 * energyDefect (groundState L g) / (2 * b) ≤
        b ^ 3 / 7680 := by
    linarith only [herr, hEerr]
  have herrProb :
      4 * 16 ^ 3 * (1 / 4) ^ R +
          (4 + 2 * R : ℝ) ^ 2 * energyDefect (groundState L g) / (2 * b) ≤
        b * (1 / 30) / 4 := by
    refine herror.trans ?_
    linarith only [hbCube, hbnonneg]
  obtain ⟨u, humid, hu⟩ :=
    exists_fourSite_likely hp (meanProb C (groundState L g))
      (sum_meanProb_middle hL hfour hg hg' hCinj hp)
  obtain ⟨v, hvmid, hvactive⟩ := hmid
  have huv : upCount u = upCount v := humid.trans hvmid.symm
  have hpv :=
    meanProb_lower hL hfour hC0 hCinj hconn hρ
      (d := 6) (R := R) (b := b) (M := 1 / 30)
      (by norm_num) (by norm_num [hp]) (by omega) hb
      (by norm_num) hu huv (by simpa [hp] using herrProb)
  have hactive :
      meanProb C (groundState L g) v ≤
        meanOver univ (groundState L g) (activeOp f) := by
    rw [meanOver_activeOp_eq hCinj f (groundState L g)]
    calc
      meanProb C (groundState L g) v =
          (if f v ≠ v then meanProb C (groundState L g) v else 0) := by
        rw [if_pos hvactive]
      _ ≤ ∑ x : Conf C, if f x ≠ x then meanProb C (groundState L g) x else 0 := by
        exact Finset.single_le_sum
          (s := (univ : Finset (Conf C))) (a := v)
          (f := fun x : Conf C =>
            if f x ≠ x then meanProb C (groundState L g) x else 0)
          (by
            intro x hx
            split_ifs
            · exact meanProb_nonneg hCinj hρ x
            · exact le_rfl)
          (Finset.mem_univ v)
  have hlower :
      b ^ 3 / 3840 ≤ b / 2 * meanOver univ (groundState L g) (activeOp f) := by
    have hmul :=
      mul_le_mul_of_nonneg_left (hpv.trans hactive)
        (show 0 ≤ b / 2 by positivity)
    nlinarith only [hmul]
  have hreach : ∀ x : Conf C, ExchangeReach 6 x (f x) := by
    intro x
    have h := exchangeReach_of_upCount hconn (hf.2 x).symm
    simpa [hp] using h
  have hsign :=
    sign_bound_univ hL hfour hC0 hCinj hconn hf
      (by norm_num : 1 ≤ 6) hreach hρ
      (by omega : 2 * C.card ≤ R) hb
  norm_num only [hp] at hsign
  linarith only [hsign, hlower, herror]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- The proof of `theorem_1_3_ground_state_signs`, see `MainTheorems.lean`. -/
theorem theorem_1_3_ground_state_signs_proof :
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
        ∀ g : ℝ, 0 ≤ g → g ≤ 1 / 10 ^ 112 → 1 / 10 ^ 81 ≤ meanOver univ (groundState L g) (flipOp f)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A hA
    rcases theorem_1_3_strict_local_signs_proof A hA with
      ⟨δ₀, hδ₀, h, hh, L₀, hstrict⟩
    refine ⟨min (δ₀ / 2) (1 / 2), by positivity,
      h, hh, max L₀ 4, ?_⟩
    intro L _ hL hlarge g hg hgs ρ hρ hE x y hxy
    have hlarge₀ : L₀ ≤ L :=
      (le_max_left L₀ 4).trans hlarge
    have hfour : 4 ≤ L :=
      (le_max_right L₀ 4).trans hlarge
    have hgδ : g ≤ δ₀ / 2 :=
      hgs.trans (min_le_left _ _)
    have henergy : energyDefect ρ ≤ 5 / 4 * g :=
      energyDefect_groundState_le hfour hg hρ hE
    have hdefect : energyDefect ρ ≤ δ₀ := by
      linarith
    exact hstrict L hL hlarge₀ ρ hρ hdefect x y hxy
  · intro u hu
    refine ⟨8, ?_⟩
    intro L _ hL hlarge g hg hgmax
    have hhalf : g ≤ 1 / 2 :=
      hgmax.trans (by norm_num)
    let b : ℝ :=
      (1 / 128) ^ 2 / ∏ j ∈ range 2, ((19 : ℝ) + j)
    have hbound :=
      pairFlip_mean_lower (m := 2) (R := 19) (b := b)
        (by norm_num) (by norm_num) rfl hu hL
        (by omega) hg hhalf
    norm_num [b, Finset.prod_range_succ] at hbound hgmax ⊢
    linarith only [hbound, hgmax]
  · intro u hu
    refine ⟨20, ?_⟩
    intro L _ hL hlarge g hg hgmax
    have hhalf : g ≤ 1 / 2 :=
      hgmax.trans (by norm_num)
    let b : ℝ :=
      (1 / 128) ^ 8 / ∏ j ∈ range 8, ((73 : ℝ) + j)
    have hbound :=
      pairFlip_mean_lower (m := 8) (R := 73) (b := b)
        (by norm_num) (by norm_num) rfl hu hL
        (by omega) hg hhalf
    norm_num [b, Finset.prod_range_succ] at hbound hgmax ⊢
    linarith only [hbound, hgmax]
  · intro C f hp hconn hf hmid
    refine ⟨8, ?_⟩
    intro L _ hL hlarge g hg hgmax
    have hhalf : g ≤ 1 / 2 :=
      hgmax.trans (by norm_num)
    let b : ℝ :=
      (1 / 128) ^ 6 / ∏ j ∈ range 6, ((143 : ℝ) + j)
    have herr :
        4 * 16 ^ 3 * (1 / 4) ^ 143 +
            (4 + 2 * 143 : ℝ) ^ 2 * (5 / 4 * g) / (2 * b) ≤
          b ^ 3 / 7680 := by
      norm_num [b, Finset.prod_range_succ] at hgmax ⊢
      linarith only [hgmax]
    have hbound :=
      fourSite_mean_lower (R := 143) (b := b)
        (by norm_num) rfl hp hconn hf hmid hL hlarge hg hhalf herr
    have hnum : (1 : ℝ) / 10 ^ 81 ≤ b ^ 3 / 7680 := by
      norm_num [b, Finset.prod_range_succ]
    exact hnum.trans hbound

end J1J2NeelLRO
