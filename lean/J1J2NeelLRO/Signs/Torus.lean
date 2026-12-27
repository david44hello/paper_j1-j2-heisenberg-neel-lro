-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Signs.Gauge
import all J1J2NeelLRO.Signs.Gauge
import all J1J2NeelLRO.Signs.Frame
public import J1J2NeelLRO.Signs.Expectation

/-!
# The sign bounds of Theorem 4.2 and Lemma 4.3 on the torus
-/

public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace J1J2NeelLRO

variable {L : ℕ} [NeZero L] {C : Finset (ℤ × ℤ)} {f : Conf C → Conf C}

/-- Projection formulas for the bonds, translated cores, and extended flips. -/
private theorem packingFrame_spec_aux {n : ℕ} (t : Fin n → Site L) :
    (∀ e : Site L × Bool, (packingFrame C f t).fst e = e.1) ∧
    (∀ e : Site L × Bool,
      (packingFrame C f t).snd e =
        e.1 + (if e.2 then (0, 1) else (1, 0))) ∧
    (∀ i : Fin n, (packingFrame C f t).core i = C.image (shift (t i))) ∧
    (∀ (i : Fin n) (x : Conf (Site L)) (j : Site L),
      (packingFrame C f t).flip i x j =
        if h : ∃ c : C, shift (t i) c = j then
          f (fun c : C => x (shift (t i) c)) h.choose
        else x j) := by
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- Translation preserves injectivity of the embedding of a core into the torus. -/
private theorem packingFrame_shift_injOn_aux
    (hC : Set.InjOn (shift (0 : Site L)) C) (t : Site L) :
    Set.InjOn (shift t) C := by
  intro c hc d hd hcd
  have h₁ : t.1 + (c.1 : ZMod L) = t.1 + (d.1 : ZMod L) :=
    congrArg Prod.fst hcd
  have h₂ : t.2 + (c.2 : ZMod L) = t.2 + (d.2 : ZMod L) :=
    congrArg Prod.snd hcd
  apply hC hc hd
  apply Prod.ext
  · simpa [shift] using (add_left_cancel h₁)
  · simpa [shift] using (add_left_cancel h₂)

/-- On an embedded core, the extended flip agrees with the original flip. -/
private theorem packingFrame_flip_shift_aux
    (hC : Set.InjOn (shift (0 : Site L)) C) {n : ℕ}
    (t : Fin n → Site L) (i : Fin n) (x : Conf (Site L)) (c : C) :
    (packingFrame C f t).flip i x (shift (t i) c) =
      f (fun d : C => x (shift (t i) d)) c := by
  classical
  have h : ∃ d : C, shift (t i) d = shift (t i) c := ⟨c, rfl⟩
  have hc : h.choose = c := by
    apply Subtype.ext
    exact packingFrame_shift_injOn_aux hC (t i)
      h.choose.property c.property h.choose_spec
  rw [(packingFrame_spec_aux (C := C) (f := f) t).2.2.2
    i x (shift (t i) c), dif_pos h, hc]

theorem packingFrame_isGood (h4 : 4 ≤ L) (hC0 : C.Nonempty) (hC : Set.InjOn (shift (0 : Site L)) C) (hf : IsBalancedFlip f) {n : ℕ} {t : Fin n → Site L}
    (ht : ∀ i j, i ≠ j → ∀ c ∈ C, ∀ d ∈ C, shift (t i) c ≠ shift (t j) d) : (packingFrame C f t).IsGood := by
  classical
  letI : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨hfst, hsnd, hcore, hflip⟩ :=
    packingFrame_spec_aux (C := C) (f := f) t
  refine
    { ne := ?_
      nonempty := ?_
      disjoint := ?_
      flip_flip := ?_
      flip_outside := ?_
      flip_congr := ?_ }
  · rintro ⟨u, b⟩ h
    rw [hfst, hsnd] at h
    cases b with
    | false =>
        have hx : u.1 = u.1 + (1 : ZMod L) := congrArg Prod.fst h
        have hx' : u.1 + (1 : ZMod L) = u.1 + 0 := by
          simpa only [add_zero] using hx.symm
        exact one_ne_zero (add_left_cancel hx')
    | true =>
        have hx : u.2 = u.2 + (1 : ZMod L) := congrArg Prod.snd h
        have hx' : u.2 + (1 : ZMod L) = u.2 + 0 := by
          simpa only [add_zero] using hx.symm
        exact one_ne_zero (add_left_cancel hx')
  · intro i
    rw [hcore i]
    rcases hC0 with ⟨c, hc⟩
    exact ⟨shift (t i) c, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩
  · intro i j hij
    rw [hcore i, hcore j]
    apply Finset.disjoint_left.mpr
    intro v hvi hvj
    rcases Finset.mem_image.mp hvi with ⟨c, hc, hcv⟩
    rcases Finset.mem_image.mp hvj with ⟨d, hd, hdv⟩
    exact ht i j hij c hc d hd (hcv.trans hdv.symm)
  · intro i x
    funext v
    by_cases hv : ∃ c : C, shift (t i) c = v
    · rcases hv with ⟨c, rfl⟩
      have hx :
          (fun d : C => (packingFrame C f t).flip i x (shift (t i) d)) =
            f (fun d : C => x (shift (t i) d)) := by
        funext d
        exact packingFrame_flip_shift_aux (f := f) hC t i x d
      calc
        (packingFrame C f t).flip i ((packingFrame C f t).flip i x)
            (shift (t i) c) =
            f (fun d : C => (packingFrame C f t).flip i x (shift (t i) d)) c :=
          packingFrame_flip_shift_aux (f := f) hC t i
            ((packingFrame C f t).flip i x) c
        _ = f (f (fun d : C => x (shift (t i) d))) c := by rw [hx]
        _ = x (shift (t i) c) := congrFun (hf.1 _) c
    · simp only [hflip, dif_neg hv]
  · intro i x v hv
    have hnot : ¬ ∃ c : C, shift (t i) c = v := by
      rintro ⟨c, hc⟩
      apply hv
      rw [hcore i]
      exact Finset.mem_image.mpr ⟨c, c.property, hc⟩
    simp only [hflip, dif_neg hnot]
  · intro i x y hxy v hv
    rw [hcore i] at hv
    rcases Finset.mem_image.mp hv with ⟨c, hc, rfl⟩
    have hxy' :
        (fun d : C => x (shift (t i) d)) =
          (fun d : C => y (shift (t i) d)) := by
      funext d
      apply hxy (shift (t i) d)
      rw [hcore i]
      exact Finset.mem_image.mpr ⟨d, d.property, rfl⟩
    rw [packingFrame_flip_shift_aux (f := f) hC t i x ⟨c, hc⟩,
      packingFrame_flip_shift_aux (f := f) hC t i y ⟨c, hc⟩, hxy']

/-- The bond between two neighbors of the core. -/
private theorem exists_bond_aux (t : Site L) {c d : ℤ × ℤ} (h : Adjacent c d) : ∃ e : Site L × Bool,
    (e.1 = shift t c ∧ e.1 + (if e.2 then ((0, 1) : Site L) else (1, 0)) = shift t d) ∨
      (e.1 = shift t d ∧ e.1 + (if e.2 then ((0, 1) : Site L) else (1, 0)) = shift t c) := by
  obtain ⟨c1, c2⟩ := c
  obtain ⟨d1, d2⟩ := d
  have h' : |c1 - d1| + |c2 - d2| = 1 := h
  have hcases : (d1 = c1 + 1 ∧ d2 = c2) ∨ (c1 = d1 + 1 ∧ d2 = c2) ∨ (d1 = c1 ∧ d2 = c2 + 1) ∨ (d1 = c1 ∧ c2 = d2 + 1) := by
    rcases abs_cases (c1 - d1) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases abs_cases (c2 - d2) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨(shift t (c1, d2), false), Or.inl ⟨rfl, by simp [shift, Prod.ext_iff, add_assoc]⟩⟩
  · exact ⟨(shift t (d1, d2), false), Or.inr ⟨rfl, by simp [shift, Prod.ext_iff, add_assoc]⟩⟩
  · exact ⟨(shift t (d1, c2), true), Or.inl ⟨rfl, by simp [shift, Prod.ext_iff, add_assoc]⟩⟩
  · exact ⟨(shift t (d1, d2), true), Or.inr ⟨rfl, by simp [shift, Prod.ext_iff, add_assoc]⟩⟩

/-- A tree that grows by one site and one bond in each step. -/
private theorem exists_partial_tree_aux (hC : Set.InjOn (shift (0 : Site L)) C) (hconn : IsConnectedCore C) (t : Site L) {c₀ : ℤ × ℤ}
    (hc₀ : c₀ ∈ C) (n : ℕ) (hn : n + 1 ≤ C.card) :
    ∃ (D : Finset (ℤ × ℤ)) (T : Finset (Site L × Bool)), D ⊆ C ∧ c₀ ∈ D ∧ D.card = n + 1 ∧ T.card = n ∧
      (∀ e ∈ T, e.1 ∈ D.image (shift t) ∧ e.1 + (if e.2 then ((0, 1) : Site L) else (1, 0)) ∈ D.image (shift t)) ∧
      ∀ d ∈ D, Relation.ReflTransGen (fun a b => ∃ e ∈ T, (e.1 = a ∧ e.1 + (if e.2 then ((0, 1) : Site L) else (1, 0)) = b) ∨
        (e.1 = b ∧ e.1 + (if e.2 then ((0, 1) : Site L) else (1, 0)) = a)) (shift t c₀) (shift t d) := by
  classical
  have hinj := packingFrame_shift_injOn_aux hC t
  induction n with
  | zero =>
    refine ⟨{c₀}, ∅, by simpa using hc₀, by simp, by simp, by simp, by simp, ?_⟩
    intro d hd
    rw [Finset.mem_singleton.mp hd]
  | succ n ih =>
    obtain ⟨D, T, hDC, hcD, hDn, hTn, hTD, hreach⟩ := ih (by omega)
    obtain ⟨x, hxC, hxD⟩ : ∃ x ∈ C, x ∉ D := by
      by_contra h
      push Not at h
      have := Finset.card_le_card (show C ⊆ D from h)
      omega
    -- the first step that leaves `D`
    obtain ⟨c, d, hc, hdC, hd, hcd⟩ : ∃ c d, c ∈ D ∧ d ∈ C ∧ d ∉ D ∧ Adjacent c d := by
      have h : ∀ y : C, Relation.ReflTransGen (fun a b : C => Adjacent a b) ⟨c₀, hc₀⟩ y →
          (y : ℤ × ℤ) ∈ D ∨ ∃ c d, c ∈ D ∧ d ∈ C ∧ d ∉ D ∧ Adjacent c d := by
        intro y hy
        induction hy with
        | refl => exact Or.inl hcD
        | @tail a b _ hab ih =>
          rcases ih with ha | h
          · by_cases hb : (b : ℤ × ℤ) ∈ D
            · exact Or.inl hb
            · exact Or.inr ⟨a, b, ha, b.2, hb, hab⟩
          · exact Or.inr h
      rcases h ⟨x, hxC⟩ (hconn _ _) with h1 | h1
      · exact absurd h1 hxD
      · exact h1
    obtain ⟨e, he⟩ := exists_bond_aux (L := L) t hcd
    have hdim : shift t d ∉ D.image (shift t) := by
      intro h
      obtain ⟨d', hd', h1⟩ := Finset.mem_image.mp h
      exact hd (hinj (hDC hd') hdC h1 ▸ hd')
    have heT : e ∉ T := by
      intro h
      obtain ⟨h1, h2⟩ := hTD e h
      rcases he with ⟨-, h3⟩ | ⟨h3, -⟩
      · exact hdim (h3 ▸ h2)
      · exact hdim (h3 ▸ h1)
    refine ⟨insert d D, insert e T, Finset.insert_subset hdC hDC, Finset.mem_insert_of_mem hcD, by rw [Finset.card_insert_of_notMem hd, hDn],
      by rw [Finset.card_insert_of_notMem heT, hTn], ?_, ?_⟩
    · have hcm : shift t c ∈ (insert d D).image (shift t) := Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hc)
      have hdm : shift t d ∈ (insert d D).image (shift t) := Finset.mem_image_of_mem _ (Finset.mem_insert_self d D)
      intro e' he'
      rcases Finset.mem_insert.mp he' with rfl | he'
      · rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h2, h1]; exact ⟨hcm, hdm⟩
        · rw [h2, h1]; exact ⟨hdm, hcm⟩
      · obtain ⟨h1, h2⟩ := hTD e' he'
        exact ⟨Finset.image_subset_image (Finset.subset_insert d D) h1, Finset.image_subset_image (Finset.subset_insert d D) h2⟩
    · have hold : ∀ y ∈ D, Relation.ReflTransGen (fun a b => ∃ e' ∈ insert e T, (e'.1 = a ∧ e'.1 + (if e'.2 then ((0, 1) : Site L) else (1, 0)) = b) ∨
          (e'.1 = b ∧ e'.1 + (if e'.2 then ((0, 1) : Site L) else (1, 0)) = a)) (shift t c₀) (shift t y) := fun y hy =>
        Relation.ReflTransGen.mono (fun a b ⟨e', he', h1⟩ => ⟨e', Finset.mem_insert_of_mem he', h1⟩) _ _ (hreach y hy)
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (hold c hc).tail ⟨e, Finset.mem_insert_self e T, he.imp id fun h => ⟨h.1, h.2⟩⟩
      · exact hold y hy

/-- Each embedded connected core is connected by a set of exactly one fewer internal bonds than sites. -/
private theorem packingFrame_tree_aux
    (h4 : 4 ≤ L) (hC0 : C.Nonempty)
    (hC : Set.InjOn (shift (0 : Site L)) C)
    (hconn : IsConnectedCore C) {n : ℕ} (t : Fin n → Site L) :
    ∀ i, ∃ T : Finset (Site L × Bool),
      T.card = C.card - 1 ∧
      T ⊆ (packingFrame C f t).inside ((packingFrame C f t).core i) ∧
      ∀ u ∈ (packingFrame C f t).core i,
        ∀ v ∈ (packingFrame C f t).core i,
          Relation.ReflTransGen
            (fun a b => ∃ e ∈ T,
              ((packingFrame C f t).fst e = a ∧
                (packingFrame C f t).snd e = b) ∨
              ((packingFrame C f t).fst e = b ∧
                (packingFrame C f t).snd e = a)) u v := by
  classical
  obtain ⟨hfst, hsnd, hcore, -⟩ := packingFrame_spec_aux (C := C) (f := f) t
  intro i
  obtain ⟨c₀, hc₀⟩ := hC0
  have hpos : 0 < C.card := Finset.card_pos.mpr ⟨c₀, hc₀⟩
  obtain ⟨D, T, hDC, hcD, hDn, hTn, hTD, hreach⟩ := exists_partial_tree_aux hC hconn (t i) hc₀ (C.card - 1) (by omega)
  have hD : D = C := Finset.eq_of_subset_of_card_le hDC (by omega)
  subst hD
  refine ⟨T, hTn, fun e he => ?_, ?_⟩
  · rw [Frame.inside, Finset.mem_filter, hfst, hsnd, hcore]
    exact ⟨Finset.mem_univ e, hTD e he⟩
  simp only [hfst, hsnd, hcore]
  intro u hu v hv
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
  refine Relation.ReflTransGen.trans ?_ (hreach d hd)
  have hsymm : ∀ {R' : Site L → Site L → Prop}, (∀ a b, R' a b → R' b a) → ∀ a b, Relation.ReflTransGen R' a b → Relation.ReflTransGen R' b a := by
    intro R' hR a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (hR _ _ hbc)) ih
  exact hsymm (fun a b ⟨e, he, h⟩ => ⟨e, he, h.symm⟩) _ _ (hreach c hc)

/-- Every site has four neighbors, for `L ≥ 4` the bonds are determined by their ends, and a connected core has a spanning tree of `p - 1` of its bonds. -/
theorem packingFrame_isLattice (h4 : 4 ≤ L) (hC0 : C.Nonempty) (hC : Set.InjOn (shift (0 : Site L)) C) (hconn : IsConnectedCore C) {n : ℕ} (t : Fin n → Site L) :
    (packingFrame C f t).IsLattice (C.card - 1) := by
  classical
  refine
    { nbr := ?_
      ends := ?_
      tree := ?_ }
  · refine ⟨fun u => ![u + (1, 0), u + (0, 1),
      u - (1, 0), u - (0, 1)], ?_⟩
    rintro ⟨u, b⟩
    cases b with
    | false =>
        constructor
        · exact ⟨0, rfl⟩
        · refine ⟨2, ?_⟩
          change (u + (1, 0)) - (1, 0) = u
          exact add_sub_cancel_right _ _
    | true =>
        constructor
        · exact ⟨1, rfl⟩
        · refine ⟨3, ?_⟩
          change (u + (0, 1)) - (0, 1) = u
          exact add_sub_cancel_right _ _
  · rintro ⟨u, b⟩ ⟨v, c⟩ he
    letI : Fact (1 < L) := ⟨by omega⟩
    have hone : (1 : ZMod L) ≠ 0 := one_ne_zero
    have htwo : (2 : ZMod L) ≠ 0 := by
      intro hz
      have hdiv : L ∣ 2 := (ZMod.natCast_eq_zero_iff 2 L).mp hz
      have hle : L ≤ 2 := Nat.le_of_dvd (by norm_num) hdiv
      omega
    change s(u, u + (if b then (0, 1) else (1, 0))) =
      s(v, v + (if c then (0, 1) else (1, 0))) at he
    cases b <;> cases c
    · rcases Sym2.eq_iff.mp he with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact congrArg (fun z : Site L => (z, false)) h
      · have hx : u.1 = v.1 + (1 : ZMod L) := congrArg Prod.fst h
        have hy : u.1 + (1 : ZMod L) = v.1 := congrArg Prod.fst h'
        exfalso
        apply htwo
        linear_combination hy - hx
    · rcases Sym2.eq_iff.mp he with ⟨h, h'⟩ | ⟨h, h'⟩
      · have hx : u.1 = v.1 := congrArg Prod.fst h
        have hy : u.1 + (1 : ZMod L) = v.1 + 0 := congrArg Prod.fst h'
        exfalso
        apply hone
        linear_combination hy - hx
      · have hx : u.1 = v.1 + 0 := congrArg Prod.fst h
        have hy : u.1 + (1 : ZMod L) = v.1 := congrArg Prod.fst h'
        exfalso
        apply hone
        linear_combination hy - hx
    · rcases Sym2.eq_iff.mp he with ⟨h, h'⟩ | ⟨h, h'⟩
      · have hx : u.2 = v.2 := congrArg Prod.snd h
        have hy : u.2 + (1 : ZMod L) = v.2 + 0 := congrArg Prod.snd h'
        exfalso
        apply hone
        linear_combination hy - hx
      · have hx : u.2 = v.2 + 0 := congrArg Prod.snd h
        have hy : u.2 + (1 : ZMod L) = v.2 := congrArg Prod.snd h'
        exfalso
        apply hone
        linear_combination hy - hx
    · rcases Sym2.eq_iff.mp he with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact congrArg (fun z : Site L => (z, true)) h
      · have hx : u.2 = v.2 + (1 : ZMod L) := congrArg Prod.snd h
        have hy : u.2 + (1 : ZMod L) = v.2 := congrArg Prod.snd h'
        exfalso
        apply htwo
        linear_combination hy - hx
  · exact packingFrame_tree_aux h4 hC0 hC hconn t

/-- A nearest-neighbor displacement in the square lattice has one of four directions. -/
private theorem adjacent_directions_aux {c d : ℤ × ℤ} (h : Adjacent c d) :
    d = c + (1, 0) ∨ c = d + (1, 0) ∨
      d = c + (0, 1) ∨ c = d + (0, 1) := by
  rcases c with ⟨a₁, a₂⟩
  rcases d with ⟨b₁, b₂⟩
  change |a₁ - b₁| + |a₂ - b₂| = 1 at h
  have hdirs :
      (b₁ = a₁ + 1 ∧ b₂ = a₂) ∨
      (a₁ = b₁ + 1 ∧ a₂ = b₂) ∨
      (b₁ = a₁ ∧ b₂ = a₂ + 1) ∨
      (a₁ = b₁ ∧ a₂ = b₂ + 1) := by
    rcases le_total 0 (a₁ - b₁) with h₁ | h₁ <;>
      rcases le_total 0 (a₂ - b₂) with h₂ | h₂
    · rw [abs_of_nonneg h₁, abs_of_nonneg h₂] at h
      omega
    · rw [abs_of_nonneg h₁, abs_of_nonpos h₂] at h
      omega
    · rw [abs_of_nonpos h₁, abs_of_nonneg h₂] at h
      omega
    · rw [abs_of_nonpos h₁, abs_of_nonpos h₂] at h
      omega
  rcases hdirs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · left
    apply Prod.ext <;> dsimp <;> omega
  · right
    left
    apply Prod.ext <;> dsimp <;> omega
  · right
    right
    left
    apply Prod.ext <;> dsimp <;> omega
  · right
    right
    right
    apply Prod.ext <;> dsimp <;> omega

/-- Every translated nearest-neighbor pair is the pair of ends of a torus bond. -/
private theorem packingFrame_adjacent_ends_aux {n : ℕ}
    (t : Fin n → Site L) (i : Fin n) (c d : C) (hadj : Adjacent c d) :
    ∃ e : Site L × Bool,
      ((packingFrame C f t).fst e = shift (t i) c ∧
        (packingFrame C f t).snd e = shift (t i) d) ∨
      ((packingFrame C f t).fst e = shift (t i) d ∧
        (packingFrame C f t).snd e = shift (t i) c) := by
  rcases adjacent_directions_aux hadj with h | h | h | h
  · refine ⟨(shift (t i) c, false), Or.inl ⟨rfl, ?_⟩⟩
    change shift (t i) c + (1, 0) = shift (t i) d
    rw [h]
    simp [shift, add_assoc]
  · refine ⟨(shift (t i) d, false), Or.inr ⟨rfl, ?_⟩⟩
    change shift (t i) d + (1, 0) = shift (t i) c
    rw [h]
    simp [shift, add_assoc]
  · refine ⟨(shift (t i) c, true), Or.inl ⟨rfl, ?_⟩⟩
    change shift (t i) c + (0, 1) = shift (t i) d
    rw [h]
    simp [shift, add_assoc]
  · refine ⟨(shift (t i) d, true), Or.inr ⟨rfl, ?_⟩⟩
    change shift (t i) d + (0, 1) = shift (t i) c
    rw [h]
    simp [shift, add_assoc]

/-- Restriction to an embedded core intertwines the corresponding spin swaps. -/
private theorem packingFrame_restrict_swap_aux
    (hC : Set.InjOn (shift (0 : Site L)) C) {n : ℕ}
    (t : Fin n → Site L) (i : Fin n) (x : Conf (Site L)) (c d : C) :
    (fun a : C =>
      (x ∘ Equiv.swap (shift (t i) c) (shift (t i) d)) (shift (t i) a)) =
      (fun a : C => x (shift (t i) a)) ∘ Equiv.swap c d := by
  classical
  have hinj : Function.Injective (fun a : C => shift (t i) a) := by
    intro a b hab
    apply Subtype.ext
    exact packingFrame_shift_injOn_aux hC (t i) a.property b.property hab
  funext a
  by_cases hac : a = c
  · subst a
    simp only [Function.comp_apply, Equiv.swap_apply_left]
  · by_cases had : a = d
    · subst a
      simp only [Function.comp_apply, Equiv.swap_apply_right]
    · have hac' : shift (t i) a ≠ shift (t i) c :=
        fun h => hac (hinj h)
      have had' : shift (t i) a ≠ shift (t i) d :=
        fun h => had (hinj h)
      simp only [Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hac' had',
        Equiv.swap_apply_of_ne_of_ne hac had]

/-- A local exchange lifts to an internal torus bond with matrix entry one half. -/
private theorem packingFrame_exchangeStep_aux
    (hC : Set.InjOn (shift (0 : Site L)) C) {n : ℕ}
    (t : Fin n → Site L) (i : Fin n) (x : Conf (Site L))
    {z : Conf C}
    (hstep : ExchangeStep (fun c : C => x (shift (t i) c)) z) :
    ∃ e : Site L × Bool,
      e ∈ (packingFrame C f t).inside ((packingFrame C f t).core i) ∧
      (packingFrame C f t).bond e x
        (x ∘ Equiv.swap ((packingFrame C f t).fst e)
          ((packingFrame C f t).snd e)) = 1 / 2 ∧
      (fun c : C =>
        (x ∘ Equiv.swap ((packingFrame C f t).fst e)
          ((packingFrame C f t).snd e)) (shift (t i) c)) = z ∧
      ∀ v, v ∉ (packingFrame C f t).core i →
        (x ∘ Equiv.swap ((packingFrame C f t).fst e)
          ((packingFrame C f t).snd e)) v = x v := by
  classical
  rcases hstep with ⟨c, d, hadj, hopp, hz⟩
  obtain ⟨e, he⟩ :=
    packingFrame_adjacent_ends_aux (f := f) t i c d hadj
  have hcore := (packingFrame_spec_aux (C := C) (f := f) t).2.2.1
  have hc : shift (t i) c ∈ (packingFrame C f t).core i := by
    rw [hcore i]
    exact Finset.mem_image.mpr ⟨c, c.property, rfl⟩
  have hd : shift (t i) d ∈ (packingFrame C f t).core i := by
    rw [hcore i]
    exact Finset.mem_image.mpr ⟨d, d.property, rfl⟩
  have hswap :
      Equiv.swap ((packingFrame C f t).fst e) ((packingFrame C f t).snd e) =
        Equiv.swap (shift (t i) c) (shift (t i) d) := by
    rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]
    · rw [h₁, h₂, Equiv.swap_comm]
  have hne :
      x ((packingFrame C f t).fst e) ≠
        x ((packingFrame C f t).snd e) := by
    rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · simpa only [h₁, h₂] using hopp
    · simpa only [h₁, h₂] using Ne.symm hopp
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · simp only [Frame.inside, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]
      exact ⟨hc, hd⟩
    · rw [h₁, h₂]
      exact ⟨hd, hc⟩
  · simp [Frame.bond, hne]
  · rw [hswap, packingFrame_restrict_swap_aux hC t i x c d]
    exact hz.symm
  · intro v hv
    have hvc : v ≠ shift (t i) c := by
      intro h
      exact hv (h.symm ▸ hc)
    have hvd : v ≠ shift (t i) d := by
      intro h
      exact hv (h.symm ▸ hd)
    rw [hswap]
    simp only [Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne hvc hvd]

/-- Configurations agreeing on an embedded core and its complement are equal. -/
private theorem packingFrame_conf_ext_aux {n : ℕ}
    (t : Fin n → Site L) (i : Fin n) {x y : Conf (Site L)}
    (hin :
      (fun c : C => x (shift (t i) c)) =
        (fun c : C => y (shift (t i) c)))
    (hout : ∀ v, v ∉ (packingFrame C f t).core i → x v = y v) :
    x = y := by
  classical
  funext v
  by_cases hv : v ∈ (packingFrame C f t).core i
  · rw [(packingFrame_spec_aux (C := C) (f := f) t).2.2.1 i] at hv
    rcases Finset.mem_image.mp hv with ⟨c, hc, rfl⟩
    exact congrFun hin ⟨c, hc⟩
  · exact hout v hv

/-- Prepending a bond prepends its matrix to the product of a word. -/
private theorem packingFrame_word_cons_aux {n m : ℕ}
    (t : Fin n → Site L) (e : Site L × Bool)
    (w : Fin m → Site L × Bool) :
    (packingFrame C f t).wordProd (Fin.cons e w) =
      (packingFrame C f t).bond e * (packingFrame C f t).wordProd w := by
  simp [Frame.wordProd, List.ofFn_succ]

/-- A bounded local exchange sequence contributes its product of half-weights to a word. -/
private theorem packingFrame_reach_word_aux
    (hC : Set.InjOn (shift (0 : Site L)) C) {n : ℕ}
    (t : Fin n → Site L) (i : Fin n) :
    ∀ (r : ℕ) (x y : Conf (Site L)),
      (∀ v, v ∉ (packingFrame C f t).core i → x v = y v) →
      ExchangeReach r
        (fun c : C => x (shift (t i) c))
        (fun c : C => y (shift (t i) c)) →
      ∃ m, m ≤ r ∧ ∃ w : Fin m → Site L × Bool,
        (∀ k, w k ∈ (packingFrame C f t).inside
          ((packingFrame C f t).core i)) ∧
        (1 / 2 : ℝ) ^ m ≤ (packingFrame C f t).wordProd w x y := by
  classical
  intro r
  induction r with
  | zero =>
      intro x y hout hreach
      have hxy : x = y :=
        packingFrame_conf_ext_aux t i hreach hout
      refine ⟨0, Nat.zero_le _, Fin.elim0, ?_, ?_⟩
      · intro k
        exact Fin.elim0 k
      · simp [Frame.wordProd, hxy]
  | succ r ih =>
      intro x y hout hreach
      rcases hreach with hxy | ⟨z, hxz, hzy⟩
      · have hxy' : x = y :=
          packingFrame_conf_ext_aux t i hxy hout
        refine ⟨0, Nat.zero_le _, Fin.elim0, ?_, ?_⟩
        · intro k
          exact Fin.elim0 k
        · simp [Frame.wordProd, hxy']
      · obtain ⟨e, he, heentry, herest, heout⟩ :=
          packingFrame_exchangeStep_aux (f := f) hC t i x hxz
        let x' : Conf (Site L) :=
          x ∘ Equiv.swap ((packingFrame C f t).fst e)
            ((packingFrame C f t).snd e)
        have hout' :
            ∀ v, v ∉ (packingFrame C f t).core i → x' v = y v := by
          intro v hv
          exact (heout v hv).trans (hout v hv)
        have hreach' :
            ExchangeReach r
              (fun c : C => x' (shift (t i) c))
              (fun c : C => y (shift (t i) c)) := by
          rw [show (fun c : C => x' (shift (t i) c)) = z from herest]
          exact hzy
        obtain ⟨m, hm, w, hw, hweight⟩ := ih x' y hout' hreach'
        refine ⟨m + 1, by omega, Fin.cons e w, ?_, ?_⟩
        · intro k
          refine Fin.cases ?_ ?_ k
          · simpa only [Fin.cons_zero] using he
          · intro j
            simpa only [Fin.cons_succ] using hw j
        · calc
            (1 / 2 : ℝ) ^ (m + 1) =
                (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
              rw [pow_succ]
              ring
            _ ≤ (1 / 2 : ℝ) *
                (packingFrame C f t).wordProd w x' y :=
              mul_le_mul_of_nonneg_left hweight (by norm_num)
            _ = (packingFrame C f t).bond e x x' *
                (packingFrame C f t).wordProd w x' y := by
              rw [heentry]
            _ ≤ ((packingFrame C f t).bond e *
                (packingFrame C f t).wordProd w) x y := by
              rw [Matrix.mul_apply]
              exact Finset.single_le_sum
                (fun a _ => mul_nonneg
                  (Frame.bond_nonneg (𝓕 := packingFrame C f t) e x a)
                  (Frame.wordProd_nonneg (𝓕 := packingFrame C f t) w a y))
                (Finset.mem_univ x')
            _ = (packingFrame C f t).wordProd (Fin.cons e w) x y := by
              rw [packingFrame_word_cons_aux]

theorem packingFrame_hasPaths (h4 : 4 ≤ L) (hC : Set.InjOn (shift (0 : Site L)) C) {d : ℕ} (hd : ∀ x, ExchangeReach d x (f x)) {n : ℕ} (t : Fin n → Site L) :
    (packingFrame C f t).HasPaths d := by
  classical
  intro i x hx
  have hout :
      ∀ v, v ∉ (packingFrame C f t).core i →
        x v = (packingFrame C f t).flip i x v := by
    intro v hv
    have hnot : ¬ ∃ c : C, shift (t i) c = v := by
      rintro ⟨c, hc⟩
      apply hv
      rw [(packingFrame_spec_aux (C := C) (f := f) t).2.2.1 i]
      exact Finset.mem_image.mpr ⟨c, c.property, hc⟩
    rw [(packingFrame_spec_aux (C := C) (f := f) t).2.2.2 i x v,
      dif_neg hnot]
  have hreach :
      ExchangeReach d
        (fun c : C => x (shift (t i) c))
        (fun c : C => (packingFrame C f t).flip i x (shift (t i) c)) := by
    have hrest :
        (fun c : C => (packingFrame C f t).flip i x (shift (t i) c)) =
          f (fun c : C => x (shift (t i) c)) := by
      funext c
      exact packingFrame_flip_shift_aux (f := f) hC t i x c
    rw [hrest]
    exact hd _
  obtain ⟨m, hm, w, hw, hweight⟩ :=
    packingFrame_reach_word_aux (f := f) hC t i d x
      ((packingFrame C f t).flip i x) hout hreach
  have hmpos : 1 ≤ m := by
    by_contra hmpos
    have hmzero : m = 0 := by omega
    subst m
    have hxy : x ≠ (packingFrame C f t).flip i x := Ne.symm hx
    norm_num [Frame.wordProd, hxy] at hweight
  exact ⟨m, hmpos, hm, w, hw, hweight⟩

theorem torusDist_self (u : Site L) : torusDist u u = 0 := by
  simp [torusDist]

theorem torusDist_comm (u v : Site L) : torusDist u v = torusDist v u := by
  have h₁ :
      (u.1 - v.1).valMinAbs.natAbs = (v.1 - u.1).valMinAbs.natAbs := by
    simpa only [neg_sub] using
      (ZMod.natAbs_valMinAbs_neg (v.1 - u.1))
  have h₂ :
      (u.2 - v.2).valMinAbs.natAbs = (v.2 - u.2).valMinAbs.natAbs := by
    simpa only [neg_sub] using
      (ZMod.natAbs_valMinAbs_neg (v.2 - u.2))
  exact congrArg₂ (fun a b : ℕ => a + b) h₁ h₂

theorem torusDist_triangle (u v w : Site L) : torusDist u w ≤ torusDist u v + torusDist v w := by
  have h₁ :
      (u.1 - w.1).valMinAbs.natAbs ≤
        (u.1 - v.1).valMinAbs.natAbs + (v.1 - w.1).valMinAbs.natAbs := by
    simpa only [sub_add_sub_cancel] using
      (ZMod.natAbs_valMinAbs_add_le (u.1 - v.1) (v.1 - w.1)).trans
        (Int.natAbs_add_le _ _)
  have h₂ :
      (u.2 - w.2).valMinAbs.natAbs ≤
        (u.2 - v.2).valMinAbs.natAbs + (v.2 - w.2).valMinAbs.natAbs := by
    simpa only [sub_add_sub_cancel] using
      (ZMod.natAbs_valMinAbs_add_le (u.2 - v.2) (v.2 - w.2)).trans
        (Int.natAbs_add_le _ _)
  dsimp only [torusDist]
  omega

theorem torusDist_bond_le (e : Site L × Bool) : torusDist e.1 (e.1 + (if e.2 then (0, 1) else (1, 0))) ≤ 1 := by
  have hunit : (1 : ZMod L).valMinAbs.natAbs ≤ 1 := by
    by_cases hL : L = 1
    · subst L
      have hone : (1 : ZMod 1) = 0 := Subsingleton.elim _ _
      simp [hone]
    · have hLpos := NeZero.pos L
      have hhalf : 1 ≤ L / 2 := by omega
      have hval : (1 : ZMod L).valMinAbs = (1 : ℤ) := by
        simpa using
          (ZMod.valMinAbs_natCast_of_le_half (n := L) (a := 1) hhalf)
      rw [hval]
      norm_num
  rcases e with ⟨u, b⟩
  cases b <;> simpa [torusDist, sub_add_eq_sub_sub] using hunit

/-- The path weight is positive and at most one half. -/
private theorem path_weight_bounds_aux {q : ℝ} {d R : ℕ}
    (hq : 0 < q) (hqhalf : q ≤ 1 / 2) (hd : 1 ≤ d) (hR : 1 ≤ R) :
    0 < q ^ d / ∏ j ∈ range d, ((R : ℝ) + j) ∧
      q ^ d / ∏ j ∈ range d, ((R : ℝ) + j) ≤ 1 / 2 := by
  have hden : ∀ k : ℕ, (1 : ℝ) ≤ ∏ j ∈ range k, ((R : ℝ) + j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [prod_range_succ]
        have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hfac : (1 : ℝ) ≤ (R : ℝ) + k := by linarith
        simpa only [one_mul] using
          (mul_le_mul ih hfac (by norm_num : (0 : ℝ) ≤ 1)
            (le_trans (by norm_num : (0 : ℝ) ≤ 1) ih))
  have hqone : q ≤ 1 := by linarith
  have hpows : ∀ k : ℕ, q ^ k ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ]
        simpa only [one_mul] using
          (mul_le_mul ih hqone hq.le (by norm_num : (0 : ℝ) ≤ 1))
  have hpow : q ^ d ≤ 1 / 2 := by
    cases d with
    | zero => omega
    | succ k =>
        calc
          q ^ (k + 1) = q ^ k * q := pow_succ _ _
          _ ≤ 1 * q := mul_le_mul_of_nonneg_right (hpows k) hq.le
          _ ≤ 1 / 2 := by simpa only [one_mul] using hqhalf
  have hdenpos : 0 < ∏ j ∈ range d, ((R : ℝ) + j) :=
    lt_of_lt_of_le zero_lt_one (hden d)
  refine ⟨div_pos (pow_pos hq d) hdenpos, ?_⟩
  apply (div_le_iff₀ hdenpos).2
  nlinarith [hden d]

/-- Dividing the extensive expectation inequality by the pulse strength and the number of cores. -/
private theorem sign_bound_normalize_aux
    {b n N s err δ A X q : ℝ}
    (hb : 0 < b) (hn : 0 < n) (hN : N ≠ 0)
    (h : (b / 8 * q) * A - n * (b / 8 * err) - s * (N * δ) ≤
      b / 8 * X) :
    q * (1 / n * A) - err - 8 * s * δ / (n / N * b) ≤
      1 / n * X := by
  have hscale : 0 < b / 8 * n := mul_pos (by positivity) hn
  apply (mul_le_mul_iff_right₀ hscale).mp
  calc
    (b / 8 * n) * (q * (1 / n * A) - err - 8 * s * δ / (n / N * b)) =
        (b / 8 * q) * A - n * (b / 8 * err) - s * (N * δ) := by
      field_simp [hb.ne', hn.ne', hN] <;> ring
    _ ≤ b / 8 * X := h
    _ = (b / 8 * n) * (1 / n * X) := by
      field_simp [hn.ne'] <;> ring

/-- A pulse norm estimate for numbered copies gives the corresponding bound on their spatial mean. -/
private theorem sign_bound_of_norm_aux
    (hL : Even L) (h4 : 4 ≤ L) (hC0 : C.Nonempty)
    (hC : Set.InjOn (shift (0 : Site L)) C) (hf : IsBalancedFlip f)
    {ρ : Op (Site L)} (hρ : IsState ρ)
    {T : Finset (Site L)} (hT : T.Nonempty) {D : ℕ}
    (hpack : IsPacking C D T)
    {b q κ err s : ℝ} (hb : 0 < b) (herr : 0 ≤ err)
    (h1 : Real.exp (b / 8 * q - b / 8) ≤ 1 + κ - b / 8)
    (h2 : Real.exp (b / 8 * q + b / 8) ≤ 1 + κ + b / 8)
    (hnorm : ∀ (n : ℕ) (t : Fin n → Site L),
      (packingFrame C f t).IsGood →
      (∀ i j, i ≠ j → ∀ u ∈ (packingFrame C f t).core i,
        ∀ v ∈ (packingFrame C f t).core j, D < torusDist u v) →
      ‖(packingFrame C f t).pulse κ (-(b / 8)) univ *
          NormedSpace.exp (s • (packingFrame C f t).gen univ)‖ ≤
        (1 + b / 8 * err) ^ n *
          Real.exp (s * ((L : ℝ) ^ 2 / 2 - groundEnergy (hamiltonian L 0)))) :
    q * meanOver T ρ (activeOp f) - err -
        8 * s * energyDefect ρ / (T.card / (L : ℝ) ^ 2 * b) ≤
      meanOver T ρ (flipOp f) := by
  classical
  let eT : T ≃ Fin T.card :=
    Fintype.equivFinOfCardEq (by simp)
  let t : Fin T.card → Site L := fun i => (eT.symm i : Site L)
  have htmem (i : Fin T.card) : t i ∈ T :=
    (eT.symm i).property
  have htinj : Function.Injective t := by
    intro i j hij
    apply eT.symm.injective
    exact Subtype.ext hij
  have ht :
      ∀ i j, i ≠ j → ∀ c ∈ C, ∀ d ∈ C,
        shift (t i) c ≠ shift (t j) d := by
    intro i j hij c hc d hd heq
    have hdist := hpack (t i) (htmem i) (t j) (htmem j)
      (fun htij => hij (htinj htij)) c hc d hd
    rw [heq, torusDist_self] at hdist
    omega
  have hF : (packingFrame C f t).IsGood :=
    packingFrame_isGood h4 hC0 hC hf ht
  have hcore := (packingFrame_spec_aux (C := C) (f := f) t).2.2.1
  have hcores :
      ∀ i j, i ≠ j → ∀ u ∈ (packingFrame C f t).core i,
        ∀ v ∈ (packingFrame C f t).core j, D < torusDist u v := by
    intro i j hij u hu v hv
    rw [hcore i] at hu
    rw [hcore j] at hv
    rcases Finset.mem_image.mp hu with ⟨c, hc, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨d, hd, rfl⟩
    exact hpack (t i) (htmem i) (t j) (htmem j)
      (fun htij => hij (htinj htij)) c hc d hd
  have hsum (g : Site L → ℝ) :
      (∑ i : Fin T.card, g (t i)) = ∑ u ∈ T, g u := by
    refine Finset.sum_bij (fun i _ => t i) ?_ ?_ ?_ ?_
    · intro i hi
      exact htmem i
    · intro i hi j hj hij
      exact htinj hij
    · intro u hu
      refine ⟨eT ⟨u, hu⟩, Finset.mem_univ _, ?_⟩
      exact congrArg (fun z : T => (z : Site L))
        (eT.symm_apply_apply ⟨u, hu⟩)
    · intro i hi
      rfl
  let A : Site L → ℝ :=
    fun u => (ρ * gauge (place (activeOp f) u)).trace.re
  let X : Site L → ℝ :=
    fun u => (ρ * gauge (place (flipOp f) u)).trace.re
  have h := Frame.expectation_of_norm_pulse
    (𝓕 := packingFrame C f t)
    (t := s) (κ := κ) (κ' := b / 8 * q) (a := b / 8)
    (θ := b / 8 * err)
    (lam := (L : ℝ) ^ 2 / 2 - groundEnergy (hamiltonian L 0))
    hF (mul_nonneg (by positivity) herr) h1 h2
    (by simpa only [Fintype.card_fin] using hnorm T.card t hF hcores)
    (gauge_isState hρ)
  rw [gen_mean hL h4 C f t hρ] at h
  have hraw :
      (b / 8 * q) * (∑ i : Fin T.card, A (t i)) -
          (T.card : ℝ) * (b / 8 * err) -
          s * ((L : ℝ) ^ 2 * energyDefect ρ) ≤
        b / 8 * (∑ i : Fin T.card, X (t i)) := by
    simpa only [Fintype.card_fin,
      ← place_activeOp_eq C hC hf t,
      ← place_flipOp_eq C hC hf t,
      ← trace_mul_gauge, A, X] using h
  rw [hsum A, hsum X] at hraw
  have hn : (0 : ℝ) < T.card := by
    exact_mod_cast (Finset.card_pos.mpr hT)
  have hLp : (0 : ℝ) < L := by
    exact_mod_cast (NeZero.pos L)
  have hN : (L : ℝ) ^ 2 ≠ 0 := by positivity
  have hbound := sign_bound_normalize_aux hb hn hN hraw
  simpa only [meanOver, A, X] using hbound

/-- **The bound (4.3) of Theorem 4.2.** -/
theorem sign_bound_connected (hL : Even L) (h4 : 4 ≤ L) (hp : 2 ≤ C.card) (hC : Set.InjOn (shift (0 : Site L)) C) (hconn : IsConnectedCore C)
    (hf : IsBalancedFlip f) {d : ℕ} (hd : 1 ≤ d) (hreach : ∀ x, ExchangeReach d x (f x)) {ρ : Op (Site L)} (hρ : IsState ρ) {T : Finset (Site L)}
    (hT : T.Nonempty) (hpack : IsPacking C (8 * (C.card - 1)) T) {R : ℕ} (hR : 1 ≤ R) {b : ℝ} (hb : b = (1 / 512) ^ d / ∏ j ∈ range d, ((R : ℝ) + j)) :
    b / 4 * meanOver T ρ (activeOp f) - 16 / 3 * 16 ^ (C.card - 1) * (1 / 4) ^ R - 8 * (1 / 256) * energyDefect ρ / (T.card / (L : ℝ) ^ 2 * b) ≤
      meanOver T ρ (flipOp f) := by
  have hC0 : C.Nonempty := Finset.card_pos.mp (by omega)
  have hbnds : 0 < b ∧ b ≤ 1 / 2 := by
    rw [hb]
    exact path_weight_bounds_aux (by norm_num) (by norm_num) hd hR
  refine sign_bound_of_norm_aux
    (q := b / 4) (κ := b / 8 * b / 2)
    (err := 16 / 3 * 16 ^ (C.card - 1) * (1 / 4) ^ R)
    (s := 1 / 256)
    hL h4 hC0 hC hf hρ hT hpack hbnds.1 (by positivity) ?_ ?_ ?_
  · simpa only [mul_div_assoc] using (pulse_exponents hbnds.1 hbnds.2).1.1
  · simpa only [mul_div_assoc] using (pulse_exponents hbnds.1 hbnds.2).1.2
  · intro n t hF hcores
    simpa only [Fintype.card_fin] using
      (Frame.norm_pulse_connected hF (m := C.card - 1) (by omega)
        (packingFrame_isLattice h4 hC0 hC hconn t)
        torusDist torusDist_self torusDist_comm torusDist_triangle
        (fun e => by
          simpa only [(packingFrame_spec_aux (C := C) (f := f) t).1,
            (packingFrame_spec_aux (C := C) (f := f) t).2.1] using
              torusDist_bond_le e)
        hcores hd hR (packingFrame_hasPaths h4 hC hreach t)
        hb (gen_quadratic_le hL h4 C f t))

/-- **The bound of Lemma 4.3**, with the constant `4 · 16^(p-1) 4^(-R)` for the error of the long words. -/
theorem sign_bound_separated (hL : Even L) (h4 : 4 ≤ L) (hC0 : C.Nonempty) (hC : Set.InjOn (shift (0 : Site L)) C) (hconn : IsConnectedCore C)
    (hf : IsBalancedFlip f) {d : ℕ} (hd : 1 ≤ d) (hreach : ∀ x, ExchangeReach d x (f x)) {ρ : Op (Site L)} (hρ : IsState ρ) {T : Finset (Site L)}
    (hT : T.Nonempty) {R : ℕ} (hR : 2 * C.card ≤ R) (hpack : IsPacking C (2 * R) T) {b : ℝ} (hb : b = (1 / 128) ^ d / ∏ j ∈ range d, ((R : ℝ) + j)) :
    b / 2 * meanOver T ρ (activeOp f) - 4 * 16 ^ (C.card - 1) * (1 / 4) ^ R - 8 * (1 / 64) * energyDefect ρ / (T.card / (L : ℝ) ^ 2 * b) ≤
      meanOver T ρ (flipOp f) := by
  have hCpos : 0 < C.card := Finset.card_pos.mpr hC0
  have hR1 : 1 ≤ R := by omega
  have hR' : 2 * (C.card - 1 + 1) ≤ R := by omega
  have hbnds : 0 < b ∧ b ≤ 1 / 2 := by
    rw [hb]
    exact path_weight_bounds_aux (by norm_num) (by norm_num) hd hR1
  refine sign_bound_of_norm_aux
    (q := b / 2) (κ := b / 8 * b)
    (err := 4 * 16 ^ (C.card - 1) * (1 / 4) ^ R)
    (s := 1 / 64)
    hL h4 hC0 hC hf hρ hT hpack hbnds.1 (by positivity) ?_ ?_ ?_
  · simpa only [mul_div_assoc] using (pulse_exponents hbnds.1 hbnds.2).2.1
  · simpa only [mul_div_assoc] using (pulse_exponents hbnds.1 hbnds.2).2.2
  · intro n t hF hcores
    simpa only [Fintype.card_fin] using
      (Frame.norm_pulse_separated hF (m := C.card - 1)
        (packingFrame_isLattice h4 hC0 hC hconn t)
        torusDist torusDist_self torusDist_comm torusDist_triangle
        (fun e => by
          simpa only [(packingFrame_spec_aux (C := C) (f := f) t).1,
            (packingFrame_spec_aux (C := C) (f := f) t).2.1] using
              torusDist_bond_le e)
        hcores hd hR' (packingFrame_hasPaths h4 hC hreach t)
        hb (gen_quadratic_le hL h4 C f t))

end J1J2NeelLRO
