-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Signs.Frame
import all J1J2NeelLRO.Signs.Frame

/-!
# Counting connected words with closed walks
-/

public section

open Finset

namespace J1J2NeelLRO

/-! ### Steps of a walk -/

/-- The number of steps of the walk `l` along the pair `e`. -/
private def stepCount {V : Type} [DecidableEq V] (l : List V) (e : Sym2 V) : ℕ := (l.zip l.tail).countP fun q => s(q.1, q.2) = e

private theorem stepCount_cons {V : Type} [DecidableEq V] (a b : V) (l : List V) (e : Sym2 V) :
    stepCount (a :: b :: l) e = stepCount (b :: l) e + if s(a, b) = e then 1 else 0 := by
  simp only [stepCount, List.tail_cons, List.zip_cons_cons, List.countP_cons, decide_eq_true_eq]

private theorem stepCount_append {V : Type} [DecidableEq V] (l₁ : List V) (u : V) (l₂ : List V) (e : Sym2 V) :
    stepCount (l₁ ++ u :: l₂) e = stepCount (l₁ ++ [u]) e + stepCount (u :: l₂) e := by
  induction l₁ with
  | nil => simp [stepCount]
  | cons a l₁ ih =>
    cases l₁ with
    | nil =>
      simp only [List.cons_append, List.nil_append, stepCount_cons]
      simp [stepCount]
      ring
    | cons b l₁ =>
      simp only [List.cons_append, stepCount_cons] at ih ⊢
      rw [ih]
      ring

private theorem ends_mem_of_stepCount_pos {V : Type} [DecidableEq V] {l : List V} {a b : V} (h : 0 < stepCount l s(a, b)) : a ∈ l ∧ b ∈ l := by
  obtain ⟨q, hq, h1⟩ := List.countP_pos_iff.mp h
  have h2 : q.1 ∈ l ∧ q.2 ∈ l := ⟨(List.of_mem_zip hq).1, List.mem_of_mem_tail (List.of_mem_zip hq).2⟩
  have h3 : s(q.1, q.2) = s(a, b) := by simpa using h1
  rcases Sym2.eq_iff.mp h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
  · exact ⟨h4 ▸ h2.1, h5 ▸ h2.2⟩
  · exact ⟨h5 ▸ h2.2, h4 ▸ h2.1⟩

/-- The number of the pairs of a list with the two ends `e`. -/
private def pairCount {V : Type} [DecidableEq V] (T : List (V × V)) (e : Sym2 V) : ℕ := T.countP fun q => s(q.1, q.2) = e

private theorem pairCount_pos {V : Type} [DecidableEq V] {T : List (V × V)} {q : V × V} (h : q ∈ T) : 0 < pairCount T s(q.1, q.2) :=
  List.countP_pos_iff.mpr ⟨q, h, by simp⟩

/-- A double walk through a part of the list, that grows by one pair in each step. -/
private theorem exists_partial_walk {V : Type} [DecidableEq V] (T : List (V × V)) (v : V)
    (h : ∀ q ∈ T, Relation.ReflTransGen (fun a b => (a, b) ∈ T ∨ (b, a) ∈ T) v q.1) (n : ℕ) (hn : n ≤ T.length) :
    ∃ T' R : List (V × V), T'.length = n ∧ (T' ++ R).Perm T ∧ ∃ l : List V, l.length = 2 * n + 1 ∧ l.head? = some v ∧ l.getLast? = some v ∧
      ∀ e, stepCount l e = 2 * pairCount T' e := by
  induction n with
  | zero => exact ⟨[], T, rfl, List.Perm.refl T, [v], rfl, rfl, rfl, fun e => by simp [stepCount, pairCount]⟩
  | succ n ih =>
    obtain ⟨T', R, hT', hperm, l, hl, hhead, hlast, hcount⟩ := ih (by omega)
    have hv : v ∈ l := List.mem_of_mem_head? hhead
    have hT'l : ∀ q ∈ T', q.1 ∈ l ∧ q.2 ∈ l := fun q hq =>
      ends_mem_of_stepCount_pos (by rw [hcount]; have := pairCount_pos hq; omega)
    -- an unused pair with one end on the walk
    have hstep : ∀ w, Relation.ReflTransGen (fun a b => (a, b) ∈ T ∨ (b, a) ∈ T) v w → w ∈ l ∨ ∃ r ∈ R, r.1 ∈ l ∨ r.2 ∈ l := by
      intro w hw
      induction hw with
      | refl => exact Or.inl hv
      | @tail b c _ hbc ih =>
        rcases ih with hb | hr
        · rcases hbc with hbc | hbc
          · rcases List.mem_append.mp (hperm.mem_iff.mpr hbc) with h1 | h1
            · exact Or.inl (hT'l _ h1).2
            · exact Or.inr ⟨_, h1, Or.inl hb⟩
          · rcases List.mem_append.mp (hperm.mem_iff.mpr hbc) with h1 | h1
            · exact Or.inl (hT'l _ h1).1
            · exact Or.inr ⟨_, h1, Or.inr hb⟩
        · exact Or.inr hr
    have hlen : T'.length + R.length = T.length := by rw [← List.length_append]; exact hperm.length_eq
    have hRpos : 0 < R.length := by omega
    obtain ⟨q, hq⟩ := List.exists_mem_of_length_pos hRpos
    obtain ⟨r, hr, hrl⟩ : ∃ r ∈ R, r.1 ∈ l ∨ r.2 ∈ l := by
      rcases hstep q.1 (h q (hperm.mem_iff.mp (List.mem_append_right T' hq))) with h1 | h1
      · exact ⟨q, hq, Or.inl h1⟩
      · exact h1
    obtain ⟨u, u', hu, huu⟩ : ∃ u u', u ∈ l ∧ s(u, u') = s(r.1, r.2) := by
      rcases hrl with h1 | h1
      · exact ⟨r.1, r.2, h1, rfl⟩
      · exact ⟨r.2, r.1, h1, Sym2.eq_swap⟩
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hu
    refine ⟨r :: T', R.erase r, by rw [List.length_cons, hT'], ?_, l₁ ++ u :: u' :: u :: l₂, ?_, ?_, ?_, ?_⟩
    · refine List.Perm.trans ?_ hperm
      rw [List.cons_append]
      exact (List.perm_middle.symm).trans (List.Perm.append_left T' (List.perm_cons_erase hr).symm)
    · simp only [List.length_append, List.length_cons] at hl ⊢
      omega
    · cases l₁ with
      | nil => simpa using hhead
      | cons a l₁ => simpa using hhead
    · rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons_cons, List.getLast?_cons_cons]
      rwa [List.getLast?_append_of_ne_nil _ (by simp)] at hlast
    · intro e
      have h1 := hcount e
      rw [stepCount_append] at h1 ⊢
      rw [stepCount_cons, stepCount_cons, Sym2.eq_swap (a := u') (b := u), huu]
      have h2 : pairCount (r :: T') e = pairCount T' e + if s(r.1, r.2) = e then 1 else 0 := by
        simp only [pairCount, List.countP_cons, decide_eq_true_eq]
      rw [h2]
      omega

/-- **The double walk.** Let `T` be a list of pairs of sites, each with one end that is connected with `v` by pairs of the list. Then there is a closed walk
from `v` that runs through every pair of the list exactly twice: start with the walk `[v]`; as long as a pair of the list is not used, one unused pair
has an end `u` on the walk, and the detour `u → u' → u` can be inserted. The walk is a list of sites that starts and ends in `v`. -/
theorem exists_double_walk {V : Type} [DecidableEq V] (T : List (V × V)) (v : V)
    (h : ∀ q ∈ T, Relation.ReflTransGen (fun a b => (a, b) ∈ T ∨ (b, a) ∈ T) v q.1) :
    ∃ l : List V, l.length = 2 * T.length + 1 ∧ l.head? = some v ∧ l.getLast? = some v ∧
      ∀ e : Sym2 V, (l.zip l.tail).countP (fun q => s(q.1, q.2) = e) = 2 * T.countP (fun q => s(q.1, q.2) = e) := by
  obtain ⟨T', R, hT', hperm, l, hl, hhead, hlast, hcount⟩ := exists_partial_walk T v h T.length le_rfl
  have hR : R = [] := by
    have h1 := hperm.length_eq
    rw [List.length_append] at h1
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hR
  rw [List.append_nil] at hperm
  refine ⟨l, hl, hhead, hlast, fun e => ?_⟩
  have h1 := hcount e
  unfold stepCount pairCount at h1
  rw [h1, hperm.countP_eq]

/-- The walk from `v` along the neighbors with the given numbers. -/
private def runWalk {V : Type} (nbr : V → Fin 4 → V) : V → List (Fin 4) → List V
  | v, [] => [v]
  | v, j :: js => v :: runWalk nbr (nbr v j) js

private theorem exists_runWalk {V : Type} (nbr : V → Fin 4 → V) (m : ℕ) : ∀ (v : V) (l : List V), l.length = m + 1 → l.head? = some v →
    (∀ q ∈ l.zip l.tail, ∃ j, nbr q.1 j = q.2) → ∃ js : Fin m → Fin 4, runWalk nbr v (List.ofFn js) = l := by
  induction m with
  | zero =>
    intro v l hl hh _
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
    simp only [List.head?_cons, Option.some.injEq] at hh
    exact ⟨Fin.elim0, by simp [runWalk, hh]⟩
  | succ m ih =>
    intro v l hl hh hs
    match l, hl, hh, hs with
    | a :: b :: l, hl, hh, hs =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      obtain ⟨j, hj⟩ := hs (a, b) (by simp)
      obtain ⟨js, hjs⟩ := ih b (b :: l) (by simpa using hl) rfl fun q hq => hs q (by
        simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hq ⊢
        exact Or.inr hq)
      refine ⟨Fin.cons j js, ?_⟩
      rw [List.ofFn_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, runWalk]
      simp only at hj
      rw [hj, hjs]

/-- The number of walks with `m` steps from `v` in a graph with at most `4` neighbors at every site is at most `4^m`. -/
theorem card_walks_le {V : Type} [Fintype V] [DecidableEq V] (nbr : V → Fin 4 → V) (v : V) (m : ℕ) (W : Finset (List V))
    (hW : ∀ l ∈ W, l.length = m + 1 ∧ l.head? = some v ∧ ∀ q ∈ l.zip l.tail, ∃ j, nbr q.1 j = q.2) : W.card ≤ 4 ^ m := by
  have h : W ⊆ (univ : Finset (Fin m → Fin 4)).image fun js => runWalk nbr v (List.ofFn js) := by
    intro l hl
    obtain ⟨h1, h2, h3⟩ := hW l hl
    obtain ⟨js, hjs⟩ := exists_runWalk nbr m v l h1 h2 h3
    exact Finset.mem_image.mpr ⟨js, Finset.mem_univ _, hjs⟩
  calc W.card ≤ _ := Finset.card_le_card h
    _ ≤ (univ : Finset (Fin m → Fin 4)).card := Finset.card_image_le
    _ = 4 ^ m := by simp

namespace Frame
variable {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {𝓕 : Frame V E ι}

/-- The bonds form a graph with at most `4` neighbors at every site, different bonds have different pairs of ends, and every core is connected
by a tree of `m` of its own bonds. -/
structure IsLattice (𝓕 : Frame V E ι) (m : ℕ) : Prop where
  nbr : ∃ nbr : V → Fin 4 → V, ∀ e, (∃ j, nbr (𝓕.fst e) j = 𝓕.snd e) ∧ ∃ j, nbr (𝓕.snd e) j = 𝓕.fst e
  ends : ∀ e e', s(𝓕.fst e, 𝓕.snd e) = s(𝓕.fst e', 𝓕.snd e') → e = e'
  tree : ∀ i, ∃ T : Finset E, T.card = m ∧ T ⊆ 𝓕.inside (𝓕.core i) ∧ ∀ u ∈ 𝓕.core i, ∀ v ∈ 𝓕.core i,
    Relation.ReflTransGen (fun a b => ∃ e ∈ T, (𝓕.fst e = a ∧ 𝓕.snd e = b) ∨ (𝓕.fst e = b ∧ 𝓕.snd e = a)) u v

/-- The two ends of a bond. -/
private def ends (𝓕 : Frame V E ι) (e : E) : V × V := (𝓕.fst e, 𝓕.snd e)

/-- The pairs of the trees of the cores in `S`. -/
private noncomputable def treePairs (𝓕 : Frame V E ι) (tree : ι → Finset E) (S : Finset V) : List (V × V) :=
  (𝓕.coresIn S).toList.flatMap fun i => (tree i).toList.map 𝓕.ends

private theorem mem_treePairs {tree : ι → Finset E} {S : Finset V} {q : V × V} :
    q ∈ 𝓕.treePairs tree S ↔ ∃ i, 𝓕.core i ⊆ S ∧ ∃ e ∈ tree i, 𝓕.ends e = q := by
  simp only [treePairs, List.mem_flatMap, Finset.mem_toList, List.mem_map, coresIn, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem length_treePairs {tree : ι → Finset E} {m : ℕ} (htree : ∀ i, (tree i).card = m) (S : Finset V) :
    (𝓕.treePairs tree S).length = (𝓕.coresIn S).card * m := by
  simp only [treePairs, List.length_flatMap, List.length_map, Finset.length_toList, htree, List.map_const', List.sum_replicate, smul_eq_mul]

/-- The double walk of a word with its trees. The walk determines the sites of the cluster and the number of times that each bond occurs. -/
private theorem exists_word_walk (hF : 𝓕.IsGood) {tree : ι → Finset E} {m : ℕ} (htree : ∀ i, (tree i).card = m)
    (hsub : ∀ i, tree i ⊆ 𝓕.inside (𝓕.core i))
    (hconn : ∀ i, ∀ u ∈ 𝓕.core i, ∀ v ∈ 𝓕.core i,
      Relation.ReflTransGen (fun a b => ∃ e ∈ tree i, (𝓕.fst e = a ∧ 𝓕.snd e = b) ∨ (𝓕.fst e = b ∧ 𝓕.snd e = a)) u v)
    {r : ι} {v₀ : V} (hv₀ : v₀ ∈ 𝓕.core r) {S : Finset V} {M : ℕ} {w : Fin M → E} (hw : 𝓕.Spans r S w) (hr : 𝓕.core r ⊆ S) :
    ∃ l : List V, l.length = 2 * (M + (𝓕.coresIn S).card * m) + 1 ∧ l.head? = some v₀ ∧
      (∀ q ∈ l.zip l.tail, ∃ e, s(𝓕.fst e, 𝓕.snd e) = s(q.1, q.2)) ∧ l.toFinset = S ∧
      ∀ e, stepCount l e = 2 * (pairCount ((List.ofFn w).map 𝓕.ends) e + pairCount (𝓕.treePairs tree S) e) := by
  classical
  set T : List (V × V) := (List.ofFn w).map 𝓕.ends ++ 𝓕.treePairs tree S with hT
  have hTlen : T.length = M + (𝓕.coresIn S).card * m := by
    rw [hT, List.length_append, List.length_map, List.length_ofFn, length_treePairs htree]
  have hTw : ∀ k, 𝓕.ends (w k) ∈ T := fun k =>
    List.mem_append_left _ (List.mem_map.mpr ⟨w k, (List.mem_ofFn' _ _).mpr ⟨k, rfl⟩, rfl⟩)
  have hTt : ∀ i, 𝓕.core i ⊆ S → ∀ e ∈ tree i, 𝓕.ends e ∈ T := fun i hi e he =>
    List.mem_append_right _ (mem_treePairs.mpr ⟨i, hi, e, he, rfl⟩)
  -- every pair is a bond inside of `S`
  have hTS : ∀ q ∈ T, ∃ e, 𝓕.ends e = q ∧ q.1 ∈ S ∧ q.2 ∈ S := by
    intro q hq
    rcases List.mem_append.mp hq with h1 | h1
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
      obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).mp he
      exact ⟨w k, rfl, (Finset.mem_filter.mp (hw.1 k)).2⟩
    · obtain ⟨i, hi, e, he, rfl⟩ := mem_treePairs.mp h1
      have h2 := (Finset.mem_filter.mp (hsub i he)).2
      exact ⟨e, rfl, hi h2.1, hi h2.2⟩
  -- the cores inside of `S` are connected by the pairs
  have hcore : ∀ i, 𝓕.core i ⊆ S → ∀ u ∈ 𝓕.core i, ∀ v ∈ 𝓕.core i,
      Relation.ReflTransGen (fun a b => (a, b) ∈ T ∨ (b, a) ∈ T) u v := by
    intro i hi u hu v hv
    refine Relation.ReflTransGen.mono ?_ u v (hconn i u hu v hv)
    rintro a b ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl (by rw [← h1, ← h2]; exact hTt i hi e he)
    · exact Or.inr (by rw [← h1, ← h2]; exact hTt i hi e he)
  have hmem : ∀ v, v ∈ S ↔ ∃ u ∈ 𝓕.core r, Relation.ReflTransGen (𝓕.Wired (univ.image w)) u v := by
    intro v
    conv_lhs => rw [← hw.2]
    simp only [cluster, Finset.mem_filter, Finset.mem_univ, true_and]
  have hreach : ∀ v ∈ S, Relation.ReflTransGen (fun a b => (a, b) ∈ T ∨ (b, a) ∈ T) v₀ v := by
    intro v hv
    obtain ⟨u, hu, hp⟩ := (hmem v).mp hv
    clear hv
    induction hp with
    | refl => exact hcore r hr v₀ hv₀ u hu
    | @tail b c hab hbc ih =>
      refine ih.trans ?_
      rcases hbc with ⟨e, he, h1⟩ | ⟨i, hb, hc⟩
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp he
        rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Relation.ReflTransGen.single (Or.inl (by rw [← h1, ← h2]; exact hTw k))
        · exact Relation.ReflTransGen.single (Or.inr (by rw [← h1, ← h2]; exact hTw k))
      · have hi : 𝓕.core i ⊆ S := fun x hx => (hmem x).mpr ⟨u, hu, hab.tail (Or.inr ⟨i, hb, hx⟩)⟩
        exact hcore i hi b hb c hc
  obtain ⟨l, hl, hhead, -, hcount⟩ := exists_double_walk T v₀ fun q hq => by
    obtain ⟨-, -, h1, -⟩ := hTS q hq
    exact hreach _ h1
  have hcount' : ∀ e, stepCount l e = 2 * pairCount T e := hcount
  -- a step of the walk is a pair of the list
  have hzip : ∀ q ∈ l.zip l.tail, ∃ p ∈ T, s(p.1, p.2) = s(q.1, q.2) := by
    intro q hq
    have h1 : 0 < stepCount l s(q.1, q.2) := List.countP_pos_iff.mpr ⟨q, hq, by simp⟩
    rw [hcount'] at h1
    obtain ⟨p, hp, h2⟩ := List.countP_pos_iff.mp (show 0 < pairCount T s(q.1, q.2) by omega)
    exact ⟨p, hp, by simpa using h2⟩
  have hTl : ∀ q ∈ T, q.1 ∈ l ∧ q.2 ∈ l := fun q hq =>
    ends_mem_of_stepCount_pos (by rw [hcount']; have := pairCount_pos hq; omega)
  have hv₀l : v₀ ∈ l := List.mem_of_mem_head? hhead
  refine ⟨l, by rw [hl, hTlen], hhead, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, h1⟩ := hzip q hq
    obtain ⟨e, rfl, -⟩ := hTS p hp
    exact ⟨e, h1⟩
  · ext x
    rw [List.mem_toFinset]
    constructor
    · intro hx
      obtain ⟨l', rfl⟩ : ∃ l', l = v₀ :: l' := by
        cases l with
        | nil => simp at hhead
        | cons a l' => simp only [List.head?_cons, Option.some.injEq] at hhead; exact ⟨l', by rw [hhead]⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hr hv₀
      · have h1 : ((v₀ :: l').zip l').map Prod.snd = l' := List.map_snd_zip (by simp)
        rw [← h1] at hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        obtain ⟨p, hp, h2⟩ := hzip q hq
        obtain ⟨-, -, h3, h4⟩ := hTS p hp
        rcases Sym2.eq_iff.mp h2 with ⟨-, h5⟩ | ⟨h5, -⟩
        · exact h5 ▸ h4
        · exact h5 ▸ h3
    · intro hx
      have hp := hreach x hx
      clear hx
      induction hp with
      | refl => exact hv₀l
      | tail _ hbc _ =>
        rcases hbc with h1 | h1
        · exact (hTl _ h1).2
        · exact (hTl _ h1).1
  · intro e
    rw [hcount', hT]
    simp only [pairCount, List.countP_append]

open Classical in
/-- **The number of connected words.** At most `M! 16^(M + k m)` words of length `M` span a cluster of the core `r` with exactly `k` cores. A word is one of at
most `M!` orders of its multiset of bonds. Together with the `k m` bonds of the trees of the `k` cores the multiset is connected, so it has a double walk of length `2 (M + k m)` from a fixed site of the core `r`; the walk determines the set of its cores and the
multiset, because every bond is used twice. -/
theorem card_spanning_words_le (hF : 𝓕.IsGood) {m : ℕ} (hG : 𝓕.IsLattice m) (r : ι) (M k : ℕ) :
    ((univ : Finset (Fin M → E)).filter fun w => ∃ S, 𝓕.Spans r S w ∧ 𝓕.core r ⊆ S ∧ (𝓕.coresIn S).card = k).card ≤
      M.factorial * 16 ^ (M + k * m) := by
  obtain ⟨nbr, hnbr⟩ := hG.nbr
  choose tree htree hsub hconn using hG.tree
  obtain ⟨v₀, hv₀⟩ := hF.nonempty r
  set F := (univ : Finset (Fin M → E)).filter fun w => ∃ S, 𝓕.Spans r S w ∧ 𝓕.core r ⊆ S ∧ (𝓕.coresIn S).card = k with hFdef
  have key : ∀ w : Fin M → E, w ∈ F → ∃ l : List V, l.length = 2 * (M + k * m) + 1 ∧ l.head? = some v₀ ∧
      (∀ q ∈ l.zip l.tail, ∃ e, s(𝓕.fst e, 𝓕.snd e) = s(q.1, q.2)) ∧
      ∀ e, stepCount l e = 2 * (pairCount ((List.ofFn w).map 𝓕.ends) e + pairCount (𝓕.treePairs tree l.toFinset) e) := by
    intro w hw
    obtain ⟨S, h1, h2, h3⟩ := (Finset.mem_filter.mp hw).2
    obtain ⟨l, h4, h5, h6, h7, h8⟩ := exists_word_walk hF htree hsub hconn hv₀ h1 h2
    exact ⟨l, by rw [h4, h3], h5, h6, by rw [h7]; exact h8⟩
  choose! L hL using key
  -- the number of walks
  have hwalks : (F.image L).card ≤ 16 ^ (M + k * m) := by
    have h1 := card_walks_le nbr v₀ (2 * (M + k * m)) (F.image L) (by
      intro l hl
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨h1, h2, h3, -⟩ := hL w hw
      refine ⟨h1, h2, fun q hq => ?_⟩
      obtain ⟨e, he⟩ := h3 q hq
      rcases Sym2.eq_iff.mp he with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · rw [← h4, ← h5]; exact (hnbr e).1
      · rw [← h4, ← h5]; exact (hnbr e).2)
    rwa [pow_mul, show 4 ^ 2 = 16 by norm_num] at h1
  -- the words with the same walk are orders of the same bonds
  have hfib : ∀ l ∈ F.image L, (F.filter fun w => L w = l).card ≤ M.factorial := by
    intro l hl
    obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp hl
    have hinj : Function.Injective (List.ofFn : (Fin M → E) → List E) := List.ofFn_injective
    have hcnt : ∀ w e, pairCount ((List.ofFn w : List E).map 𝓕.ends) s(𝓕.fst e, 𝓕.snd e) = (List.ofFn (w : Fin M → E)).count e := by
      intro w e
      rw [pairCount, List.countP_map, List.count]
      refine List.countP_congr fun e' _ => ?_
      simp only [Function.comp, ends, beq_iff_eq]
      exact ⟨fun h => hG.ends _ _ (of_decide_eq_true h), fun h => decide_eq_true (by rw [h])⟩
    have hsub' : (F.filter fun w => L w = L w₀).image List.ofFn ⊆ (List.ofFn w₀).permutations.toFinset := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hwF, hwL⟩ := Finset.mem_filter.mp hw
      rw [List.mem_toFinset, List.mem_permutations, List.perm_iff_count]
      intro e
      have h1 := (hL w hwF).2.2.2 s(𝓕.fst e, 𝓕.snd e)
      have h2 := (hL w₀ hw₀).2.2.2 s(𝓕.fst e, 𝓕.snd e)
      rw [hwL] at h1
      rw [hcnt] at h1 h2
      omega
    calc (F.filter fun w => L w = L w₀).card = ((F.filter fun w => L w = L w₀).image List.ofFn).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (List.ofFn w₀).permutations.toFinset.card := Finset.card_le_card hsub'
      _ ≤ (List.ofFn w₀).permutations.length := List.toFinset_card_le _
      _ = M.factorial := by rw [List.length_permutations, List.length_ofFn]
  calc F.card ≤ M.factorial * (F.image L).card := Finset.card_le_mul_card_image F _ hfib
    _ ≤ _ := Nat.mul_le_mul_left _ hwalks

end Frame

end J1J2NeelLRO
