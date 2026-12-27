-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Signs.Frame
import all J1J2NeelLRO.Signs.Frame

/-!
# A cluster with several cores has many events
-/

public section

open Finset

namespace J1J2NeelLRO

namespace Frame

variable {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype ι] [DecidableEq ι] [LinearOrder ι] {𝓕 : Frame V E ι}

private theorem spreadDistance_exists (hF : 𝓕.IsGood) (dist : V → V → ℕ)
    (i : ι) (v : V) :
    ∃ n : ℕ, ∃ u ∈ 𝓕.core i, dist u v = n := by
  obtain ⟨u, hu⟩ := hF.nonempty i
  exact ⟨dist u v, u, hu, rfl⟩

/-- The minimum distance from a nonempty core. -/
private noncomputable def spreadDistance (hF : 𝓕.IsGood) (dist : V → V → ℕ)
    (i : ι) (v : V) : ℕ := by
  classical
  exact Nat.find (spreadDistance_exists hF dist i v)

private theorem spreadDistance_witness (hF : 𝓕.IsGood) (dist : V → V → ℕ)
    (i : ι) (v : V) :
    ∃ u ∈ 𝓕.core i, dist u v = spreadDistance hF dist i v := by
  classical
  exact Nat.find_spec (spreadDistance_exists hF dist i v)

private theorem spreadDistance_le (hF : 𝓕.IsGood) (dist : V → V → ℕ)
    (i : ι) (v : V) {u : V} (hu : u ∈ 𝓕.core i) :
    spreadDistance hF dist i v ≤ dist u v := by
  classical
  exact Nat.find_min' (spreadDistance_exists hF dist i v) ⟨u, hu, rfl⟩

private theorem spreadDistance_on_core (hF : 𝓕.IsGood) (dist : V → V → ℕ)
    (h0 : ∀ u, dist u u = 0) (i : ι) (v : V) (hv : v ∈ 𝓕.core i) :
    spreadDistance hF dist i v = 0 := by
  have h := spreadDistance_le hF dist i v hv
  rw [h0 v] at h
  omega

private theorem spreadDistance_triangle (hF : 𝓕.IsGood) (dist : V → V → ℕ)
    (htri : ∀ u v w, dist u w ≤ dist u v + dist v w)
    (i : ι) (u v : V) :
    spreadDistance hF dist i v ≤ spreadDistance hF dist i u + dist u v := by
  obtain ⟨a, ha, hau⟩ := spreadDistance_witness hF dist i u
  calc
    spreadDistance hF dist i v ≤ dist a v := spreadDistance_le hF dist i v ha
    _ ≤ dist a u + dist u v := htri a u v
    _ = spreadDistance hF dist i u + dist u v := by rw [hau]

private theorem spreadDistance_separated (hF : 𝓕.IsGood) (dist : V → V → ℕ)
    {D : ℕ}
    (hcores : ∀ i j, i ≠ j → ∀ u ∈ 𝓕.core i, ∀ v ∈ 𝓕.core j,
      2 * D < dist u v)
    {i j : ι} (hij : i ≠ j) {v : V} (hv : v ∈ 𝓕.core j) :
    2 * D < spreadDistance hF dist i v := by
  obtain ⟨u, hu, huv⟩ := spreadDistance_witness hF dist i v
  have h := hcores i j hij u hu v hv
  simpa only [huv] using h

/-- The closed distance-`D` neighborhoods of distinct cores are disjoint. -/
private theorem spreadDistance_unique (hF : 𝓕.IsGood) (dist : V → V → ℕ)
    (hsymm : ∀ u v, dist u v = dist v u)
    (htri : ∀ u v w, dist u w ≤ dist u v + dist v w)
    {D : ℕ}
    (hcores : ∀ i j, i ≠ j → ∀ u ∈ 𝓕.core i, ∀ v ∈ 𝓕.core j,
      2 * D < dist u v)
    {i j : ι} {v : V}
    (hi : spreadDistance hF dist i v ≤ D)
    (hj : spreadDistance hF dist j v ≤ D) :
    i = j := by
  classical
  by_contra hij
  obtain ⟨a, ha, hav⟩ := spreadDistance_witness hF dist i v
  obtain ⟨b, hb, hbv⟩ := spreadDistance_witness hF dist j v
  have hfar := hcores i j hij a ha b hb
  have hclose := htri a v b
  rw [hsymm v b, hav, hbv] at hclose
  omega

private theorem spread_wired_symm {B : Finset E} {u v : V}
    (h : 𝓕.Wired B u v) : 𝓕.Wired B v u := by
  rcases h with h | h
  · rcases h with ⟨e, he, hends⟩
    rcases hends with hends | hends
    · exact Or.inl ⟨e, he, Or.inr hends⟩
    · exact Or.inl ⟨e, he, Or.inl hends⟩
  · rcases h with ⟨i, hu, hv⟩
    exact Or.inr ⟨i, hv, hu⟩

private theorem spread_wired_reverse {B : Finset E} {u v : V}
    (h : Relation.ReflTransGen (𝓕.Wired B) u v) :
    Relation.ReflTransGen (𝓕.Wired B) v u := by
  induction h with
  | refl =>
      exact Relation.ReflTransGen.refl
  | @tail b c hab hbc ih =>
      have hcb : Relation.ReflTransGen (𝓕.Wired B) c b :=
        Relation.ReflTransGen.tail Relation.ReflTransGen.refl (spread_wired_symm hbc)
      exact hcb.trans ih

/-- Any two sites of a cluster are connected by wired steps. -/
private theorem spread_cluster_connected {B : Finset E} {r : ι} {u v : V}
    (hu : u ∈ 𝓕.cluster B r) (hv : v ∈ 𝓕.cluster B r) :
    Relation.ReflTransGen (𝓕.Wired B) u v := by
  classical
  have hu' : ∃ a ∈ 𝓕.core r, Relation.ReflTransGen (𝓕.Wired B) a u := by
    simpa only [cluster, mem_filter, mem_univ, true_and] using hu
  have hv' : ∃ b ∈ 𝓕.core r, Relation.ReflTransGen (𝓕.Wired B) b v := by
    simpa only [cluster, mem_filter, mem_univ, true_and] using hv
  obtain ⟨a, ha, hau⟩ := hu'
  obtain ⟨b, hb, hbv⟩ := hv'
  have hab : 𝓕.Wired B a b := Or.inr ⟨r, ha, hb⟩
  have hab' : Relation.ReflTransGen (𝓕.Wired B) a b :=
    Relation.ReflTransGen.tail Relation.ReflTransGen.refl hab
  exact ((spread_wired_reverse hau).trans hab').trans hbv

/-- A finite chain leaving a predicate contains a step that leaves it. -/
private theorem spread_chain_boundary {α : Type*} {R : α → α → Prop}
    {P : α → Prop} {u v : α} (hp : Relation.ReflTransGen R u v) :
    P u → ¬ P v → ∃ a b, P a ∧ ¬ P b ∧ R a b := by
  classical
  induction hp with
  | refl =>
      intro hu hv
      exact (hv hu).elim
  | @tail b c hab hbc ih =>
      intro hu hv
      by_cases hb : P b
      · exact ⟨b, c, hb, hv, hbc⟩
      · exact ih hu hb

/-- A low-distance boundary cannot be crossed by a step contained in a core. -/
private theorem spread_boundary_bond (hF : 𝓕.IsGood) (dist : V → V → ℕ)
    (h0 : ∀ u, dist u u = 0)
    (hsymm : ∀ u v, dist u v = dist v u)
    (htri : ∀ u v w, dist u w ≤ dist u v + dist v w)
    (hbond : ∀ e, dist (𝓕.fst e) (𝓕.snd e) ≤ 1)
    {D : ℕ}
    (hcores : ∀ i j, i ≠ j → ∀ u ∈ 𝓕.core i, ∀ v ∈ 𝓕.core j,
      2 * D < dist u v)
    {B : Finset E} {i : ι} {l : ℕ} (hl : l < D) {a b : V}
    (ha : spreadDistance hF dist i a ≤ l)
    (hb : ¬ spreadDistance hF dist i b ≤ l)
    (hab : 𝓕.Wired B a b) :
    ∃ e ∈ B,
      min (spreadDistance hF dist i (𝓕.fst e))
          (spreadDistance hF dist i (𝓕.snd e)) = l ∧
      spreadDistance hF dist i (𝓕.fst e) ≤ D ∧
      spreadDistance hF dist i (𝓕.snd e) ≤ D := by
  rcases hab with ⟨e, he, hends⟩ | ⟨j, haj, hbj⟩
  · have hdist : dist a b ≤ 1 := by
      rcases hends with ⟨hfa, hsb⟩ | ⟨hfb, hsa⟩
      · simpa only [hfa, hsb] using hbond e
      · calc
          dist a b = dist b a := hsymm a b
          _ = dist (𝓕.fst e) (𝓕.snd e) := by rw [hfb, hsa]
          _ ≤ 1 := hbond e
    have hstep := spreadDistance_triangle hF dist htri i a b
    have hda : spreadDistance hF dist i a = l := by omega
    have hdb : spreadDistance hF dist i b = l + 1 := by omega
    rcases hends with ⟨hfa, hsb⟩ | ⟨hfb, hsa⟩
    · refine ⟨e, he, ?_, ?_, ?_⟩
      · rw [hfa, hsb, hda, hdb]
        exact min_eq_left (by omega)
      · rw [hfa, hda]
        omega
      · rw [hsb, hdb]
        omega
    · refine ⟨e, he, ?_, ?_, ?_⟩
      · rw [hfb, hsa, hdb, hda]
        exact min_eq_right (by omega)
      · rw [hfb, hdb]
        omega
      · rw [hsa, hda]
        omega
  · by_cases hij : i = j
    · subst j
      have hbzero := spreadDistance_on_core hF dist h0 i b hbj
      omega
    · have hfar := spreadDistance_separated hF dist hcores hij haj
      omega

/-- Every level below `D` around a core in a multicore cluster is crossed by a word event. -/
private theorem spread_event_exists (hF : 𝓕.IsGood) (dist : V → V → ℕ)
    (h0 : ∀ u, dist u u = 0)
    (hsymm : ∀ u v, dist u v = dist v u)
    (htri : ∀ u v w, dist u w ≤ dist u v + dist v w)
    (hbond : ∀ e, dist (𝓕.fst e) (𝓕.snd e) ≤ 1)
    {D : ℕ}
    (hcores : ∀ i j, i ≠ j → ∀ u ∈ 𝓕.core i, ∀ v ∈ 𝓕.core j,
      2 * D < dist u v)
    {r : ι} {S : Finset V} {M : ℕ} {w : Fin M → E}
    (hw : 𝓕.Spans r S w) {i j : ι}
    (hi : i ∈ 𝓕.coresIn S) (hj : j ∈ 𝓕.coresIn S) (hij : i ≠ j)
    {l : ℕ} (hl : l < D) :
    ∃ k : Fin M,
      min (spreadDistance hF dist i (𝓕.fst (w k)))
          (spreadDistance hF dist i (𝓕.snd (w k))) = l ∧
      spreadDistance hF dist i (𝓕.fst (w k)) ≤ D ∧
      spreadDistance hF dist i (𝓕.snd (w k)) ≤ D := by
  classical
  have hiS : 𝓕.core i ⊆ S := by
    simpa only [coresIn, mem_filter, mem_univ, true_and] using hi
  have hjS : 𝓕.core j ⊆ S := by
    simpa only [coresIn, mem_filter, mem_univ, true_and] using hj
  obtain ⟨u, hu⟩ := hF.nonempty i
  obtain ⟨v, hv⟩ := hF.nonempty j
  have huc : u ∈ 𝓕.cluster (univ.image w) r := by
    rw [hw.2]
    exact hiS hu
  have hvc : v ∈ 𝓕.cluster (univ.image w) r := by
    rw [hw.2]
    exact hjS hv
  have hpath := spread_cluster_connected huc hvc
  have hu0 := spreadDistance_on_core hF dist h0 i u hu
  have hvfar := spreadDistance_separated hF dist hcores hij hv
  obtain ⟨a, b, ha, hb, hab⟩ :=
    spread_chain_boundary
      (P := fun x => spreadDistance hF dist i x ≤ l)
      hpath (by omega) (by omega)
  obtain ⟨e, he, hemin, hefst, hesnd⟩ :=
    spread_boundary_bond hF dist h0 hsymm htri hbond hcores hl ha hb hab
  obtain ⟨k, _, hke⟩ := Finset.mem_image.mp he
  refine ⟨k, ?_, ?_, ?_⟩
  · simpa only [hke] using hemin
  · simpa only [hke] using hefst
  · simpa only [hke] using hesnd

/-- **Several cores need many events.** Let the cores have distances greater than `2 D`. If a word spans a cluster with `k ≥ 2` cores, it has at least `k D`
events. For each core `i` of the cluster let `δ_i(v)` be the distance of `v` from the core `i`. A path in the cluster leads from the core `i` to another core, that is,
from `δ_i = 0` to `δ_i > 2 D`. A bond changes `δ_i` by at most one, and a step inside a core changes it only at `δ_i = 0` or beyond `2 D`. So for each
`l = 1, …, D` some bond of the word has ends with `δ_i = l - 1` and `δ_i = l`. These `D` bonds are different, and bonds that belong to different cores are different,
because no site has distance at most `D` from two cores. -/
theorem card_cores_mul_le (hF : 𝓕.IsGood) (dist : V → V → ℕ) (h0 : ∀ u, dist u u = 0) (hsymm : ∀ u v, dist u v = dist v u)
    (htri : ∀ u v w, dist u w ≤ dist u v + dist v w) (hbond : ∀ e, dist (𝓕.fst e) (𝓕.snd e) ≤ 1) {D : ℕ}
    (hcores : ∀ i j, i ≠ j → ∀ u ∈ 𝓕.core i, ∀ v ∈ 𝓕.core j, 2 * D < dist u v) (r : ι) {S : Finset V} {M : ℕ} {w : Fin M → E}
    (hw : 𝓕.Spans r S w) (hk : 2 ≤ (𝓕.coresIn S).card) : (𝓕.coresIn S).card * D ≤ M := by
  classical
  have hother (i : ι) : ∃ j ∈ 𝓕.coresIn S, i ≠ j := by
    by_contra h
    have hsub : 𝓕.coresIn S ⊆ {i} := by
      intro j hj
      simp only [Finset.mem_singleton]
      by_contra hji
      exact h ⟨j, hj, Ne.symm hji⟩
    have hc := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hc
    omega
  let A : Type := {i : ι // i ∈ 𝓕.coresIn S} × Fin D
  have hex : ∀ p : A, ∃ k : Fin M,
      min (spreadDistance hF dist p.1.1 (𝓕.fst (w k)))
          (spreadDistance hF dist p.1.1 (𝓕.snd (w k))) = p.2.1 ∧
      spreadDistance hF dist p.1.1 (𝓕.fst (w k)) ≤ D ∧
      spreadDistance hF dist p.1.1 (𝓕.snd (w k)) ≤ D := by
    intro p
    obtain ⟨j, hj, hij⟩ := hother p.1.1
    exact spread_event_exists hF dist h0 hsymm htri hbond hcores hw
      p.1.2 hj hij p.2.2
  choose f hf using hex
  have hfinj : Function.Injective f := by
    intro p q hpq
    have hip :
        spreadDistance hF dist p.1.1 (𝓕.fst (w (f p))) ≤ D :=
      (hf p).2.1
    have hiq :
        spreadDistance hF dist q.1.1 (𝓕.fst (w (f p))) ≤ D := by
      rw [hpq]
      exact (hf q).2.1
    have hi : p.1.1 = q.1.1 :=
      spreadDistance_unique hF dist hsymm htri hcores hip hiq
    have hl : p.2.1 = q.2.1 := by
      calc
        p.2.1 =
            min (spreadDistance hF dist p.1.1 (𝓕.fst (w (f p))))
                (spreadDistance hF dist p.1.1 (𝓕.snd (w (f p)))) :=
          (hf p).1.symm
        _ =
            min (spreadDistance hF dist q.1.1 (𝓕.fst (w (f q))))
                (spreadDistance hF dist q.1.1 (𝓕.snd (w (f q)))) := by
          rw [hi, hpq]
        _ = q.2.1 := (hf q).1
    exact Prod.ext (Subtype.ext hi) (Fin.ext hl)
  have hc := Fintype.card_le_of_injective f hfinj
  simpa [A] using hc

end Frame

end J1J2NeelLRO
