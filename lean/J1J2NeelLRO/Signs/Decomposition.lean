-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Signs.Local
import all J1J2NeelLRO.Signs.Frame

/-!
# The cluster decomposition of the exponential
-/

public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace J1J2NeelLRO

namespace Frame
variable {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {𝓕 : Frame V E ι}

/-- The part of `e^(tL)` that uses exactly the bonds of `B`, by inclusion and exclusion. -/
noncomputable def exactExp (𝓕 : Frame V E ι) (t : ℝ) (B : Finset E) : ROp V :=
  ∑ B' ∈ B.powerset, (-1 : ℝ) ^ (B.card - B'.card) • NormedSpace.exp (t • 𝓕.gen B')

/-! ### Inclusion and exclusion -/

/-- The alternating sum over the subsets. -/
private noncomputable def altSum {α W : Type*} [AddCommGroup W] [Module ℝ W] (F : Finset α → W) (B : Finset α) : W :=
  ∑ B' ∈ B.powerset, (-1 : ℝ) ^ (B.card - B'.card) • F B'

private theorem altSum_insert {α W : Type*} [DecidableEq α] [AddCommGroup W] [Module ℝ W] (F : Finset α → W) {a : α} {B : Finset α}
    (ha : a ∉ B) : altSum F (insert a B) = altSum (fun C => F (insert a C)) B - altSum F B := by
  unfold altSum
  rw [Finset.sum_powerset_insert ha, add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun C hC => ?_
    have h1 : a ∉ C := fun h => ha (Finset.mem_powerset.mp hC h)
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem h1, Nat.add_sub_add_right]
  · refine Finset.sum_congr rfl fun C hC => ?_
    have h1 : C.card ≤ B.card := Finset.card_le_card (Finset.mem_powerset.mp hC)
    rw [Finset.card_insert_of_notMem ha, Nat.sub_add_comm h1, pow_succ, mul_neg_one, neg_smul]

private theorem sum_altSum {α W : Type*} [DecidableEq α] [AddCommGroup W] [Module ℝ W] (B : Finset α) :
    ∀ F : Finset α → W, ∑ B' ∈ B.powerset, altSum F B' = F B := by
  induction B using Finset.induction_on with
  | empty => intro F; simp [altSum]
  | insert a B ha ih =>
    intro F
    rw [Finset.sum_powerset_insert ha, ← ih fun C => F (insert a C), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [altSum_insert F fun h => ha (Finset.mem_powerset.mp hC h)]
    abel

/-- A function of the finite sets is determined by its sums over all subsets. -/
private theorem altSum_eq_of_sum {α W : Type*} [DecidableEq α] [AddCommGroup W] [Module ℝ W] {F N : Finset α → W}
    (h : ∀ B, F B = ∑ B' ∈ B.powerset, N B') (B : Finset α) : altSum F B = N B := by
  induction B using Finset.strongInduction with
  | H B ih =>
    have h1 := (sum_altSum B F).trans (h B)
    have hmem : B ∈ B.powerset := Finset.mem_powerset_self B
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ N hmem] at h1
    have h2 : ∑ B' ∈ B.powerset.erase B, altSum F B' = ∑ B' ∈ B.powerset.erase B, N B' := by
      refine Finset.sum_congr rfl fun C hC => ih C ?_
      obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hC
      exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hsub, hne⟩
    rw [h2] at h1
    exact add_right_cancel h1

private theorem exactExp_eq_altSum (t : ℝ) (B : Finset E) : 𝓕.exactExp t B = altSum (fun B' => NormedSpace.exp (t • 𝓕.gen B')) B := rfl

/-! ### Words of bonds -/

private theorem sum_words_cons {β : Type*} [AddCommMonoid β] {M : ℕ} (f : (Fin (M + 1) → E) → β) :
    ∑ w, f w = ∑ e, ∑ w : Fin M → E, f (Fin.cons e w) := by
  rw [← (Fin.consEquiv fun _ : Fin (M + 1) => E).sum_comp, Fintype.sum_prod_type]
  rfl

private theorem wordProd_cons {M : ℕ} (e : E) (w : Fin M → E) :
    𝓕.wordProd (Fin.cons e w : Fin (M + 1) → E) = 𝓕.bond e * 𝓕.wordProd w := by
  simp [wordProd, List.ofFn_succ]

/-- A power of the generator is the sum over the words. -/
private theorem gen_pow (B : Finset E) (M : ℕ) : 𝓕.gen B ^ M = ∑ w : Fin M → E, if univ.image w ⊆ B then 𝓕.wordProd w else 0 := by
  induction M with
  | zero => simp [wordProd]
  | succ M ih =>
    rw [pow_succ', ih, sum_words_cons, gen, Finset.sum_mul]
    have h : ∀ (e : E) (w : Fin M → E), (univ.image (Fin.cons e w : Fin (M + 1) → E) ⊆ B) ↔ e ∈ B ∧ univ.image w ⊆ B := by
      intro e w
      simp only [Finset.image_subset_iff, Finset.mem_univ, true_implies, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    simp only [h, wordProd_cons]
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun e => e ∈ B), Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h0 : ∑ e ∈ univ.filter (fun e => e ∉ B), ∑ w : Fin M → E, (if e ∈ B ∧ univ.image w ⊆ B then 𝓕.bond e * 𝓕.wordProd w else 0) = 0 :=
      Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun w _ => if_neg fun h => (Finset.mem_filter.mp he).2 h.1
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : univ.image w ⊆ B
    · rw [if_pos hw, if_pos ⟨he, hw⟩]
    · rw [if_neg hw, if_neg fun h => hw h.2, mul_zero]

private theorem hasSum_exp_entry (A : ROp V) (x y : Conf V) : HasSum (fun M : ℕ => (1 / (M.factorial : ℝ)) * (A ^ M) x y) (NormedSpace.exp A x y) := by
  have h : HasSum (fun M : ℕ => ((M.factorial : ℝ)⁻¹) • A ^ M) (NormedSpace.exp A) := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A
  have h1 := Pi.hasSum.mp (Pi.hasSum.mp h x) y
  simpa [one_div] using h1

/-- Inclusion and exclusion: the sum over all subsets gives back the exponential. -/
theorem sum_exactExp (t : ℝ) (B : Finset E) : ∑ B' ∈ B.powerset, 𝓕.exactExp t B' = NormedSpace.exp (t • 𝓕.gen B) := by
  simp only [exactExp_eq_altSum]
  exact sum_altSum B _

/-- Bond sets in disjoint regions factorize, because their generators commute. -/
theorem exactExp_union (hF : 𝓕.IsGood) (t : ℝ) {S S' : Finset V} (h : Disjoint S S') {B B' : Finset E} (hB : B ⊆ 𝓕.inside S)
    (hB' : B' ⊆ 𝓕.inside S') : 𝓕.exactExp t (B ∪ B') = 𝓕.exactExp t B * 𝓕.exactExp t B' := by
  have hdisj : Disjoint B B' := by
    rw [Finset.disjoint_left]
    intro e he he'
    have h1 := (Finset.mem_filter.mp (hB he)).2.1
    have h2 := (Finset.mem_filter.mp (hB' he')).2.1
    exact Finset.disjoint_left.mp h h1 h2
  have hexp : ∀ C ⊆ B, ∀ C' ⊆ B', NormedSpace.exp (t • 𝓕.gen (C ∪ C')) = NormedSpace.exp (t • 𝓕.gen C) * NormedSpace.exp (t • 𝓕.gen C') := by
    intro C hC C' hC'
    have hd : Disjoint C C' := Finset.disjoint_of_subset_left hC (Finset.disjoint_of_subset_right hC' hdisj)
    have hl : IsLocal S (t • 𝓕.gen C) := (IsLocal.sum _ fun e he => bond_isLocal hF (hB (hC he))).smul t
    have hl' : IsLocal S' (t • 𝓕.gen C') := (IsLocal.sum _ fun e he => bond_isLocal hF (hB' (hC' he))).smul t
    have hg : 𝓕.gen (C ∪ C') = 𝓕.gen C + 𝓕.gen C' := Finset.sum_union hd
    rw [hg, smul_add, Matrix.exp_add_of_commute _ _ (IsLocal.commute h hl hl')]
  unfold exactExp
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun C => (C ∩ B, C ∩ B')) (fun q => q.1 ∪ q.2) ?_ ?_ ?_ ?_ ?_
  · intro C _
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq
    exact Finset.mem_powerset.mpr (Finset.union_subset_union (Finset.mem_powerset.mp h1) (Finset.mem_powerset.mp h2))
  · intro C hC
    change C ∩ B ∪ C ∩ B' = C
    rw [← Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hC)
  · intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq
    have h1' := Finset.mem_powerset.mp h1
    have h2' := Finset.mem_powerset.mp h2
    refine Prod.ext ?_ ?_
    · change (q.1 ∪ q.2) ∩ B = q.1
      ext e
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨ha, hb⟩ => ha.resolve_right fun hc => Finset.disjoint_left.mp hdisj hb (h2' hc), fun ha => ⟨Or.inl ha, h1' ha⟩⟩
    · change (q.1 ∪ q.2) ∩ B' = q.2
      ext e
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨ha, hb⟩ => ha.resolve_left fun hc => Finset.disjoint_left.mp hdisj (h1' hc) hb, fun ha => ⟨Or.inr ha, h2' ha⟩⟩
  · intro C hC
    have hC' := Finset.mem_powerset.mp hC
    have h1 : C ∩ B ⊆ B := Finset.inter_subset_right
    have h2 : C ∩ B' ⊆ B' := Finset.inter_subset_right
    have hCu : C = C ∩ B ∪ C ∩ B' := by
      rw [← Finset.inter_union_distrib_left]
      exact (Finset.inter_eq_left.mpr hC').symm
    have hd : Disjoint (C ∩ B) (C ∩ B') := Finset.disjoint_of_subset_left h1 (Finset.disjoint_of_subset_right h2 hdisj)
    have hcard : C.card = (C ∩ B).card + (C ∩ B').card := by
      conv_lhs => rw [hCu]
      exact Finset.card_union_of_disjoint hd
    have h3 := Finset.card_le_card h1
    have h4 := Finset.card_le_card h2
    conv_lhs => rw [hCu, hexp _ h1 _ h2, ← hCu]
    dsimp only
    rw [Finset.card_union_of_disjoint hdisj, hcard, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add]
    congr 2
    omega

/-- The part with exactly the bonds of `B` is the sum over the words whose set of bonds is `B`. -/
theorem exactExp_apply (hF : 𝓕.IsGood) (t : ℝ) (B : Finset E) (x y : Conf V) :
    HasSum (fun M : ℕ => t ^ M / (M.factorial : ℝ) * ∑ w : Fin M → E, if univ.image w = B then 𝓕.wordProd w x y else 0)
      (𝓕.exactExp t B x y) := by
  have hM : ∀ M : ℕ, t ^ M / (M.factorial : ℝ) * ∑ w : Fin M → E, (if univ.image w = B then 𝓕.wordProd w x y else 0) =
      ∑ B' ∈ B.powerset, (-1 : ℝ) ^ (B.card - B'.card) * ((1 / (M.factorial : ℝ)) * ((t • 𝓕.gen B') ^ M) x y) := by
    intro M
    have h := altSum_eq_of_sum (F := fun B' : Finset E => (𝓕.gen B' ^ M) x y)
      (N := fun B' => ∑ w : Fin M → E, if univ.image w = B' then 𝓕.wordProd w x y else 0) (by
        intro C
        rw [Finset.sum_comm, gen_pow, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_ite_eq]
        by_cases hw : univ.image w ⊆ C
        · rw [if_pos hw, if_pos (Finset.mem_powerset.mpr hw)]
        · rw [if_neg hw, if_neg fun h => hw (Finset.mem_powerset.mp h)]
          rfl) B
    rw [← h, altSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  simp only [hM]
  have hval : 𝓕.exactExp t B x y = ∑ B' ∈ B.powerset, (-1 : ℝ) ^ (B.card - B'.card) * NormedSpace.exp (t • 𝓕.gen B') x y := by
    rw [exactExp, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun C _ => by rw [Matrix.smul_apply, smul_eq_mul]
  rw [hval]
  exact hasSum_sum fun C _ => (hasSum_exp_entry (t • 𝓕.gen C) x y).mul_left _

open Classical in
theorem clusterExp_eq_sum (hF : 𝓕.IsGood) (t : ℝ) (r : ι) (S : Finset V) :
    𝓕.clusterExp t r S = ∑ B ∈ (𝓕.inside S).powerset, if 𝓕.cluster B r = S then 𝓕.exactExp t B else 0 := by
  ext x y
  have h := hasSum_sum (s := (𝓕.inside S).powerset) (f := fun B (M : ℕ) => if 𝓕.cluster B r = S then
      t ^ M / (M.factorial : ℝ) * ∑ w : Fin M → E, (if univ.image w = B then 𝓕.wordProd w x y else 0) else 0)
    (a := fun B => if 𝓕.cluster B r = S then 𝓕.exactExp t B x y else 0) (by
      intro B _
      by_cases hB : 𝓕.cluster B r = S
      · simp only [if_pos hB]
        exact exactExp_apply hF t B x y
      · simp only [if_neg hB]
        exact hasSum_zero)
  have h1 : (∑ B ∈ (𝓕.inside S).powerset, if 𝓕.cluster B r = S then 𝓕.exactExp t B else 0) x y =
      ∑ B ∈ (𝓕.inside S).powerset, if 𝓕.cluster B r = S then 𝓕.exactExp t B x y else 0 := by
    rw [Matrix.sum_apply]
    exact Finset.sum_congr rfl fun B _ => by split_ifs <;> rfl
  rw [h1, ← h.tsum_eq, clusterExp]
  refine tsum_congr fun M => ?_
  have hterm : ∀ B, (if 𝓕.cluster B r = S then t ^ M / (M.factorial : ℝ) *
      ∑ w : Fin M → E, (if univ.image w = B then 𝓕.wordProd w x y else 0) else 0) =
        ∑ w : Fin M → E, if univ.image w = B then (if 𝓕.cluster B r = S then t ^ M / (M.factorial : ℝ) * 𝓕.wordProd w x y else 0) else 0 := by
    intro B
    by_cases hB : 𝓕.cluster B r = S
    · simp only [if_pos hB, Finset.mul_sum, mul_ite, mul_zero]
    · simp only [if_neg hB, ite_self, Finset.sum_const_zero]
  simp only [hterm]
  rw [Finset.sum_comm, clusterCoeff, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_ite_eq]
  have hsp : 𝓕.Spans r S w ↔ univ.image w ∈ (𝓕.inside S).powerset ∧ 𝓕.cluster (univ.image w) r = S := by
    simp only [Spans, Finset.mem_powerset, Finset.image_subset_iff, Finset.mem_univ, true_implies]
  by_cases hw : 𝓕.Spans r S w
  · obtain ⟨h2, h3⟩ := hsp.mp hw
    rw [if_pos hw, if_pos h2, if_pos h3]
    ring
  · rw [if_neg hw]
    have h2 : ¬ (univ.image w ∈ (𝓕.inside S).powerset ∧ 𝓕.cluster (univ.image w) r = S) := fun h => hw (hsp.mpr h)
    by_cases h3 : univ.image w ∈ (𝓕.inside S).powerset
    · rw [if_pos h3, if_neg fun h => h2 ⟨h3, h⟩]
      simp
    · rw [if_neg h3]
      simp

private theorem mem_cluster {B : Finset E} {r : ι} {v : V} :
    v ∈ 𝓕.cluster B r ↔ ∃ u ∈ 𝓕.core r, Relation.ReflTransGen (𝓕.Wired B) u v := by
  classical
  unfold cluster
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem core_subset_cluster (B : Finset E) (r : ι) : 𝓕.core r ⊆ 𝓕.cluster B r := fun u hu =>
  mem_cluster.mpr ⟨u, hu, Relation.ReflTransGen.refl⟩

private theorem cluster_isClosed (B : Finset E) (r : ι) : 𝓕.Closed (𝓕.cluster B r) := by
  intro i v hv hvS w hw
  obtain ⟨u, hu, hp⟩ := mem_cluster.mp hvS
  exact mem_cluster.mpr ⟨u, hu, hp.tail (Or.inr ⟨i, hv, hw⟩)⟩

private theorem cluster_mono {B B' : Finset E} (h : B ⊆ B') (r : ι) : 𝓕.cluster B r ⊆ 𝓕.cluster B' r := by
  intro v hv
  obtain ⟨u, hu, hp⟩ := mem_cluster.mp hv
  refine mem_cluster.mpr ⟨u, hu, Relation.ReflTransGen.mono ?_ u v hp⟩
  rintro a b (⟨e, he, h1⟩ | h1)
  · exact Or.inl ⟨e, h he, h1⟩
  · exact Or.inr h1

/-- The cluster of `r` for a bond set `B` inside a closed region splits `B` into the bonds of the cluster and the bonds that do not meet it. -/
theorem cluster_split (hF : 𝓕.IsGood) {U : Finset V} (hU : 𝓕.Closed U) {r : ι} (hr : 𝓕.core r ⊆ U) {B : Finset E} (hB : B ⊆ 𝓕.inside U) :
    let S := 𝓕.cluster B r
    S ⊆ U ∧ 𝓕.core r ⊆ S ∧ 𝓕.Closed S ∧ B = (B ∩ 𝓕.inside S) ∪ (B ∩ 𝓕.inside (U \ S)) ∧ 𝓕.cluster (B ∩ 𝓕.inside S) r = S := by
  intro S
  have hin : ∀ e ∈ B, 𝓕.fst e ∈ U ∧ 𝓕.snd e ∈ U := fun e he => (Finset.mem_filter.mp (hB he)).2
  have hSU : S ⊆ U := by
    intro v hv
    obtain ⟨u, hu, hp⟩ := mem_cluster.mp hv
    induction hp with
    | refl => exact hr hu
    | tail hab hbc ih =>
      have ih' := ih (mem_cluster.mpr ⟨u, hu, hab⟩)
      rcases hbc with ⟨e, he, ⟨-, h2⟩ | ⟨h1, -⟩⟩ | ⟨i, h1, h2⟩
      · exact h2 ▸ (hin e he).2
      · exact h1 ▸ (hin e he).1
      · exact hU i _ h1 ih' h2
  -- a bond of `B` that meets the cluster lies in it
  have hends : ∀ e ∈ B, (𝓕.fst e ∈ S ↔ 𝓕.snd e ∈ S) := by
    intro e he
    constructor
    · intro h
      obtain ⟨u, hu, hp⟩ := mem_cluster.mp h
      exact mem_cluster.mpr ⟨u, hu, hp.tail (Or.inl ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩)⟩
    · intro h
      obtain ⟨u, hu, hp⟩ := mem_cluster.mp h
      exact mem_cluster.mpr ⟨u, hu, hp.tail (Or.inl ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩)⟩
  refine ⟨hSU, core_subset_cluster B r, cluster_isClosed B r, ?_, ?_⟩
  · ext e
    simp only [Finset.mem_union, Finset.mem_inter, inside, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · intro he
      by_cases h : 𝓕.fst e ∈ S
      · exact Or.inl ⟨he, h, (hends e he).mp h⟩
      · exact Or.inr ⟨he, ⟨(hin e he).1, h⟩, (hin e he).2, fun h' => h ((hends e he).mpr h')⟩
    · rintro (h | h) <;> exact h.1
  · refine Finset.Subset.antisymm (cluster_mono Finset.inter_subset_left r) ?_
    intro v hv
    obtain ⟨u, hu, hp⟩ := mem_cluster.mp hv
    refine mem_cluster.mpr ⟨u, hu, ?_⟩
    clear hv
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hab hbc ih =>
      refine ih.tail ?_
      have hb : b ∈ S := mem_cluster.mpr ⟨u, hu, hab⟩
      have hc : c ∈ S := mem_cluster.mpr ⟨u, hu, hab.tail hbc⟩
      rcases hbc with ⟨e, he, h1⟩ | h1
      · refine Or.inl ⟨e, Finset.mem_inter.mpr ⟨he, Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩⟩, h1⟩
        rcases h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact ⟨h2 ▸ hb, h3 ▸ hc⟩
        · exact ⟨h2 ▸ hc, h3 ▸ hb⟩
      · exact Or.inr h1

/-- Bonds away from the cluster do not change it. -/
theorem cluster_union (hF : 𝓕.IsGood) {U S : Finset V} {r : ι} {B B' : Finset E} (hB : B ⊆ 𝓕.inside S) (hS : 𝓕.cluster B r = S)
    (hB' : B' ⊆ 𝓕.inside (U \ S)) : 𝓕.cluster (B ∪ B') r = S := by
  refine Finset.Subset.antisymm ?_ (by rw [← hS]; exact cluster_mono Finset.subset_union_left r)
  have hcl : 𝓕.Closed S := hS ▸ cluster_isClosed B r
  intro v hv
  obtain ⟨u, hu, hp⟩ := mem_cluster.mp hv
  clear hv
  induction hp with
  | refl => rw [← hS]; exact core_subset_cluster B r hu
  | @tail b c hab hbc ih =>
    rcases hbc with ⟨e, he, h1⟩ | ⟨i, h1, h2⟩
    · rcases Finset.mem_union.mp he with he | he
      · have h2 := (Finset.mem_filter.mp (hB he)).2
        rcases h1 with ⟨-, h3⟩ | ⟨h3, -⟩
        · exact h3 ▸ h2.2
        · exact h3 ▸ h2.1
      · have h2 := (Finset.mem_filter.mp (hB' he)).2
        exfalso
        rcases h1 with ⟨h3, -⟩ | ⟨-, h3⟩
        · exact (Finset.mem_sdiff.mp h2.1).2 (h3 ▸ ih)
        · exact (Finset.mem_sdiff.mp h2.2).2 (h3 ▸ ih)
    · exact hcl i b h1 ih h2

/-- **The cluster decomposition.** Sum over the cluster `S` of the core `r`; the bonds outside of `S` are free. -/
theorem exp_gen_eq_sum_cluster (hF : 𝓕.IsGood) (t : ℝ) {U : Finset V} (hU : 𝓕.Closed U) {r : ι} (hr : 𝓕.core r ⊆ U) :
    NormedSpace.exp (t • 𝓕.gen (𝓕.inside U)) =
      ∑ S ∈ U.powerset.filter (fun S => 𝓕.core r ⊆ S), 𝓕.clusterExp t r S * NormedSpace.exp (t • 𝓕.gen (𝓕.inside (U \ S))) := by
  classical
  have hmaps : ∀ B ∈ (𝓕.inside U).powerset, 𝓕.cluster B r ∈ U.powerset.filter (fun S => 𝓕.core r ⊆ S) := by
    intro B hB
    obtain ⟨h1, h2, -⟩ := cluster_split hF hU hr (Finset.mem_powerset.mp hB)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h1, h2⟩
  rw [← sum_exactExp, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSU : S ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  rw [clusterExp_eq_sum hF, ← sum_exactExp, Finset.sum_mul_sum, ← Finset.sum_product']
  have hite : ∀ q : Finset E × Finset E, (if 𝓕.cluster q.1 r = S then 𝓕.exactExp t q.1 else 0) * 𝓕.exactExp t q.2 =
      if 𝓕.cluster q.1 r = S then 𝓕.exactExp t q.1 * 𝓕.exactExp t q.2 else 0 := by
    intro q; split_ifs <;> simp
  simp only [hite]
  rw [← Finset.sum_filter]
  have hdisj : Disjoint S (U \ S) := Finset.disjoint_sdiff
  have hinside : ∀ e, e ∈ 𝓕.inside S → e ∈ 𝓕.inside (U \ S) → False := fun e h1 h2 =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).2.1).2 (Finset.mem_filter.mp h1).2.1
  have hsub1 : 𝓕.inside S ⊆ 𝓕.inside U := fun e he => by
    have h := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, hSU h.1, hSU h.2⟩
  have hsub2 : 𝓕.inside (U \ S) ⊆ 𝓕.inside U := fun e he => by
    have h := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, (Finset.mem_sdiff.mp h.1).1, (Finset.mem_sdiff.mp h.2).1⟩
  refine Finset.sum_nbij' (fun B => (B ∩ 𝓕.inside S, B ∩ 𝓕.inside (U \ S))) (fun q => q.1 ∪ q.2) ?_ ?_ ?_ ?_ ?_
  · intro B hB
    obtain ⟨hB1, hB2⟩ := Finset.mem_filter.mp hB
    obtain ⟨-, -, -, -, h5⟩ := cluster_split hF hU hr (Finset.mem_powerset.mp hB1)
    simp only [hB2] at h5
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩, h5⟩
  · intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
    obtain ⟨h3, h4⟩ := Finset.mem_product.mp h1
    have h3' := Finset.mem_powerset.mp h3
    have h4' := Finset.mem_powerset.mp h4
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset (h3'.trans hsub1) (h4'.trans hsub2)),
      cluster_union hF h3' h2 h4'⟩
  · intro B hB
    obtain ⟨hB1, hB2⟩ := Finset.mem_filter.mp hB
    obtain ⟨-, -, -, h4, -⟩ := cluster_split hF hU hr (Finset.mem_powerset.mp hB1)
    simp only [hB2] at h4
    exact h4.symm
  · intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
    obtain ⟨h3, h4⟩ := Finset.mem_product.mp h1
    have h3' := Finset.mem_powerset.mp h3
    have h4' := Finset.mem_powerset.mp h4
    refine Prod.ext ?_ ?_
    · change (q.1 ∪ q.2) ∩ 𝓕.inside S = q.1
      ext e
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨ha, hb⟩ => ha.resolve_right fun hc => hinside e hb (h4' hc), fun ha => ⟨Or.inl ha, h3' ha⟩⟩
    · change (q.1 ∪ q.2) ∩ 𝓕.inside (U \ S) = q.2
      ext e
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨ha, hb⟩ => ha.resolve_left fun hc => hinside e (h3' hc) hb, fun ha => ⟨Or.inr ha, h4' ha⟩⟩
  · intro B hB
    obtain ⟨hB1, hB2⟩ := Finset.mem_filter.mp hB
    obtain ⟨-, -, -, h4, -⟩ := cluster_split hF hU hr (Finset.mem_powerset.mp hB1)
    simp only [hB2] at h4
    conv_lhs => rw [h4]
    exact exactExp_union hF t hdisj Finset.inter_subset_right Finset.inter_subset_right

end Frame

end J1J2NeelLRO
