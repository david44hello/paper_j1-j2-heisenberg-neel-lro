-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Signs.Decomposition
import all J1J2NeelLRO.Signs.Frame

/-!
# The norm of a product of pulses with the exponential
-/

public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace J1J2NeelLRO

namespace Frame
variable {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {𝓕 : Frame V E ι}

/-! ### Closed regions -/

theorem mem_coresIn {U : Finset V} {i : ι} : i ∈ 𝓕.coresIn U ↔ 𝓕.core i ⊆ U := by
  simp [coresIn]

theorem closed_univ : 𝓕.Closed univ := fun _ _ _ _ => subset_univ _

theorem inside_univ : 𝓕.inside univ = univ := by
  simp [inside]

theorem coresIn_univ : 𝓕.coresIn univ = univ := by
  ext i
  simp [mem_coresIn]

theorem Closed.sdiff {U S : Finset V} (hU : 𝓕.Closed U) (hS : 𝓕.Closed S) : 𝓕.Closed (U \ S) := by
  intro i v hv hvU w hw
  rw [mem_sdiff] at hvU ⊢
  exact ⟨hU i v hv hvU.1 hw, fun hwS => hvU.2 (hS i w hw hwS hv)⟩

/-- The cluster of a core is closed. -/
theorem cluster_closed (B : Finset E) (r : ι) : 𝓕.Closed (𝓕.cluster B r) := by
  intro i v hv hvS w hw
  simp only [cluster, mem_filter, mem_univ, true_and] at hvS ⊢
  obtain ⟨u, hu, hchain⟩ := hvS
  exact ⟨u, hu, hchain.tail (Or.inr ⟨i, hv, hw⟩)⟩

/-- Only closed regions are clusters. -/
theorem clusterCoeff_eq_zero_of_not_closed {S : Finset V} (hS : ¬ 𝓕.Closed S) (r : ι) (M : ℕ) : 𝓕.clusterCoeff r S M = 0 := by
  classical
  have h0 : ∀ w : Fin M → E, ¬ 𝓕.Spans r S w := fun w hw => hS (hw.2 ▸ cluster_closed _ _)
  unfold clusterCoeff
  rw [Finset.sum_eq_zero fun w _ => ite_eq_right (h0 w), smul_zero]

theorem clusterExp_eq_zero_of_not_closed {S : Finset V} (hS : ¬ 𝓕.Closed S) (t : ℝ) (r : ι) : 𝓕.clusterExp t r S = 0 := by
  ext x y
  simp [clusterExp, clusterCoeff_eq_zero_of_not_closed hS]

/-- The cores of a closed region are those of a closed part and those of the rest. -/
theorem coresIn_eq_union {U S : Finset V} (hS : 𝓕.Closed S) (hSU : S ⊆ U) :
    𝓕.coresIn U = 𝓕.coresIn S ∪ 𝓕.coresIn (U \ S) := by
  ext i
  rw [mem_union, mem_coresIn, mem_coresIn, mem_coresIn]
  constructor
  · intro hi
    by_cases h : ∃ v ∈ 𝓕.core i, v ∈ S
    · obtain ⟨v, hv, hvS⟩ := h
      exact Or.inl (hS i v hv hvS)
    · push Not at h
      exact Or.inr fun v hv => mem_sdiff.2 ⟨hi hv, h v hv⟩
  · rintro (h | h)
    · exact h.trans hSU
    · exact h.trans sdiff_subset

theorem disjoint_coresIn (hF : 𝓕.IsGood) (U S : Finset V) : Disjoint (𝓕.coresIn S) (𝓕.coresIn (U \ S)) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  rw [mem_coresIn] at h1 h2
  obtain ⟨v, hv⟩ := hF.nonempty i
  exact (mem_sdiff.1 (h2 hv)).2 (h1 hv)

/-! ### The dominating matrices -/

/-- The clusters inside of `U` with the first core `k`. -/
def FirstCluster (𝓕 : Frame V E ι) (U : Finset V) (k : ι) (S : Finset V) : Prop :=
  𝓕.core k ⊆ S ∧ 𝓕.Closed S ∧ (∀ i ∈ 𝓕.coresIn S, k ≤ i) ∧ S ⊆ U

open Classical in
/-- The matrices `Y_U` of the proof below, by recursion on the list of the cores. -/
noncomputable def dominating (𝓕 : Frame V E ι) (t : ℝ) (D : ι → Finset V → ROp V) : List ι → Finset V → ROp V
  | [], U => NormedSpace.exp (t • 𝓕.gen (𝓕.inside U))
  | k :: l, U => dominating 𝓕 t D l U + ∑ S ∈ univ.filter (𝓕.FirstCluster U k), D k S * dominating 𝓕 t D l (U \ S)

theorem gen_nonneg (B : Finset E) (x y : Conf V) : 0 ≤ 𝓕.gen B x y := by
  unfold gen
  rw [Matrix.sum_apply]
  exact Finset.sum_nonneg fun e _ => bond_nonneg e x y

theorem mul_nonneg_entries {A B : ROp V} (hA : ∀ x y, 0 ≤ A x y) (hB : ∀ x y, 0 ≤ B x y) (x y : Conf V) : 0 ≤ (A * B) x y := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun z _ => mul_nonneg (hA x z) (hB z y)

/-- Domination of the entries is compatible with products. -/
theorem abs_mul_entries_le {A B A' B' : ROp V} (hA : ∀ x y, |A x y| ≤ A' x y) (hB : ∀ x y, |B x y| ≤ B' x y) (x y : Conf V) :
    |(A * B) x y| ≤ (A' * B') x y := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hA x z) (hB z y) (abs_nonneg _) ((abs_nonneg _).trans (hA x z))

theorem exp_gen_nonneg {t : ℝ} (ht : 0 ≤ t) (B : Finset E) (x y : Conf V) : 0 ≤ NormedSpace.exp (t • 𝓕.gen B) x y :=
  exp_nonneg_entries (fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg ht (gen_nonneg B i j)) x y

theorem dominating_nonneg {t : ℝ} (ht : 0 ≤ t) {D : ι → Finset V → ROp V} (hD : ∀ r S x y, 0 ≤ D r S x y) (l : List ι) :
    ∀ (U : Finset V) (x y : Conf V), 0 ≤ 𝓕.dominating t D l U x y := by
  classical
  induction l with
  | nil => exact fun U x y => exp_gen_nonneg ht _ x y
  | cons k l ih =>
    intro U x y
    rw [dominating, Matrix.add_apply, Matrix.sum_apply]
    exact add_nonneg (ih U x y) (Finset.sum_nonneg fun S _ => mul_nonneg_entries (hD k S) (ih _) x y)

/-- Step (1) of the proof below. -/
theorem norm_dominating_le {t θ lam : ℝ} (hθ : 0 ≤ θ) {D : ι → Finset V → ROp V}
    (hnorm : ∀ r, ∑ S ∈ univ.filter (fun S => 𝓕.core r ⊆ S), ‖D r S‖ ≤ θ)
    (hlam : ∀ U : Finset V, ‖NormedSpace.exp (t • 𝓕.gen (𝓕.inside U))‖ ≤ Real.exp (t * lam)) (l : List ι) :
    ∀ U : Finset V, ‖𝓕.dominating t D l U‖ ≤ (1 + θ) ^ l.length * Real.exp (t * lam) := by
  classical
  induction l with
  | nil => intro U; simpa [dominating] using hlam U
  | cons k l ih =>
    intro U
    rw [dominating, List.length_cons]
    set c := (1 + θ) ^ l.length * Real.exp (t * lam) with hc
    have hc0 : 0 ≤ c := by positivity
    calc _ ≤ ‖𝓕.dominating t D l U‖ + ∑ S ∈ univ.filter (𝓕.FirstCluster U k), ‖D k S * 𝓕.dominating t D l (U \ S)‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_sum_le _ _)
      _ ≤ c + ∑ S ∈ univ.filter (𝓕.FirstCluster U k), ‖D k S‖ * c := by
          gcongr with S _
          · exact ih U
          · exact (norm_mul_le _ _).trans (by gcongr; exact ih _)
      _ ≤ c + ∑ S ∈ univ.filter (fun S => 𝓕.core k ⊆ S), ‖D k S‖ * c := by
          gcongr
          exact fun h => h.1
      _ ≤ c + θ * c := by
          rw [← Finset.sum_mul]
          gcongr
          exact hnorm k
      _ = _ := by rw [hc]; ring

/-- Step (2) of the proof below. -/
theorem dominating_eq_sum (hF : 𝓕.IsGood) (t : ℝ) {D : ι → Finset V → ROp V} (hloc : ∀ r S, 𝓕.core r ⊆ S → IsLocal S (D r S))
    (r : ι) (l : List ι) (hl : ∀ k ∈ l, r < k) :
    ∀ U : Finset V, 𝓕.Closed U → 𝓕.core r ⊆ U →
      𝓕.dominating t D l U = ∑ S ∈ U.powerset.filter (fun S => 𝓕.core r ⊆ S), 𝓕.clusterExp t r S * 𝓕.dominating t D l (U \ S) := by
  classical
  induction l with
  | nil =>
    intro U hU hr
    simp only [dominating]
    exact exp_gen_eq_sum_cluster hF t hU hr
  | cons k l ih =>
    intro U hU hr
    have hl' : ∀ k ∈ l, r < k := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have hrk : r < k := hl k List.mem_cons_self
    simp only [dominating, mul_add, Finset.sum_add_distrib]
    rw [← ih hl' U hU hr]
    congr 1
    have hdisj : ∀ S, 𝓕.FirstCluster U k S → 𝓕.core r ⊆ U \ S := by
      intro S hS v hv
      refine mem_sdiff.2 ⟨hr hv, fun hvS => ?_⟩
      exact absurd (hS.2.2.1 r (mem_coresIn.2 (hS.2.1 r v hv hvS))) (not_le.2 hrk)
    calc _ = ∑ S ∈ univ.filter (𝓕.FirstCluster U k), ∑ S' ∈ (U \ S).powerset.filter (fun S' => 𝓕.core r ⊆ S'),
          D k S * (𝓕.clusterExp t r S' * 𝓕.dominating t D l ((U \ S) \ S')) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [mem_filter] at hS
          rw [ih hl' (U \ S) (hU.sdiff hS.2.2.1) (hdisj S hS.2), Finset.mul_sum]
      _ = ∑ S' ∈ U.powerset.filter (fun S' => 𝓕.core r ⊆ S'), ∑ S ∈ univ.filter (𝓕.FirstCluster (U \ S') k),
          D k S * (𝓕.clusterExp t r S' * 𝓕.dominating t D l ((U \ S) \ S')) := by
          refine Finset.sum_comm' fun S S' => ?_
          simp only [mem_filter, mem_univ, true_and, mem_powerset, FirstCluster, Finset.subset_sdiff]
          constructor
          · rintro ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6⟩, h7⟩
            exact ⟨⟨h1, h2, h3, h4, h6.symm⟩, h5, h7⟩
          · rintro ⟨⟨h1, h2, h3, h4, h6⟩, h5, h7⟩
            exact ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6.symm⟩, h7⟩
      _ = _ := by
          refine Finset.sum_congr rfl fun S' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          simp only [mem_filter, mem_univ, true_and, FirstCluster, Finset.subset_sdiff] at hS
          rw [← mul_assoc, ← mul_assoc, (hloc k S hS.1).commute hS.2.2.2.2 (clusterExp_isLocal hF t r S'), sdiff_sdiff_comm]

/-- Step (3) of the proof below. -/
theorem abs_pulse_mul_exp_le (hF : 𝓕.IsGood) {t κ a : ℝ} (ht : 0 ≤ t) {D : ι → Finset V → ROp V}
    (hD : ∀ r S x y, 0 ≤ D r S x y) (hloc : ∀ r S, 𝓕.core r ⊆ S → IsLocal S (D r S))
    (hbound : ∀ r S, 𝓕.core r ⊆ S → 𝓕.Closed S → (∀ i ∈ 𝓕.coresIn S, r ≤ i) → ∀ x y,
      |(𝓕.pulse κ a (𝓕.coresIn S) * 𝓕.clusterExp t r S) x y| ≤ (𝓕.clusterExp t r S + D r S) x y)
    (l : List ι) (hl : l.Pairwise (· < ·)) :
    ∀ U : Finset V, 𝓕.Closed U → (∀ i ∈ 𝓕.coresIn U, i ∈ l) → ∀ x y,
      |(𝓕.pulse κ a (𝓕.coresIn U) * NormedSpace.exp (t • 𝓕.gen (𝓕.inside U))) x y| ≤ 𝓕.dominating t D l U x y := by
  classical
  induction l with
  | nil =>
    intro U hU h x y
    have h0 : 𝓕.coresIn U = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by simpa using h i hi
    have h1 : 𝓕.pulse κ a ∅ = 1 := by simp [pulse]
    rw [h0, h1, one_mul, abs_of_nonneg (exp_gen_nonneg ht _ x y), dominating]
  | cons k l ih =>
    rw [List.pairwise_cons] at hl
    intro U hU h x y
    by_cases hk : 𝓕.core k ⊆ U
    · have hY := dominating_eq_sum hF t hloc k l hl.1 U hU hk
      have hfirst : ∀ S, S ⊆ U → ∀ i ∈ 𝓕.coresIn S, k ≤ i := by
        intro S hS i hi
        rcases List.mem_cons.1 (h i (mem_coresIn.2 ((mem_coresIn.1 hi).trans hS))) with rfl | hi'
        · exact le_rfl
        · exact (hl.1 i hi').le
      have hrest : ∀ S, 𝓕.core k ⊆ S → ∀ i ∈ 𝓕.coresIn (U \ S), i ∈ l := by
        intro S hS i hi
        rw [mem_coresIn] at hi
        rcases List.mem_cons.1 (h i (mem_coresIn.2 (hi.trans sdiff_subset))) with rfl | hi'
        · obtain ⟨v, hv⟩ := hF.nonempty i
          exact absurd (hS hv) (mem_sdiff.1 (hi hv)).2
        · exact hi'
      -- the sum over all clusters of the core `k` may be restricted to the closed ones
      have hclosed : ∀ A : Finset V → ROp V, (∀ S, ¬ 𝓕.Closed S → A S = 0) →
          ∑ S ∈ U.powerset.filter (fun S => 𝓕.core k ⊆ S), A S = ∑ S ∈ univ.filter (𝓕.FirstCluster U k), A S := by
        intro A hA
        symm
        refine Finset.sum_subset (fun S hS => ?_) fun S hS hS' => hA S fun hc => hS' ?_
        · simp only [mem_filter, mem_univ, true_and, mem_powerset, FirstCluster] at hS ⊢
          exact ⟨hS.2.2.2, hS.1⟩
        · simp only [mem_filter, mem_univ, true_and, mem_powerset, FirstCluster] at hS ⊢
          exact ⟨hS.2, hc, hfirst S hS.1, hS.1⟩
      have hleft : 𝓕.pulse κ a (𝓕.coresIn U) * NormedSpace.exp (t • 𝓕.gen (𝓕.inside U)) =
          ∑ S ∈ univ.filter (𝓕.FirstCluster U k), (𝓕.pulse κ a (𝓕.coresIn S) * 𝓕.clusterExp t k S) *
            (𝓕.pulse κ a (𝓕.coresIn (U \ S)) * NormedSpace.exp (t • 𝓕.gen (𝓕.inside (U \ S)))) := by
        rw [exp_gen_eq_sum_cluster hF t hU hk, hclosed _ fun S hS => by rw [clusterExp_eq_zero_of_not_closed hS, zero_mul], Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        simp only [mem_filter, mem_univ, true_and, FirstCluster] at hS
        have hcomm : 𝓕.clusterExp t k S * 𝓕.pulse κ a (𝓕.coresIn (U \ S)) = 𝓕.pulse κ a (𝓕.coresIn (U \ S)) * 𝓕.clusterExp t k S :=
          (clusterExp_isLocal hF t k S).commute disjoint_sdiff (pulse_isLocal hF κ a fun i hi => mem_coresIn.1 hi)
        rw [coresIn_eq_union hS.2.1 hS.2.2.2, pulse_union hF κ a (disjoint_coresIn hF U S)]
        simp only [mul_assoc]
        rw [← mul_assoc (𝓕.clusterExp t k S), hcomm, mul_assoc]
      have hright : 𝓕.dominating t D (k :: l) U = ∑ S ∈ univ.filter (𝓕.FirstCluster U k),
          (𝓕.clusterExp t k S + D k S) * 𝓕.dominating t D l (U \ S) := by
        rw [dominating, hY, hclosed _ fun S hS => by rw [clusterExp_eq_zero_of_not_closed hS, zero_mul], ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun S _ => (add_mul _ _ _).symm
      rw [hleft, hright, Matrix.sum_apply, Matrix.sum_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S hS => ?_)
      simp only [mem_filter, mem_univ, true_and, FirstCluster] at hS
      exact abs_mul_entries_le (hbound k S hS.1 hS.2.1 hS.2.2.1) (ih hl.2 (U \ S) (hU.sdiff hS.2.1) (hrest S hS.1)) x y
    · have h' : ∀ i ∈ 𝓕.coresIn U, i ∈ l := by
        intro i hi
        rcases List.mem_cons.1 (h i hi) with rfl | hi'
        · exact absurd (mem_coresIn.1 hi) hk
        · exact hi'
      refine (ih hl.2 U hU h' x y).trans ?_
      rw [dominating, Matrix.add_apply, Matrix.sum_apply]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun S _ => mul_nonneg_entries (hD k S) (dominating_nonneg ht hD l _) x y)

/-- **The norm bound from the bounds of the clusters.** Suppose that on each cluster `S`, with its first core `r`, the pulses change `E_S` at most by a
nonnegative matrix `D r S`, and that the norms of these matrices add up to at most `θ` for each `r`. Then the norm of the product of all pulses
with `e^(tL)` is at most `(1 + θ)^n e^(tλ)`.

Proof. Number the cores. For a closed region `U` and `k` let `Y_U(k) = Y_U(k+1) + ∑_S D(k, S) Y_(U \ S)(k+1)`, where `S ⊆ U` runs over the clusters with the first core
`k`, and `Y_U = e^(t L_U)` after the last core. (1) By induction `‖Y_U(k)‖ ≤ (1 + θ)^(number of cores from k on) e^(tλ)`. (2) For a core `r` in `U` and `k > r`
one has `Y_U(k) = ∑_(S ∋ r) E_S Y_(U \ S)(k)`, by induction from the cluster decomposition, because operators on disjoint regions commute.
(3) `|F_U e^(t L_U)| ≤ Y_U(k)` entry by entry if all cores of `U` are at least `k`: by (2) both sides are sums over the cluster of the first core. -/
theorem norm_pulse_mul_exp_le (hF : 𝓕.IsGood) {t κ a θ lam : ℝ} (ht : 0 ≤ t) (hθ : 0 ≤ θ) (D : ι → Finset V → ROp V)
    (hD : ∀ r S x y, 0 ≤ D r S x y) (hloc : ∀ r S, 𝓕.core r ⊆ S → IsLocal S (D r S))
    (hbound : ∀ r S, 𝓕.core r ⊆ S → 𝓕.Closed S → (∀ i ∈ 𝓕.coresIn S, r ≤ i) → ∀ x y,
      |(𝓕.pulse κ a (𝓕.coresIn S) * 𝓕.clusterExp t r S) x y| ≤ (𝓕.clusterExp t r S + D r S) x y)
    (hnorm : ∀ r, ∑ S ∈ univ.filter (fun S => 𝓕.core r ⊆ S), ‖D r S‖ ≤ θ)
    (hlam : ∀ U : Finset V, ‖NormedSpace.exp (t • 𝓕.gen (𝓕.inside U))‖ ≤ Real.exp (t * lam)) :
    ‖𝓕.pulse κ a univ * NormedSpace.exp (t • 𝓕.gen univ)‖ ≤ (1 + θ) ^ Fintype.card ι * Real.exp (t * lam) := by
  have h := abs_pulse_mul_exp_le hF ht hD hloc hbound ((univ : Finset ι).sort (· ≤ ·)) (Finset.sortedLT_sort _).pairwise univ closed_univ
    fun i _ => (Finset.mem_sort _).2 (mem_univ i)
  rw [coresIn_univ, inside_univ] at h
  refine (norm_le_of_abs_le h).trans ?_
  have h2 := norm_dominating_le (𝓕 := 𝓕) hθ hnorm hlam ((univ : Finset ι).sort (· ≤ ·)) univ
  rwa [Finset.length_sort, Finset.card_univ] at h2

theorem gen_isHermitian (hF : 𝓕.IsGood) (B : Finset E) : (𝓕.gen B).IsHermitian := by
  unfold gen Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun e _ => bond_isHermitian hF e

/-- The generators are monotone in the set of bonds, as quadratic forms. -/
theorem gen_quadratic_mono (hF : 𝓕.IsGood) {B B' : Finset E} (h : B ⊆ B') (v : Conf V → ℝ) : v ⬝ᵥ 𝓕.gen B *ᵥ v ≤ v ⬝ᵥ 𝓕.gen B' *ᵥ v := by
  unfold gen
  rw [Matrix.sum_mulVec, Matrix.sum_mulVec, dotProduct_sum, dotProduct_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun e _ _ => bond_quadratic_nonneg hF e v

/-- The generators of all regions have the bound of the full generator, because the bond projectors are positive. -/
theorem norm_exp_gen_inside_le (hF : 𝓕.IsGood) {t lam : ℝ} (ht : 0 ≤ t) (h : ∀ v : Conf V → ℝ, v ⬝ᵥ 𝓕.gen univ *ᵥ v ≤ lam * (v ⬝ᵥ v))
    (U : Finset V) : ‖NormedSpace.exp (t • 𝓕.gen (𝓕.inside U))‖ ≤ Real.exp (t * lam) :=
  norm_exp_le (gen_isHermitian hF _) ht fun v => (gen_quadratic_mono hF (subset_univ _) v).trans (h v)

end Frame

end J1J2NeelLRO
