-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Strip.Ceiling
public import J1J2NeelLRO.Spin.LowestSector
public import J1J2NeelLRO.Main.T2Moments

/-!
# Theorem 1.3 (3): ferromagnetic diagonal correlations
-/

public section

open Matrix Finset Complex
open scoped ComplexOrder

namespace J1J2NeelLRO

open Moments

/-! ### Translates of the patch -/

/-- The place of the site `c` of the patch in the translate that starts at `t`. -/
private def patchAt {L : ℕ} (t : Site L) (c : Fin 3 × Fin 3) : Site L := (t.1 + (c.1 : ℕ), t.2 + (c.2 : ℕ))

/-- A vector of the lattice as a site of the torus. -/
private def latt (L : ℕ) (v : ℤ × ℤ) : Site L := ((v.1 : ZMod L), (v.2 : ZMod L))

private theorem latt_add (L : ℕ) (v w : ℤ × ℤ) : latt L (v + w) = latt L v + latt L w := by
  ext <;> simp [latt]

private theorem latt_neg (L : ℕ) (v : ℤ × ℤ) : latt L (-v) = -latt L v := by
  ext <;> simp [latt]

/-- The coordinates of the image of the site number `k` under the symmetry `e`. -/
private def orbitCoord (e : Bool × Bool × Bool) (k : ℕ) : ℤ × ℤ :=
  let c := patchSymmetry e (Fin.ofNat 3 (k / 3), Fin.ofNat 3 k)
  (((c.1 : ℕ) : ℤ), ((c.2 : ℕ) : ℤ))

private theorem patchAt_orbit {L : ℕ} (t : Site L) (e : Bool × Bool × Bool) (k : ℕ) :
    patchAt t (patchSymmetry e (Fin.ofNat 3 (k / 3), Fin.ofNat 3 k)) = t + latt L (orbitCoord e k) := by
  ext <;> simp [patchAt, latt, orbitCoord]

private theorem patchAt_injective {L : ℕ} (h4 : 4 ≤ L) (t : Site L) : Function.Injective (patchAt t) := by
  have h : ∀ a b : Fin 3, ((a : ℕ) : ZMod L) = ((b : ℕ) : ZMod L) → a = b := by
    intro a b hab
    have h1 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hab
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    exact Fin.ext h1
  rintro ⟨a, b⟩ ⟨a', b'⟩ hc
  simp only [patchAt, Prod.mk.injEq, add_right_inj] at hc
  exact Prod.ext (h _ _ hc.1) (h _ _ hc.2)

private theorem exchange_comm_of_disjoint {V : Type*} [Fintype V] [DecidableEq V] {i j k l : V} (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) : exchange i j * exchange k l = exchange k l * exchange i j := by
  have hc : ∀ {x y : V}, x ≠ y → ∀ a b, Commute (spin a x) (spin b y) := fun hxy a b => spin_commute hxy a b
  have h : ∀ a b, Commute (spin a i * spin a j) (spin b k * spin b l) := fun a b =>
    ((hc hik a b).mul_right (hc hil a b)).mul_left ((hc hjk a b).mul_right (hc hjl a b))
  exact (Commute.sum_left _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ => h a b).eq

/-- The sum of the exchanges over all bonds with the direction `v`. -/
private noncomputable def dirSum (L : ℕ) [NeZero L] (v : ℤ × ℤ) : Op (Site L) := ∑ i : Site L, exchange i (i + latt L v)

private theorem dirSum_neg {L : ℕ} [NeZero L] (v : ℤ × ℤ) : dirSum L (-v) = dirSum L v := by
  unfold dirSum
  refine Fintype.sum_equiv (Equiv.addRight (latt L (-v))) _ _ fun i => ?_
  rw [exchange_comm, Equiv.coe_addRight, latt_neg, neg_add_cancel_right]

/-- The sum over all translates of a product of two exchanges. -/
private noncomputable def wordSum (L : ℕ) [NeZero L] (p q r s : ℤ × ℤ) : Op (Site L) :=
  ∑ t : Site L, exchange (t + latt L p) (t + latt L q) * exchange (t + latt L r) (t + latt L s)

private theorem wordSum_shift {L : ℕ} [NeZero L] {p q r s p' q' r' s' : ℤ × ℤ} (h1 : q - p = q' - p') (h2 : r - p = r' - p')
    (h3 : s - p = s' - p') : wordSum L p q r s = wordSum L p' q' r' s' := by
  unfold wordSum
  refine Fintype.sum_equiv (Equiv.addRight (latt L (p - p'))) _ _ fun t => ?_
  have hz : ∀ x x' : ℤ × ℤ, x - p = x' - p' → t + latt L (p - p') + latt L x' = t + latt L x := by
    intro x x' h
    rw [add_assoc, ← latt_add]
    congr 2
    have : x = x' - p' + p := by rw [← h]; abel
    rw [this]; abel
  simp only [Equiv.coe_addRight]
  rw [hz p p' (by simp), hz q q' h1, hz r r' h2, hz s s' h3]

private theorem sum_embed_pairOrbit {L : ℕ} [NeZero L] (h4 : 4 ≤ L) (a b : ℕ) :
    ∑ t : Site L, embed (patchAt t) (pairOrbit a b) = ∑ e, dirSum L (orbitCoord e b - orbitCoord e a) := by
  simp only [pairOrbit, embed_sum, embed_exchange (patchAt_injective h4 _), patchAt_orbit]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold dirSum
  refine Fintype.sum_equiv (Equiv.addRight (latt L (orbitCoord e a))) _ _ fun t => ?_
  rw [Equiv.coe_addRight, add_assoc, ← latt_add, add_sub_cancel]

private theorem sum_embed_quadOrbit {L : ℕ} [NeZero L] (h4 : 4 ≤ L) (a b c d : ℕ) :
    ∑ t : Site L, embed (patchAt t) (quadOrbit a b c d) =
      ∑ e, wordSum L (orbitCoord e a) (orbitCoord e b) (orbitCoord e c) (orbitCoord e d) := by
  simp only [quadOrbit, embed_sum, ← embed_mul (patchAt_injective h4 _), embed_exchange (patchAt_injective h4 _), patchAt_orbit]
  rw [Finset.sum_comm]
  rfl

private theorem quadOrbit_swap_left (a b c d : ℕ) : quadOrbit a b c d = quadOrbit b a c d :=
  Finset.sum_congr rfl fun e _ => by simp only; rw [exchange_comm]

private theorem quadOrbit_swap_right (a b c d : ℕ) : quadOrbit a b c d = quadOrbit a b d c :=
  Finset.sum_congr rfl fun e _ => by simp only; rw [exchange_comm (patchSymmetry e (Fin.ofNat 3 (c / 3), Fin.ofNat 3 c))]

private theorem quadOrbit_exchange (a b c d : ℕ)
    (h : ∀ e, let s := fun k : ℕ => patchSymmetry e (Fin.ofNat 3 (k / 3), Fin.ofNat 3 k)
      s a ≠ s c ∧ s a ≠ s d ∧ s b ≠ s c ∧ s b ≠ s d) : quadOrbit a b c d = quadOrbit c d a b :=
  Finset.sum_congr rfl fun e _ => exchange_comm_of_disjoint (h e).1 (h e).2.1 (h e).2.2.1 (h e).2.2.2

/-- The composition of two symmetries. -/
private def symmMul (e f : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (xor e.1 f.1, if e.1 then (xor e.2.1 f.2.2, xor e.2.2 f.2.1) else (xor e.2.1 f.2.1, xor e.2.2 f.2.2))

private theorem symmMul_bijective (f : Bool × Bool × Bool) : Function.Bijective fun e => symmMul e f := by
  revert f; decide

/-- Two words that are translates of images of each other under a symmetry have the same sum. -/
private theorem sum_quadOrbit_eq {L : ℕ} [NeZero L] (h4 : 4 ≤ L) (f : Bool × Bool × Bool) (a b c d a' b' c' d' : ℕ)
    (h : ∀ e, orbitCoord e b - orbitCoord e a = orbitCoord (symmMul e f) b' - orbitCoord (symmMul e f) a' ∧
      orbitCoord e c - orbitCoord e a = orbitCoord (symmMul e f) c' - orbitCoord (symmMul e f) a' ∧
      orbitCoord e d - orbitCoord e a = orbitCoord (symmMul e f) d' - orbitCoord (symmMul e f) a') :
    ∑ t : Site L, embed (patchAt t) (quadOrbit a b c d) = ∑ t : Site L, embed (patchAt t) (quadOrbit a' b' c' d') := by
  rw [sum_embed_quadOrbit h4, sum_embed_quadOrbit h4]
  exact Fintype.sum_equiv (Equiv.ofBijective _ (symmMul_bijective f)) _ _ fun e => wordSum_shift (h e).1 (h e).2.1 (h e).2.2

private theorem sum_pair_1_4 {L : ℕ} [NeZero L] (h4 : 4 ≤ L) :
    ∑ t : Site L, embed (patchAt t) (pairOrbit 1 4) = (4 : ℂ) • (dirSum L (1, 0) + dirSum L (0, 1)) := by
  rw [sum_embed_pairOrbit h4]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rw [show orbitCoord (true, true, true) 4 - orbitCoord (true, true, true) 1 = -(0, 1) from by decide,
    show orbitCoord (true, true, false) 4 - orbitCoord (true, true, false) 1 = (0, 1) from by decide,
    show orbitCoord (true, false, true) 4 - orbitCoord (true, false, true) 1 = -(0, 1) from by decide,
    show orbitCoord (true, false, false) 4 - orbitCoord (true, false, false) 1 = (0, 1) from by decide,
    show orbitCoord (false, true, true) 4 - orbitCoord (false, true, true) 1 = -(1, 0) from by decide,
    show orbitCoord (false, true, false) 4 - orbitCoord (false, true, false) 1 = -(1, 0) from by decide,
    show orbitCoord (false, false, true) 4 - orbitCoord (false, false, true) 1 = (1, 0) from by decide,
    show orbitCoord (false, false, false) 4 - orbitCoord (false, false, false) 1 = (1, 0) from by decide]
  simp only [dirSum_neg]
  module

private theorem sum_pair_0_1 {L : ℕ} [NeZero L] (h4 : 4 ≤ L) :
    ∑ t : Site L, embed (patchAt t) (pairOrbit 0 1) = (4 : ℂ) • (dirSum L (1, 0) + dirSum L (0, 1)) := by
  rw [sum_embed_pairOrbit h4]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rw [show orbitCoord (true, true, true) 1 - orbitCoord (true, true, true) 0 = -(1, 0) from by decide,
    show orbitCoord (true, true, false) 1 - orbitCoord (true, true, false) 0 = -(1, 0) from by decide,
    show orbitCoord (true, false, true) 1 - orbitCoord (true, false, true) 0 = (1, 0) from by decide,
    show orbitCoord (true, false, false) 1 - orbitCoord (true, false, false) 0 = (1, 0) from by decide,
    show orbitCoord (false, true, true) 1 - orbitCoord (false, true, true) 0 = -(0, 1) from by decide,
    show orbitCoord (false, true, false) 1 - orbitCoord (false, true, false) 0 = (0, 1) from by decide,
    show orbitCoord (false, false, true) 1 - orbitCoord (false, false, true) 0 = -(0, 1) from by decide,
    show orbitCoord (false, false, false) 1 - orbitCoord (false, false, false) 0 = (0, 1) from by decide]
  simp only [dirSum_neg]
  module

private theorem sum_pair_0_4 {L : ℕ} [NeZero L] (h4 : 4 ≤ L) :
    ∑ t : Site L, embed (patchAt t) (pairOrbit 0 4) = (4 : ℂ) • (dirSum L (1, 1) + dirSum L (1, -1)) := by
  rw [sum_embed_pairOrbit h4]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rw [show orbitCoord (true, true, true) 4 - orbitCoord (true, true, true) 0 = -(1, 1) from by decide,
    show orbitCoord (true, true, false) 4 - orbitCoord (true, true, false) 0 = -(1, -1) from by decide,
    show orbitCoord (true, false, true) 4 - orbitCoord (true, false, true) 0 = (1, -1) from by decide,
    show orbitCoord (true, false, false) 4 - orbitCoord (true, false, false) 0 = (1, 1) from by decide,
    show orbitCoord (false, true, true) 4 - orbitCoord (false, true, true) 0 = -(1, 1) from by decide,
    show orbitCoord (false, true, false) 4 - orbitCoord (false, true, false) 0 = -(1, -1) from by decide,
    show orbitCoord (false, false, true) 4 - orbitCoord (false, false, true) 0 = (1, -1) from by decide,
    show orbitCoord (false, false, false) 4 - orbitCoord (false, false, false) 0 = (1, 1) from by decide]
  simp only [dirSum_neg]
  module

private theorem sum_pair_1_5 {L : ℕ} [NeZero L] (h4 : 4 ≤ L) :
    ∑ t : Site L, embed (patchAt t) (pairOrbit 1 5) = (4 : ℂ) • (dirSum L (1, 1) + dirSum L (1, -1)) := by
  rw [sum_embed_pairOrbit h4]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rw [show orbitCoord (true, true, true) 5 - orbitCoord (true, true, true) 1 = -(1, 1) from by decide,
    show orbitCoord (true, true, false) 5 - orbitCoord (true, true, false) 1 = -(1, -1) from by decide,
    show orbitCoord (true, false, true) 5 - orbitCoord (true, false, true) 1 = (1, -1) from by decide,
    show orbitCoord (true, false, false) 5 - orbitCoord (true, false, false) 1 = (1, 1) from by decide,
    show orbitCoord (false, true, true) 5 - orbitCoord (false, true, true) 1 = -(1, 1) from by decide,
    show orbitCoord (false, true, false) 5 - orbitCoord (false, true, false) 1 = -(1, -1) from by decide,
    show orbitCoord (false, false, true) 5 - orbitCoord (false, false, true) 1 = (1, -1) from by decide,
    show orbitCoord (false, false, false) 5 - orbitCoord (false, false, false) 1 = (1, 1) from by decide]
  simp only [dirSum_neg]
  module

private theorem sum_pair_far {L : ℕ} [NeZero L] (h4 : 4 ≤ L) :
    ∑ t : Site L, embed (patchAt t) (pairOrbit 0 2) = ∑ t : Site L, embed (patchAt t) (pairOrbit 3 5) := by
  rw [sum_embed_pairOrbit h4, sum_embed_pairOrbit h4]
  have h : ∀ e, orbitCoord e 2 - orbitCoord e 0 = orbitCoord e 5 - orbitCoord e 3 := by decide
  exact Finset.sum_congr rfl fun e _ => by rw [h]

private theorem sum_quad_1 {L : ℕ} [NeZero L] (h4 : 4 ≤ L) :
    ∑ t : Site L, embed (patchAt t) (quadOrbit 0 1 2 3) = ∑ t : Site L, embed (patchAt t) (quadOrbit 0 5 3 4) := by
  rw [quadOrbit_exchange 0 5 3 4 (by decide), quadOrbit_swap_right 3 4 0 5]
  exact sum_quadOrbit_eq h4 (false, true, false) _ _ _ _ _ _ _ _ (by decide)

private theorem sum_quad_2 {L : ℕ} [NeZero L] (h4 : 4 ≤ L) :
    ∑ t : Site L, embed (patchAt t) (quadOrbit 0 2 1 3) = ∑ t : Site L, embed (patchAt t) (quadOrbit 0 4 1 7) := by
  rw [quadOrbit_exchange 0 4 1 7 (by decide), quadOrbit_swap_right 1 7 0 4]
  exact sum_quadOrbit_eq h4 (true, true, false) _ _ _ _ _ _ _ _ (by decide)

private theorem sum_quad_3 {L : ℕ} [NeZero L] (h4 : 4 ≤ L) :
    ∑ t : Site L, embed (patchAt t) (quadOrbit 0 1 2 5) = ∑ t : Site L, embed (patchAt t) (quadOrbit 0 1 4 7) := by
  rw [quadOrbit_exchange 0 1 4 7 (by decide), quadOrbit_swap_left 4 7 0 1, quadOrbit_swap_right 7 4 0 1]
  exact sum_quadOrbit_eq h4 (true, true, true) _ _ _ _ _ _ _ _ (by decide)

private theorem sum_quad_4 {L : ℕ} [NeZero L] (h4 : 4 ≤ L) :
    ∑ t : Site L, embed (patchAt t) (quadOrbit 0 1 2 4) = ∑ t : Site L, embed (patchAt t) (quadOrbit 1 3 4 5) := by
  rw [quadOrbit_exchange 1 3 4 5 (by decide), quadOrbit_swap_left 4 5 1 3, quadOrbit_swap_right 5 4 1 3]
  exact sum_quadOrbit_eq h4 (false, true, true) _ _ _ _ _ _ _ _ (by decide)

private theorem sum_quad_5 {L : ℕ} [NeZero L] (h4 : 4 ≤ L) :
    ∑ t : Site L, embed (patchAt t) (quadOrbit 0 2 1 4) = ∑ t : Site L, embed (patchAt t) (quadOrbit 1 4 3 5) := by
  rw [quadOrbit_exchange 1 4 3 5 (by decide), quadOrbit_swap_right 3 5 1 4]
  exact sum_quadOrbit_eq h4 (false, true, false) _ _ _ _ _ _ _ _ (by decide)

private theorem sum_quad_6 {L : ℕ} [NeZero L] (h4 : 4 ≤ L) :
    ∑ t : Site L, embed (patchAt t) (quadOrbit 0 1 3 5) = ∑ t : Site L, embed (patchAt t) (quadOrbit 0 2 3 4) := by
  rw [quadOrbit_exchange 0 2 3 4 (by decide)]
  exact sum_quadOrbit_eq h4 (false, true, false) _ _ _ _ _ _ _ _ (by decide)

private theorem sum_quad_7 {L : ℕ} [NeZero L] (h4 : 4 ≤ L) :
    ∑ t : Site L, embed (patchAt t) (quadOrbit 0 1 3 7) = ∑ t : Site L, embed (patchAt t) (quadOrbit 0 1 4 6) := by
  rw [quadOrbit_swap_left 0 1 4 6]
  exact sum_quadOrbit_eq h4 (false, false, true) _ _ _ _ _ _ _ _ (by decide)

private theorem sum_quad_8 {L : ℕ} [NeZero L] (h4 : 4 ≤ L) :
    ∑ t : Site L, embed (patchAt t) (quadOrbit 0 4 1 6) = ∑ t : Site L, embed (patchAt t) (quadOrbit 0 5 1 3) := by
  rw [quadOrbit_exchange 0 5 1 3 (by decide), quadOrbit_swap_left 1 3 0 5]
  exact sum_quadOrbit_eq h4 (true, false, true) _ _ _ _ _ _ _ _ (by decide)

/-- The exchanges `(S_a · S_b)`, summed over all translates, depend only on the direction `b - a`, and the products of two exchanges cancel in pairs that
are translates of each other. -/
theorem sum_translates_anchor {L : ℕ} [NeZero L] (hL : Even L) (h4 : 4 ≤ L) :
    ∑ t : Site L, embed (fun c : Fin 3 × Fin 3 => (t.1 + (c.1 : ℕ), t.2 + (c.2 : ℕ))) anchor =
      hamiltonian L (73 / 128 + 2842 / 2 ^ 20) := by
  have hfun : ∀ t : Site L, (fun c : Fin 3 × Fin 3 => (t.1 + (c.1 : ℕ), t.2 + (c.2 : ℕ))) = patchAt t := fun _ => rfl
  simp only [hfun, anchor, embed_add, embed_sub, embed_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [sum_pair_1_4 h4, sum_pair_0_1 h4, sum_pair_0_4 h4, sum_pair_1_5 h4, sum_pair_far h4, sum_quad_1 h4, sum_quad_2 h4, sum_quad_3 h4, sum_quad_4 h4, sum_quad_5 h4, sum_quad_6 h4, sum_quad_7 h4, sum_quad_8 h4]
  have hH : hamiltonian L (73 / 128 + 2842 / 2 ^ 20) = (dirSum L (1, 0) + dirSum L (0, 1)) +
      ((73 / 128 + 2842 / 2 ^ 20 : ℝ) : ℂ) • (dirSum L (1, 1) + dirSum L (1, -1)) := by
    simp only [hamiltonian, dirSum, latt, Finset.sum_add_distrib, Int.cast_one, Int.cast_zero, Int.cast_neg]
  rw [hH]
  push_cast
  module

/-- The sum of the exchanges over all diagonal bonds. -/
private noncomputable def diagSum (L : ℕ) [NeZero L] : Op (Site L) :=
  ∑ i : Site L, (exchange i (i + (1, 1)) + exchange i (i + (1, -1)))

private theorem hamiltonian_eq_add_diagSum {L : ℕ} [NeZero L] (g h' : ℝ) :
    hamiltonian L h' = hamiltonian L g + ((h' - g : ℝ) : ℂ) • diagSum L := by
  simp only [hamiltonian, diagSum]
  push_cast
  module

private theorem card_site (L : ℕ) [NeZero L] : (Fintype.card (Site L) : ℝ) = (L : ℝ) ^ 2 := by
  simp [Site, ZMod.card, sq]

private theorem groundMean_ham_self {L : ℕ} [NeZero L] (g : ℝ) :
    groundMean (hamiltonian L g) (hamiltonian L g) = (groundEnergy (hamiltonian L g) : ℂ) := by
  have hH := hamiltonian_isHermitian (L := L) g
  have h := groundMean_mul_shift hH (1 : Op (Site L))
  rw [Matrix.one_mul, groundMean_sub, groundMean_smul, groundMean_one hH, mul_one, sub_eq_zero] at h
  exact h

private theorem groundMean_exchange_dir {L : ℕ} [NeZero L] (g : ℝ) (i d : Site L) :
    groundMean (hamiltonian L g) (exchange i (i + d)) = 3 * groundMean (hamiltonian L g) (spin 2 0 * spin 2 d) := by
  have h : ∀ a : Fin 3, groundMean (hamiltonian L g) (spin a i * spin a (i + d)) = groundMean (hamiltonian L g) (spin 2 0 * spin 2 d) := by
    intro a
    have := groundMean_spin_spin_symm g a 2 (0 : Site L) d i
    rwa [zero_add, add_comm d i] at this
  simp only [exchange, groundMean_sum, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

private theorem groundMean_diagSum {L : ℕ} [NeZero L] (g : ℝ) :
    (groundMean (hamiltonian L g) (diagSum L)).re =
      6 * (L : ℝ) ^ 2 * (groundMean (hamiltonian L g) (spin 0 (0, 0) * spin 0 (1, 1))).re := by
  have h1 : groundMean (hamiltonian L g) (spin 2 0 * spin 2 ((1, -1) : Site L)) =
      groundMean (hamiltonian L g) (spin 2 0 * spin 2 ((1, 1) : Site L)) := spinCorr_neg_snd g ((1, 1) : Site L)
  have h2 : groundMean (hamiltonian L g) (spin 2 0 * spin 2 ((1, 1) : Site L)) =
      groundMean (hamiltonian L g) (spin 0 (0, 0) * spin 0 (1, 1)) := groundMean_axis g 2 0 0 (1, 1)
  simp only [diagSum, groundMean_sum, groundMean_add, groundMean_exchange_dir, h1, h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← card_site L]
  have h3 : ∀ (m : ℕ) (z : ℂ), ((m : ℂ) * (3 * z + 3 * z)).re = 6 * (m : ℝ) * z.re := by
    intro m z
    have : (m : ℂ) * (3 * z + 3 * z) = ((6 * (m : ℝ) : ℝ) : ℂ) * z := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]
  exact h3 _ _

/-- The mean energy of a diagonal bond, in terms of one correlation: there are `2 L²` diagonal bonds and three components. -/
theorem groundEnergy_eq_correlations {L : ℕ} [NeZero L] (h4 : 4 ≤ L) (g h' : ℝ) :
    (groundMean (hamiltonian L g) (hamiltonian L h')).re = groundEnergy (hamiltonian L g) +
      (h' - g) * (6 * (L : ℝ) ^ 2 * (groundMean (hamiltonian L g) (spin 0 (0, 0) * spin 0 (1, 1))).re) := by
  rw [hamiltonian_eq_add_diagSum g h', groundMean_add, groundMean_smul, groundMean_ham_self, Complex.add_re, Complex.ofReal_re,
    Complex.re_ofReal_mul, groundMean_diagSum]

/-- **The comparison.** A lower bound `-a` of the anchor and a ceiling of the energy bound the diagonal correlation from below, uniformly in `g`. -/
theorem diagonal_correlation_lower {a e₀ e₁ p g₁ : ℝ} (hK : (anchor + (a : ℂ) • 1).PosSemidef) (hE : IsEnergyCeiling e₀ e₁)
    (hg₁ : 0 ≤ g₁) (hg₁' : g₁ < 73 / 128 + 2842 / 2 ^ 20) (h0 : 0 < -a - e₀ - p * (73 / 128 + 2842 / 2 ^ 20))
    (h1 : 0 < -a - e₀ - e₁ * g₁ - p * (73 / 128 + 2842 / 2 ^ 20 - g₁)) :
    ∃ c > p / 6, ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L → ∀ g : ℝ, 0 ≤ g → g ≤ g₁ →
      c ≤ (groundMean (hamiltonian L g) (spin 0 (0, 0) * spin 0 (1, 1))).re := by
  set h' : ℝ := 73 / 128 + 2842 / 2 ^ 20 with hh'
  have hh0 : 0 < h' := by rw [hh']; norm_num
  obtain ⟨m, hm, hm0, hm1⟩ : ∃ m > 0, m ≤ -a - e₀ - p * h' ∧ m ≤ -a - e₀ - e₁ * g₁ - p * (h' - g₁) :=
    ⟨min (-a - e₀ - p * h') (-a - e₀ - e₁ * g₁ - p * (h' - g₁)), lt_min h0 h1, min_le_left _ _, min_le_right _ _⟩
  have hlin : ∀ g, 0 ≤ g → g ≤ g₁ → m ≤ -a - e₀ - e₁ * g - p * (h' - g) := by
    intro g hg hgg
    rcases eq_or_lt_of_le hg₁ with h | h
    · have : g = 0 := le_antisymm (hgg.trans h.symm.le) hg
      rw [this]; linarith
    · have h2 : 0 ≤ g₁ - g := by linarith
      have h3 : g₁ * m ≤ g₁ * (-a - e₀ - e₁ * g - p * (h' - g)) := by nlinarith
      exact le_of_mul_le_mul_left h3 h
  have hg1 : 0 < 1 + g₁ := by linarith
  obtain ⟨L₀, hL₀⟩ := hE (m / (2 * (1 + g₁))) (by positivity)
  refine ⟨p / 6 + m / (12 * h'), by have : 0 < m / (12 * h') := by positivity
                                    linarith, max 4 L₀, ?_⟩
  intro L _ hL hLL g hg hgg
  have h4 : 4 ≤ L := (le_max_left _ _).trans hLL
  have hLr : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hE' := hL₀ L ((le_max_right _ _).trans hLL) g hg
  have hH := hamiltonian_isHermitian (L := L) g
  set c₂ := (groundMean (hamiltonian L g) (spin 0 (0, 0) * spin 0 (1, 1))).re with hc₂
  -- the sum of the positive translates
  have hpos : 0 ≤ (groundMean (hamiltonian L g) (∑ t : Site L, embed (patchAt t) (anchor + (a : ℂ) • 1))).re := by
    refine (Complex.nonneg_iff.mp (groundMean_nonneg hH (Matrix.posSemidef_sum _ fun t _ => ?_))).1
    exact embed_posSemidef (patchAt_injective h4 t) hK
  have hsum : ∑ t : Site L, embed (patchAt t) (anchor + (a : ℂ) • 1) = hamiltonian L h' + ((a * (L : ℝ) ^ 2 : ℝ) : ℂ) • 1 := by
    simp only [embed_add, embed_smul, embed_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
    have h5 : ∑ t : Site L, embed (patchAt t) anchor = hamiltonian L h' := sum_translates_anchor hL h4
    rw [h5, ← card_site L]
    push_cast
    module
  rw [hsum, groundMean_add, groundMean_smul, groundMean_one hH, mul_one, Complex.add_re, Complex.ofReal_re,
    groundEnergy_eq_correlations h4 g h'] at hpos
  have hgap : 0 < h' - g := by linarith
  have h6 : 0 ≤ (e₀ + e₁ * g + m / (2 * (1 + g₁)) * (1 + g) + a + (h' - g) * (6 * c₂)) * (L : ℝ) ^ 2 := by
    calc (0 : ℝ) ≤ _ := hpos
      _ ≤ (e₀ + e₁ * g + m / (2 * (1 + g₁)) * (1 + g)) * (L : ℝ) ^ 2 + (h' - g) * (6 * (L : ℝ) ^ 2 * c₂) + a * (L : ℝ) ^ 2 := by
        linarith
      _ = _ := by ring
  have h7 : 0 ≤ e₀ + e₁ * g + m / (2 * (1 + g₁)) * (1 + g) + a + (h' - g) * (6 * c₂) := nonneg_of_mul_nonneg_left h6 hLr
  have h8 : m / (2 * (1 + g₁)) * (1 + g) ≤ m / 2 := by
    calc m / (2 * (1 + g₁)) * (1 + g) ≤ m / (2 * (1 + g₁)) * (1 + g₁) := by gcongr
      _ = m / 2 := by field_simp
  have h9 := hlin g hg hgg
  have h10 : m / (12 * h') * (6 * (h' - g)) ≤ m / 2 := by
    calc m / (12 * h') * (6 * (h' - g)) ≤ m / (12 * h') * (6 * h') := by gcongr; linarith
      _ = m / 2 := by field_simp; norm_num
  have h11 : (p / 6 + m / (12 * h')) * (6 * (h' - g)) ≤ c₂ * (6 * (h' - g)) := by
    have : (p / 6 + m / (12 * h')) * (6 * (h' - g)) = p * (h' - g) + m / (12 * h') * (6 * (h' - g)) := by ring
    rw [this]
    have h12 : c₂ * (6 * (h' - g)) = (h' - g) * (6 * c₂) := by ring
    rw [h12]
    generalize m / (2 * (1 + g₁)) * (1 + g) = A at h7 h8
    generalize m / (12 * h') * (6 * (h' - g)) = B at h10 ⊢
    generalize (h' - g) * (6 * c₂) = C at h7 ⊢
    generalize p * (h' - g) = D at h9 ⊢
    linarith
  exact le_of_mul_le_mul_right h11 (by linarith)

/-- The energy defect: `δ_L(g) ≤ g (1/2 - 6 c)` if the diagonal correlation is at least `c`, because each `S_i · S_j ≤ 1/4`. -/
theorem energyDefect_le {L : ℕ} [NeZero L] (h4 : 4 ≤ L) {g c : ℝ} (hg : 0 ≤ g)
    (hc : c ≤ (groundMean (hamiltonian L g) (spin 0 (0, 0) * spin 0 (1, 1))).re) :
    energyDefect (groundState L g) ≤ g * (1 / 2 - 6 * c) := by
  haveI : Fact (1 < L) := ⟨by omega⟩
  have hLr : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hH0 := hamiltonian_isHermitian (L := L) 0
  have hH := hamiltonian_isHermitian (L := L) g
  -- the energy of the ground state of `g = 0` in the Hamiltonian with `g`
  have h1 : groundEnergy (hamiltonian L g) ≤ groundEnergy (hamiltonian L 0) + g * ((L : ℝ) ^ 2 / 2) := by
    have hp := (Complex.nonneg_iff.mp (groundMean_nonneg hH0 (sub_groundEnergy_posSemidef hH))).1
    rw [groundMean_sub, groundMean_smul, groundMean_one hH0, mul_one, hamiltonian_eq_add_diagSum 0 g, groundMean_add, groundMean_smul,
      groundMean_ham_self, ← hamiltonian_eq_add_diagSum 0 g, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re,
      Complex.re_ofReal_mul, sub_zero] at hp
    have hV : (groundMean (hamiltonian L 0) (diagSum L)).re ≤ (L : ℝ) ^ 2 / 2 := by
      have hne : ∀ (i : Site L) (y : ZMod L), i ≠ i + (1, y) := by
        intro i y h
        have := congrArg Prod.fst h
        simp at this
      have hb : ∀ i : Site L, (groundMean (hamiltonian L 0) (exchange i (i + (1, 1)) + exchange i (i + (1, -1)))).re ≤ 1 / 2 := by
        intro i
        rw [groundMean_add, Complex.add_re]
        have := groundMean_exchange_le 0 (hne i 1)
        have := groundMean_exchange_le 0 (hne i (-1))
        linarith
      rw [diagSum, groundMean_sum, Complex.re_sum]
      calc _ ≤ ∑ _i : Site L, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => hb i
        _ = (L : ℝ) ^ 2 / 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_site]; ring
    have := mul_le_mul_of_nonneg_left hV hg
    linarith
  -- the energy of the ground state of `g` in the Hamiltonian with `g = 0`
  have h2 : (groundState L g * hamiltonian L 0).trace.re = groundEnergy (hamiltonian L g) -
      g * (6 * (L : ℝ) ^ 2 * (groundMean (hamiltonian L g) (spin 0 (0, 0) * spin 0 (1, 1))).re) := by
    have h3 := groundEnergy_eq_correlations (L := L) h4 g 0
    have h4' : (groundState L g * hamiltonian L 0).trace = groundMean (hamiltonian L g) (hamiltonian L 0) := by
      rw [groundState, groundMean, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [h4', h3]
    ring
  rw [energyDefect, h2, div_le_iff₀ hLr]
  have h5 := mul_le_mul_of_nonneg_left hc (mul_nonneg hg (by positivity : (0 : ℝ) ≤ 6 * (L : ℝ) ^ 2))
  nlinarith

/-- Theorem 1.3 (3), from the bound of the anchor. -/
theorem diagonal_ferromagnetism_of_anchor (hK : (anchor + (0.531764 : ℂ) • 1).PosSemidef) (h512 : NarrowStrip) (h3072 : RotatedStrip) :
    (∃ c > (1 / 1500 : ℝ), ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L → ∀ g : ℝ, 0 ≤ g → g ≤ 1 / 3 →
      c ≤ (groundMean (hamiltonian L g) (spin 0 (0, 0) * spin 0 (1, 1))).re) ∧
    (∃ c > (1 / 30 : ℝ), ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L → ∀ g : ℝ, 0 ≤ g → g ≤ 0.1045 →
      c ≤ (groundMean (hamiltonian L g) (spin 0 (0, 0) * spin 0 (1, 1))).re) ∧
    (∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L → ∀ g : ℝ, 0 ≤ g → g ≤ 0.10 →
      energyDefect (groundState L g) ≤ 0.2981 * g) := by
  have hK' : (anchor + ((0.531764 : ℝ) : ℂ) • 1).PosSemidef := by
    have : ((0.531764 : ℝ) : ℂ) = (0.531764 : ℂ) := by push_cast; rfl
    rwa [this]
  have hN := theorem_energy_ceilings_proof.2.2 h512
  have hR := theorem_energy_ceilings_proof.1 h3072
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c, hc, L₀, h⟩ := diagonal_correlation_lower (p := 1 / 250) (g₁ := 1 / 3) hK' hN (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    exact ⟨c, by linarith, L₀, h⟩
  · obtain ⟨c, hc, L₀, h⟩ := diagonal_correlation_lower (p := 1 / 5) (g₁ := 0.1045) hK' hR (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    exact ⟨c, by linarith, L₀, h⟩
  · obtain ⟨c, hc, L₀, h⟩ := diagonal_correlation_lower (p := 0.2019) (g₁ := 0.10) hK' hR (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    refine ⟨max 4 L₀, fun L _ hL hLL g hg hgg => ?_⟩
    have h1 := energyDefect_le ((le_max_left _ _).trans hLL) hg (h L hL ((le_max_right _ _).trans hLL) g hg hgg)
    refine h1.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) hg

end J1J2NeelLRO
