-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Spin.Embed

/-!
# Operators on the box, placed on a large torus
-/

public section

open Matrix Finset Complex
open scoped ComplexConjugate ComplexOrder

namespace J1J2NeelLRO

variable {L : ℕ} [NeZero L] {g : ℝ}

/-- Reduction modulo `L ≥ 42` is injective on the coordinate interval of the box. -/
private theorem box_coordinate_intCast_injective (h42 : 42 ≤ L) {a b : ℤ}
    (ha : -20 ≤ a ∧ a ≤ 21) (hb : -20 ≤ b ∧ b ≤ 21)
    (hab : (a : ZMod L) = (b : ZMod L)) : a = b := by
  let m : ℕ := Int.toNat (a + 20)
  let n : ℕ := Int.toNat (b + 20)
  have hm : (m : ℤ) = a + 20 := by
    dsimp [m]
    omega
  have hn : (n : ℤ) = b + 20 := by
    dsimp [n]
    omega
  have hmL : m < L := by omega
  have hnL : n < L := by omega
  have hab' : (m : ZMod L) = (n : ZMod L) := by
    calc
      (m : ZMod L) = ((a + 20 : ℤ) : ZMod L) := by
        rw [← hm]
        simp
      _ = ((b + 20 : ℤ) : ZMod L) := by
        push_cast
        rw [hab]
      _ = (n : ZMod L) := by
        rw [← hn]
        simp
  have hmn : m = n := by
    have hv := congrArg (fun z : ZMod L => z.val) hab'
    simpa only [ZMod.val_natCast_of_lt hmL, ZMod.val_natCast_of_lt hnL] using hv
  omega

/-- The box has `42` sites in each direction, so it fits into the torus for `L ≥ 42`. -/
theorem shift_box_injective (h42 : 42 ≤ L) (t : Site L) : Function.Injective (fun c : Box => shift t c) := by
  intro c d hcd
  apply Subtype.ext
  have hc := c.2
  have hd := d.2
  simp only [Finset.mem_Icc, Prod.le_def] at hc hd
  have hx : (c.1.1 : ZMod L) = (d.1.1 : ZMod L) := by
    have h := congrArg (fun i : Site L => i.1) hcd
    change t.1 + (c.1.1 : ZMod L) = t.1 + (d.1.1 : ZMod L) at h
    exact add_left_cancel h
  have hy : (c.1.2 : ZMod L) = (d.1.2 : ZMod L) := by
    have h := congrArg (fun i : Site L => i.2) hcd
    change t.2 + (c.1.2 : ZMod L) = t.2 + (d.1.2 : ZMod L) at h
    exact add_left_cancel h
  apply Prod.ext
  · exact box_coordinate_intCast_injective h42
      ⟨hc.1.1, hc.2.1⟩ ⟨hd.1.1, hd.2.1⟩ hx
  · exact box_coordinate_intCast_injective h42
      ⟨hc.1.2, hc.2.2⟩ ⟨hd.1.2, hd.2.2⟩ hy

theorem place_box_mul (h42 : 42 ≤ L) (A B : Op Box) : place (A * B) (0 : Site L) = place A 0 * place B 0 := by
  simpa only [place_eq_embed] using
    (embed_mul (shift_box_injective h42 (0 : Site L)) A B).symm

theorem place_box_one : place (1 : Op Box) (0 : Site L) = 1 := by
  simpa only [place_eq_embed] using
    (embed_one (fun c : Box => shift (0 : Site L) c))

theorem place_box_add (A B : Op Box) : place (A + B) (0 : Site L) = place A 0 + place B 0 := by
  simpa only [place_eq_embed] using
    (embed_add (fun c : Box => shift (0 : Site L) c) A B)

theorem place_box_smul (z : ℂ) (A : Op Box) : place (z • A) (0 : Site L) = z • place A 0 := by
  simpa only [place_eq_embed] using
    (embed_smul (fun c : Box => shift (0 : Site L) c) z A)

theorem place_box_conjTranspose (A : Op Box) : place Aᴴ (0 : Site L) = (place A 0)ᴴ := by
  simpa only [place_eq_embed] using
    (embed_conjTranspose (fun c : Box => shift (0 : Site L) c) A).symm

theorem place_box_transpose (A : Op Box) : place Aᵀ (0 : Site L) = (place A 0)ᵀ := by
  simpa only [place_eq_embed] using
    (embed_transpose (fun c : Box => shift (0 : Site L) c) A).symm

theorem place_boxExchange (h42 : 42 ≤ L) {c d : ℤ × ℤ} (hc : c ∈ Box) (hd : d ∈ Box) :
    place (boxExchange c d) (0 : Site L) = exchange (shift 0 c) (shift 0 d) := by
  rw [boxExchange, dif_pos ⟨hc, hd⟩, place_eq_embed]
  exact embed_exchange (shift_box_injective h42 (0 : Site L)) ⟨c, hc⟩ ⟨d, hd⟩

theorem place_boxSpin (h42 : 42 ≤ L) {l : ℕ × ℕ} (h : l.1 ≤ 20 ∧ l.2 ≤ 20) :
    place (boxSpin l) (0 : Site L) = spin 2 ((l.1 : ZMod L), (l.2 : ZMod L)) := by
  have hl : ((l.1 : ℤ), (l.2 : ℤ)) ∈ Box := by
    simp only [Finset.mem_Icc, Prod.le_def]
    omega
  rw [boxSpin, dif_pos hl, place_eq_embed]
  simpa [shift] using
    (embed_spin (shift_box_injective h42 (0 : Site L)) (2 : Fin 3)
      (⟨((l.1 : ℤ), (l.2 : ℤ)), hl⟩ : Box))

/-- The sites of the box between `p` and `q`. -/
def boxPart (p q : ℤ × ℤ) : Set Box := {c | c.1 ∈ Finset.Icc p q}

instance (p q : ℤ × ℤ) : DecidablePred (· ∈ boxPart p q) := fun c => inferInstanceAs (Decidable (c.1 ∈ Finset.Icc p q))

section Support

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {S T : Set V} [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)]

/-- An embedded operator is supported on any set containing the image of its sites. -/
private theorem supportedOn_embed_into (φ : W → V) (hφ : Function.Injective φ)
    (hS : ∀ w, φ w ∈ S) (b : Op W) : SupportedOn S (embed φ b) := by
  let ψ : W → S := fun w => ⟨φ w, hS w⟩
  have hψ : Function.Injective ψ := by
    intro w w' h
    apply hφ
    exact congrArg Subtype.val h
  refine ⟨embed ψ b, ?_⟩
  rw [extend_eq_embed, embed_embed Subtype.val_injective hψ]
  rfl

/-- Enlarging the set of sites preserves support. -/
private theorem supportedOn_mono_local (hST : S ⊆ T) {X : Op V}
    (hX : SupportedOn S X) : SupportedOn T X := by
  rcases hX with ⟨b, rfl⟩
  rw [extend_eq_embed]
  exact supportedOn_embed_into Subtype.val Subtype.val_injective
    (fun s => hST s.property) b

private theorem supportedOn_zero_local : SupportedOn S (0 : Op V) := by
  refine ⟨0, ?_⟩
  ext x y
  simp [extend]

private theorem supportedOn_add_local {X Y : Op V}
    (hX : SupportedOn S X) (hY : SupportedOn S Y) : SupportedOn S (X + Y) := by
  rcases hX with ⟨x, rfl⟩
  rcases hY with ⟨y, rfl⟩
  refine ⟨x + y, ?_⟩
  simp only [extend_eq_embed, embed_add]

private theorem supportedOn_sub_local {X Y : Op V}
    (hX : SupportedOn S X) (hY : SupportedOn S Y) : SupportedOn S (X - Y) := by
  rcases hX with ⟨x, rfl⟩
  rcases hY with ⟨y, rfl⟩
  refine ⟨x - y, ?_⟩
  simp only [extend_eq_embed, embed_sub]

private theorem supportedOn_smul_local (z : ℂ) {X : Op V}
    (hX : SupportedOn S X) : SupportedOn S (z • X) := by
  rcases hX with ⟨x, rfl⟩
  refine ⟨z • x, ?_⟩
  simp only [extend_eq_embed, embed_smul]

private theorem supportedOn_mul_local {X Y : Op V}
    (hX : SupportedOn S X) (hY : SupportedOn S Y) : SupportedOn S (X * Y) := by
  rcases hX with ⟨x, rfl⟩
  rcases hY with ⟨y, rfl⟩
  exact ⟨x * y, extend_mul S x y⟩

/-- Finite sums of operators with a common support have that support. -/
private theorem supportedOn_sum_local {ι : Type*} (s : Finset ι) (X : ι → Op V)
    (hX : ∀ i ∈ s, SupportedOn S (X i)) : SupportedOn S (∑ i ∈ s, X i) := by
  classical
  revert hX
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simpa only [Finset.sum_empty] using (supportedOn_zero_local (S := S))
  | @insert i s hi ih =>
      intro hX
      rw [Finset.sum_insert hi]
      exact supportedOn_add_local
        (hX i (Finset.mem_insert_self i s))
        (ih (fun j hj => hX j (Finset.mem_insert_of_mem hj)))

private theorem supportedOn_exchange_local {i j : V} (hi : i ∈ S) (hj : j ∈ S) :
    SupportedOn S (exchange i j) := by
  unfold exchange
  exact supportedOn_sum_local Finset.univ _ (fun a _ =>
    supportedOn_mul_local (spin_supportedOn hi a) (spin_supportedOn hj a))

/-- A bond disjoint from the support commutes with the operator. -/
private theorem supportedOn_commute_exchange_local {X : Op V}
    (hX : SupportedOn S X) {i j : V} (hi : i ∉ S) (hj : j ∉ S) :
    exchange i j * X = X * exchange i j := by
  unfold exchange
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  calc
    (spin a i * spin a j) * X = spin a i * (X * spin a j) := by
      rw [mul_assoc, ← hX.commute_spin hj a]
    _ = (X * spin a i) * spin a j := by
      rw [← mul_assoc, ← hX.commute_spin hi a]
    _ = X * (spin a i * spin a j) := mul_assoc _ _ _

end Support

private theorem place_box_sub_local (A B : Op Box) :
    place (A - B) (0 : Site L) = place A 0 - place B 0 := by
  simpa only [place_eq_embed] using
    (embed_sub (fun c : Box => shift (0 : Site L) c) A B)

/-- Reduction to the torus respects addition of lattice coordinates. -/
private theorem shift_zero_add (c e : ℤ × ℤ) :
    shift (0 : Site L) (c + e) = shift 0 c + shift 0 e := by
  ext <;> simp [shift, Int.cast_add]

/-- A one-step displacement of an inner site remains in the box. -/
private theorem box_inner_add_mem {c : Box}
    (hc : c.1 ∈ Finset.Icc (-19, -19) (20, 20)) (e : ℤ × ℤ)
    (he : (-1 ≤ e.1 ∧ e.1 ≤ 1) ∧ (-1 ≤ e.2 ∧ e.2 ≤ 1)) :
    c.1 + e ∈ Box := by
  simp only [Finset.mem_Icc, Prod.le_def] at hc ⊢
  change
    ((-20 : ℤ) ≤ c.1.1 + e.1 ∧ (-20 : ℤ) ≤ c.1.2 + e.2) ∧
      (c.1.1 + e.1 ≤ 21 ∧ c.1.2 + e.2 ≤ 21)
  omega

/-- The predecessor of an inner site in a bond direction remains in the box. -/
private theorem box_inner_sub_mem {c : Box}
    (hc : c.1 ∈ Finset.Icc (-19, -19) (20, 20)) (e : ℤ × ℤ)
    (he : (-1 ≤ e.1 ∧ e.1 ≤ 1) ∧ (-1 ≤ e.2 ∧ e.2 ≤ 1)) :
    c.1 - e ∈ Box := by
  simp only [Finset.mem_Icc, Prod.le_def] at hc ⊢
  change
    ((-20 : ℤ) ≤ c.1.1 - e.1 ∧ (-20 : ℤ) ≤ c.1.2 - e.2) ∧
      (c.1.1 - e.1 ≤ 21 ∧ c.1.2 - e.2 ≤ 21)
  omega

/-- A torus bond from the box to an inner site is the corresponding lattice bond. -/
private theorem shift_box_inner_endpoint_eq (h42 : 42 ≤ L) {c d : Box}
    (hd : d.1 ∈ Finset.Icc (-19, -19) (20, 20)) (e : ℤ × ℤ)
    (he : (-1 ≤ e.1 ∧ e.1 ≤ 1) ∧ (-1 ≤ e.2 ∧ e.2 ≤ 1))
    (hcd : shift (0 : Site L) c + shift 0 e = shift 0 d) :
    c.1 + e = d.1 := by
  let b : Box := ⟨d.1 - e, box_inner_sub_mem hd e he⟩
  have hb : shift (0 : Site L) b + shift 0 e = shift 0 d := by
    change shift (0 : Site L) (d.1 - e) + shift 0 e = shift 0 d.1
    rw [← shift_zero_add, sub_add_cancel]
  have hcb : c = b :=
    shift_box_injective h42 (0 : Site L) (add_right_cancel (hcd.trans hb.symm))
  have hv : c.1 = d.1 - e := congrArg Subtype.val hcb
  rw [hv, sub_add_cancel]

/-- Directional bond commutators agree after placement of an inner-supported operator. -/
private theorem commutator_place_direction (h42 : 42 ≤ L) {O : Op Box}
    (hO : SupportedOn {c : Box | c.1 ∈ Finset.Icc (-19, -19) (20, 20)} O)
    (e : ℤ × ℤ)
    (he : (-1 ≤ e.1 ∧ e.1 ≤ 1) ∧ (-1 ≤ e.2 ∧ e.2 ≤ 1)) :
    (∑ i : Site L,
      (exchange i (i + shift (0 : Site L) e) * place O 0 -
        place O 0 * exchange i (i + shift (0 : Site L) e))) =
      place (∑ c ∈ Box,
        (boxExchange c (c + e) * O - O * boxExchange c (c + e))) 0 := by
  classical
  let φ : Box → Site L := fun c => shift 0 c
  have hφ : Function.Injective φ := shift_box_injective h42 (0 : Site L)
  let T : Set (Site L) :=
    {i | ∃ c : Box, c.1 ∈ Finset.Icc (-19, -19) (20, 20) ∧ φ c = i}
  have hP : SupportedOn T (place O (0 : Site L)) := by
    rcases hO with ⟨b, rfl⟩
    rw [place_eq_embed, extend_eq_embed,
      embed_embed (shift_box_injective h42 (0 : Site L)) Subtype.val_injective]
    exact supportedOn_embed_into (S := T) _
      ((shift_box_injective h42 (0 : Site L)).comp Subtype.val_injective)
      (fun c => ⟨c.1, c.2, rfl⟩) b
  let F : Site L → Op (Site L) := fun i =>
    exchange i (i + shift (0 : Site L) e) * place O 0 -
      place O 0 * exchange i (i + shift (0 : Site L) e)
  let G : (ℤ × ℤ) → Op Box := fun c =>
    boxExchange c (c + e) * O - O * boxExchange c (c + e)
  have hzero (i : Site L) (hi : i ∉ Finset.univ.image φ) : F i = 0 := by
    have hiT : i ∉ T := by
      rintro ⟨c, hc, hci⟩
      exact hi (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, hci⟩)
    have hjT : i + shift (0 : Site L) e ∉ T := by
      rintro ⟨d, hd, hdi⟩
      let c : Box := ⟨d.1 - e, box_inner_sub_mem hd e he⟩
      have hce : φ c + shift (0 : Site L) e = φ d := by
        change shift (0 : Site L) (d.1 - e) + shift 0 e = shift 0 d.1
        rw [← shift_zero_add, sub_add_cancel]
      have hci : φ c = i := add_right_cancel (hce.trans hdi)
      exact hi (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, hci⟩)
    dsimp only [F]
    rw [supportedOn_commute_exchange_local hP hiT hjT, sub_self]
  have hpoint (c : Box) : F (φ c) = place (G c.1) (0 : Site L) := by
    by_cases hd : c.1 + e ∈ Box
    · dsimp only [F, G, φ]
      rw [place_box_sub_local, place_box_mul h42, place_box_mul h42,
        place_boxExchange h42 c.property hd, shift_zero_add]
    · have hcT : φ c ∉ T := by
        rintro ⟨d, hd', hdc⟩
        have hdc' : d = c := hφ hdc
        have hc : c.1 ∈ Finset.Icc (-19, -19) (20, 20) := by
          simpa only [hdc'] using hd'
        exact hd (box_inner_add_mem hc e he)
      have hcET : φ c + shift (0 : Site L) e ∉ T := by
        rintro ⟨d, hd', hdc⟩
        have hval : c.1 + e = d.1 :=
          shift_box_inner_endpoint_eq h42 hd' e he hdc.symm
        apply hd
        rw [hval]
        exact d.property
      have hF : F (φ c) = 0 := by
        dsimp only [F]
        rw [supportedOn_commute_exchange_local hP hcT hcET, sub_self]
      have hG : G c.1 = 0 := by
        have hnot : ¬(c.1 ∈ Box ∧ c.1 + e ∈ Box) := fun h => hd h.2
        simp only [G, boxExchange, dif_neg hnot, zero_mul, mul_zero, sub_self]
      rw [hF, hG]
      ext x y
      simp [place]
  change (∑ i : Site L, F i) = place (∑ c ∈ Box, G c) (0 : Site L)
  calc
    (∑ i : Site L, F i) = ∑ i ∈ Finset.univ.image φ, F i := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _)
        (fun i _ hi => hzero i hi)
    _ = ∑ c : Box, F (φ c) := by
      exact Finset.sum_image (fun a _ b _ hab => hφ hab)
    _ = ∑ c : Box, place (G c.1) (0 : Site L) := by
      exact Finset.sum_congr rfl (fun c _ => hpoint c)
    _ = ∑ c ∈ Box, place (G c) (0 : Site L) := by
      simpa only [Finset.attach_eq_univ] using
        (Finset.sum_attach Box
          (fun c : ℤ × ℤ => place (G c) (0 : Site L)))
    _ = place (∑ c ∈ Box, G c) (0 : Site L) := by
      simpa only [place_eq_embed] using
        (embed_sum (fun c : Box => shift (0 : Site L) c) Box G).symm

/-- **Commutators in the box are commutators on the torus.** For an operator on the inner sites every bond that does not commute with it
lies in the box, and the bonds of the torus at these sites are exactly the images of the bonds of the box. -/
theorem commutator_place (h42 : 42 ≤ L) (g : ℝ) {O : Op Box}
    (hO : SupportedOn {c : Box | c.1 ∈ Finset.Icc (-19, -19) (20, 20)} O) :
    hamiltonian L g * place O 0 - place O 0 * hamiltonian L g = place (boxAd g O) 0 := by
  let F : (ℤ × ℤ) → Op (Site L) := fun e =>
    ∑ i : Site L,
      (exchange i (i + shift (0 : Site L) e) * place O 0 -
        place O 0 * exchange i (i + shift (0 : Site L) e))
  let K : (ℤ × ℤ) → Op Box := fun e =>
    ∑ c ∈ Box, (boxExchange c (c + e) * O - O * boxExchange c (c + e))
  have hdir (e : ℤ × ℤ)
      (he : (-1 ≤ e.1 ∧ e.1 ≤ 1) ∧ (-1 ≤ e.2 ∧ e.2 ≤ 1)) :
      F e = place (K e) (0 : Site L) := by
    exact commutator_place_direction h42 hO e he
  have ht :
      hamiltonian L g * place O 0 - place O 0 * hamiltonian L g =
        F (1, 0) + F (0, 1) + (g : ℂ) • (F (1, 1) + F (1, -1)) := by
    have h10 : shift (0 : Site L) (1, 0) = (1, 0) := by simp [shift]
    have h01 : shift (0 : Site L) (0, 1) = (0, 1) := by simp [shift]
    have h11 : shift (0 : Site L) (1, 1) = (1, 1) := by simp [shift]
    have h1n : shift (0 : Site L) (1, -1) = (1, -1) := by simp [shift]
    simp only [F, h10, h01, h11, h1n, hamiltonian, add_mul, mul_add,
      Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add, smul_sub]
    abel
  have hb :
      boxAd g O =
        K (1, 0) + K (0, 1) + (g : ℂ) • (K (1, 1) + K (1, -1)) := by
    simp only [K, boxAd, boxHamiltonian, add_mul, mul_add,
      Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add, smul_sub]
    abel
  rw [ht, hb]
  simp only [place_box_add, place_box_smul,
    hdir (1, 0) (by norm_num), hdir (0, 1) (by norm_num),
    hdir (1, 1) (by norm_num), hdir (1, -1) (by norm_num)]

/-- A bond meeting a rectangle has both ends in its one-step enlargement. -/
private theorem boxPart_pair_mem_enlarged {p q : ℤ × ℤ} {c d : Box}
    (hnear :
      (-1 ≤ d.1.1 - c.1.1 ∧ d.1.1 - c.1.1 ≤ 1) ∧
      (-1 ≤ d.1.2 - c.1.2 ∧ d.1.2 - c.1.2 ≤ 1))
    (hmem : c ∈ boxPart p q ∨ d ∈ boxPart p q) :
    c ∈ boxPart (p - (1, 1)) (q + (1, 1)) ∧
      d ∈ boxPart (p - (1, 1)) (q + (1, 1)) := by
  simp only [boxPart, Set.mem_setOf_eq, Finset.mem_Icc, Prod.le_def] at hmem ⊢
  change
    ((p.1 - 1 ≤ c.1.1 ∧ p.2 - 1 ≤ c.1.2) ∧
      (c.1.1 ≤ q.1 + 1 ∧ c.1.2 ≤ q.2 + 1)) ∧
    ((p.1 - 1 ≤ d.1.1 ∧ p.2 - 1 ≤ d.1.2) ∧
      (d.1.1 ≤ q.1 + 1 ∧ d.1.2 ≤ q.2 + 1))
  rcases hmem with hmem | hmem <;> omega

private theorem boxPart_subset_enlarged (p q : ℤ × ℤ) :
    boxPart p q ⊆ boxPart (p - (1, 1)) (q + (1, 1)) := by
  intro c hc
  exact (boxPart_pair_mem_enlarged (c := c) (d := c) (by omega) (Or.inl hc)).1

/-- Each bond commutator is supported in the one-step enlargement. -/
private theorem boxExchange_commutator_supportedOn {p q : ℤ × ℤ} {A : Op Box}
    (hA : SupportedOn (boxPart p q) A) (c e : ℤ × ℤ)
    (he : (-1 ≤ e.1 ∧ e.1 ≤ 1) ∧ (-1 ≤ e.2 ∧ e.2 ≤ 1)) :
    SupportedOn (boxPart (p - (1, 1)) (q + (1, 1)))
      (boxExchange c (c + e) * A - A * boxExchange c (c + e)) := by
  have hAT := supportedOn_mono_local (boxPart_subset_enlarged p q) hA
  unfold boxExchange
  split_ifs with hcd
  · let i : Box := ⟨c, hcd.1⟩
    let j : Box := ⟨c + e, hcd.2⟩
    change SupportedOn (boxPart (p - (1, 1)) (q + (1, 1)))
      (exchange i j * A - A * exchange i j)
    by_cases hm : i ∈ boxPart p q ∨ j ∈ boxPart p q
    · have hnear :
          (-1 ≤ j.1.1 - i.1.1 ∧ j.1.1 - i.1.1 ≤ 1) ∧
          (-1 ≤ j.1.2 - i.1.2 ∧ j.1.2 - i.1.2 ≤ 1) := by
        change
          (-1 ≤ c.1 + e.1 - c.1 ∧ c.1 + e.1 - c.1 ≤ 1) ∧
          (-1 ≤ c.2 + e.2 - c.2 ∧ c.2 + e.2 - c.2 ≤ 1)
        omega
      have hij := boxPart_pair_mem_enlarged hnear hm
      have hE := supportedOn_exchange_local hij.1 hij.2
      exact supportedOn_sub_local
        (supportedOn_mul_local hE hAT) (supportedOn_mul_local hAT hE)
    · have hi : i ∉ boxPart p q := fun hi => hm (Or.inl hi)
      have hj : j ∉ boxPart p q := fun hj => hm (Or.inr hj)
      rw [supportedOn_commute_exchange_local hA hi hj, sub_self]
      exact supportedOn_zero_local
  · simp only [zero_mul, mul_zero, sub_self]
    exact supportedOn_zero_local

/-- A commutator with the Hamiltonian of the box is supported one step farther. -/
theorem boxAd_supportedOn (g : ℝ) {p q : ℤ × ℤ} {A : Op Box} (hA : SupportedOn (boxPart p q) A) :
    SupportedOn (boxPart (p - (1, 1)) (q + (1, 1))) (boxAd g A) := by
  let K : (ℤ × ℤ) → Op Box := fun e =>
    ∑ c ∈ Box, (boxExchange c (c + e) * A - A * boxExchange c (c + e))
  have hK (e : ℤ × ℤ)
      (he : (-1 ≤ e.1 ∧ e.1 ≤ 1) ∧ (-1 ≤ e.2 ∧ e.2 ≤ 1)) :
      SupportedOn (boxPart (p - (1, 1)) (q + (1, 1))) (K e) := by
    exact supportedOn_sum_local Box _ (fun c _ =>
      boxExchange_commutator_supportedOn hA c e he)
  have hid :
      boxAd g A =
        K (1, 0) + K (0, 1) + (g : ℂ) • (K (1, 1) + K (1, -1)) := by
    simp only [K, boxAd, boxHamiltonian, add_mul, mul_add,
      Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add, smul_sub]
    abel
  rw [hid]
  exact supportedOn_add_local
    (supportedOn_add_local (hK (1, 0) (by norm_num)) (hK (0, 1) (by norm_num)))
    (supportedOn_smul_local (g : ℂ)
      (supportedOn_add_local (hK (1, 1) (by norm_num)) (hK (1, -1) (by norm_num))))

/-- After `k` commutators a spin is supported in the rectangle of radius `k`. -/
private theorem boxSpin_iterate_supportedOn (g : ℝ) {l : ℕ × ℕ}
    (hl : l.1 ≤ 20 ∧ l.2 ≤ 20) (k : ℕ) :
    SupportedOn
      (boxPart
        ((l.1 : ℤ) - (k : ℤ), (l.2 : ℤ) - (k : ℤ))
        ((l.1 : ℤ) + (k : ℤ), (l.2 : ℤ) + (k : ℤ)))
      ((boxAd g)^[k] (boxSpin l)) := by
  have hlbox : ((l.1 : ℤ), (l.2 : ℤ)) ∈ Box := by
    simp only [Finset.mem_Icc, Prod.le_def]
    omega
  induction k with
  | zero =>
      rw [Function.iterate_zero_apply, boxSpin, dif_pos hlbox]
      apply spin_supportedOn
      simp [boxPart]
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hp :
          ((l.1 : ℤ) - (k : ℤ), (l.2 : ℤ) - (k : ℤ)) - (1, 1) =
            ((l.1 : ℤ) - ((k + 1 : ℕ) : ℤ),
              (l.2 : ℤ) - ((k + 1 : ℕ) : ℤ)) := by
        ext <;> simp <;> ring
      have hq :
          ((l.1 : ℤ) + (k : ℤ), (l.2 : ℤ) + (k : ℤ)) + (1, 1) =
            ((l.1 : ℤ) + ((k + 1 : ℕ) : ℤ),
              (l.2 : ℤ) + ((k + 1 : ℕ) : ℤ)) := by
        ext <;> simp <;> ring
      simpa only [hp, hq] using (boxAd_supportedOn g ih)

/-- The iterated commutators of a spin. -/
theorem commutator_iterate_boxSpin (h42 : 42 ≤ L) (g : ℝ) {l : ℕ × ℕ} {k : ℕ} (hk : k ≤ 20) (hl : l.1 + k ≤ 20 ∧ l.2 + k ≤ 20) :
    (fun X => hamiltonian L g * X - X * hamiltonian L g)^[k] (spin 2 ((l.1 : ZMod L), (l.2 : ZMod L))) =
      place ((boxAd g)^[k] (boxSpin l)) 0 := by
  revert hk hl
  induction k with
  | zero =>
      intro hk hl
      simpa only [Function.iterate_zero_apply] using
        (place_boxSpin h42 (l := l) ⟨by omega, by omega⟩).symm
  | succ k ih =>
      intro hk hl
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [ih (by omega) ⟨by omega, by omega⟩]
      apply commutator_place h42 g
      apply supportedOn_mono_local
        (S := boxPart
          ((l.1 : ℤ) - (k : ℤ), (l.2 : ℤ) - (k : ℤ))
          ((l.1 : ℤ) + (k : ℤ), (l.2 : ℤ) + (k : ℤ)))
      · intro c hc
        change c.1 ∈ Finset.Icc
          ((l.1 : ℤ) - (k : ℤ), (l.2 : ℤ) - (k : ℤ))
          ((l.1 : ℤ) + (k : ℤ), (l.2 : ℤ) + (k : ℤ)) at hc
        change c.1 ∈ Finset.Icc (-19, -19) (20, 20)
        simp only [Finset.mem_Icc, Prod.le_def] at hc ⊢
        omega
      · exact boxSpin_iterate_supportedOn g ⟨by omega, by omega⟩ k

/-- The mirror of the box is the mirror between the columns `0` and `1` of the torus. -/
theorem place_boxReflection (hL : Even L) (h42 : 42 ≤ L) (B : Op Box) :
    place (boxReflection B) 0 = timeReflection false (-((L / 2 : ℕ) : ZMod L)) (place B 0) := by
  classical
  let φ : Box → Site L := fun c => shift 0 c
  let θ : Site L → Site L := mirror false (-((L / 2 : ℕ) : ZMod L))
  have hφ : Function.Injective φ := shift_box_injective h42 (0 : Site L)
  have hhalf : 2 * (L / 2) = L := by
    obtain ⟨k, hk⟩ := hL
    omega
  have hhalf_cast : (2 : ZMod L) * ((L / 2 : ℕ) : ZMod L) = 0 := by
    have h := congrArg (fun k : ℕ => (k : ZMod L)) hhalf
    simpa using h
  have hθφ (c : Box) : θ (φ c) = φ (boxMirror c) := by
    ext <;> simp [θ, φ, mirror, shift, boxMirror, mul_neg, hhalf_cast]
  have hθθ (i : Site L) : θ (θ i) = i := by
    ext <;> simp [θ, mirror] <;> ring
  have houtside (i : Site L) (hi : ∀ c : Box, i ≠ φ c) :
      ∀ c : Box, θ i ≠ φ c := by
    intro c hc
    apply hi (boxMirror c)
    calc
      i = θ (θ i) := (hθθ i).symm
      _ = θ (φ c) := congrArg θ hc
      _ = φ (boxMirror c) := hθφ c
  have hcondition (x y : Conf (Site L)) :
      (∀ j, (∀ c : Box, j ≠ φ c) → x j = y j) ↔
      (∀ j, (∀ c : Box, j ≠ φ c) → (!x (θ j)) = (!y (θ j))) := by
    constructor
    · intro h j hj
      rw [h (θ j) (houtside j hj)]
    · intro h j hj
      have hh := h (θ j) (houtside j hj)
      have hh' := congrArg (fun b : Bool => !b) hh
      simpa only [hθθ, Bool.not_not] using hh'
  have hsign (x y : Conf (Site L))
      (hxy : ∀ j, (∀ c : Box, j ≠ φ c) → x j = y j) :
      (∏ i : Site L, if x i then (1 : ℂ) else -1) *
          (∏ i : Site L, if y i then (1 : ℂ) else -1) =
        (∏ c : Box, if x (φ c) then (1 : ℂ) else -1) *
          (∏ c : Box, if y (φ c) then (1 : ℂ) else -1) := by
    let f : Site L → ℂ := fun i =>
      (if x i then 1 else -1) * (if y i then 1 else -1)
    calc
      (∏ i : Site L, if x i then (1 : ℂ) else -1) *
          (∏ i : Site L, if y i then (1 : ℂ) else -1) =
          ∏ i : Site L, f i := by
        dsimp only [f]
        exact (Finset.prod_mul_distrib).symm
      _ = ∏ i ∈ Finset.univ.image φ, f i := by
        symm
        apply Finset.prod_subset (Finset.subset_univ _)
        intro i _ hi
        have hi' : ∀ c : Box, i ≠ φ c := by
          intro c hc
          exact hi (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc.symm⟩)
        have heq := hxy i hi'
        dsimp only [f]
        rw [heq]
        cases y i <;> norm_num
      _ = ∏ c : Box, f (φ c) := by
        exact Finset.prod_image (fun a _ b _ hab => hφ hab)
      _ = (∏ c : Box, if x (φ c) then (1 : ℂ) else -1) *
          (∏ c : Box, if y (φ c) then (1 : ℂ) else -1) := by
        dsimp only [f]
        exact Finset.prod_mul_distrib
  simp only [place_eq_embed]
  change embed φ (boxReflection B) =
    timeReflection false (-((L / 2 : ℕ) : ZMod L)) (embed φ B)
  ext x y
  change
    (if ∀ j, (∀ c : Box, j ≠ φ c) → x j = y j then
      (∏ c : Box, if x (φ c) then (1 : ℂ) else -1) *
        (∏ c : Box, if y (φ c) then (1 : ℂ) else -1) *
        conj (B (fun c => !x (φ (boxMirror c))) (fun c => !y (φ (boxMirror c))))
    else 0) =
      (∏ i : Site L, if x i then (1 : ℂ) else -1) *
        (∏ i : Site L, if y i then (1 : ℂ) else -1) *
        conj (if ∀ j, (∀ c : Box, j ≠ φ c) → (!x (θ j)) = (!y (θ j)) then
          B (fun c => !x (θ (φ c))) (fun c => !y (θ (φ c)))
        else 0)
  by_cases h : ∀ j, (∀ c : Box, j ≠ φ c) → x j = y j
  · rw [if_pos h, if_pos ((hcondition x y).mp h), hsign x y h]
    simp only [hθφ]
  · rw [if_neg h, if_neg (fun h' => h ((hcondition x y).mpr h'))]
    simp

/-- The left columns of the box lie in the corresponding half torus. -/
private theorem shift_box_left_mem_halfTorus (h42 : 42 ≤ L) {c : Box}
    (hc : c.1.1 ≤ 0) :
    shift (0 : Site L) c ∈ halfTorus false (-((L / 2 : ℕ) : ZMod L)) := by
  have hb := c.2
  simp only [Finset.mem_Icc, Prod.le_def] at hb
  let m : ℕ := Int.toNat (c.1.1 + ((L / 2 : ℕ) : ℤ) - 1)
  have hm : (m : ℤ) = c.1.1 + ((L / 2 : ℕ) : ℤ) - 1 := by
    dsimp [m]
    omega
  have hmhalf : m < L / 2 := by omega
  have hmL : m < L := by omega
  have hz :
      (c.1.1 : ZMod L) - (-((L / 2 : ℕ) : ZMod L) + 1) = (m : ZMod L) := by
    calc
      (c.1.1 : ZMod L) - (-((L / 2 : ℕ) : ZMod L) + 1) =
          ((c.1.1 + ((L / 2 : ℕ) : ℤ) - 1 : ℤ) : ZMod L) := by
        simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
        ring
      _ = (m : ZMod L) := by
        rw [← hm]
        simp
  change
    ((0 + (c.1.1 : ZMod L)) - (-((L / 2 : ℕ) : ZMod L) + 1)).val < L / 2
  rw [zero_add, hz, ZMod.val_natCast_of_lt hmL]
  exact hmhalf

theorem place_left_supportedOn (hL : Even L) (h42 : 42 ≤ L) {B : Op Box} (hB : SupportedOn {c : Box | c.1.1 ≤ 0} B) :
    SupportedOn (halfTorus false (-((L / 2 : ℕ) : ZMod L))) (place B (0 : Site L)) := by
  rcases hB with ⟨b, rfl⟩
  rw [place_eq_embed, extend_eq_embed,
    embed_embed (shift_box_injective h42 (0 : Site L)) Subtype.val_injective]
  exact supportedOn_embed_into _
    ((shift_box_injective h42 (0 : Site L)).comp Subtype.val_injective)
    (fun c => shift_box_left_mem_halfTorus h42 c.property) b

end J1J2NeelLRO
