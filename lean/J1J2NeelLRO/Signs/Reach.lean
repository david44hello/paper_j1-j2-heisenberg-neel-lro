-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Defs

/-!
# Paths of exchanges in a connected core
-/

public section

open Matrix Finset

namespace J1J2NeelLRO

variable {C : Finset (ℤ × ℤ)}

theorem ExchangeReach.mono {m n : ℕ} (h : m ≤ n) {x y : Conf C} (hx : ExchangeReach m x y) : ExchangeReach n x y := by
  induction m generalizing n x y with
  | zero =>
    change x = y at hx
    subst y
    cases n with
    | zero => rfl
    | succ n => exact Or.inl rfl
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      change x = y ∨ ∃ z, ExchangeStep x z ∧ ExchangeReach m z y at hx
      change x = y ∨ ∃ z, ExchangeStep x z ∧ ExchangeReach n z y
      rcases hx with hxy | ⟨z, hxz, hzy⟩
      · exact Or.inl hxy
      · exact Or.inr
          ⟨z, hxz, ih (n := n) (x := z) (y := y) (by omega) hzy⟩

theorem ExchangeReach.trans {m n : ℕ} {x y z : Conf C} (h : ExchangeReach m x y) (h' : ExchangeReach n y z) : ExchangeReach (m + n) x z := by
  induction m generalizing x y with
  | zero =>
    change x = y at h
    subst y
    simpa only [Nat.zero_add] using h'
  | succ m ih =>
    rw [Nat.succ_add]
    change x = z ∨ ∃ w, ExchangeStep x w ∧ ExchangeReach (m + n) w z
    change x = y ∨ ∃ w, ExchangeStep x w ∧ ExchangeReach m w y at h
    rcases h with hxy | ⟨w, hxw, hwy⟩
    · subst y
      have hxz : ExchangeReach ((m + n) + 1) x z :=
        ExchangeReach.mono (by omega) h'
      exact hxz
    · exact Or.inr
        ⟨w, hxw, ih (x := w) (y := y) hwy h'⟩

/-- A configuration is reachable from itself with any allowed bound. -/
theorem ExchangeReach.refl (m : ℕ) (x : Conf C) : ExchangeReach m x x := by
  cases m with
  | zero => rfl
  | succ m => exact Or.inl rfl

private theorem conf_comp_swap_eq_self {V : Type*} [DecidableEq V]
    (x : Conf V) {a b : V} (h : x a = x b) :
    x ∘ Equiv.swap a b = x := by
  funext t
  by_cases hta : t = a <;> by_cases htb : t = b <;>
    simp_all [Function.comp_apply, Equiv.swap_apply_def]

/-- Swapping the spins at adjacent sites requires at most one exchange. -/
theorem exchangeReach_swap_of_adjacent {a b : C} (hadj : Adjacent a b)
    (x : Conf C) : ExchangeReach 1 x (x ∘ Equiv.swap a b) := by
  by_cases hspin : x a = x b
  · exact Or.inl (conf_comp_swap_eq_self x hspin).symm
  · exact Or.inr
      ⟨x ∘ Equiv.swap a b, ⟨a, b, hadj, hspin, rfl⟩, rfl⟩

private theorem conf_swap_tail_head {V : Type*} [DecidableEq V]
    (x : Conf V) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hspin : x b = x a) :
    (x ∘ Equiv.swap b c) ∘ Equiv.swap a b =
      x ∘ Equiv.swap a c := by
  funext t
  by_cases hta : t = a <;> by_cases htb : t = b <;>
    by_cases htc : t = c <;>
      simp_all [Function.comp_apply, Equiv.swap_apply_def,
        Ne.symm hab, Ne.symm hac, Ne.symm hbc]

private theorem conf_swap_head_tail {V : Type*} [DecidableEq V]
    (x : Conf V) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hspin : x b = x c) :
    (x ∘ Equiv.swap a b) ∘ Equiv.swap b c =
      x ∘ Equiv.swap a c := by
  funext t
  by_cases hta : t = a <;> by_cases htb : t = b <;>
    by_cases htc : t = c <;>
      simp_all [Function.comp_apply, Equiv.swap_apply_def,
        Ne.symm hab, Ne.symm hac, Ne.symm hbc]

private theorem bool_eq_of_ne_common {a b c : Bool}
    (hab : a ≠ b) (hcb : c ≠ b) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- The endpoint spins of a simple chain can be swapped using at most its length. -/
theorem exchangeReach_swap_chain (m : ℕ) (f : ℕ → C)
    (hinj : ∀ i ≤ m, ∀ j ≤ m, f i = f j → i = j)
    (hadj : ∀ i, i < m → Adjacent (f i) (f (i + 1)))
    (x : Conf C) :
    ExchangeReach m x (x ∘ Equiv.swap (f 0) (f m)) := by
  induction m generalizing f x with
  | zero =>
    change x = x ∘ Equiv.swap (f 0) (f 0)
    exact (conf_comp_swap_eq_self x (a := f 0) (b := f 0) rfl).symm
  | succ n ih =>
    by_cases hends : x (f 0) = x (f (n + 1))
    · exact Or.inl (conf_comp_swap_eq_self x hends).symm
    · cases n with
      | zero =>
        exact exchangeReach_swap_of_adjacent (hadj 0 (by omega)) x
      | succ k =>
        let a : C := f 0
        let b : C := f 1
        let c : C := f (k + 2)
        have hab : a ≠ b := by
          intro he
          have hh := hinj 0 (by omega) 1 (by omega) he
          omega
        have hac : a ≠ c := by
          intro he
          have hh := hinj 0 (by omega) (k + 2) (by omega) he
          omega
        have hbc : b ≠ c := by
          intro he
          have hh := hinj 1 (by omega) (k + 2) (by omega) he
          omega
        have hends' : x a ≠ x c := hends
        have hti :
            ∀ i ≤ k + 1, ∀ j ≤ k + 1,
              f (i + 1) = f (j + 1) → i = j := by
          intro i hi j hj hij
          have hh :=
            hinj (i + 1) (by omega) (j + 1) (by omega) hij
          omega
        have hta :
            ∀ i, i < k + 1 →
              Adjacent (f (i + 1)) (f ((i + 1) + 1)) := by
          intro i hi
          exact hadj (i + 1) (by omega)
        have htail (w : Conf C) :
            ExchangeReach (k + 1) w (w ∘ Equiv.swap b c) := by
          exact ih (f := fun i => f (i + 1)) (x := w) hti hta
        by_cases hba : x b = x a
        · have hr :=
            (htail x).trans
              (exchangeReach_swap_of_adjacent (hadj 0 (by omega))
                (x ∘ Equiv.swap b c))
          rw [conf_swap_tail_head x hab hac hbc hba] at hr
          exact hr
        · have hbcspin : x b = x c :=
            bool_eq_of_ne_common hba (Ne.symm hends')
          have hr :=
            (exchangeReach_swap_of_adjacent (hadj 0 (by omega)) x).trans
              (htail (x ∘ Equiv.swap a b))
          rw [conf_swap_head_tail x hab hac hbc hbcspin] at hr
          have hn : 1 + (k + 1) = k + 2 := by omega
          rw [hn] at hr
          exact hr

private theorem adjacent_symm_aux {c d : ℤ × ℤ}
    (h : Adjacent c d) : Adjacent d c := by
  change |d.1 - c.1| + |d.2 - c.2| = 1
  rw [abs_sub_comm d.1 c.1, abs_sub_comm d.2 c.2]
  exact h

private theorem isConnectedCore_of_covering_chain (m : ℕ) (f : ℕ → C)
    (hcover : ∀ c : C, ∃ i, i ≤ m ∧ f i = c)
    (hadj : ∀ i, i < m → Adjacent (f i) (f (i + 1))) :
    IsConnectedCore C := by
  let R : C → C → Prop := fun a b => Adjacent a b
  have hreach : ∀ k, k ≤ m →
      Relation.ReflTransGen R (f 0) (f k) ∧
        Relation.ReflTransGen R (f k) (f 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    | succ k ih =>
      intro hk
      obtain ⟨hf, hb⟩ := ih (by omega)
      have hfor : R (f k) (f (k + 1)) := hadj k (by omega)
      have hrev : R (f (k + 1)) (f k) := adjacent_symm_aux hfor
      exact ⟨hf.tail hfor, (Relation.ReflTransGen.single hrev).trans hb⟩
  intro c d
  obtain ⟨i, hi, hic⟩ := hcover c
  obtain ⟨j, hj, hjd⟩ := hcover d
  change Relation.ReflTransGen R c d
  rw [← hic, ← hjd]
  exact (hreach i hi).2.trans (hreach j hj).1

/-- Repeated vertices can be removed from a finite chain without changing its endpoints. -/
private theorem exists_simple_chain_of_reflTransGen {a b : C}
    (h : Relation.ReflTransGen (fun c d : C => Adjacent c d) a b) :
    ∃ (m : ℕ) (f : ℕ → C),
      f 0 = a ∧ f m = b ∧
        (∀ i ≤ m, ∀ j ≤ m, f i = f j → i = j) ∧
        (∀ i, i < m → Adjacent (f i) (f (i + 1))) := by
  classical
  induction h with
  | refl =>
    refine ⟨0, fun _ => a, rfl, rfl, ?_, ?_⟩
    · intro i hi j hj hij
      omega
    · intro i hi
      omega
  | @tail b c hprev hbc ih =>
    obtain ⟨m, f, hf0, hfm, hinj, hadj⟩ := ih
    by_cases hseen : ∃ i, i ≤ m ∧ f i = c
    · obtain ⟨i, him, hic⟩ := hseen
      refine ⟨i, f, hf0, hic, ?_, ?_⟩
      · intro j hj k hk hjk
        exact hinj j (by omega) k (by omega) hjk
      · intro j hj
        exact hadj j (by omega)
    · let g : ℕ → C := fun i => if i ≤ m then f i else c
      refine ⟨m + 1, g, ?_, ?_, ?_, ?_⟩
      · simpa [g] using hf0
      · simp [g]
      · intro i hi j hj hij
        by_cases hi' : i ≤ m
        · by_cases hj' : j ≤ m
          · apply hinj i hi' j hj'
            simpa only [g, if_pos hi', if_pos hj'] using hij
          · exfalso
            apply hseen
            refine ⟨i, hi', ?_⟩
            simpa only [g, if_pos hi', if_neg hj'] using hij
        · by_cases hj' : j ≤ m
          · exfalso
            apply hseen
            refine ⟨j, hj', ?_⟩
            have he : c = f j := by
              simpa only [g, if_neg hi', if_pos hj'] using hij
            exact he.symm
          · omega
      · intro i hi
        by_cases him : i < m
        · have hi0 : i ≤ m := by omega
          have hi1 : i + 1 ≤ m := by omega
          simpa only [g, if_pos hi0, if_pos hi1] using hadj i him
        · have hieq : i = m := by omega
          subst i
          have hg0 : g m = b := by
            simp only [g, if_pos (le_refl m), hfm]
          have hg1 : g (m + 1) = c := by
            simp [g]
          rw [hg0, hg1]
          exact hbc

/-- Any two sites of a connected core can have their spins swapped in at most `card - 1` exchanges. -/
theorem exchangeReach_swap_of_connected (hconn : IsConnectedCore C)
    (a b : C) (x : Conf C) :
    ExchangeReach (C.card - 1) x (x ∘ Equiv.swap a b) := by
  classical
  obtain ⟨m, f, hf0, hfm, hinj, hadj⟩ :=
    exists_simple_chain_of_reflTransGen (hconn a b)
  have hfinj : Function.Injective (fun i : Fin (m + 1) => f i.val) := by
    intro i j hij
    apply Fin.ext
    exact hinj i.val (Nat.le_of_lt_succ i.isLt)
      j.val (Nat.le_of_lt_succ j.isLt) hij
  have hcard : m + 1 ≤ C.card := by
    simpa using
      (Fintype.card_le_of_injective (fun i : Fin (m + 1) => f i.val) hfinj)
  have hr := exchangeReach_swap_chain m f hinj hadj x
  rw [hf0, hfm] at hr
  exact ExchangeReach.mono (by omega) hr

/-- The number of sites which are up in the first configuration and down in the second. -/
private def wrongUpCount (x y : Conf C) : ℕ :=
  (Finset.univ.filter fun i => x i = true ∧ y i = false).card

private theorem wrongUpCount_balance (x y : Conf C) :
    upCount x + wrongUpCount y x = upCount y + wrongUpCount x y := by
  classical
  simp only [upCount, wrongUpCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy]

private theorem wrongUpCount_eq_of_upCount {x y : Conf C}
    (h : upCount x = upCount y) :
    wrongUpCount x y = wrongUpCount y x := by
  have hb := wrongUpCount_balance x y
  omega

private theorem wrongUpCount_pos_iff (x y : Conf C) :
    0 < wrongUpCount x y ↔ ∃ a : C, x a = true ∧ y a = false := by
  change
    0 < (Finset.univ.filter fun i : C => x i = true ∧ y i = false).card ↔ _
  rw [Finset.card_pos]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, (Finset.mem_filter.mp ha).2⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩

private theorem eq_of_wrongUpCount_eq_zero {x y : Conf C}
    (h : upCount x = upCount y) (hzero : wrongUpCount x y = 0) :
    x = y := by
  have heq := wrongUpCount_eq_of_upCount h
  have hzero' : wrongUpCount y x = 0 := by omega
  funext a
  cases hx : x a <;> cases hy : y a
  · rfl
  · have hp : 0 < wrongUpCount y x :=
      (wrongUpCount_pos_iff y x).2 ⟨a, hy, hx⟩
    exfalso
    omega
  · have hp : 0 < wrongUpCount x y :=
      (wrongUpCount_pos_iff x y).2 ⟨a, hx, hy⟩
    exfalso
    omega
  · rfl

private theorem wrongUpCount_twice_le {x y : Conf C}
    (h : upCount x = upCount y) :
    2 * wrongUpCount x y ≤ C.card := by
  classical
  have heq := wrongUpCount_eq_of_upCount h
  have hle : wrongUpCount x y + wrongUpCount y x ≤ C.card := by
    calc
      wrongUpCount x y + wrongUpCount y x =
          ∑ i : C,
            ((if x i = true ∧ y i = false then (1 : ℕ) else 0) +
              (if y i = true ∧ x i = false then (1 : ℕ) else 0)) := by
        simp only [wrongUpCount, Finset.card_eq_sum_ones, Finset.sum_filter,
          Finset.sum_add_distrib]
      _ ≤ ∑ _i : C, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro i hi
        cases hx : x i <;> cases hy : y i <;> simp [hx, hy]
      _ = C.card := by simp
  omega

private theorem upCount_comp_swap (x : Conf C) (a b : C) :
    upCount (x ∘ Equiv.swap a b) = upCount x := by
  classical
  simp only [upCount, Finset.card_eq_sum_ones, Finset.sum_filter,
    Function.comp_apply]
  apply Finset.sum_bij (fun i _ => Equiv.swap a b i)
  · intro i hi
    exact Finset.mem_univ _
  · intro i hi j hj hij
    exact (Equiv.swap a b).injective hij
  · intro j hj
    obtain ⟨i, hi⟩ := (Equiv.swap a b).surjective j
    exact ⟨i, Finset.mem_univ _, hi⟩
  · intro i hi
    rfl

/-- Swapping a wrongly up spin with a wrongly down spin removes one wrong up spin. -/
private theorem wrongUpCount_comp_swap {x y : Conf C} {a b : C}
    (ha : x a = true ∧ y a = false)
    (hb : x b = false ∧ y b = true) :
    wrongUpCount (x ∘ Equiv.swap a b) y + 1 = wrongUpCount x y := by
  classical
  have hab : a ≠ b := by
    intro he
    subst b
    have hbad : (true : Bool) = false := ha.1.symm.trans hb.1
    cases hbad
  have hset :
      (Finset.univ.filter fun i : C =>
        (x ∘ Equiv.swap a b) i = true ∧ y i = false) =
      (Finset.univ.filter fun i : C =>
        x i = true ∧ y i = false).erase a := by
    ext t
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.comp_apply]
    by_cases hta : t = a
    · subst t
      simp [Equiv.swap_apply_def, hab, Ne.symm hab,
        ha.1, ha.2, hb.1, hb.2]
    · by_cases htb : t = b
      · subst t
        simp [Equiv.swap_apply_def, hab, Ne.symm hab,
          ha.1, ha.2, hb.1, hb.2]
      · simp [Equiv.swap_apply_def,
          hta, htb, Ne.symm hta, Ne.symm htb]
  have hamem :
      a ∈ Finset.univ.filter (fun i : C => x i = true ∧ y i = false) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
  unfold wrongUpCount
  rw [hset]
  exact Finset.card_erase_add_one hamem

/-- Each pair of opposite mismatches can be corrected by swapping its two sites. -/
private theorem exchangeReach_wrongUpCount (hconn : IsConnectedCore C)
    {x y : Conf C} (h : upCount x = upCount y) :
    ExchangeReach (wrongUpCount x y * (C.card - 1)) x y := by
  classical
  suffices haux :
      ∀ (k : ℕ) (x y : Conf C), upCount x = upCount y →
        wrongUpCount x y = k →
        ExchangeReach (k * (C.card - 1)) x y by
    exact haux _ x y h rfl
  intro k
  induction k with
  | zero =>
    intro x y hxy hk
    have heq : x = y := eq_of_wrongUpCount_eq_zero hxy hk
    subst y
    exact ExchangeReach.refl _ x
  | succ k ih =>
    intro x y hxy hk
    have hpos : 0 < wrongUpCount x y := by omega
    have heq := wrongUpCount_eq_of_upCount hxy
    have hpos' : 0 < wrongUpCount y x := by omega
    obtain ⟨a, ha⟩ := (wrongUpCount_pos_iff x y).1 hpos
    obtain ⟨b, hb⟩ := (wrongUpCount_pos_iff y x).1 hpos'
    let z : Conf C := x ∘ Equiv.swap a b
    have hzcount : wrongUpCount z y + 1 = wrongUpCount x y :=
      wrongUpCount_comp_swap ha ⟨hb.2, hb.1⟩
    have hzup : upCount z = upCount y :=
      (upCount_comp_swap x a b).trans hxy
    have hzk : wrongUpCount z y = k := by omega
    have hrec : ExchangeReach (k * (C.card - 1)) z y :=
      ih z y hzup hzk
    have hmove : ExchangeReach (C.card - 1) x z :=
      exchangeReach_swap_of_connected hconn a b x
    rw [Nat.succ_mul, Nat.add_comm]
    exact hmove.trans hrec

/-- In a connected core of `p` sites at most `p (p - 1) / 2` exchanges of opposite
neighbors lead from one configuration to any other with the same number of up spins.
Pair opposite mismatches and swap each pair along a simple chain. There are at most
`p / 2` pairs, and each chain has at most `p - 1` edges. -/
theorem exchangeReach_of_upCount (hconn : IsConnectedCore C) {x y : Conf C} (h : upCount x = upCount y) :
    ExchangeReach (C.card * (C.card - 1) / 2) x y := by
  have htwice := wrongUpCount_twice_le h
  have hmul :
      2 * (wrongUpCount x y * (C.card - 1)) ≤ C.card * (C.card - 1) := by
    simpa only [Nat.mul_assoc] using
      (Nat.mul_le_mul_right (C.card - 1) htwice)
  have hbound :
      wrongUpCount x y * (C.card - 1) ≤ C.card * (C.card - 1) / 2 := by
    omega
  exact ExchangeReach.mono hbound (exchangeReach_wrongUpCount hconn h)

/-- Signed motion along one coordinate toward a fixed integer. -/
private def signedCoordinate (z : ℤ) (n : ℕ) : ℤ :=
  if 0 ≤ z then (n : ℤ) else -(n : ℤ)

private theorem signedCoordinate_natAbs (z : ℤ) :
    signedCoordinate z z.natAbs = z := by
  by_cases hz : 0 ≤ z
  · simp only [signedCoordinate, if_pos hz, Int.natCast_natAbs,
      abs_of_nonneg hz]
  · simp only [signedCoordinate, if_neg hz, Int.natCast_natAbs,
      abs_of_neg (lt_of_not_ge hz), neg_neg]

private theorem abs_signedCoordinate (z : ℤ) (n : ℕ) :
    |signedCoordinate z n| = (n : ℤ) := by
  unfold signedCoordinate
  split_ifs <;> simp

private theorem abs_signedCoordinate_sub (z : ℤ) (n k : ℕ) :
    |signedCoordinate z n - signedCoordinate z k| =
      |(n : ℤ) - (k : ℤ)| := by
  by_cases hz : 0 ≤ z
  · simp only [signedCoordinate, if_pos hz]
  · simp only [signedCoordinate, if_neg hz]
    rw [show -(n : ℤ) - -(k : ℤ) = -((n : ℤ) - (k : ℤ)) by ring,
      abs_neg]

/-- A coordinate path takes the horizontal steps first and the vertical steps second. -/
private theorem exists_coordinate_chain {u : ℤ × ℤ} {m : ℕ}
    (hu : |u.1| + |u.2| = m) :
    ∃ f : ℕ → ℤ × ℤ,
      f 0 = (0, 0) ∧ f m = u ∧
        (∀ i ≤ m, ∀ j ≤ m, f i = f j → i = j) ∧
        (∀ i, i < m → Adjacent (f i) (f (i + 1))) := by
  let a : ℕ := u.1.natAbs
  let b : ℕ := u.2.natAbs
  have hlen : a + b = m := by
    have hh : (a : ℤ) + (b : ℤ) = (m : ℤ) := by
      simpa only [a, b, Int.natCast_natAbs] using hu
    exact_mod_cast hh
  let f : ℕ → ℤ × ℤ := fun i =>
    (signedCoordinate u.1 (min i a), signedCoordinate u.2 (i - a))
  have hfzero : f 0 = (0, 0) := by
    simp [f, signedCoordinate]
  have hfend : f m = u := by
    have ham : a ≤ m := by omega
    have hmb : m - a = b := by omega
    change
      (signedCoordinate u.1 (min m a), signedCoordinate u.2 (m - a)) = u
    rw [Nat.min_eq_right ham, hmb]
    apply Prod.ext
    · exact signedCoordinate_natAbs u.1
    · exact signedCoordinate_natAbs u.2
  have hnorm (i : ℕ) : |(f i).1| + |(f i).2| = (i : ℤ) := by
    change
      |signedCoordinate u.1 (min i a)| +
        |signedCoordinate u.2 (i - a)| = (i : ℤ)
    rw [abs_signedCoordinate, abs_signedCoordinate]
    have he : min i a + (i - a) = i := by omega
    have hc := congrArg (fun n : ℕ => (n : ℤ)) he
    simpa only [Nat.cast_add] using hc
  refine ⟨f, hfzero, hfend, ?_, ?_⟩
  · intro i hi j hj hij
    have he := congrArg (fun p : ℤ × ℤ => |p.1| + |p.2|) hij
    change |(f i).1| + |(f i).2| = |(f j).1| + |(f j).2| at he
    rw [hnorm i, hnorm j] at he
    exact_mod_cast he
  · intro i hi
    change
      |signedCoordinate u.1 (min i a) -
          signedCoordinate u.1 (min (i + 1) a)| +
        |signedCoordinate u.2 (i - a) -
          signedCoordinate u.2 (i + 1 - a)| = 1
    rw [abs_signedCoordinate_sub, abs_signedCoordinate_sub]
    by_cases hia : i < a
    · have hi0 : i ≤ a := by omega
      have hi1 : i + 1 ≤ a := by omega
      have hs0 : i - a = 0 := by omega
      have hs1 : i + 1 - a = 0 := by omega
      rw [Nat.min_eq_left hi0, Nat.min_eq_left hi1, hs0, hs1]
      have hd : (i : ℤ) - ((i + 1 : ℕ) : ℤ) = -1 := by omega
      rw [hd]
      norm_num
    · have hai : a ≤ i := by omega
      have hai1 : a ≤ i + 1 := by omega
      rw [Nat.min_eq_right hai, Nat.min_eq_right hai1]
      have hd :
          ((i - a : ℕ) : ℤ) - ((i + 1 - a : ℕ) : ℤ) = -1 := by
        omega
      rw [hd]
      norm_num

/-- **A path core for a pair.** For every `u` with `|u_1| + |u_2| = m ≥ 1` there is a connected core with `m + 1` sites that contains `0` and `u`, on which the exchange of the spins
at `0` and `u` takes at most `m` exchanges of opposite neighbors: along the path every up spin moves to the place of the next one, in all `m` steps. -/
theorem exists_path_core {u : ℤ × ℤ} {m : ℕ} (hm : 1 ≤ m) (hu : |u.1| + |u.2| = m) :
    ∃ (P : Finset (ℤ × ℤ)) (h0 : (0, 0) ∈ P) (h1 : u ∈ P), P.card = m + 1 ∧ IsConnectedCore P ∧
      ∀ x : Conf P, ExchangeReach m x (x ∘ Equiv.swap ⟨(0, 0), h0⟩ ⟨u, h1⟩) := by
  obtain ⟨f, hf0, hfm, hinj, hadj⟩ := exists_coordinate_chain hu
  let P : Finset (ℤ × ℤ) := (Finset.range (m + 1)).image f
  have hmem (i : ℕ) (hi : i ≤ m) : f i ∈ P := by
    apply Finset.mem_image.mpr
    exact ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
  have h0 : (0, 0) ∈ P := by
    simpa only [hf0] using hmem 0 (Nat.zero_le m)
  have h1 : u ∈ P := by
    simpa only [hfm] using hmem m le_rfl
  have hcard : P.card = m + 1 := by
    calc
      P.card = (Finset.range (m + 1)).card := by
        apply Finset.card_image_iff.mpr
        intro i hi j hj hij
        have hi' : i ≤ m := by
          have hh := Finset.mem_range.mp hi
          omega
        have hj' : j ≤ m := by
          have hh := Finset.mem_range.mp hj
          omega
        exact hinj i hi' j hj' hij
      _ = m + 1 := Finset.card_range _
  let F : ℕ → P :=
    fun i => ⟨f (min i m), hmem (min i m) (Nat.min_le_right i m)⟩
  have hFval (i : ℕ) (hi : i ≤ m) : (F i : ℤ × ℤ) = f i := by
    change f (min i m) = f i
    rw [Nat.min_eq_left hi]
  have hF0 : F 0 = ⟨(0, 0), h0⟩ := by
    apply Subtype.ext
    exact (hFval 0 (Nat.zero_le m)).trans hf0
  have hFm : F m = ⟨u, h1⟩ := by
    apply Subtype.ext
    exact (hFval m le_rfl).trans hfm
  have hFinj : ∀ i ≤ m, ∀ j ≤ m, F i = F j → i = j := by
    intro i hi j hj hij
    apply hinj i hi j hj
    have hv := congrArg Subtype.val hij
    change f (min i m) = f (min j m) at hv
    simpa only [Nat.min_eq_left hi, Nat.min_eq_left hj] using hv
  have hFadj : ∀ i, i < m → Adjacent (F i) (F (i + 1)) := by
    intro i hi
    change Adjacent (f (min i m)) (f (min (i + 1) m))
    rw [Nat.min_eq_left (show i ≤ m by omega),
      Nat.min_eq_left (show i + 1 ≤ m by omega)]
    exact hadj i hi
  have hcover : ∀ c : P, ∃ i, i ≤ m ∧ F i = c := by
    intro c
    obtain ⟨i, hi, hic⟩ := Finset.mem_image.mp c.property
    have him : i ≤ m := by
      have hh := Finset.mem_range.mp hi
      omega
    refine ⟨i, him, ?_⟩
    apply Subtype.ext
    exact (hFval i him).trans hic
  refine ⟨P, h0, h1, hcard,
    isConnectedCore_of_covering_chain m F hcover hFadj, ?_⟩
  intro x
  have hr := exchangeReach_swap_chain m F hFinj hFadj x
  simpa only [hF0, hFm] using hr

end J1J2NeelLRO
