-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Main.T3Diagonal
public import J1J2NeelLRO.Main.T3AnchorData
import all J1J2NeelLRO.Spin.Algebra

/-!
# The bound of the 3 x 3 operator, and Theorem 1.3 (3)

By spin symmetry the operator `K' + 0.531764` is positive semidefinite if its quadratic form is nonnegative on the `126`
configurations with four spins up. Every exchange is half a permutation matrix minus `1/4`, so there `2^27 (K' + 0.531764)` is an
integer matrix `A` plus a small positive multiple of `1`. The kernel has checked an integer matrix `Λ` such that `2^34 A - Λ Λᵀ` is
diagonally dominant. So the quadratic form of `A` is nonnegative.
-/

public section

open Matrix Finset Complex
open scoped ComplexConjugate ComplexOrder

namespace J1J2NeelLRO

/-! ### A criterion for nonnegative quadratic forms -/

/-- **The criterion.** If `A - Λ Λᵀ` has entries of at most `e` outside the diagonal and of at least `n e` on the diagonal, then the
quadratic form of the `n × n` matrix `A` is nonnegative. -/
theorem quadratic_form_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (A : ι → ι → ℝ) (Λ : ι → κ → ℝ) {e : ℝ}
    (he : 0 ≤ e) (hoff : ∀ i j, i ≠ j → |A i j - ∑ k, Λ i k * Λ j k| ≤ e)
    (hdiag : ∀ i, Fintype.card ι * e ≤ A i i - ∑ k, Λ i k * Λ i k) (w : ι → ℂ) :
    0 ≤ (∑ i, conj (w i) * ∑ j, (A i j : ℂ) * w j).re := by
  set r : ι → ι → ℝ := fun i j => (w i).re * (w j).re + (w i).im * (w j).im with hr
  set q : ι → ℝ := fun i => (w i).re ^ 2 + (w i).im ^ 2 with hq
  have h1 : (∑ i, conj (w i) * ∑ j, (A i j : ℂ) * w j).re = ∑ i, ∑ j, A i j * r i j := by
    simp_rw [mul_sum, Complex.re_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp [hr, Complex.mul_re, Complex.mul_im]
    ring
  have h2 : ∑ i, ∑ j, (∑ k, Λ i k * Λ j k) * r i j = ∑ k, ((∑ i, Λ i k * (w i).re) ^ 2 + (∑ i, Λ i k * (w i).im) ^ 2) := by
    simp_rw [pow_two, sum_mul_sum, ← sum_add_distrib, sum_mul]
    rw [sum_comm' (s := univ) (t := fun _ => univ) (t' := univ) (s' := fun _ => univ) (by simp)]
    rw [sum_comm]
    simp_rw [← sum_comm (s := (univ : Finset κ))]
    refine sum_congr rfl fun k _ => ?_
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [hr]; ring
  have h3 : 0 ≤ ∑ k, ((∑ i, Λ i k * (w i).re) ^ 2 + (∑ i, Λ i k * (w i).im) ^ 2) :=
    sum_nonneg fun k _ => by positivity
  have h4 : ∀ i j, (if i = j then Fintype.card ι * e * q i else 0) - e * ((q i + q j) / 2) ≤
      (A i j - ∑ k, Λ i k * Λ j k) * r i j := by
    intro i j
    have hqi : 0 ≤ q i := by simp only [hq]; positivity
    by_cases hij : i = j
    · subst hij
      have hrq : r i i = q i := by simp only [hr, hq]; ring
      rw [ite_eq_left rfl, hrq]
      nlinarith [mul_le_mul_of_nonneg_right (hdiag i) hqi, mul_nonneg he hqi]
    · have hrq : |r i j| ≤ (q i + q j) / 2 := by
        simp only [hr, hq, abs_le]
        constructor <;> nlinarith [sq_nonneg ((w i).re - (w j).re), sq_nonneg ((w i).im - (w j).im),
          sq_nonneg ((w i).re + (w j).re), sq_nonneg ((w i).im + (w j).im)]
      rw [ite_eq_right hij, zero_sub]
      have := mul_le_mul (hoff i j hij) hrq (abs_nonneg _) he
      rw [← abs_mul] at this
      exact (neg_le_neg this).trans (neg_abs_le _)
  have h5 : ∑ i, ∑ j, ((if i = j then Fintype.card ι * e * q i else 0) - e * ((q i + q j) / 2)) = 0 := by
    simp only [sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum, ← sum_div, sum_add_distrib, sum_const, card_univ,
      nsmul_eq_mul]
    ring
  have h6 : 0 ≤ ∑ i, ∑ j, (A i j - ∑ k, Λ i k * Λ j k) * r i j :=
    h5.symm.le.trans (sum_le_sum fun i _ => sum_le_sum fun j _ => h4 i j)
  have h7 : ∑ i, ∑ j, A i j * r i j =
      ∑ i, ∑ j, (A i j - ∑ k, Λ i k * Λ j k) * r i j + ∑ i, ∑ j, (∑ k, Λ i k * Λ j k) * r i j := by
    simp_rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h1, h7, h2]
  exact add_nonneg h6 h3

/-! ### Exchanges on configurations -/

theorem permOp_mulVec {V : Type*} [Fintype V] [DecidableEq V] (π : Equiv.Perm V) (v : Conf V → ℂ) (x : Conf V) :
    (permOp π *ᵥ v) x = v (x ∘ π) := by
  simp [Matrix.mulVec, dotProduct, permOp]

theorem exchange_mulVec {V : Type*} [Fintype V] [DecidableEq V] {i j : V} (hij : i ≠ j) (v : Conf V → ℂ) (x : Conf V) :
    (exchange i j *ᵥ v) x = 1 / 2 * v (x ∘ Equiv.swap i j) - 1 / 4 * v x := by
  rw [exchange_eq_swap hij, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    Pi.smul_apply, Pi.smul_apply, permOp_mulVec, smul_eq_mul, smul_eq_mul]

theorem exchange_mul_comm {V : Type*} [Fintype V] [DecidableEq V] {i j k l : V} (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) : exchange i j * exchange k l = exchange k l * exchange i j := by
  have h : ∀ a, Commute (exchange i j) (spin a k) ∧ Commute (exchange i j) (spin a l) := fun a =>
    ⟨Commute.sum_left _ _ _ fun b _ => Commute.mul_left (spin_commute hik b a) (spin_commute hjk b a),
      Commute.sum_left _ _ _ fun b _ => Commute.mul_left (spin_commute hil b a) (spin_commute hjl b a)⟩
  exact Commute.sum_right _ _ _ fun a _ => Commute.mul_right (h a).1 (h a).2

namespace AnchorCheck

/-! ### The packed rows -/

theorem sumN_eq (n : ℕ) (f : ℕ → ℕ) : sumN n f = ∑ k ∈ range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem sumZ_eq (n : ℕ) (f : ℕ → ℤ) : sumZ n f = ∑ k ∈ range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem of_allTo {n : ℕ} {f : ℕ → Bool} (h : allTo n f = true) : ∀ k < n, f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    have h' : (allTo n f && f n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact ih h'.1 k hk
    · exact h'.2

/-- The base `X = 2^80` of the packed rows. -/
def base : ℕ := 2 ^ 80

theorem xpow_eq (j : ℕ) : xpow j = base ^ j := by
  change 2 ^ (80 * j) = _
  rw [pow_mul, base]

theorem digit_eq (i k : ℕ) : digit i k = rows.getD i 0 / 2 ^ (32 * k) % 2 ^ 32 := by
  change (rows.getD i 0 >>> (32 * k)) % 4294967296 = _
  rw [Nat.shiftRight_eq_div_pow, show (4294967296 : ℕ) = 2 ^ 32 by norm_num]

theorem topBit_eq (i k : ℕ) : topBit i k = digit i k / 2 ^ 31 := by
  change digit i k >>> 31 = _
  rw [Nat.shiftRight_eq_div_pow]

theorem entry_eq (i k : ℕ) : entry i k = (digit i k : ℤ) - 2 ^ 32 * (topBit i k : ℤ) := by
  change Int.subNatNat (digit i k) (4294967296 * topBit i k) = _
  rw [Int.subNatNat_eq_coe]
  push_cast
  ring

theorem abs_entry_le (i k : ℕ) : |entry i k| ≤ 2 ^ 31 := by
  have h : digit i k < 2 ^ 32 := by rw [digit_eq]; exact Nat.mod_lt _ (by positivity)
  rw [entry_eq, topBit_eq, abs_le]
  constructor <;> omega

/-- `Λ` is lower triangular. -/
theorem entry_eq_zero {i k : ℕ} (hi : i < 126) (hk : i < k) : entry i k = 0 := by
  have h : rows.getD i 0 < 2 ^ (32 * (i + 1)) := by simpa using of_allTo rows_lt i hi
  have h' : rows.getD i 0 < 2 ^ (32 * k) := h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [entry_eq, topBit_eq, digit_eq, Nat.div_eq_of_lt h']
  simp

theorem column_eq (k : ℕ) : column k = ∑ j ∈ range 126, entry j k * (base : ℤ) ^ j := by
  change Int.subNatNat (sumN 126 fun j => digit j k * xpow j) (4294967296 * sumN 126 fun j => topBit j k * xpow j) = _
  rw [Int.subNatNat_eq_coe, sumN_eq, sumN_eq]
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [entry_eq, xpow_eq]
  push_cast
  ring

/-- The packed row of `Λ Λᵀ`. -/
theorem sum_entry_mul_column {i : ℕ} (hi : i < 126) :
    sumZ (Nat.succ i) (fun k => Int.mul (entry i k) (column k)) =
      ∑ j ∈ range 126, (∑ k ∈ range 126, entry i k * entry j k) * (base : ℤ) ^ j := by
  rw [sumZ_eq]
  change ∑ k ∈ range (i + 1), entry i k * column k = _
  rw [sum_subset (range_subset_range.2 (show i + 1 ≤ 126 by omega)) (fun k _ hk => by
    rw [entry_eq_zero hi (by simpa using hk), zero_mul])]
  simp_rw [column_eq, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

/-- Integers are determined by their digits to a large base. -/
theorem digits_unique {X : ℤ} (n : ℕ) : ∀ (c : ℕ → ℤ) (r : ℤ), (∀ j < n, |c j| < X) →
    ∑ j ∈ range n, c j * X ^ j + X ^ n * r = 0 → ∀ j < n, c j = 0 := by
  induction n with
  | zero => intro c r _ _ j hj; omega
  | succ n ih =>
    intro c r hc h
    have hX : 0 < X := (abs_nonneg _).trans_lt (hc 0 (by omega))
    rw [sum_range_succ'] at h
    have hs : ∑ j ∈ range n, c (j + 1) * X ^ (j + 1) = X * ∑ j ∈ range n, c (j + 1) * X ^ j := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [hs] at h
    have h0 : c 0 = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd (m := X) ⟨-(∑ j ∈ range n, c (j + 1) * X ^ j + X ^ n * r), ?_⟩ (hc 0 (by omega))
      linear_combination h
    have h1 : ∑ j ∈ range n, c (j + 1) * X ^ j + X ^ n * r = 0 := by
      have : X * (∑ j ∈ range n, c (j + 1) * X ^ j + X ^ n * r) = 0 := by
        rw [h0] at h; linear_combination h
      exact (mul_eq_zero.1 this).resolve_left hX.ne'
    intro j hj
    rcases j with _ | j
    · exact h0
    · exact ih (fun j => c (j + 1)) r (fun j hj => hc _ (by omega)) h1 j (by omega)

/-- The sum of `c F(m')` over the terms, where `m'` is the image of the mask `m`. -/
def act {R : Type*} [CommSemiring R] (l : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (F : ℕ → R) (m : ℕ) : R :=
  (l.map fun t => (t.1 : R) * F (move t m)).sum

/-- The entry between the mask `m` and the mask with the number `j`. -/
def weight (l : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (m j : ℕ) : ℕ := act l (fun m' => if pos m' = j then 1 else 0) m

theorem operatorRow_eq (l : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (m : ℕ) :
    operatorRow l m = act l (fun m' => xpow (pos m')) m := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [act, List.map_cons, List.sum_cons]
    change t.1 * xpow (pos (move t m)) + operatorRow l m = _
    rw [ih]
    rfl

theorem act_eq_sum {R : Type*} [CommSemiring R] (l : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (m : ℕ) (F G : ℕ → R)
    (h : ∀ t ∈ l, pos (move t m) < 126 ∧ F (move t m) = G (pos (move t m))) :
    act l F m = ∑ j ∈ range 126, (weight l m j : R) * G j := by
  induction l with
  | nil => simp [act, weight]
  | cons t l ih =>
    have ih' := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    obtain ⟨h1, h2⟩ := h t List.mem_cons_self
    simp only [act, weight, List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih', h2]
    push_cast
    simp_rw [add_mul, sum_add_distrib]
    congr 1
    simp [h1]

theorem weight_le (l : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (m j : ℕ) : weight l m j ≤ (l.map fun t => t.1).sum := by
  induction l with
  | nil => simp [act, weight]
  | cons t l ih =>
    simp only [act, weight, List.map_cons, List.sum_cons] at ih ⊢
    refine add_le_add ?_ ih
    split_ifs <;> simp

/-! ### The masks -/

/-- The mask `m` has a number. -/
def Listed (m : ℕ) : Prop := pos m < 126 ∧ mask (pos m) = m

theorem pos_mask {i : ℕ} (hi : i < 126) : pos (mask i) = i := by
  have h : allTo 126 (fun i => Nat.beq (pos (mask i)) i) = true := by decide +kernel
  simpa using of_allTo h i hi

theorem listed_mask {i : ℕ} (hi : i < 126) : Listed (mask i) := by
  rw [Listed, pos_mask hi]; exact ⟨hi, rfl⟩

set_option maxRecDepth 100000 in
theorem swapBits_check : allTo 126 (fun i => allTo 9 fun a => allTo 9 fun b =>
    and (Nat.blt (pos (swapBits a b (mask i))) 126)
      (Nat.beq (mask (pos (swapBits a b (mask i)))) (swapBits a b (mask i)))) = true := by decide +kernel

/-- An exchange of two bits gives a mask of the list again. -/
theorem listed_swapBits {a b m : ℕ} (ha : a < 9) (hb : b < 9) (hm : Listed m) : Listed (swapBits a b m) := by
  have h := of_allTo (of_allTo (of_allTo swapBits_check _ hm.1) a ha) b hb
  rw [hm.2] at h
  simpa [Listed] using h

/-- All site numbers in the terms are below `9`. -/
def Bounded (l : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : Prop :=
  ∀ t ∈ l, t.2.1 < 9 ∧ t.2.2.1 < 9 ∧ t.2.2.2.1 < 9 ∧ t.2.2.2.2 < 9

theorem bounded_plusTerms : Bounded plusTerms := by unfold Bounded; decide +kernel

theorem bounded_minusTerms : Bounded minusTerms := by unfold Bounded; decide +kernel

theorem listed_move {l : List (ℕ × ℕ × ℕ × ℕ × ℕ)} (hl : Bounded l) {t : ℕ × ℕ × ℕ × ℕ × ℕ} (ht : t ∈ l) {m : ℕ}
    (hm : Listed m) : Listed (move t m) := by
  obtain ⟨h1, h2, h3, h4⟩ := hl t ht
  exact listed_swapBits h3 h4 (listed_swapBits h1 h2 hm)

/-! ### The matrix and the result of the check -/

/-- The integer matrix `A` of the operator. -/
def matrixA (i j : ℕ) : ℤ :=
  (weight plusTerms (mask i) j : ℤ) - weight minusTerms (mask i) j - if j = i then (diagonalTerm : ℤ) else 0

/-- The entries of `2^34 A - Λ Λᵀ`. -/
def defect (i j : ℕ) : ℤ := 2 ^ 34 * matrixA i j - ∑ k ∈ range 126, entry i k * entry j k

theorem abs_matrixA_le (i j : ℕ) : |matrixA i j| ≤ 2 ^ 30 := by
  have h1 := weight_le plusTerms (mask i) j
  have h2 := weight_le minusTerms (mask i) j
  have h3 : (plusTerms.map fun t => t.1).sum ≤ 2 ^ 29 := by decide +kernel
  have h4 : (minusTerms.map fun t => t.1).sum ≤ 2 ^ 29 := by decide +kernel
  have h5 : diagonalTerm ≤ 2 ^ 26 := by decide +kernel
  rw [matrixA, abs_le]
  split_ifs <;> constructor <;> omega

theorem abs_defect_le (i j : ℕ) : |defect i j| ≤ 2 ^ 70 := by
  have h1 : |∑ k ∈ range 126, entry i k * entry j k| ≤ ∑ k ∈ range 126, (2 : ℤ) ^ 62 := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    calc |entry i k| * |entry j k| ≤ 2 ^ 31 * 2 ^ 31 :=
          mul_le_mul (abs_entry_le i k) (abs_entry_le j k) (abs_nonneg _) (by positivity)
      _ = 2 ^ 62 := by norm_num
  have h2 := abs_matrixA_le i j
  rw [sum_const, card_range, abs_le] at h1
  rw [abs_le] at h2
  rw [defect, abs_le]
  simp only [nsmul_eq_mul] at h1
  constructor <;> push_cast at h1 <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem rest_eq {i : ℕ} (hi : i < 126) : rest i = ∑ j ∈ range 126, (defect i j + 2 ^ 31) * (base : ℤ) ^ j := by
  have hrow : ∀ l, Bounded l → (operatorRow l (mask i) : ℤ) =
      ∑ j ∈ range 126, (weight l (mask i) j : ℤ) * (base : ℤ) ^ j := by
    intro l hl
    rw [operatorRow_eq, act_eq_sum l (mask i) _ (fun j => base ^ j) fun t ht =>
      ⟨(listed_move hl ht (listed_mask hi)).1, xpow_eq _⟩]
    push_cast
    rfl
  have hrest : rest i = Int.subNatNat (17179869184 * operatorRow plusTerms (mask i) + 2147483648 * sumN 126 xpow)
      (17179869184 * (operatorRow minusTerms (mask i) + diagonalTerm * xpow i)) -
        sumZ (Nat.succ i) (fun k => Int.mul (entry i k) (column k)) := by
    have h1 : ∀ a b : ℤ, Int.sub a b = a - b := fun _ _ => rfl
    have h2 : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
    have h3 : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
    rw [rest, h1]
    simp only [h2, h3]
  rw [hrest, sum_entry_mul_column hi, Int.subNatNat_eq_coe, sumN_eq]
  push_cast
  rw [hrow _ bounded_plusTerms, hrow _ bounded_minusTerms]
  have hd : (diagonalTerm : ℤ) * (xpow i : ℤ) = ∑ j ∈ range 126, (if j = i then (diagonalTerm : ℤ) else 0) * (base : ℤ) ^ j := by
    simp [ite_mul, hi, xpow_eq]
  rw [hd, mul_add, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [defect, matrixA, xpow_eq]
  push_cast
  ring

theorem restDigit_eq (N j : ℕ) : restDigit N j = N / base ^ j % base := by
  change (N >>> (80 * j)) % 2 ^ 80 = _
  rw [Nat.shiftRight_eq_div_pow, pow_mul, base]

theorem digit_expansion (N n : ℕ) :
    N = ∑ k ∈ range n, restDigit N k * base ^ k + base ^ n * (N / base ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, restDigit_eq, pow_succ, ← Nat.div_div_eq_div_mul]
    have h := Nat.div_add_mod (N / base ^ n) base
    calc N = ∑ k ∈ range n, restDigit N k * base ^ k + base ^ n * (N / base ^ n) := ih
      _ = ∑ k ∈ range n, restDigit N k * base ^ k +
          base ^ n * (base * (N / base ^ n / base) + N / base ^ n % base) := by rw [h]
      _ = _ := by ring

theorem exists_rest {i : ℕ} (hi : i < 126) : ∃ N : ℕ, rest i = N ∧ digitsOk i N = true := by
  have h : ∀ z : ℤ, packedOk i z = true → ∃ N : ℕ, z = N ∧ digitsOk i N = true := by
    rintro (N | N) hN
    · exact ⟨N, rfl, hN⟩
    · exact absurd hN Bool.false_ne_true
  exact h _ (of_allTo rowOk_all i hi)

theorem restDigit_bounds {i N : ℕ} (hok : digitsOk i N = true) {k : ℕ} (hk : k < 126) :
    (i = k → 127 * 2 ^ 31 ≤ restDigit N k ∧ restDigit N k ≤ 2 ^ 79) ∧ (i ≠ k → restDigit N k ≤ 2 ^ 32) := by
  rw [digitsOk] at hok
  have h := of_allTo hok k hk
  by_cases hik : i = k
  · subst hik
    rw [show Nat.beq i i = true from Nat.beq_refl i, Bool.cond_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
    refine ⟨fun _ => ⟨le_trans (by norm_num) h.1, h.2⟩, fun hne => absurd rfl hne⟩
  · rw [show Nat.beq i k = false by rw [← Bool.not_eq_true, Nat.beq_eq]; exact hik, Bool.cond_false, Nat.ble_eq] at h
    exact ⟨fun he => absurd he hik, fun _ => h.trans (by norm_num)⟩

/-- The digits of the packed row are the entries of the matrix. -/
theorem defect_eq_digit {i N : ℕ} (hi : i < 126) (hN : rest i = N) (hok : digitsOk i N = true) {k : ℕ} (hk : k < 126) :
    defect i k + 2 ^ 31 = restDigit N k := by
  have hbase : (base : ℤ) = 2 ^ 80 := by rw [base]; norm_num
  have key : ∀ k < 126, (fun k => defect i k + 2 ^ 31 - (restDigit N k : ℤ)) k = 0 := by
    refine digits_unique (X := base) 126 _ (-((N / base ^ 126 : ℕ) : ℤ)) (fun k hk => ?_) ?_
    · have h1 := abs_defect_le i k
      have h2 : restDigit N k ≤ 2 ^ 79 := by
        by_cases hik : i = k
        · exact ((restDigit_bounds hok hk).1 hik).2
        · exact ((restDigit_bounds hok hk).2 hik).trans (by norm_num)
      rw [abs_le] at h1
      rw [hbase, abs_lt]
      constructor <;> omega
    · have h1 : (N : ℤ) =
          ∑ k ∈ range 126, (restDigit N k : ℤ) * (base : ℤ) ^ k + (base : ℤ) ^ 126 * ((N / base ^ 126 : ℕ) : ℤ) := by
        have h := congrArg (Nat.cast : ℕ → ℤ) (digit_expansion N 126)
        rw [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] at h
        simp_rw [Nat.cast_mul, Nat.cast_pow] at h
        exact h
      rw [rest_eq hi] at hN
      simp_rw [sub_mul]
      rw [sum_sub_distrib, hN]
      linear_combination h1
  exact sub_eq_zero.1 (key k hk)

/-- The result of the check: the matrix `2^34 A - Λ Λᵀ` is diagonally dominant. -/
theorem defect_bounds {i j : ℕ} (hi : i < 126) (hj : j < 126) :
    (i ≠ j → |defect i j| ≤ 2 ^ 31) ∧ (i = j → 126 * 2 ^ 31 ≤ defect i j) := by
  obtain ⟨N, hN, hok⟩ := exists_rest hi
  have h := defect_eq_digit hi hN hok hj
  obtain ⟨h1, h2⟩ := restDigit_bounds hok hj
  constructor
  · intro hij
    have := h2 hij
    rw [abs_le]
    constructor <;> omega
  · intro hij
    have := (h1 hij).1
    omega

/-- The site with the number `k`. -/
def siteOf (k : ℕ) : Fin 3 × Fin 3 := (Fin.ofNat 3 (k / 3), Fin.ofNat 3 k)

/-- The configuration of the mask `m`. -/
def config (m : ℕ) : Conf (Fin 3 × Fin 3) := fun c => m.testBit (3 * (c.1 : ℕ) + (c.2 : ℕ))

theorem land_shiftRight_one (m c : ℕ) : Nat.land (Nat.shiftRight m c) 1 = (m.testBit c).toNat := by
  change (m >>> c) &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ c) with h | h <;> simp [h]

theorem swapBits_testBit (a b m k : ℕ) :
    (swapBits a b m).testBit k = if k = a then m.testBit b else if k = b then m.testBit a else m.testBit k := by
  rw [swapBits, land_shiftRight_one, land_shiftRight_one]
  change (cond (Nat.beq _ _) m (m ^^^ (2 ^ a ^^^ 2 ^ b))).testBit k = _
  by_cases h : m.testBit a = m.testBit b
  · rw [h, show Nat.beq (m.testBit b).toNat (m.testBit b).toNat = true from Nat.beq_refl _, Bool.cond_true]
    by_cases ha : k = a
    · simp [ha, h]
    · by_cases hb : k = b <;> simp [ha, hb]
  · have h' : Nat.beq (m.testBit a).toNat (m.testBit b).toNat = false := by
      revert h; cases m.testBit a <;> cases m.testBit b <;> intro h <;> first | rfl | exact absurd rfl h
    have hab : a ≠ b := fun hab => h (by rw [hab])
    rw [h', Bool.cond_false, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow]
    by_cases ha : k = a
    · subst ha
      revert h; simp [hab.symm]; cases m.testBit k <;> cases m.testBit b <;> simp
    · by_cases hb : k = b
      · subst hb
        revert h; simp [ha, Ne.symm ha]; cases m.testBit k <;> cases m.testBit a <;> simp
      · simp [ha, hb, Ne.symm ha, Ne.symm hb]

theorem config_swapBits {a b : ℕ} (ha : a < 9) (hb : b < 9) (m : ℕ) :
    config (swapBits a b m) = config m ∘ Equiv.swap (siteOf a) (siteOf b) := by
  have hsite : ∀ k < 9, ∀ c : Fin 3 × Fin 3, (3 * (c.1 : ℕ) + (c.2 : ℕ) = k ↔ c = siteOf k) := by decide
  have hnum : ∀ k < 9, 3 * ((siteOf k).1 : ℕ) + ((siteOf k).2 : ℕ) = k := by decide
  funext c
  simp only [config, Function.comp_apply, swapBits_testBit, hsite a ha, hsite b hb, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [hnum b hb]
  · rw [hnum a ha]
  · rfl

/-! ### The orbits -/

/-- The function `F` at the masks with exchanged bits, summed over the images of the pair. -/
def pairSum (F : ℕ → ℂ) (m a b : ℕ) : ℂ := ∑ e ∈ range 8, F (swapBits (symm e a) (symm e b) m)

/-- The same for two pairs. -/
def quadSum (F : ℕ → ℂ) (m a b c d : ℕ) : ℂ :=
  ∑ e ∈ range 8, F (swapBits (symm e c) (symm e d) (swapBits (symm e a) (symm e b) m))

/-- The symmetries in the order of the table. -/
def symmOf (e : ℕ) : Bool × Bool × Bool := (e / 4 % 2 == 1, e / 2 % 2 == 1, e % 2 == 1)

theorem sum_symmetries {M : Type*} [AddCommMonoid M] (f : Bool × Bool × Bool → M) : ∑ e, f e = ∑ e ∈ range 8, f (symmOf e) := by
  refine (sum_bij (fun e _ => symmOf e) (fun _ _ => mem_univ _) ?_ ?_ fun _ _ => rfl).symm
  · decide
  · decide

theorem patchSymmetry_siteOf : ∀ e < 8, ∀ k < 9, patchSymmetry (symmOf e) (siteOf k) = siteOf (symm e k) ∧ symm e k < 9 := by
  decide

theorem siteOf_symm_ne : ∀ e < 8, ∀ a < 9, ∀ b < 9, a ≠ b → siteOf (symm e a) ≠ siteOf (symm e b) := by decide

theorem pairOrbit_mulVec {a b : ℕ} (ha : a < 9) (hb : b < 9) (hab : a ≠ b) (v : Conf (Fin 3 × Fin 3) → ℂ) (m : ℕ) :
    (pairOrbit a b *ᵥ v) (config m) = 1 / 2 * pairSum (fun m => v (config m)) m a b - 2 * v (config m) := by
  have h : ∀ e ∈ range 8, (exchange (patchSymmetry (symmOf e) (siteOf a)) (patchSymmetry (symmOf e) (siteOf b)) *ᵥ v) (config m) =
      1 / 2 * v (config (swapBits (symm e a) (symm e b) m)) - 1 / 4 * v (config m) := by
    intro e he
    have he := mem_range.1 he
    obtain ⟨h1, h1'⟩ := patchSymmetry_siteOf e he a ha
    obtain ⟨h2, h2'⟩ := patchSymmetry_siteOf e he b hb
    rw [h1, h2, exchange_mulVec (siteOf_symm_ne e he a ha b hb hab), config_swapBits h1' h2']
  change ((∑ e, exchange (patchSymmetry e (siteOf a)) (patchSymmetry e (siteOf b))) *ᵥ v) (config m) = _
  rw [sum_symmetries, Matrix.sum_mulVec, Finset.sum_apply, sum_congr rfl h, sum_sub_distrib, ← mul_sum, sum_const, card_range,
    pairSum, nsmul_eq_mul]
  push_cast
  ring

theorem quadOrbit_mulVec {a b c d : ℕ} (ha : a < 9) (hb : b < 9) (hc : c < 9) (hd : d < 9) (hab : a ≠ b) (hcd : c ≠ d)
    (v : Conf (Fin 3 × Fin 3) → ℂ) (m : ℕ) :
    (quadOrbit a b c d *ᵥ v) (config m) = 1 / 4 * quadSum (fun m => v (config m)) m a b c d -
      1 / 8 * pairSum (fun m => v (config m)) m a b - 1 / 8 * pairSum (fun m => v (config m)) m c d + 1 / 2 * v (config m) := by
  have h : ∀ e ∈ range 8, ((exchange (patchSymmetry (symmOf e) (siteOf a)) (patchSymmetry (symmOf e) (siteOf b)) *
        exchange (patchSymmetry (symmOf e) (siteOf c)) (patchSymmetry (symmOf e) (siteOf d))) *ᵥ v) (config m) =
      1 / 4 * v (config (swapBits (symm e c) (symm e d) (swapBits (symm e a) (symm e b) m))) -
        1 / 8 * v (config (swapBits (symm e a) (symm e b) m)) - 1 / 8 * v (config (swapBits (symm e c) (symm e d) m)) +
          1 / 16 * v (config m) := by
    intro e he
    have he := mem_range.1 he
    obtain ⟨h1, h1'⟩ := patchSymmetry_siteOf e he a ha
    obtain ⟨h2, h2'⟩ := patchSymmetry_siteOf e he b hb
    obtain ⟨h3, h3'⟩ := patchSymmetry_siteOf e he c hc
    obtain ⟨h4, h4'⟩ := patchSymmetry_siteOf e he d hd
    rw [h1, h2, h3, h4, ← Matrix.mulVec_mulVec, exchange_mulVec (siteOf_symm_ne e he a ha b hb hab),
      ← config_swapBits h1' h2', exchange_mulVec (siteOf_symm_ne e he c hc d hd hcd),
      exchange_mulVec (siteOf_symm_ne e he c hc d hd hcd), ← config_swapBits h3' h4', ← config_swapBits h3' h4']
    ring
  change ((∑ e, exchange (patchSymmetry e (siteOf a)) (patchSymmetry e (siteOf b)) *
    exchange (patchSymmetry e (siteOf c)) (patchSymmetry e (siteOf d))) *ᵥ v) (config m) = _
  rw [sum_symmetries, Matrix.sum_mulVec, Finset.sum_apply, sum_congr rfl h, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    ← mul_sum, ← mul_sum, ← mul_sum, sum_const, card_range, pairSum, pairSum, quadSum, nsmul_eq_mul]
  push_cast
  ring

theorem swapBits_comm (a b m : ℕ) : swapBits a b m = swapBits b a m := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [swapBits_testBit, swapBits_testBit]
  split_ifs with h1 h2 h2 <;> simp_all

theorem swapBits_zero (m : ℕ) : swapBits 0 0 m = m := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [swapBits_testBit]
  split_ifs with h <;> simp [h]

theorem symm_lt : ∀ e < 8, ∀ k < 9, symm e k < 9 := fun e he k hk => (patchSymmetry_siteOf e he k hk).2

theorem sum_range_eq_list {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ e ∈ range n, f e = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, List.range_succ]; simp

/-- The eight images of a pair, each as one number. -/
def pairCodes (a b : ℕ) : List ℕ :=
  (List.range 8).map fun e => if symm e a ≤ symm e b then 9 * symm e a + symm e b else 9 * symm e b + symm e a

theorem pairSum_eq_codes (F : ℕ → ℂ) (m : ℕ) {a b : ℕ} (ha : a < 9) (hb : b < 9) :
    pairSum F m a b = ((pairCodes a b).map fun k => F (swapBits (k / 9) (k % 9) m)).sum := by
  rw [pairSum, pairCodes, List.map_map, ← sum_range_eq_list]
  refine sum_congr rfl fun e he => ?_
  have h1 := symm_lt e (mem_range.1 he) a ha
  have h2 := symm_lt e (mem_range.1 he) b hb
  simp only [Function.comp_apply]
  split_ifs with h
  · rw [show (9 * symm e a + symm e b) / 9 = symm e a by omega, show (9 * symm e a + symm e b) % 9 = symm e b by omega]
  · rw [show (9 * symm e b + symm e a) / 9 = symm e b by omega, show (9 * symm e b + symm e a) % 9 = symm e a by omega,
      swapBits_comm]

/-- Pairs that are images of each other have the same sum. -/
theorem pairSum_eq_of_perm {F : ℕ → ℂ} {m a b a' b' : ℕ} (ha : a < 9) (hb : b < 9) (ha' : a' < 9) (hb' : b' < 9)
    (h : (pairCodes a b).Perm (pairCodes a' b')) : pairSum F m a b = pairSum F m a' b' := by
  rw [pairSum_eq_codes F m ha hb, pairSum_eq_codes F m ha' hb']
  exact (h.map _).sum_eq

theorem act_images (ps : List (ℕ × ℕ × ℕ)) (qs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (F : ℕ → ℂ) (m : ℕ) :
    act (images ps qs) F m = (ps.map fun t => (t.1 : ℂ) * pairSum F m t.2.1 t.2.2).sum +
      (qs.map fun t => (t.1 : ℂ) * quadSum F m t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).sum := by
  rw [act, images, List.map_append, List.sum_append]
  congr 1
  · induction ps with
    | nil => simp
    | cons t ps ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons, List.map_map, ← sum_range_eq_list,
        pairSum, mul_sum]
      congr 1
      refine sum_congr rfl fun e _ => ?_
      simp only [Function.comp_apply, move, swapBits_zero]
  · induction qs with
    | nil => simp
    | cons t qs ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons, List.map_map, ← sum_range_eq_list,
        quadSum, mul_sum]
      rfl

/-- The operator `K'` as an integer combination of exchanges. -/
theorem anchor_mulVec (v : Conf (Fin 3 × Fin 3) → ℂ) (m : ℕ) :
    2 ^ 27 * (anchor *ᵥ v) (config m) = act plusTerms (fun m => v (config m)) m - act minusTerms (fun m => v (config m)) m -
      105563776 * v (config m) := by
  rw [plusTerms, minusTerms, act_images, act_images]
  simp only [anchor, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [pairOrbit_mulVec (a := 1) (b := 4) (by norm_num) (by norm_num) (by norm_num),
    pairOrbit_mulVec (a := 0) (b := 1) (by norm_num) (by norm_num) (by norm_num),
    pairOrbit_mulVec (a := 0) (b := 4) (by norm_num) (by norm_num) (by norm_num),
    pairOrbit_mulVec (a := 1) (b := 5) (by norm_num) (by norm_num) (by norm_num),
    pairOrbit_mulVec (a := 0) (b := 2) (by norm_num) (by norm_num) (by norm_num),
    pairOrbit_mulVec (a := 3) (b := 5) (by norm_num) (by norm_num) (by norm_num)]
  simp (discharger := norm_num) only [quadOrbit_mulVec]
  generalize (fun m => v (config m)) = F
  generalize v (config m) = z
  have h15 : pairSum F m 1 5 = pairSum F m 1 3 :=
    pairSum_eq_of_perm (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h16 : pairSum F m 1 6 = pairSum F m 0 5 :=
    pairSum_eq_of_perm (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h23 : pairSum F m 2 3 = pairSum F m 0 5 :=
    pairSum_eq_of_perm (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h24 : pairSum F m 2 4 = pairSum F m 0 4 :=
    pairSum_eq_of_perm (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h25 : pairSum F m 2 5 = pairSum F m 0 1 :=
    pairSum_eq_of_perm (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h34 : pairSum F m 3 4 = pairSum F m 1 4 :=
    pairSum_eq_of_perm (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h35 : pairSum F m 3 5 = pairSum F m 1 7 :=
    pairSum_eq_of_perm (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h37 : pairSum F m 3 7 = pairSum F m 1 3 :=
    pairSum_eq_of_perm (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h45 : pairSum F m 4 5 = pairSum F m 1 4 :=
    pairSum_eq_of_perm (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h46 : pairSum F m 4 6 = pairSum F m 0 4 :=
    pairSum_eq_of_perm (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h47 : pairSum F m 4 7 = pairSum F m 1 4 :=
    pairSum_eq_of_perm (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  rw [h15, h16, h23, h24, h25, h34, h35, h37, h45, h46, h47]
  simp only [pairPlus, pairMinus, quadPlus, quadMinus, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

/-! ### `K'` is Hermitian and commutes with the total spin -/

theorem pairOrbit_isHermitian (a b : ℕ) : (pairOrbit a b).IsHermitian := by
  rw [pairOrbit, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact sum_congr rfl fun e _ => exchange_isHermitian _ _

theorem patchSymmetry_injective : ∀ e, Function.Injective (patchSymmetry e) := by
  unfold Function.Injective; decide

theorem quadOrbit_isHermitian {a b c d : ℕ} 
    (h : siteOf a ≠ siteOf c ∧ siteOf a ≠ siteOf d ∧ siteOf b ≠ siteOf c ∧ siteOf b ≠ siteOf d) : (quadOrbit a b c d).IsHermitian := by
  rw [quadOrbit, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine sum_congr rfl fun e _ => ?_
  have he := patchSymmetry_injective e
  dsimp only
  rw [Matrix.conjTranspose_mul, (exchange_isHermitian _ _).eq, (exchange_isHermitian _ _).eq]
  exact exchange_mul_comm (he.ne h.1.symm) (he.ne h.2.2.1.symm) (he.ne h.2.1.symm) (he.ne h.2.2.2.symm)

theorem quadOrbit_conjTranspose {a b c d : ℕ} 
    (h : siteOf a ≠ siteOf c ∧ siteOf a ≠ siteOf d ∧ siteOf b ≠ siteOf c ∧ siteOf b ≠ siteOf d) : (quadOrbit a b c d)ᴴ = quadOrbit a b c d :=
  quadOrbit_isHermitian h

theorem pairOrbit_commute (s : Fin 3) (a b : ℕ) : Commute (totalSpin s) (pairOrbit a b) :=
  Commute.sum_right _ _ _ fun _ _ => totalSpin_commute_exchange _ _ _

theorem quadOrbit_commute (s : Fin 3) (a b c d : ℕ) : Commute (totalSpin s) (quadOrbit a b c d) :=
  Commute.sum_right _ _ _ fun _ _ => Commute.mul_right (totalSpin_commute_exchange _ _ _) (totalSpin_commute_exchange _ _ _)

theorem anchor_commute (s : Fin 3) : totalSpin s * anchor = anchor * totalSpin s := by
  rw [anchor]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, (pairOrbit_commute s _ _).eq,
    (quadOrbit_commute s _ _ _ _).eq]

theorem anchor_isHermitian : anchor.IsHermitian := by
  rw [Matrix.IsHermitian, anchor]
  simp (discharger := decide) only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    (pairOrbit_isHermitian _ _).eq, quadOrbit_conjTranspose, star_ofNat, star_div₀, star_one, star_pow, star_neg]

/-! ### The sector -/

theorem num_siteOf : ∀ k < 9, 3 * ((siteOf k).1 : ℕ) + ((siteOf k).2 : ℕ) = k := by decide

theorem config_injective {m m' : ℕ} (hm : m < 512) (hm' : m' < 512) (h : config m = config m') : m = m' := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases hk : k < 9
  · have := congrFun h (siteOf k)
    rwa [config, config, num_siteOf k hk] at this
  · have h9 : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

theorem exists_config (x : Conf (Fin 3 × Fin 3)) : ∃ m < 512, config m = x := by
  have h : Function.Bijective fun m : Fin 512 => config m := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun m m' h => Fin.ext (config_injective m.2 m'.2 h), by simp⟩
  obtain ⟨m, hm⟩ := h.2 x
  exact ⟨m, m.2, hm⟩

/-- The number of the bits below `9`. -/
def bitCount (m : ℕ) : ℕ := sumN 9 fun k => Nat.land (Nat.shiftRight m k) 1

theorem upCount_config (m : ℕ) : upCount (config m) = bitCount m := by
  rw [bitCount, sumN_eq, upCount, card_filter, Fintype.sum_prod_type]
  have hb : ∀ b : Bool, (if b = true then 1 else 0) = b.toNat := by decide
  simp only [hb, Fin.sum_univ_three, sum_range_succ, sum_range_zero, land_shiftRight_one]
  simp only [config, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, mul_zero, mul_one, add_zero, Nat.reduceAdd, Nat.reduceMul,
    add_assoc]

theorem mask_check : allTo 512 (fun m => cond (Nat.beq (bitCount m) 4) (and (Nat.blt (pos m) 126) (Nat.beq (mask (pos m)) m)) true) =
    true := by decide +kernel

theorem bitCount_check : allTo 126 (fun i => Nat.beq (bitCount (mask i)) 4) = true := by decide +kernel

theorem listed_of_upCount {m : ℕ} (hm : m < 512) (h : upCount (config m) = 4) : Listed m := by
  have h1 := of_allTo mask_check m hm
  rw [upCount_config] at h
  rw [h, show Nat.beq 4 4 = true from rfl, Bool.cond_true] at h1
  simpa [Listed] using h1

theorem mask_lt (i : ℕ) : mask i < 512 := Nat.mod_lt _ (by norm_num)

/-- A sum over the configurations with four spins up is a sum over the numbers of the masks. -/
theorem sum_config_mask (f : Conf (Fin 3 × Fin 3) → ℂ) (hf : ∀ x, upCount x ≠ 4 → f x = 0) :
    ∑ x, f x = ∑ i ∈ range 126, f (config (mask i)) := by
  symm
  refine sum_of_injOn (fun i => config (mask i)) ?_ (by simp) ?_ fun _ _ => rfl
  · intro i hi j hj h
    have h := config_injective (mask_lt i) (mask_lt j) h
    rw [← pos_mask (mem_range.1 (mem_coe.1 hi)), h, pos_mask (mem_range.1 (mem_coe.1 hj))]
  · intro x _ hx
    refine hf x fun h4 => hx ?_
    obtain ⟨m, hm, rfl⟩ := exists_config x
    have h := listed_of_upCount hm h4
    exact ⟨pos m, mem_coe.2 (mem_range.2 h.1), by simp only [h.2]⟩

/-! ### The bound -/

/-- `2^27 (K' + 0.531764) = A + δ` on the configurations with four spins up. -/
theorem anchor_add_mulVec (v : Conf (Fin 3 × Fin 3) → ℂ) {i : ℕ} (hi : i < 126) :
    2 ^ 27 * ((anchor + (0.531764 : ℂ) • 1) *ᵥ v) (config (mask i)) =
      ∑ j ∈ range 126, (matrixA i j : ℂ) * v (config (mask j)) + (2 ^ 27 * 0.531764 - 71372155 : ℝ) * v (config (mask i)) := by
  have h : ∀ l, Bounded l → act l (fun m => v (config m)) (mask i) =
      ∑ j ∈ range 126, (weight l (mask i) j : ℂ) * v (config (mask j)) := fun l hl =>
    act_eq_sum l (mask i) _ (fun j => v (config (mask j))) fun t ht => by
      have h := listed_move hl ht (listed_mask hi)
      exact ⟨h.1, by rw [h.2]⟩
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, anchor_mulVec,
    h _ bounded_plusTerms, h _ bounded_minusTerms]
  have hd : (34191621 : ℂ) * v (config (mask i)) = ∑ j ∈ range 126, (if j = i then (34191621 : ℂ) else 0) * v (config (mask j)) := by
    simp [ite_mul, hi]
  have hA : ∑ j ∈ range 126, (matrixA i j : ℂ) * v (config (mask j)) =
      ∑ j ∈ range 126, (weight plusTerms (mask i) j : ℂ) * v (config (mask j)) -
        ∑ j ∈ range 126, (weight minusTerms (mask i) j : ℂ) * v (config (mask j)) - 34191621 * v (config (mask i)) := by
    rw [hd, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [matrixA, show diagonalTerm = 34191621 from rfl]
    push_cast
    ring
  rw [hA]
  push_cast
  ring

theorem nonnegOnSector_anchor : NonnegOnSector (anchor + (0.531764 : ℂ) • 1) 4 := by
  intro v hv
  set K := anchor + (0.531764 : ℂ) • (1 : Op (Fin 3 × Fin 3)) with hK
  set w : Fin 126 → ℂ := fun i => v (config (mask i)) with hw
  have h1 : star v ⬝ᵥ (K *ᵥ v) = ∑ i : Fin 126, conj (w i) * (K *ᵥ v) (config (mask i)) := by
    rw [dotProduct, sum_config_mask _ fun x hx => ?_, Finset.sum_range]
    · rfl
    · rw [Pi.star_apply, show v x = 0 from by_contra fun h => hx (hv x h), star_zero, zero_mul]
  have h2 := quadratic_form_nonneg (fun i j : Fin 126 => ((2 ^ 34 * matrixA i j : ℤ) : ℝ)) (fun i k : Fin 126 => (entry i k : ℝ))
    (e := 2 ^ 31) (by positivity) (fun i j hij => ?_) (fun i => ?_) w
  · have h3 : (2 : ℂ) ^ 61 * (star v ⬝ᵥ (K *ᵥ v)) =
        ∑ i : Fin 126, conj (w i) * ∑ j : Fin 126, (((2 ^ 34 * matrixA i j : ℤ) : ℝ) : ℂ) * w j +
          ((2 ^ 34 * (2 ^ 27 * 0.531764 - 71372155) * ∑ i : Fin 126, Complex.normSq (w i) : ℝ) : ℂ) := by
      rw [h1]
      push_cast
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have h := anchor_add_mulVec v i.2
      rw [← hK, Finset.sum_range] at h
      have h' : ∑ j : Fin 126, (17179869184 : ℂ) * (matrixA i j : ℂ) * w j = 17179869184 * ∑ j : Fin 126, (matrixA i j : ℂ) * v (config (mask j)) := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [hw]; ring
      rw [h', Complex.normSq_eq_conj_mul_self]
      push_cast at h
      linear_combination (2 ^ 34 * conj (w i)) * h
    have h4 := congrArg Complex.re h3
    rw [Complex.add_re, Complex.ofReal_re] at h4
    have h5 : 0 ≤ 2 ^ 34 * (2 ^ 27 * 0.531764 - 71372155) * ∑ i : Fin 126, Complex.normSq (w i) :=
      mul_nonneg (by norm_num) (sum_nonneg fun i _ => Complex.normSq_nonneg _)
    have h6 : ((2 : ℂ) ^ 61 * (star v ⬝ᵥ (K *ᵥ v))).re = 2 ^ 61 * (star v ⬝ᵥ (K *ᵥ v)).re := by
      rw [show (2 : ℂ) ^ 61 = ((2 ^ 61 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    rw [h6] at h4
    have h7 : 0 ≤ 2 ^ 61 * (star v ⬝ᵥ (K *ᵥ v)).re := h4 ▸ add_nonneg h2 h5
    exact nonneg_of_mul_nonneg_right h7 (by positivity)
  · have h := (defect_bounds i.2 j.2).1 (fun h => hij (Fin.ext h))
    rw [defect, Finset.sum_range] at h
    exact_mod_cast h
  · have h := (defect_bounds i.2 i.2).2 rfl
    rw [defect, Finset.sum_range] at h
    rw [Fintype.card_fin]
    exact_mod_cast h

end AnchorCheck

/-- **The bound `K' ≥ -0.531764`.** By spin symmetry it is enough to look at the `126` configurations with four spins up. There an exact factorization with integers shows that
the matrix is positive semidefinite. -/
theorem anchor_add_posSemidef : (anchor + (0.531764 : ℂ) • 1).PosSemidef := by
  refine posSemidef_of_nonnegOnSector (AnchorCheck.anchor_isHermitian.add ?_) (fun a => ?_) ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    norm_num
  · rw [mul_add, add_mul, AnchorCheck.anchor_commute, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  · exact AnchorCheck.nonnegOnSector_anchor

/-- The proof of `theorem_3_by_3_anchor`, see `MainTheorems.lean`. -/
theorem theorem_3_by_3_anchor_proof :
    (anchor + (0.531764 : ℂ) • 1).PosSemidef ∧
    ∀ (L : ℕ) [NeZero L], Even L → 4 ≤ L →
      ∑ t : Site L, embed (fun c : Fin 3 × Fin 3 => (t.1 + (c.1 : ℕ), t.2 + (c.2 : ℕ))) anchor =
        hamiltonian L (73 / 128 + 2842 / 2 ^ 20) :=
  ⟨anchor_add_posSemidef, fun _ _ hL h4 => sum_translates_anchor hL h4⟩

/-- The proof of `theorem_1_3_diagonal_ferromagnetism`, see `MainTheorems.lean`. -/
theorem theorem_1_3_diagonal_ferromagnetism_proof (h512 : NarrowStrip) (h3072 : RotatedStrip) :
    (∃ c > (1 / 1500 : ℝ), ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L → ∀ g : ℝ, 0 ≤ g → g ≤ 1 / 3 →
      c ≤ (groundMean (hamiltonian L g) (spin 0 (0, 0) * spin 0 (1, 1))).re) ∧
    (∃ c > (1 / 30 : ℝ), ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L → ∀ g : ℝ, 0 ≤ g → g ≤ 0.1045 →
      c ≤ (groundMean (hamiltonian L g) (spin 0 (0, 0) * spin 0 (1, 1))).re) ∧
    (∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], Even L → L₀ ≤ L → ∀ g : ℝ, 0 ≤ g → g ≤ 0.10 →
      energyDefect (groundState L g) ≤ 0.2981 * g) :=
  diagonal_ferromagnetism_of_anchor anchor_add_posSemidef h512 h3072

end J1J2NeelLRO
