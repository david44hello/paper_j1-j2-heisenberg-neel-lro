-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Strip.Torus
public import J1J2NeelLRO.Strip.Cell
public import J1J2NeelLRO.Strip.Drift
public import J1J2NeelLRO.Strip.Gates
import all J1J2NeelLRO.Strip.Torus
import all J1J2NeelLRO.Strip.Blocks
import all J1J2NeelLRO.Strip.Slab
import all J1J2NeelLRO.Strip.Chain

/-!
# The energy of a patch of strips
-/

public section

open Matrix Finset Complex
open scoped ComplexOrder

namespace J1J2NeelLRO

/-! ### Sums over the columns and the rows of a patch -/

/-- The columns in pairs. -/
private theorem sum_range_two_mul (f : ℕ → ℝ) (n : ℕ) :
    ∑ X ∈ range (2 * n), f X = ∑ j ∈ range n, ∑ x ∈ range 2, f (2 * j + x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    simp [sum_range_succ, add_assoc]

/-- The rows in seams of twelve rows, without the first and the last six rows. -/
private theorem sum_rows_eq (f : ℕ → ℝ) (K : ℕ) :
    ∑ Y ∈ range (12 * K + 6), f Y = ∑ Y ∈ range 6, f Y + ∑ k ∈ range K, ∑ h ∈ Ico 6 18, f (12 * k + h) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 12 * (K + 1) + 6 = (12 * K + 6) + 12 by ring, sum_range_add, ih, sum_range_succ _ K, add_assoc]
    rw [sum_Ico_eq_sum_range]
    simp only [add_assoc]

private theorem sum_rows_le (f : ℕ → ℝ) (c : ℝ) (hf : ∀ Y, f Y ≤ c) (K : ℕ) :
    ∑ Y ∈ range (12 * (K + 1)), f Y ≤ 12 * c + ∑ k ∈ range K, ∑ h ∈ Ico 6 18, f (12 * k + h) := by
  rw [show 12 * (K + 1) = (12 * K + 6) + 6 by ring, sum_range_add, sum_rows_eq]
  have h1 : ∑ Y ∈ range 6, f Y ≤ 6 * c := by
    calc _ ≤ ∑ _Y ∈ range 6, c := sum_le_sum fun Y _ => hf Y
      _ = 6 * c := by simp
  have h2 : ∑ Y ∈ range 6, f (12 * K + 6 + Y) ≤ 6 * c := by
    calc _ ≤ ∑ _Y ∈ range 6, c := sum_le_sum fun Y _ => hf _
      _ = 6 * c := by simp
  linarith

/-- The sum over a patch: the first and the last six rows, and the seam cells. -/
private theorem sum_patch_le (f : ℕ → ℕ → ℝ) (hf : ∀ X Y, f X Y ≤ 1 / 2) (n K : ℕ) (C : ℕ → ℝ)
    (hC : ∀ k < K, ∀ j < n, ∑ x ∈ range 2, ∑ h ∈ Ico 6 18, f (2 * j + x) (12 * k + h) ≤ C j) :
    ∑ X ∈ range (2 * n), ∑ Y ∈ range (12 * (K + 1)), f X Y ≤ 12 * n + K * ∑ j ∈ range n, C j := by
  calc ∑ X ∈ range (2 * n), ∑ Y ∈ range (12 * (K + 1)), f X Y
      ≤ ∑ X ∈ range (2 * n), (12 * (1 / 2) + ∑ k ∈ range K, ∑ h ∈ Ico 6 18, f X (12 * k + h)) :=
        sum_le_sum fun X _ => sum_rows_le _ _ (hf X) K
    _ = 12 * n + ∑ X ∈ range (2 * n), ∑ k ∈ range K, ∑ h ∈ Ico 6 18, f X (12 * k + h) := by
        rw [sum_add_distrib]
        simp only [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring
    _ = 12 * n + ∑ k ∈ range K, ∑ j ∈ range n, ∑ x ∈ range 2, ∑ h ∈ Ico 6 18, f (2 * j + x) (12 * k + h) := by
        rw [sum_comm]
        congr 1
        exact sum_congr rfl fun k _ => sum_range_two_mul (fun X => ∑ h ∈ Ico 6 18, f X (12 * k + h)) n
    _ ≤ 12 * n + ∑ _k ∈ range K, ∑ j ∈ range n, C j := by
        gcongr with k hk j hj
        exact hC k (mem_range.mp hk) j (mem_range.mp hj)
    _ = _ := by simp

/-- The sum over the cells of a strip of a constant, the drift, and a term of the last cell. -/
private theorem sum_cells (r c a : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ range n, (r + a * j - if j + 1 = n then c else 0) = n * r + a * (n * (n - 1) / 2) - c := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h (l : ℕ) : ∑ j ∈ range l, (r + a * j) = l * r + a * (l * (l - 1) / 2) := by
    induction l with
    | zero => simp
    | succ l ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [sum_sub_distrib, h, sum_ite, sum_const_zero, add_zero]
  congr 1
  rw [show (range (m + 1)).filter (fun j => j + 1 = m + 1) = {m} by ext j; simp]
  simp

/-! ### The bonds of a rectangle -/

section Bonds
variable {M N : ℕ}

/-- The value of `E` at the bond that starts at `(X, Y)` and has the direction `d`, and zero if one end is not in the rectangle. -/
private noncomputable def bondAt (E : Fin M × Fin N → Fin M × Fin N → ℝ) (d : ℤ × ℤ) (X Y : ℕ) : ℝ :=
  ∑ u, ∑ v, if (u.1 : ℕ) = X ∧ (u.2 : ℕ) = Y ∧ ((v.1 : ℕ) : ℤ) = X + d.1 ∧ ((v.2 : ℕ) : ℤ) = Y + d.2 then E u v else 0

private theorem bondAt_eq (E : Fin M × Fin N → Fin M × Fin N → ℝ) {d : ℤ × ℤ} {X Y : ℕ} (u v : Fin M × Fin N)
    (h1 : (u.1 : ℕ) = X) (h2 : (u.2 : ℕ) = Y) (h3 : ((v.1 : ℕ) : ℤ) = X + d.1) (h4 : ((v.2 : ℕ) : ℤ) = Y + d.2) :
    bondAt E d X Y = E u v := by
  unfold bondAt
  rw [Fintype.sum_eq_single u, Fintype.sum_eq_single v]
  · rw [ite_eq_left ⟨h1, h2, h3, h4⟩]
  · intro v' hv'
    refine ite_eq_right fun h => hv' ?_
    ext
    · have := h.2.2.1; omega
    · have := h.2.2.2; omega
  · intro u' hu'
    refine sum_eq_zero fun v' _ => ite_eq_right fun h => hu' ?_
    ext
    · have := h.1; omega
    · have := h.2.1; omega

private theorem bondAt_eq_zero (E : Fin M × Fin N → Fin M × Fin N → ℝ) {d : ℤ × ℤ} {X Y : ℕ}
    (h : ∀ u v : Fin M × Fin N, ¬ ((u.1 : ℕ) = X ∧ (u.2 : ℕ) = Y ∧ ((v.1 : ℕ) : ℤ) = X + d.1 ∧ ((v.2 : ℕ) : ℤ) = Y + d.2)) :
    bondAt E d X Y = 0 :=
  sum_eq_zero fun u _ => sum_eq_zero fun v _ => ite_eq_right (h u v)

private theorem bondAt_le {E : Fin M × Fin N → Fin M × Fin N → ℝ} {c : ℝ} (hc : 0 ≤ c) (hE : ∀ u v, u ≠ v → E u v ≤ c)
    {d : ℤ × ℤ} (hd : d ≠ 0) (X Y : ℕ) : bondAt E d X Y ≤ c := by
  by_cases h : ∃ u v : Fin M × Fin N,
      (u.1 : ℕ) = X ∧ (u.2 : ℕ) = Y ∧ ((v.1 : ℕ) : ℤ) = X + d.1 ∧ ((v.2 : ℕ) : ℤ) = Y + d.2
  · obtain ⟨u, v, h1, h2, h3, h4⟩ := h
    rw [bondAt_eq E u v h1 h2 h3 h4]
    refine hE u v fun huv => hd ?_
    subst huv
    ext
    · simp only [Prod.fst_zero]; omega
    · simp only [Prod.snd_zero]; omega
  · rw [bondAt_eq_zero E fun u v huv => h ⟨u, v, huv⟩]
    exact hc

private theorem sum_bondAt (E : Fin M × Fin N → Fin M × Fin N → ℝ) (d : ℤ × ℤ) :
    ∑ X ∈ range M, ∑ Y ∈ range N, bondAt E d X Y =
      ∑ u, ∑ v, if (((v.1 : ℕ) : ℤ), ((v.2 : ℕ) : ℤ)) = (((u.1 : ℕ) : ℤ), ((u.2 : ℕ) : ℤ)) + d then E u v else 0 := by
  unfold bondAt
  rw [← Fin.sum_univ_eq_sum_range (fun X => ∑ Y ∈ range N, ∑ u : Fin M × Fin N, ∑ v : Fin M × Fin N, _) M]
  simp_rw [← Fin.sum_univ_eq_sum_range (fun Y => ∑ u : Fin M × Fin N, ∑ v : Fin M × Fin N, _) N]
  rw [← Fintype.sum_prod_type'
    (f := fun (X : Fin M) (Y : Fin N) => ∑ u : Fin M × Fin N, ∑ v : Fin M × Fin N,
      if (u.1 : ℕ) = X ∧ (u.2 : ℕ) = Y ∧ ((v.1 : ℕ) : ℤ) = (X : ℕ) + d.1 ∧ ((v.2 : ℕ) : ℤ) = (Y : ℕ) + d.2 then E u v else 0)]
  refine sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_eq_single w]
  · refine sum_congr rfl fun v _ => ?_
    simp [Prod.ext_iff]
  · intro u hu
    refine sum_eq_zero fun v _ => ite_eq_right fun h => hu ?_
    ext
    · exact h.1
    · exact h.2.1

/-- The energy of a rectangle as a sum over the base points of the bonds. -/
private theorem half_sum_rectCoupling (g : ℝ) (E : Fin M × Fin N → Fin M × Fin N → ℝ) (hE : ∀ u v, E u v = E v u) :
    1 / 2 * ∑ u, ∑ v, rectCoupling g M N u v * E u v =
      ∑ X ∈ range M, ∑ Y ∈ range N, (bondAt E (1, 0) X Y + bondAt E (0, 1) X Y) +
        g * ∑ X ∈ range M, ∑ Y ∈ range N, (bondAt E (1, 1) X Y + bondAt E (1, -1) X Y) := by
  simp only [sum_add_distrib, sum_bondAt]
  have hs (d : ℤ × ℤ) :
      ∑ u : Fin M × Fin N, ∑ v : Fin M × Fin N,
        (if (((u.1 : ℕ) : ℤ), ((u.2 : ℕ) : ℤ)) = (((v.1 : ℕ) : ℤ), ((v.2 : ℕ) : ℤ)) + d then E u v else 0) =
      ∑ u : Fin M × Fin N, ∑ v : Fin M × Fin N,
        if (((v.1 : ℕ) : ℤ), ((v.2 : ℕ) : ℤ)) = (((u.1 : ℕ) : ℤ), ((u.2 : ℕ) : ℤ)) + d then E u v else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [hE v u]
  have hterm (u v : Fin M × Fin N) : rectCoupling g M N u v * E u v =
      ((if (((v.1 : ℕ) : ℤ), ((v.2 : ℕ) : ℤ)) = (((u.1 : ℕ) : ℤ), ((u.2 : ℕ) : ℤ)) + (1, 0) then E u v else 0) +
        (if (((v.1 : ℕ) : ℤ), ((v.2 : ℕ) : ℤ)) = (((u.1 : ℕ) : ℤ), ((u.2 : ℕ) : ℤ)) + (0, 1) then E u v else 0) +
        (if (((u.1 : ℕ) : ℤ), ((u.2 : ℕ) : ℤ)) = (((v.1 : ℕ) : ℤ), ((v.2 : ℕ) : ℤ)) + (1, 0) then E u v else 0) +
        (if (((u.1 : ℕ) : ℤ), ((u.2 : ℕ) : ℤ)) = (((v.1 : ℕ) : ℤ), ((v.2 : ℕ) : ℤ)) + (0, 1) then E u v else 0)) +
      g * ((if (((v.1 : ℕ) : ℤ), ((v.2 : ℕ) : ℤ)) = (((u.1 : ℕ) : ℤ), ((u.2 : ℕ) : ℤ)) + (1, 1) then E u v else 0) +
        (if (((v.1 : ℕ) : ℤ), ((v.2 : ℕ) : ℤ)) = (((u.1 : ℕ) : ℤ), ((u.2 : ℕ) : ℤ)) + (1, -1) then E u v else 0) +
        (if (((u.1 : ℕ) : ℤ), ((u.2 : ℕ) : ℤ)) = (((v.1 : ℕ) : ℤ), ((v.2 : ℕ) : ℤ)) + (1, 1) then E u v else 0) +
        (if (((u.1 : ℕ) : ℤ), ((u.2 : ℕ) : ℤ)) = (((v.1 : ℕ) : ℤ), ((v.2 : ℕ) : ℤ)) + (1, -1) then E u v else 0)) := by
    unfold rectCoupling planeCoupling
    simp only [add_mul, mul_assoc, ite_mul, one_mul, zero_mul]
  simp only [hterm, sum_add_distrib, ← mul_sum, hs]
  ring

end Bonds

/-! ### The sites of a patch -/

/-- The cell and the number in the cell of a site of the window. -/
private def winIdx (w : Window) : Fin 2 × Fin 2 × Fin 24 :=
  (⟨(w.2 : ℕ) / 12, by have := w.2.isLt; omega⟩, ⟨(w.1 : ℕ) / 2, by have := w.1.isLt; omega⟩,
    ⟨12 * ((w.1 : ℕ) % 2) + (w.2 : ℕ) % 12, by omega⟩)

private theorem winIdx_windowSite (k j : Fin 2) (i : Fin 24) : winIdx (windowSite k j i) = (k, j, i) := by
  have hk := k.isLt
  have hj := j.isLt
  have hi := i.isLt
  ext <;> simp [winIdx, windowSite] <;> omega

private theorem windowSite_winIdx (w : Window) : windowSite (winIdx w).1 (winIdx w).2.1 (winIdx w).2.2 = w := by
  have h1 := w.1.isLt
  have h2 := w.2.isLt
  ext <;> simp [winIdx, windowSite] <;> omega

private theorem winIdx_injective : Function.Injective winIdx := fun v w h => by
  rw [← windowSite_winIdx v, ← windowSite_winIdx w, h]

/-- The window at the strips `k, k + 1` and the cells `j, j + 1` of a slab. -/
private def winMap {K N : ℕ} (k j : ℕ) (hk : k + 1 < K) (hj : j + 1 < N) (w : Window) : Fin K × Fin N × Fin 24 :=
  (⟨k + (w.2 : ℕ) / 12, by have := w.2.isLt; omega⟩, ⟨j + (w.1 : ℕ) / 2, by have := w.1.isLt; omega⟩,
    ⟨12 * ((w.1 : ℕ) % 2) + (w.2 : ℕ) % 12, by omega⟩)

private theorem winMap_eq {K N : ℕ} (k j : ℕ) (hk : k + 1 < K) (hj : j + 1 < N) :
    winMap k j hk hj = slabWindow k j hk hj ∘ winIdx := rfl

private theorem winMap_injective {K N : ℕ} (k j : ℕ) (hk : k + 1 < K) (hj : j + 1 < N) :
    Function.Injective (winMap k j hk hj) := by
  rw [winMap_eq]
  exact (slabWindow_injective k j hk hj).comp winIdx_injective

/-- The sites of the rectangle in the slab: the row `12 k + y` belongs to the strip `k`, the column `2 j + x` to the cell `j`. The slab
has one cell more than the rectangle. -/
private def rectMap {n K : ℕ} (u : Fin (2 * n) × Fin (12 * K)) : Fin K × Fin (n + 1) × Fin 24 :=
  (⟨(u.2 : ℕ) / 12, by have := u.2.isLt; omega⟩, ⟨(u.1 : ℕ) / 2, by have := u.1.isLt; omega⟩,
    ⟨12 * ((u.1 : ℕ) % 2) + (u.2 : ℕ) % 12, by omega⟩)

private theorem rectMap_injective {n K : ℕ} : Function.Injective (rectMap (n := n) (K := K)) := fun u v h => by
  simp only [rectMap, Prod.mk.injEq, Fin.mk.injEq] at h
  ext <;> omega

/-- The sites of the gate at the seam between the strips `k, k + 1` and the cell `j`. -/
private def gateMap {K N : ℕ} (i : Fin K × Fin N) (q : Fin 2 × Fin 4) : Fin (K + 1) × Fin N × Fin 24 :=
  (⟨(i.1 : ℕ) + (10 + (q.2 : ℕ)) / 12, by have := i.1.isLt; have := q.2.isLt; omega⟩, i.2,
    ⟨12 * (q.1 : ℕ) + (10 + (q.2 : ℕ)) % 12, by have := q.1.isLt; omega⟩)

private theorem gateMap_injective {K N : ℕ} (i : Fin K × Fin N) : Function.Injective (gateMap i) := fun p q h => by
  simp only [gateMap, Prod.mk.injEq, Fin.mk.injEq] at h
  have := p.1.isLt; have := q.1.isLt; have := p.2.isLt; have := q.2.isLt
  ext <;> omega

private theorem gateMap_ne {K N : ℕ} {i i' : Fin K × Fin N} (h : i ≠ i') (p q : Fin 2 × Fin 4) : gateMap i p ≠ gateMap i' q := by
  intro he
  simp only [gateMap, Prod.mk.injEq, Fin.mk.injEq] at he
  have := p.1.isLt; have := q.1.isLt; have := p.2.isLt; have := q.2.isLt
  refine h (Prod.ext (Fin.ext ?_) he.2.1)
  omega

/-! ### The gates -/

section Gates
variable {K N : ℕ} (G : Op (Fin 2 × Fin 4))

/-- The two gates of the window. -/
private def seamMap (a : Fin 2) (q : Fin 2 × Fin 4) : Window := (Fin.ofNat 4 (2 * a + q.1), Fin.ofNat 24 (10 + q.2))

private theorem seamMap_injective (a : Fin 2) : Function.Injective (seamMap a) := fun p q h => by
  simp only [seamMap, Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at h
  have := p.1.isLt; have := q.1.isLt; have := p.2.isLt; have := q.2.isLt; have := a.isLt
  ext <;> omega

private theorem seamGates_eq : seamGates G = embed (seamMap 0) G * embed (seamMap 1) G := by
  have h0 : (fun q : Fin 2 × Fin 4 => ((Fin.ofNat 4 q.1, Fin.ofNat 24 (10 + q.2)) : Window)) = seamMap 0 := by
    funext q; simp [seamMap]
  have h1 : (fun q : Fin 2 × Fin 4 => ((Fin.ofNat 4 (2 + q.1), Fin.ofNat 24 (10 + q.2)) : Window)) = seamMap 1 := by
    funext q; simp [seamMap]
  unfold seamGates
  rw [h0, h1]

private theorem embed_unitary {A V : Type*} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V] {φ : A → V}
    (hφ : Function.Injective φ) {b : Op A} (hb : bᴴ * b = 1) : (embed φ b)ᴴ * embed φ b = 1 := by
  rw [embed_conjTranspose, embed_mul hφ, hb, embed_one]

private theorem seamGates_unitary {G : Op (Fin 2 × Fin 4)} (hG : Gᴴ * G = 1) : (seamGates G)ᴴ * seamGates G = 1 := by
  rw [seamGates_eq, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (embed (seamMap 0) G),
    embed_unitary (seamMap_injective 0) hG, Matrix.one_mul, embed_unitary (seamMap_injective 1) hG]

private theorem embed_commute_exchange {A V : Type*} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V] {φ : A → V}
    (hφ : Function.Injective φ) (b : Op A) {i j : V} (hi : ∀ a, φ a ≠ i) (hj : ∀ a, φ a ≠ j) :
    embed φ b * exchange i j = exchange i j * embed φ b := by
  simp only [exchange, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [← Matrix.mul_assoc, embed_commute_spin hφ b hi, Matrix.mul_assoc, embed_commute_spin hφ b hj, Matrix.mul_assoc]

/-- The gates of the window act on the rows `10, …, 13`. -/
private theorem seamGates_commute_exchange {u v : Window} (hu : (u.2 : ℕ) < 10 ∨ 14 ≤ (u.2 : ℕ))
    (hv : (v.2 : ℕ) < 10 ∨ 14 ≤ (v.2 : ℕ)) : seamGates G * exchange u v = exchange u v * seamGates G := by
  have h (a : Fin 2) {w : Window} (hw : (w.2 : ℕ) < 10 ∨ 14 ≤ (w.2 : ℕ)) (q : Fin 2 × Fin 4) : seamMap a q ≠ w := by
    rintro rfl
    simp only [seamMap, Fin.val_ofNat] at hw
    have := q.2.isLt
    omega
  rw [seamGates_eq, Matrix.mul_assoc, embed_commute_exchange (seamMap_injective 1) G (h 1 hu) (h 1 hv), ← Matrix.mul_assoc,
    embed_commute_exchange (seamMap_injective 0) G (h 0 hu) (h 0 hv), Matrix.mul_assoc]

/-- The gate at one cell of one seam. -/
private def gateOp (i : Fin K × Fin N) : Op (Fin (K + 1) × Fin N × Fin 24) := embed (gateMap i) G

private theorem gateOp_commute (i i' : Fin K × Fin N) : Commute (gateOp G i) (gateOp G i') := by
  by_cases h : i = i'
  · rw [h]
  · exact embed_commute (gateMap_injective i) (gateMap_injective i') (gateMap_ne h) G G

/-- The product of all gates. -/
private noncomputable def allGates (K N : ℕ) (G : Op (Fin 2 × Fin 4)) : Op (Fin (K + 1) × Fin N × Fin 24) :=
  (univ : Finset (Fin K × Fin N)).noncommProd (gateOp G) fun i _ j _ _ => gateOp_commute G i j

variable {G}

private theorem allGates_unitary (hG : Gᴴ * G = 1) : (allGates K N G)ᴴ * allGates K N G = 1 :=
  noncommProd_unitary univ (gateOp G) (fun i _ => embed_unitary (gateMap_injective i) hG) (gateOp_commute G)

/-- Only the two gates of the window act on a bond of the window. -/
private theorem allGates_conj (hG : Gᴴ * G = 1) {k j : ℕ} (hk : k < K) (hj : j + 1 < N) {u v : Window}
    (hu : 2 ≤ (u.2 : ℕ) ∧ (u.2 : ℕ) < 22) (hv : 2 ≤ (v.2 : ℕ) ∧ (v.2 : ℕ) < 22) :
    (allGates K N G)ᴴ * exchange (winMap k j (Nat.succ_lt_succ hk) hj u) (winMap k j (Nat.succ_lt_succ hk) hj v) * allGates K N G =
      embed (winMap k j (Nat.succ_lt_succ hk) hj) ((seamGates G)ᴴ * exchange u v * seamGates G) := by
  classical
  set φ := winMap k j (Nat.succ_lt_succ hk) hj with hφdef
  have hφ : Function.Injective φ := winMap_injective _ _ _ _
  let i₀ : Fin K × Fin N := (⟨k, hk⟩, ⟨j, by omega⟩)
  let i₁ : Fin K × Fin N := (⟨k, hk⟩, ⟨j + 1, hj⟩)
  have hne : i₀ ∉ ({i₁} : Finset (Fin K × Fin N)) := by simp [i₀, i₁]
  have hout {i : Fin K × Fin N} (hi : i ∉ ({i₀, i₁} : Finset (Fin K × Fin N)))
      {w : Window} (hw : 2 ≤ (w.2 : ℕ) ∧ (w.2 : ℕ) < 22) (q : Fin 2 × Fin 4) : gateMap i q ≠ φ w := by
    intro he
    simp only [gateMap, hφdef, winMap, Prod.mk.injEq, Fin.ext_iff] at he
    simp only [i₀, i₁, mem_insert, mem_singleton, Prod.ext_iff, Fin.ext_iff, not_or, not_and] at hi
    have := q.1.isLt; have := q.2.isLt; have := w.1.isLt; have := w.2.isLt
    omega
  unfold allGates
  have hprod : ({i₀, i₁} : Finset (Fin K × Fin N)).noncommProd (gateOp G) (fun i _ j _ _ => gateOp_commute G i j) =
      gateOp G i₀ * gateOp G i₁ :=
    (noncommProd_insert_of_notMem _ _ _ _ hne).trans (by rw [noncommProd_singleton])
  rw [conj_noncommProd univ ({i₀, i₁} : Finset (Fin K × Fin N)) (subset_univ _) (gateOp G)
    (fun i _ => embed_unitary (gateMap_injective i) hG) (gateOp_commute G)
    (fun i _ hi => embed_commute_exchange (gateMap_injective i) G (hout hi hu) (hout hi hv)), hprod]
  have h0 : gateOp G i₀ = embed φ (embed (seamMap 0) G) := by
    rw [embed_embed hφ (seamMap_injective 0)]
    unfold gateOp
    congr 1
    funext q
    have := q.1.isLt; have := q.2.isLt
    ext <;> simp [i₀, gateMap, hφdef, winMap, seamMap] <;> omega
  have h1 : gateOp G i₁ = embed φ (embed (seamMap 1) G) := by
    rw [embed_embed hφ (seamMap_injective 1)]
    unfold gateOp
    congr 1
    funext q
    have := q.1.isLt; have := q.2.isLt
    ext <;> simp [i₁, gateMap, hφdef, winMap, seamMap] <;> omega
  rw [h0, h1, embed_mul hφ, ← seamGates_eq, ← embed_exchange hφ, embed_conjTranspose, embed_mul hφ, embed_mul hφ]

end Gates

/-! ### The state of a window -/

section State
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {A : Conf (Fin 24) → Matrix κ κ ℂ}

private theorem transfer_iterate_isState (hA : ∑ s, A s * (A s)ᴴ = 1) {σ : Matrix κ κ ℂ} (hσ : IsState σ) (j : ℕ) :
    IsState ((transfer A)^[j] σ) := by
  induction j with
  | zero => exact hσ
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨transfer_posSemidef ih.1, (trace_transfer hA _).trans ih.2⟩

/-- The expectation of an operator on the window at the strips `k, k + 1` and the cells `j, j + 1`. -/
private theorem trace_slabState_winMap (hA : ∑ s, A s * (A s)ᴴ = 1) {K N : ℕ} {σ : Matrix κ κ ℂ} (hσ : σ.trace = 1)
    (k j : ℕ) (hk : k + 1 < K) (hj : j + 1 < N) (X : Op Window) :
    (slabState A N (fun _ : Fin K => σ) * embed (winMap k j hk hj) X).trace =
      (slabState A 2 ![(transfer A)^[j] σ, (transfer A)^[j] σ] * embed winIdx X).trace := by
  rw [winMap_eq, ← embed_embed (slabWindow_injective k j hk hj) winIdx_injective,
    trace_slabState_window hA (fun _ => hσ) k j hk hj]
  congr 3
  funext a
  fin_cases a <;> rfl

/-- Slabs of two strips and two cells, on the sites of the window. -/
private theorem trace_stripState {D : ℕ} (B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ) (p : Fin D → ℝ) (X : Op Window) :
    (slabState (cellTensor B) 2 ![diagonal (fun a => (p a : ℂ)), diagonal (fun a => (p a : ℂ))] * embed winIdx X).trace =
      (stripState B p * X).trace := by
  let e : Conf (Fin 2 × Fin 2 × Fin 24) ≃ Conf Window :=
    { toFun := fun x => x ∘ winIdx
      invFun := fun s q => s (windowSite q.1 q.2.1 q.2.2)
      left_inv := fun x => by funext q; simp [winIdx_windowSite]
      right_inv := fun s => by funext w; simp [windowSite_winIdx] }
  have hslab (x y : Conf (Fin 2 × Fin 2 × Fin 24)) :
      slabState (cellTensor B) 2 ![diagonal (fun a => (p a : ℂ)), diagonal (fun a => (p a : ℂ))] x y =
        stripState B p (e x) (e y) := by
    unfold slabState stripState
    refine prod_congr rfl fun k _ => ?_
    have hc (z : Conf (Fin 2 × Fin 2 × Fin 24)) : chainProd (cellTensor B) (fun j i => z (k, j, i)) =
        cellTensor B (e z ∘ windowSite k 0) * cellTensor B (e z ∘ windowSite k 1) := by
      have h (j : Fin 2) : e z ∘ windowSite k j = fun i => z (k, j, i) := by
        funext i
        simp [e, winIdx_windowSite]
      rw [h, h]
      simp [chainProd, List.ofFn_succ]
    have hd : (![diagonal (fun a => (p a : ℂ)), diagonal (fun a => (p a : ℂ))] : Fin 2 → Matrix (Fin D) (Fin D) ℂ) k =
        diagonal (fun a => (p a : ℂ)) := by
      fin_cases k <;> rfl
    rw [hc, hc, hd, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hemb (x y : Conf (Fin 2 × Fin 2 × Fin 24)) : embed winIdx X x y = X (e x) (e y) := by
    unfold embed
    refine ite_eq_left fun q hq => absurd (winIdx_windowSite q.1 q.2.1 q.2.2).symm (hq _)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Fintype.sum_equiv e _ _ fun x => Fintype.sum_equiv e _ _ fun y => ?_
  rw [hslab, hemb]

/-- The drift changes the energy of a bond by at most `2 η`. -/
private theorem drift_window (hA : ∑ s, A s * (A s)ᴴ = 1) {ρ σ P Q : Matrix κ κ ℂ} (hρ : IsState ρ) (hσ : IsState σ)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (h : ρ - σ = P - Q) {η : ℝ} (hPη : P.trace.re ≤ η) (hQη : Q.trace.re ≤ η)
    {U : Op Window} (hU : Uᴴ * U = 1) {u v : Window} (huv : u ≠ v) :
    (slabState A 2 ![ρ, ρ] * embed winIdx (Uᴴ * exchange u v * U)).trace.re ≤
      (slabState A 2 ![σ, σ] * embed winIdx (Uᴴ * exchange u v * U)).trace.re + 2 * η := by
  set Z := Uᴴ * exchange u v * U with hZ
  have h1 : ((1 / 4 : ℂ) • 1 - Z).PosSemidef := by
    have := (quarter_sub_exchange_posSemidef huv).conjTranspose_mul_mul_same U
    rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU, ← hZ] at this
  have h2 : (1 - ((1 / 4 : ℂ) • 1 - Z)).PosSemidef := by
    have := (exchange_add_posSemidef huv).conjTranspose_mul_mul_same U
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU, ← hZ] at this
    convert this using 1
    module
  have h1' := embed_posSemidef winIdx_injective h1
  have h2' := embed_posSemidef winIdx_injective h2
  rw [embed_sub, embed_one] at h2'
  have hd := slab_drift_two hA 2 hρ hσ hP hQ h hPη hQη h1' h2'
  have ht {τ : Matrix κ κ ℂ} (hτ : IsState τ) :
      (slabState A 2 ![τ, τ] * embed winIdx ((1 / 4 : ℂ) • 1 - Z)).trace.re =
        1 / 4 - (slabState A 2 ![τ, τ] * embed winIdx Z).trace.re := by
    rw [embed_sub, embed_smul, embed_one, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      trace_slabState_two hA, hτ.2]
    norm_num
  rw [ht hρ, ht hσ] at hd
  linarith

/-- The drift changes the energy of a bond inside one strip by at most `η`. -/
private theorem drift_window_one (hA : ∑ s, A s * (A s)ᴴ = 1) {ρ σ P Q : Matrix κ κ ℂ} (hρ : IsState ρ) (hσ : IsState σ)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (h : ρ - σ = P - Q) {η : ℝ} (hPη : P.trace.re ≤ η) (hQη : Q.trace.re ≤ η)
    {u v : Window} (huv : u ≠ v) (hs : (winIdx u).1 = (winIdx v).1) :
    (slabState A 2 ![ρ, ρ] * embed winIdx (exchange u v)).trace.re ≤
      (slabState A 2 ![σ, σ] * embed winIdx (exchange u v)).trace.re + η := by
  have hi : Function.Injective (fun w : Fin 2 × Fin 24 => ((winIdx u).1, w)) := fun v w hvw => congrArg Prod.snd hvw
  have huv' : (winIdx u).2 ≠ (winIdx v).2 := fun h2 => huv (winIdx_injective (Prod.ext hs h2))
  have he : embed winIdx (exchange u v) =
      embed (fun w : Fin 2 × Fin 24 => ((winIdx u).1, w)) (exchange (winIdx u).2 (winIdx v).2) := by
    rw [embed_exchange winIdx_injective, embed_exchange hi]
    congr 1
    rw [hs]
  have h1 := quarter_sub_exchange_posSemidef huv'
  have h2 : (1 - ((1 / 4 : ℂ) • 1 - exchange (winIdx u).2 (winIdx v).2)).PosSemidef := by
    convert exchange_add_posSemidef huv' using 1
    module
  have hd := slab_drift_one hA 2 hρ hσ hP hQ h hPη hQη (winIdx u).1 h1 h2
  have ht {τ : Matrix κ κ ℂ} (hτ : IsState τ) :
      (slabState A 2 ![τ, τ] * embed (fun w : Fin 2 × Fin 24 => ((winIdx u).1, w))
        ((1 / 4 : ℂ) • 1 - exchange (winIdx u).2 (winIdx v).2)).trace.re =
        1 / 4 - (slabState A 2 ![τ, τ] * embed winIdx (exchange u v)).trace.re := by
    rw [he, embed_sub, embed_smul, embed_one, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      trace_slabState_two hA, hτ.2]
    norm_num
  rw [ht hρ, ht hσ] at hd
  linarith

end State

/-! ### The energy of the trial state -/

/-- The energy of a state on more sites is at least the ground energy. -/
theorem groundEnergy_le_trace_embed {A V : Type*} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V] {φ : A → V}
    (hφ : Function.Injective φ) {H : Op A} (hH : H.IsHermitian) {ρ : Op V} (hρ : IsState ρ) :
    groundEnergy H ≤ (ρ * embed φ H).trace.re := by
  have h := trace_mul_nonneg hρ.1 (embed_posSemidef hφ (sub_groundEnergy_posSemidef hH))
  rw [embed_sub, embed_smul, embed_one, Matrix.mul_sub, Matrix.trace_sub, hρ.trace_mul_smul_one] at h
  have h' := (Complex.le_def.mp h).1
  simp only [Complex.zero_re, Complex.sub_re, Complex.ofReal_re] at h'
  linarith

private theorem trace_embed_pairHam {A V : Type*} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V] {φ : A → V}
    (hφ : Function.Injective φ) (J : A → A → ℝ) (ρ : Op V) :
    (ρ * embed φ (pairHam J)).trace.re = 1 / 2 * ∑ u, ∑ v, J u v * (ρ * exchange (φ u) (φ v)).trace.re := by
  unfold pairHam
  simp only [embed_smul, embed_sum, embed_exchange hφ, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum,
    smul_eq_mul]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.re_sum]
  simp only [Complex.re_sum, Complex.re_ofReal_mul]

private theorem trace_conj_mul {m : Type*} [Fintype m] [DecidableEq m] (U R X : Matrix m m ℂ) :
    (U * R * Uᴴ * X).trace = (R * (Uᴴ * X * U)).trace := by
  rw [Matrix.mul_assoc U, Matrix.mul_assoc U, Matrix.trace_mul_comm U]
  simp only [Matrix.mul_assoc]

/-- The number of density matrices that a bond between the rows `a` and `b` sees: one, if no end lies in the rows of the gates. -/
private def touch (a b : ℕ) : ℕ := if (a < 10 ∧ b < 10) ∨ (14 ≤ a ∧ 14 ≤ b) then 1 else 2

private theorem rectMap_eq_winMap {n K k j : ℕ} (hk : k + 1 < K) (hj : j + 1 < n + 1) (u : Fin (2 * n) × Fin (12 * K)) {x h : ℕ}
    (hx : x < 4) (hh : h < 24) (h1 : (u.1 : ℕ) = 2 * j + x) (h2 : (u.2 : ℕ) = 12 * k + h) :
    rectMap u = winMap k j hk hj (Fin.ofNat 4 x, Fin.ofNat 24 h) := by
  ext <;> simp only [rectMap, winMap, Fin.val_ofNat] <;> omega

section Trial
variable {D : ℕ} {B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ} {p : Fin D → ℝ} {G : Op (Fin 2 × Fin 4)}

/-- The trial state: independent strips, and a gate at every cell of every seam. -/
private noncomputable def trial (B : Fin 24 → Bool → Matrix (Fin D) (Fin D) ℂ) (p : Fin D → ℝ) (G : Op (Fin 2 × Fin 4)) (K N : ℕ) :
    Op (Fin (K + 1) × Fin N × Fin 24) :=
  allGates K N G * slabState (cellTensor B) N (fun _ => diagonal (fun a => (p a : ℂ))) * (allGates K N G)ᴴ

private theorem trial_isState (hA : ∑ s, cellTensor B s * (cellTensor B s)ᴴ = 1) (hσ : IsState (diagonal (fun a => (p a : ℂ))))
    (hG : Gᴴ * G = 1) (K N : ℕ) : IsState (trial B p G K N) :=
  (slabState_isState hA fun _ => hσ).conj (allGates_unitary hG)

/-- The energy of one bond at a seam: the energy in the window of the certificate, and the drift of `j` cells. -/
private theorem trial_bond_le (hA : ∑ s, cellTensor B s * (cellTensor B s)ᴴ = 1)
    (hσ : IsState (diagonal (fun a => (p a : ℂ)))) (hG : Gᴴ * G = 1) {P Q : Matrix (Fin D) (Fin D) ℂ} {η : ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (h : transfer (cellTensor B) (diagonal (fun a => (p a : ℂ))) - diagonal (fun a => (p a : ℂ)) = P - Q)
    (hPη : P.trace.re ≤ η) (hQη : Q.trace.re ≤ η) {K N k j : ℕ} (hk : k < K) (hj : j + 1 < N) {u v : Window} (huv : u ≠ v)
    (hu : 2 ≤ (u.2 : ℕ) ∧ (u.2 : ℕ) < 22) (hv : 2 ≤ (v.2 : ℕ) ∧ (v.2 : ℕ) < 22) :
    (trial B p G K N * exchange (winMap k j (Nat.succ_lt_succ hk) hj u) (winMap k j (Nat.succ_lt_succ hk) hj v)).trace.re ≤
      (seamGates G * stripState B p * (seamGates G)ᴴ * exchange u v).trace.re + touch u.2 v.2 * (j * η) := by
  obtain ⟨P', Q', hP', hQ', h', hPη', hQη'⟩ := drift hA hP hQ h hPη hQη j
  have hT := transfer_iterate_isState hA hσ j
  have hU := seamGates_unitary hG
  unfold trial
  rw [trace_conj_mul, allGates_conj hG hk hj hu hv, trace_slabState_winMap hA hσ.2, trace_conj_mul, ← trace_stripState]
  unfold touch
  split_ifs with ht
  · have hu' : (u.2 : ℕ) < 10 ∨ 14 ≤ (u.2 : ℕ) := by omega
    have hv' : (v.2 : ℕ) < 10 ∨ 14 ≤ (v.2 : ℕ) := by omega
    have hZ : (seamGates G)ᴴ * exchange u v * seamGates G = exchange u v := by
      rw [Matrix.mul_assoc, ← seamGates_commute_exchange G hu' hv', ← Matrix.mul_assoc, hU, Matrix.one_mul]
    have hs : (winIdx u).1 = (winIdx v).1 := by
      ext
      simp only [winIdx]
      omega
    rw [hZ]
    simpa using drift_window_one hA hT hσ hP' hQ' h' hPη' hQη' huv hs
  · simpa using drift_window hA hT hσ hP' hQ' h' hPη' hQη' hU huv

private theorem window_val {x y : ℕ} (hx : x < 4) (hy : y < 24) :
    (((Fin.ofNat 4 x, Fin.ofNat 24 y) : Window).1 : ℕ) = x ∧ (((Fin.ofNat 4 x, Fin.ofNat 24 y) : Window).2 : ℕ) = y :=
  ⟨Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy⟩

/-- The definition of `bondEnergy`, as an equality of functions: in this form no sum over the configurations of the window is unfolded. -/
private theorem bondEnergy_eq : bondEnergy = fun (ρ : Op Window) (x y x' y' : ℕ) =>
    (ρ * exchange (Fin.ofNat 4 x, Fin.ofNat 24 y) (Fin.ofNat 4 x', Fin.ofNat 24 y')).trace.re := rfl

/-- The same with natural numbers as coordinates. -/
private theorem trial_bond_nat (hA : ∑ s, cellTensor B s * (cellTensor B s)ᴴ = 1)
    (hσ : IsState (diagonal (fun a => (p a : ℂ)))) (hG : Gᴴ * G = 1) {P Q : Matrix (Fin D) (Fin D) ℂ} {η : ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (h : transfer (cellTensor B) (diagonal (fun a => (p a : ℂ))) - diagonal (fun a => (p a : ℂ)) = P - Q)
    (hPη : P.trace.re ≤ η) (hQη : Q.trace.re ≤ η) {K N k j : ℕ} (hk : k < K) (hj : j + 1 < N)
    {x y x' y' : ℕ} (hx : x < 4) (hy : 2 ≤ y ∧ y < 22) (hx' : x' < 4) (hy' : 2 ≤ y' ∧ y' < 22) (hd : x ≠ x' ∨ y ≠ y') :
    (trial B p G K N * exchange (winMap k j (Nat.succ_lt_succ hk) hj (Fin.ofNat 4 x, Fin.ofNat 24 y))
        (winMap k j (Nat.succ_lt_succ hk) hj (Fin.ofNat 4 x', Fin.ofNat 24 y'))).trace.re ≤
      bondEnergy (seamGates G * stripState B p * (seamGates G)ᴴ) x y x' y' + touch y y' * (j * η) := by
  obtain ⟨u, hu⟩ : ∃ u : Window, u = (Fin.ofNat 4 x, Fin.ofNat 24 y) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Window, v = (Fin.ofNat 4 x', Fin.ofNat 24 y') := ⟨_, rfl⟩
  have hu' : (u.1 : ℕ) = x ∧ (u.2 : ℕ) = y := hu ▸ window_val hx (by omega)
  have hv' : (v.1 : ℕ) = x' ∧ (v.2 : ℕ) = y' := hv ▸ window_val hx' (by omega)
  have huv : u ≠ v := by
    rintro rfl
    omega
  have := trial_bond_le hA hσ hG hP hQ h hPη hQη hk hj huv (by omega) (by omega)
  rw [hu'.2, hv'.2] at this
  rw [bondEnergy_eq]
  beta_reduce
  rw [← hu, ← hv]
  exact this

/-- The same for a bond of the rectangle. At the last cell the crossing bonds are missing. -/
private theorem trial_bondAt_le (hA : ∑ s, cellTensor B s * (cellTensor B s)ᴴ = 1)
    (hσ : IsState (diagonal (fun a => (p a : ℂ)))) (hG : Gᴴ * G = 1) {P Q : Matrix (Fin D) (Fin D) ℂ} {η : ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (h : transfer (cellTensor B) (diagonal (fun a => (p a : ℂ))) - diagonal (fun a => (p a : ℂ)) = P - Q)
    (hPη : P.trace.re ≤ η) (hQη : Q.trace.re ≤ η) (hη : 0 ≤ η) {K n k j : ℕ} (hk : k < K) (hj : j < n) (d : ℤ × ℤ)
    {x y x' y' : ℕ} (hx : x < 2) (hy : 6 ≤ y ∧ y < 18) (hx' : (x' : ℤ) = x + d.1) (hy' : (y' : ℤ) = y + d.2)
    (hx2 : x' ≤ 2) (hy2 : 2 ≤ y' ∧ y' < 22) (hd : x ≠ x' ∨ y ≠ y') :
    bondAt (fun u v : Fin (2 * n) × Fin (12 * (K + 1)) => (trial B p G K (n + 1) * exchange (rectMap u) (rectMap v)).trace.re) d
        (2 * j + x) (12 * k + y) ≤
      bondEnergy (seamGates G * stripState B p * (seamGates G)ᴴ) x y x' y' + touch y y' * (j * η) -
        if j + 1 = n ∧ x' = 2 then bondEnergy (seamGates G * stripState B p * (seamGates G)ᴴ) x y x' y' else 0 := by
  have hpos : 0 ≤ (touch y y' : ℝ) * (j * η) := by positivity
  split_ifs with hlast
  · rw [bondAt_eq_zero]
    · linarith
    · rintro u v ⟨h1, h2, h3, h4⟩
      have := v.1.isLt
      push_cast at h3
      omega
  · have hb1 : 2 * j + x < 2 * n := by omega
    have hb2 : 12 * k + y < 12 * (K + 1) := by omega
    have hb3 : 2 * j + x' < 2 * n := by omega
    have hb4 : 12 * k + y' < 12 * (K + 1) := by omega
    rw [bondAt_eq _ ((⟨2 * j + x, hb1⟩, ⟨12 * k + y, hb2⟩) : Fin (2 * n) × Fin (12 * (K + 1)))
      (⟨2 * j + x', hb3⟩, ⟨12 * k + y', hb4⟩) rfl rfl (by push_cast; omega) (by push_cast; omega), sub_zero,
      rectMap_eq_winMap (Nat.succ_lt_succ hk) (Nat.succ_lt_succ hj) _ (x := x) (h := y) (by omega) (by omega) rfl rfl,
      rectMap_eq_winMap (Nat.succ_lt_succ hk) (Nat.succ_lt_succ hj) _ (x := x') (h := y') (by omega) (by omega) rfl rfl]
    exact trial_bond_nat hA hσ hG hP hQ h hPη hQη hk (Nat.succ_lt_succ hj) (by omega) (by omega) (by omega) (by omega) hd

end Trial

/-- The nearest bonds of a seam cell see `66` density matrices. -/
private theorem sum_touch_nearest : ∑ _x ∈ range 2, ∑ h ∈ Ico 6 18, ((touch h h + touch h (h + 1) : ℕ) : ℝ) = 66 := by
  have h : ∑ _x ∈ range 2, ∑ h ∈ Ico 6 18, (touch h h + touch h (h + 1)) = 66 := by decide
  simp only [← Nat.cast_sum, h]
  norm_num

/-- The diagonal bonds of a seam cell see `68` density matrices. -/
private theorem sum_touch_diagonal : ∑ _x ∈ range 2, ∑ h ∈ Ico 6 18, ((touch h (h + 1) + touch h (h - 1) : ℕ) : ℝ) = 68 := by
  have h : ∑ _x ∈ range 2, ∑ h ∈ Ico 6 18, (touch h (h + 1) + touch h (h - 1)) = 68 := by decide
  simp only [← Nat.cast_sum, h]
  norm_num

/-- One seam cell: the energies of the window, the drift, and the crossing bonds that are missing at the last cell. -/
private theorem sum_seam_le {f b t e : ℕ → ℕ → ℝ} {last : Prop} [Decidable last] {r c w m : ℝ}
    (hf : ∀ x ∈ range 2, ∀ h ∈ Ico 6 18, f x h ≤ b x h + t x h * w - if last ∧ x + 1 = 2 then e x h else 0)
    (hb : (1 / 24 : ℝ) * ∑ x ∈ range 2, ∑ h ∈ Ico 6 18, b x h ≤ r) (hc : c ≤ (1 / 24 : ℝ) * ∑ h ∈ Ico 6 18, e 1 h)
    (ht : ∑ x ∈ range 2, ∑ h ∈ Ico 6 18, t x h = m) :
    ∑ x ∈ range 2, ∑ h ∈ Ico 6 18, f x h ≤ 24 * r + m * w - if last then 24 * c else 0 := by
  have h1 := sum_le_sum fun x hx => sum_le_sum (hf x hx)
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, ht] at h1
  have h2 : (if last then 24 * c else 0) ≤ ∑ x ∈ range 2, ∑ h ∈ Ico 6 18, if last ∧ x + 1 = 2 then e x h else 0 := by
    rw [sum_range_succ, sum_range_one]
    by_cases hl : last
    · simp only [hl, true_and, ite_true, zero_add, OfNat.one_ne_ofNat, ite_false, sum_const_zero, Nat.reduceAdd]
      linarith
    · simp [hl]
  linarith

/-- **The energy of a patch** of `n` cells and `K` strips. The trial state is the slab state with a gate at every cell of every seam. The
first and the last six rows cost at most `12 n (1 + g)`. The bonds of a seam have the energies of the certificate, plus the drift, and
at the last cell the crossing bonds are missing. -/
theorem patch_energy {D : ℕ} {δ r₀ r₁ c₀ c₁ : ℝ} (h : StripCertificate D δ r₀ r₁ c₀ c₁) {n K : ℕ} (hn : 1 ≤ n) (hK : 2 ≤ K)
    {g : ℝ} (hg : 0 ≤ g) :
    groundEnergy (pairHam (rectCoupling g (2 * n) (12 * K))) ≤ 12 * n * (1 + g) + (K - 1) * (24 * n) *
      ((r₀ - c₀ / n + 66 * (n - 1) * δ / 96) + g * (r₁ - c₁ / n + 68 * (n - 1) * δ / 96)) := by
  obtain ⟨B, p, ε, G, hB, hp0, hp1, hT, hε, hG, h0, h1, h2, h3⟩ := h
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have hA := sum_cellTensor hB
  have hσ : IsState (diagonal (fun a => (p 0 a : ℂ))) := by
    refine ⟨PosSemidef.diagonal fun a => by simpa using hp0 0 a, ?_⟩
    rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, hp1, Complex.ofReal_one]
  obtain ⟨P, Q, hP, hQ, hPQ, hPη, hQη⟩ := cell_drift hB hp1 hT hε
  have hη : 0 ≤ δ / 2 := le_trans (Complex.le_def.mp hP.trace_nonneg).1 hPη
  set E : Fin (2 * n) × Fin (12 * (K + 1)) → Fin (2 * n) × Fin (12 * (K + 1)) → ℝ := fun u v =>
    (trial B (p 0) G K (n + 1) * exchange (rectMap u) (rectMap v)).trace.re with hE
  have hρ := trial_isState hA hσ hG K (n + 1)
  have hE1 (u v : Fin (2 * n) × Fin (12 * (K + 1))) (huv : u ≠ v) : E u v ≤ 1 / 4 :=
    (bond_bounds hρ fun he => huv (rectMap_injective he)).2
  have hEs (u v : Fin (2 * n) × Fin (12 * (K + 1))) : E u v = E v u := by
    simp only [hE, exchange_comm (rectMap u) (rectMap v)]
  have hb (d : ℤ × ℤ) (hd : d ≠ 0) (X Y : ℕ) : bondAt E d X Y ≤ 1 / 4 := bondAt_le (by norm_num) hE1 hd X Y
  set ω := seamGates G * stripState B (p 0) * (seamGates G)ᴴ
  have hbd (d : ℤ × ℤ) {k j x y x' y' : ℕ} (hk : k < K) (hj : j < n) (hx : x < 2) (hy : 6 ≤ y ∧ y < 18)
      (hx' : (x' : ℤ) = x + d.1) (hy' : (y' : ℤ) = y + d.2) (hx2 : x' ≤ 2) (hy2 : 2 ≤ y' ∧ y' < 22) (hd : x ≠ x' ∨ y ≠ y') :
      bondAt E d (2 * j + x) (12 * k + y) ≤ bondEnergy ω x y x' y' + touch y y' * (j * (δ / 2)) -
        if j + 1 = n ∧ x' = 2 then bondEnergy ω x y x' y' else 0 :=
    trial_bondAt_le hA hσ hG hP hQ hPQ hPη hQη hη hk hj d hx hy hx' hy' hx2 hy2 hd
  -- the nearest bonds
  have hS0 := sum_patch_le (fun X Y => bondAt E (1, 0) X Y + bondAt E (0, 1) X Y)
    (fun X Y => by have := hb (1, 0) (by decide) X Y; have := hb (0, 1) (by decide) X Y; linarith) n K
    (fun j => 24 * r₀ + 33 * δ * j - if j + 1 = n then 24 * c₀ else 0) (fun k hk j hj => by
      refine le_of_le_of_eq (sum_seam_le (last := j + 1 = n) (w := j * (δ / 2)) (m := 66)
        (b := fun x h => bondEnergy ω x h (x + 1) h + bondEnergy ω x h x (h + 1)) (e := fun x h => bondEnergy ω x h (x + 1) h)
        (t := fun _ h => ((touch h h + touch h (h + 1) : ℕ) : ℝ)) (fun x hx y hy => ?_) h0 h2
        sum_touch_nearest) (by ring)
      rw [mem_range] at hx
      rw [mem_Ico] at hy
      have t1 := hbd (1, 0) (x' := x + 1) (y' := y) hk hj hx hy (by simp) (by simp)
        (by omega) (by omega) (by omega)
      have t2 := hbd (0, 1) (x' := x) (y' := y + 1) hk hj hx hy (by simp) (by simp)
        (by omega) (by omega) (by omega)
      rw [ite_eq_right (c := j + 1 = n ∧ x = 2) (by omega)] at t2
      rw [Nat.cast_add]
      linarith)
  -- the diagonal bonds
  have hS1 := sum_patch_le (fun X Y => bondAt E (1, 1) X Y + bondAt E (1, -1) X Y)
    (fun X Y => by have := hb (1, 1) (by decide) X Y; have := hb (1, -1) (by decide) X Y; linarith) n K
    (fun j => 24 * r₁ + 34 * δ * j - if j + 1 = n then 24 * c₁ else 0) (fun k hk j hj => by
      refine le_of_le_of_eq (sum_seam_le (last := j + 1 = n) (w := j * (δ / 2)) (m := 68)
        (b := fun x h => bondEnergy ω x h (x + 1) (h + 1) + bondEnergy ω x h (x + 1) (h - 1))
        (e := fun x h => bondEnergy ω x h (x + 1) (h + 1) + bondEnergy ω x h (x + 1) (h - 1))
        (t := fun _ h => ((touch h (h + 1) + touch h (h - 1) : ℕ) : ℝ)) (fun x hx y hy => ?_) h1 h3
        sum_touch_diagonal) (by ring)
      rw [mem_range] at hx
      rw [mem_Ico] at hy
      have t1 := hbd (1, 1) (x' := x + 1) (y' := y + 1) hk hj hx hy (by simp) (by simp)
        (by omega) (by omega) (by omega)
      have t2 := hbd (1, -1) (x' := x + 1) (y' := y - 1) hk hj hx hy (by simp)
        (by push_cast; omega) (by omega) (by omega) (by omega)
      rw [Nat.cast_add]
      split_ifs at t1 t2 ⊢ <;> linarith)
  have hmain := groundEnergy_le_trace_embed (rectMap_injective (n := n) (K := K + 1))
    (pairHam_isHermitian (rectCoupling g (2 * n) (12 * (K + 1)))) hρ
  rw [trace_embed_pairHam rectMap_injective, half_sum_rectCoupling g E hEs] at hmain
  rw [sum_cells _ _ _ hn] at hS0 hS1
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  refine hmain.trans ((add_le_add hS0 (mul_le_mul_of_nonneg_left hS1 hg)).trans_eq ?_)
  push_cast
  field_simp
  ring

end J1J2NeelLRO
