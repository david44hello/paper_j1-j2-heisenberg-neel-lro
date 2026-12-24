-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Signs.Gauge

/-!
# Packings of cores on the torus, and the average over all translates
-/

public section

open Matrix Finset
open scoped ComplexOrder

namespace J1J2NeelLRO

variable {L : ℕ} [NeZero L] {C : Finset (ℤ × ℤ)}

open Classical in
/-- The sites of `C` reachable from `c` in at most `k` nearest-neighbor steps inside `C`. -/
private noncomputable def coreBall (c : C) : ℕ → Finset C
  | 0 => {c}
  | k + 1 => coreBall c k ∪ univ.filter fun b : C => ∃ a ∈ coreBall c k, Adjacent a.1 b.1

private theorem mem_coreBall_succ (c : C) (k : ℕ) (b : C) :
    b ∈ coreBall c (k + 1) ↔ b ∈ coreBall c k ∨ ∃ a ∈ coreBall c k, Adjacent a.1 b.1 := by
  simp [coreBall]

private theorem mem_coreBall_self (c : C) : ∀ k : ℕ, c ∈ coreBall c k
  | 0 => by simp [coreBall]
  | k + 1 => by
    rw [mem_coreBall_succ]
    exact Or.inl (mem_coreBall_self c k)

private theorem coreBall_subset (c : C) (k : ℕ) : coreBall c k ⊆ coreBall c (k + 1) := by
  intro x hx
  rw [mem_coreBall_succ]
  exact Or.inl hx

/-- Sites within `k` nearest-neighbor steps of `c` have `ℓ¹`-distance at most `k` from `c`. -/
private theorem coreBall_dist (c : C) :
    ∀ (k : ℕ) {x : C}, x ∈ coreBall c k → |x.1.1 - c.1.1| + |x.1.2 - c.1.2| ≤ (k : ℤ)
  | 0, x, hx => by
    simp [coreBall] at hx
    subst hx
    simp
  | k + 1, x, hx => by
    rw [mem_coreBall_succ] at hx
    rcases hx with hx | ⟨a, ha, hadj⟩
    · have := coreBall_dist c k hx
      push_cast
      linarith
    · have hia := coreBall_dist c k ha
      have hadj' : |a.1.1 - x.1.1| + |a.1.2 - x.1.2| = 1 := hadj
      have h1 : |x.1.1 - c.1.1| ≤ |x.1.1 - a.1.1| + |a.1.1 - c.1.1| := abs_sub_le _ _ _
      have h2 : |x.1.2 - c.1.2| ≤ |x.1.2 - a.1.2| + |a.1.2 - c.1.2| := abs_sub_le _ _ _
      rw [abs_sub_comm x.1.1 a.1.1] at h1
      rw [abs_sub_comm x.1.2 a.1.2] at h2
      push_cast
      linarith

/-- If a ball in a connected core stops growing, it equals the whole core. -/
private theorem coreBall_eq_univ_of_eq (hconn : IsConnectedCore C) (c : C) {k : ℕ}
    (heq : coreBall c (k + 1) = coreBall c k) : coreBall c k = univ := by
  rw [Finset.eq_univ_iff_forall]
  intro d
  have h := hconn c d
  induction h with
  | refl => exact mem_coreBall_self c k
  | tail _ hab ih =>
    rw [← heq, mem_coreBall_succ]
    exact Or.inr ⟨_, ih, hab⟩

/-- In a connected core, the ball of radius `k` either covers the core or has at least `k + 1` sites. -/
private theorem coreBall_card_or_univ (hconn : IsConnectedCore C) (c : C) :
    ∀ k : ℕ, coreBall c k = univ ∨ k + 1 ≤ (coreBall c k).card
  | 0 => Or.inr (by simp [coreBall])
  | k + 1 => by
    rcases coreBall_card_or_univ hconn c k with huniv | hcard
    · left
      rw [Finset.eq_univ_iff_forall]
      intro x
      exact coreBall_subset c k (by rw [huniv]; exact Finset.mem_univ x)
    · by_cases heq : coreBall c (k + 1) = coreBall c k
      · left
        rw [heq]
        exact coreBall_eq_univ_of_eq hconn c heq
      · right
        have hlt : (coreBall c k).card < (coreBall c (k + 1)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨coreBall_subset c k, Ne.symm heq⟩)
        omega

/-- Any two sites in a connected core of `p` sites have `ℓ¹`-distance at most `p - 1`. -/
private theorem connectedCore_dist (hconn : IsConnectedCore C) {c d : ℤ × ℤ}
    (hc : c ∈ C) (hd : d ∈ C) : |c.1 - d.1| + |c.2 - d.2| ≤ (C.card : ℤ) - 1 := by
  have hpos : 1 ≤ C.card := Finset.one_le_card.mpr ⟨c, hc⟩
  have huniv : coreBall (⟨d, hd⟩ : C) (C.card - 1) = univ := by
    rcases coreBall_card_or_univ hconn ⟨d, hd⟩ (C.card - 1) with h | h
    · exact h
    · apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ, Fintype.card_coe]
      omega
  have hmem : (⟨c, hc⟩ : C) ∈ coreBall (⟨d, hd⟩ : C) (C.card - 1) := by
    rw [huniv]
    exact Finset.mem_univ _
  have hle := coreBall_dist (⟨d, hd⟩ : C) (C.card - 1) hmem
  have hsub : ((C.card - 1 : ℕ) : ℤ) = (C.card : ℤ) - 1 := by omega
  linarith

/-- An integer with `D + 1 ≤ |Δ| ≤ L - (D + 1)` has distance greater than `D` from `0` modulo `L`. -/
private theorem zmod_valMinAbs_gt {D : ℕ} {Δ : ℤ}
    (hlo : (D : ℤ) + 1 ≤ |Δ|) (hhi : |Δ| ≤ (L : ℤ) - ((D : ℤ) + 1)) :
    D < (Δ : ZMod L).valMinAbs.natAbs := by
  set m : ℤ := (Δ : ZMod L).valMinAbs
  have hm_cast : (m : ZMod L) = (Δ : ZMod L) := ZMod.coe_valMinAbs (Δ : ZMod L)
  have hdvd : (L : ℤ) ∣ (m - Δ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hm_cast, sub_self]
  rcases hdvd with ⟨k, hk⟩
  have hm : m = Δ + (L : ℤ) * k := by linarith
  have hL : (0 : ℤ) ≤ (L : ℤ) := Nat.cast_nonneg L
  have hdisj : (D : ℤ) + 1 ≤ m ∨ m ≤ -((D : ℤ) + 1) := by
    rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
    · right
      have hk1 : k ≤ -1 := by omega
      have hLk : (L : ℤ) * k ≤ -(L : ℤ) := by nlinarith
      have hΔle : Δ ≤ (L : ℤ) - ((D : ℤ) + 1) := (abs_le.mp hhi).2
      linarith
    · rcases le_abs.mp hlo with h | h
      · left; linarith
      · right; linarith
    · left
      have hk1 : 1 ≤ k := by omega
      have hLk : (L : ℤ) ≤ (L : ℤ) * k := by nlinarith
      have hΔge : -((L : ℤ) - ((D : ℤ) + 1)) ≤ Δ := (abs_le.mp hhi).1
      linarith
  rcases hdisj with h | h <;> omega

/-- **A packing of fixed density.** A connected core of `p` sites lies in a square of side `p`. For `L ≥ 2 (p + D)` put one core into every cell of side `p + D`, at least
`L / (2 (p + D))` cells in each direction. For smaller `L` one copy is enough. -/
theorem exists_packing (hC0 : C.Nonempty) (hconn : IsConnectedCore C) (D : ℕ) :
    ∃ T : Finset (Site L), T.Nonempty ∧ IsPacking C D T ∧ L ^ 2 ≤ 4 * (C.card + D) ^ 2 * T.card := by
  set s : ℕ := C.card + D
  have hp_pos : 1 ≤ C.card := Finset.one_le_card.mpr hC0
  have hs_pos : 0 < s := by omega
  by_cases hL : 2 * s ≤ L
  · set q : ℕ := L / s
    have hq2 : 2 ≤ q := (Nat.le_div_iff_mul_le hs_pos).mpr hL
    have hqL : q * s ≤ L := Nat.div_mul_le_self L s
    have hL_le : L ≤ (q + 1) * s := by
      have hdm : s * q + L % s = L := Nat.div_add_mod L s
      have hml : L % s < s := Nat.mod_lt L hs_pos
      nlinarith
    have hf_inj : Function.Injective (fun u : Fin q × Fin q =>
        (((u.1.val * s : ℕ) : ZMod L), ((u.2.val * s : ℕ) : ZMod L))) := by
      intro u v huv
      have h1 := congr_arg (fun p : Site L => p.1.val) huv
      have h2 := congr_arg (fun p : Site L => p.2.val) huv
      dsimp only at h1 h2
      have hu1 : u.1.val * s < L := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right u.1.isLt hs_pos) hqL
      have hv1 : v.1.val * s < L := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right v.1.isLt hs_pos) hqL
      have hu2 : u.2.val * s < L := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right u.2.isLt hs_pos) hqL
      have hv2 : v.2.val * s < L := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right v.2.isLt hs_pos) hqL
      rw [ZMod.val_natCast_of_lt hu1, ZMod.val_natCast_of_lt hv1] at h1
      rw [ZMod.val_natCast_of_lt hu2, ZMod.val_natCast_of_lt hv2] at h2
      exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right hs_pos h1))
        (Fin.ext (Nat.eq_of_mul_eq_mul_right hs_pos h2))
    let emb : Fin q × Fin q ↪ Site L := ⟨_, hf_inj⟩
    refine ⟨Finset.univ.map emb, ?_, ?_, ?_⟩
    · refine ⟨emb (⟨0, by omega⟩, ⟨0, by omega⟩), ?_⟩
      exact Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
    · intro t ht t' ht' htt' c hc d hd
      rw [Finset.mem_map] at ht ht'
      rcases ht with ⟨u, -, rfl⟩
      rcases ht' with ⟨v, -, rfl⟩
      have huv : u ≠ v := fun h => htt' (by rw [h])
      have hcd := connectedCore_dist hconn hc hd
      have hcoord : ∀ (a b : Fin q), a ≠ b → ∀ (x y : ℤ), |x - y| ≤ (C.card : ℤ) - 1 →
          D < ((((a.val * s : ℕ) : ZMod L) + (x : ZMod L)) - (((b.val * s : ℕ) : ZMod L) + (y : ZMod L))).valMinAbs.natAbs := by
        intro a b hab x y hxy
        set Δ : ℤ := ((a.val : ℤ) - (b.val : ℤ)) * (s : ℤ) + (x - y)
        have hcast : (((a.val * s : ℕ) : ZMod L) + (x : ZMod L)) -
            (((b.val * s : ℕ) : ZMod L) + (y : ZMod L)) = (Δ : ZMod L) := by
          dsimp only [Δ]
          push_cast
          ring
        rw [hcast]
        have hxy1 : -((C.card : ℤ) - 1) ≤ x - y := (abs_le.mp hxy).1
        have hxy2 : x - y ≤ (C.card : ℤ) - 1 := (abs_le.mp hxy).2
        have hqL' : (q : ℤ) * (s : ℤ) ≤ (L : ℤ) := by exact_mod_cast hqL
        have hs' : (s : ℤ) = (C.card : ℤ) + (D : ℤ) := by
          dsimp only [s]
          push_cast
          rfl
        have haq : (a.val : ℤ) + 1 ≤ (q : ℤ) := by exact_mod_cast a.isLt
        have hbq : (b.val : ℤ) + 1 ≤ (q : ℤ) := by exact_mod_cast b.isLt
        have ha0 : (0 : ℤ) ≤ (a.val : ℤ) := Nat.cast_nonneg _
        have hb0 : (0 : ℤ) ≤ (b.val : ℤ) := Nat.cast_nonneg _
        have hD0 : (0 : ℤ) ≤ (D : ℤ) := Nat.cast_nonneg _
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
        · have hab1 : (a.val : ℤ) + 1 ≤ (b.val : ℤ) := by exact_mod_cast hlt
          have hΔ1 : Δ ≤ -((D : ℤ) + 1) := by dsimp only [Δ]; nlinarith
          have hΔ2 : -((L : ℤ) - ((D : ℤ) + 1)) ≤ Δ := by dsimp only [Δ]; nlinarith
          exact zmod_valMinAbs_gt (by rw [abs_of_nonpos (by linarith)]; linarith)
            (by rw [abs_of_nonpos (by linarith)]; linarith)
        · have hba1 : (b.val : ℤ) + 1 ≤ (a.val : ℤ) := by exact_mod_cast hlt
          have hΔ1 : (D : ℤ) + 1 ≤ Δ := by dsimp only [Δ]; nlinarith
          have hΔ2 : Δ ≤ (L : ℤ) - ((D : ℤ) + 1) := by dsimp only [Δ]; nlinarith
          exact zmod_valMinAbs_gt (by rw [abs_of_nonneg (by linarith)]; linarith)
            (by rw [abs_of_nonneg (by linarith)]; linarith)
      by_cases h1 : u.1 ≠ v.1
      · have hd1 := hcoord u.1 v.1 h1 c.1 d.1 (by linarith [abs_nonneg (c.2 - d.2)])
        have hle : ((shift (emb u) c).1 - (shift (emb v) d).1).valMinAbs.natAbs ≤
            torusDist (shift (emb u) c) (shift (emb v) d) := Nat.le_add_right _ _
        exact lt_of_lt_of_le hd1 hle
      · push_neg at h1
        have h2 : u.2 ≠ v.2 := fun h2 => huv (Prod.ext h1 h2)
        have hd2 := hcoord u.2 v.2 h2 c.2 d.2 (by linarith [abs_nonneg (c.1 - d.1)])
        have hle : ((shift (emb u) c).2 - (shift (emb v) d).2).valMinAbs.natAbs ≤
            torusDist (shift (emb u) c) (shift (emb v) d) := Nat.le_add_left _ _
        exact lt_of_lt_of_le hd2 hle
    · rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      have hL2q : L ≤ 2 * s * q := by nlinarith
      change L ^ 2 ≤ 4 * s ^ 2 * (q * q)
      nlinarith
  · refine ⟨{0}, Finset.singleton_nonempty 0, ?_, ?_⟩
    · intro t ht u hu htu
      simp only [Finset.mem_singleton] at ht hu
      exact (htu (ht.trans hu.symm)).elim
    · rw [Finset.card_singleton]
      change L ^ 2 ≤ 4 * s ^ 2 * 1
      nlinarith

/-- A translate of a packing is a packing. -/
theorem IsPacking.translate {D : ℕ} {T : Finset (Site L)} (hT : IsPacking C D T) (s : Site L) : IsPacking C D (T.map (Equiv.addRight s).toEmbedding) := by
  intro t' ht' u' hu' htu c hc d hd
  rw [Finset.mem_map] at ht' hu'
  rcases ht' with ⟨t, ht, rfl⟩
  rcases hu' with ⟨u, hu, rfl⟩
  have hne : t ≠ u := fun h => htu (by rw [h])
  have hadd : ∀ x : Site L, (Equiv.addRight s) x = x + s := fun _ => rfl
  have h1 : (shift ((Equiv.addRight s).toEmbedding t) c).1 - (shift ((Equiv.addRight s).toEmbedding u) d).1 =
      (shift t c).1 - (shift u d).1 := by
    simp only [shift, Equiv.coe_toEmbedding, hadd, Prod.fst_add]
    ring
  have h2 : (shift ((Equiv.addRight s).toEmbedding t) c).2 - (shift ((Equiv.addRight s).toEmbedding u) d).2 =
      (shift t c).2 - (shift u d).2 := by
    simp only [shift, Equiv.coe_toEmbedding, hadd, Prod.snd_add]
    ring
  have hdist : torusDist (shift ((Equiv.addRight s).toEmbedding t) c) (shift ((Equiv.addRight s).toEmbedding u) d) =
      torusDist (shift t c) (shift u d) := by
    simp only [torusDist, h1, h2]
  rw [hdist]
  exact hT t ht u hu hne c hc d hd

/-- The mean over all translates is the mean over the shifts of the means over the shifted packings. -/
theorem meanOver_univ_eq {T : Finset (Site L)} (hT : T.Nonempty) (ρ : Op (Site L)) (b : Op C) :
    meanOver univ ρ b = (1 / (L : ℝ) ^ 2) * ∑ s : Site L, meanOver (T.map (Equiv.addRight s).toEmbedding) ρ b := by
  let g : Site L → ℝ := fun t => (ρ * gauge (place b t)).trace.re
  have hcard : ((univ : Finset (Site L)).card : ℝ) = (L : ℝ) ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card]
    push_cast
    ring
  have hT0 : (T.card : ℝ) ≠ 0 := by exact_mod_cast hT.card_pos.ne'
  simp only [meanOver, hcard, Finset.card_map, Finset.sum_map, Equiv.coe_toEmbedding]
  change (1 / (L : ℝ) ^ 2) * ∑ t : Site L, g t =
    (1 / (L : ℝ) ^ 2) * ∑ s : Site L, (1 / (T.card : ℝ)) * ∑ t ∈ T, g (t + s)
  congr 1
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hshift : ∀ t ∈ T, ∑ s : Site L, g (t + s) = ∑ s : Site L, g s := fun t _ =>
    Fintype.sum_equiv (Equiv.addLeft t) (fun s => g (t + s)) g (fun _ => rfl)
  rw [Finset.sum_congr rfl hshift, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    one_div_mul_cancel hT0, one_mul]

/-- The trace of a positive semidefinite matrix against `Mᴴ * M` has nonnegative real part. -/
private theorem trace_mul_conjTranspose_mul_self_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Matrix α α ℂ} (hσ : σ.PosSemidef) (M : Matrix α α ℂ) :
    0 ≤ (σ * (Mᴴ * M)).trace.re := by
  have htr : (σ * (Mᴴ * M)).trace = (M * σ * Mᴴ).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (σ * Mᴴ) M, ← Matrix.mul_assoc]
  have hA : (M * σ * Mᴴ).PosSemidef := hσ.mul_mul_conjTranspose_same M
  rw [htr]
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  refine Finset.sum_nonneg fun x _ => ?_
  have h : (0 : ℂ) ≤ (M * σ * Mᴴ) x x := hA.diag_nonneg
  simpa using (Complex.le_def.mp h).1

/-- For an involution `φ` and a state `σ`, the flip operator has expectation in `[-1, 1]` and the active projection in `[0, 1]`. -/
private theorem involutive_flip_act_bounds {α : Type*} [Fintype α] [DecidableEq α]
    (φ : α → α) (hφ : Function.Involutive φ)
    {σ : Matrix α α ℂ} (hσ : IsState σ)
    {X P : Matrix α α ℂ}
    (hX : X = fun x y => if y = φ x ∧ φ x ≠ x then 1 else 0)
    (hP : P = fun x y => if y = x ∧ φ x ≠ x then 1 else 0) :
    |(σ * X).trace.re| ≤ 1 ∧ 0 ≤ (σ * P).trace.re ∧ (σ * P).trace.re ≤ 1 := by
  have hP_herm : Pᴴ = P := by
    ext x y
    rw [Matrix.conjTranspose_apply, hP]
    dsimp only
    by_cases hxy : y = x
    · subst hxy
      split_ifs <;> simp
    · have hyx : x ≠ y := Ne.symm hxy
      simp [hxy, hyx]
  have hX_herm : Xᴴ = X := by
    ext x y
    rw [Matrix.conjTranspose_apply, hX]
    dsimp only
    have hiff : (x = φ y ∧ φ y ≠ y) ↔ (y = φ x ∧ φ x ≠ x) := by
      constructor
      · rintro ⟨rfl, hne⟩
        exact ⟨(hφ y).symm, by rw [hφ y]; exact hne.symm⟩
      · rintro ⟨rfl, hne⟩
        exact ⟨(hφ x).symm, by rw [hφ x]; exact hne.symm⟩
    by_cases h : y = φ x ∧ φ x ≠ x
    · rw [if_pos (hiff.mpr h), if_pos h, star_one]
    · rw [if_neg (mt hiff.mp h), if_neg h, star_zero]
  have hPP : P * P = P := by
    ext x y
    rw [Matrix.mul_apply, hP]
    dsimp only
    rw [Finset.sum_eq_single x]
    · by_cases hxy : y = x <;> by_cases hx : φ x ≠ x <;> simp [hxy, hx]
    · intro z _ hzx
      simp [hzx]
    · intro h
      exact (h (Finset.mem_univ x)).elim
  have hXX : X * X = P := by
    ext x y
    rw [Matrix.mul_apply, hX, hP]
    dsimp only
    rw [Finset.sum_eq_single (φ x)]
    · by_cases hx : φ x ≠ x
      · have hφx : φ (φ x) ≠ φ x := by rw [hφ x]; exact hx.symm
        by_cases hxy : y = x
        · subst hxy
          have hx' : ¬ y = φ y := fun e => hx e.symm
          simp [hx, hx', hφ y, hφx]
        · simp [hx, hφ x, hxy]
      · simp [hx]
    · intro z _ hzx
      simp [hzx]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hPX : P * X = X := by
    ext x y
    rw [Matrix.mul_apply, hP, hX]
    dsimp only
    rw [Finset.sum_eq_single x]
    · by_cases hxy : y = φ x <;> by_cases hx : φ x ≠ x <;> simp [hxy, hx]
    · intro z _ hzx
      simp [hzx]
    · intro h
      exact (h (Finset.mem_univ x)).elim
  have hXP : X * P = X := by
    ext x y
    rw [Matrix.mul_apply, hX, hP]
    dsimp only
    rw [Finset.sum_eq_single y]
    · by_cases hxy : y = φ x
      · subst hxy
        by_cases hx : φ x ≠ x
        · have hφx : φ (φ x) ≠ φ x := by rw [hφ x]; exact hx.symm
          simp [hx, hφx]
        · simp [hx]
      · simp [hxy]
    · intro z _ hzy
      simp [Ne.symm hzy]
    · intro h
      exact (h (Finset.mem_univ y)).elim
  have h1P : (1 - P)ᴴ * (1 - P) = 1 - P := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm,
      sub_mul, mul_sub, one_mul, mul_one, hPP]
    abel
  have hPmX : (P - X)ᴴ * (P - X) = (P - X) + (P - X) := by
    rw [Matrix.conjTranspose_sub, hP_herm, hX_herm, sub_mul, mul_sub, mul_sub, hPP, hPX, hXP, hXX]
    abel
  have hPpX : (P + X)ᴴ * (P + X) = (P + X) + (P + X) := by
    rw [Matrix.conjTranspose_add, hP_herm, hX_herm, add_mul, mul_add, mul_add, hPP, hPX, hXP, hXX]
    abel
  have hP_nonneg : 0 ≤ (σ * P).trace.re := by
    have hPeq : P = Pᴴ * P := by rw [hP_herm, hPP]
    rw [hPeq]
    exact trace_mul_conjTranspose_mul_self_nonneg hσ.1 P
  have h1P_nonneg : 0 ≤ (σ * (1 - P)).trace.re := by
    rw [← h1P]
    exact trace_mul_conjTranspose_mul_self_nonneg hσ.1 (1 - P)
  rw [mul_sub, mul_one, Matrix.trace_sub, Complex.sub_re, hσ.2, Complex.one_re] at h1P_nonneg
  have hPmX_nonneg : 0 ≤ (σ * (P - X)).trace.re := by
    have h := trace_mul_conjTranspose_mul_self_nonneg hσ.1 (P - X)
    rw [hPmX, mul_add, Matrix.trace_add, Complex.add_re] at h
    linarith
  have hPpX_nonneg : 0 ≤ (σ * (P + X)).trace.re := by
    have h := trace_mul_conjTranspose_mul_self_nonneg hσ.1 (P + X)
    rw [hPpX, mul_add, Matrix.trace_add, Complex.add_re] at h
    linarith
  rw [mul_sub, Matrix.trace_sub, Complex.sub_re] at hPmX_nonneg
  rw [mul_add, Matrix.trace_add, Complex.add_re] at hPpX_nonneg
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hP_nonneg, by linarith⟩

/-- The means of flips lie between `-1` and `1`, and the means of the projections between `0` and `1`. -/
theorem abs_meanOver_flipOp_le (hC : Set.InjOn (shift (0 : Site L)) C) {f : Conf C → Conf C} (hf : IsBalancedFlip f) {ρ : Op (Site L)} (hρ : IsState ρ)
    {T : Finset (Site L)} (hT : T.Nonempty) : |meanOver T ρ (flipOp f)| ≤ 1 ∧ 0 ≤ meanOver T ρ (activeOp f) ∧ meanOver T ρ (activeOp f) ≤ 1 := by
  have hbound : ∀ t : Site L,
      |(ρ * gauge (place (flipOp f) t)).trace.re| ≤ 1 ∧
      0 ≤ (ρ * gauge (place (activeOp f) t)).trace.re ∧
      (ρ * gauge (place (activeOp f) t)).trace.re ≤ 1 := by
    intro t
    have ht_inj : Set.InjOn (shift t) C := by
      intro c₁ hc₁ c₂ hc₂ heq
      apply hC hc₁ hc₂
      have h1 := congr_arg Prod.fst heq
      have h2 := congr_arg Prod.snd heq
      simp only [shift] at h1 h2 ⊢
      exact Prod.ext (by simpa using add_left_cancel h1) (by simpa using add_left_cancel h2)
    let φ : Conf (Site L) → Conf (Site L) := fun x j =>
      if h : ∃ c : C, shift t c.1 = j then f (fun d => x (shift t d.1)) h.choose else x j
    have hφ_in : ∀ (x : Conf (Site L)) (c : C), φ x (shift t c.1) = f (fun d => x (shift t d.1)) c := by
      intro x c
      have hex : ∃ d : C, shift t d.1 = shift t c.1 := ⟨c, rfl⟩
      dsimp only [φ]
      rw [dif_pos hex]
      congr 1
      exact Subtype.ext (ht_inj hex.choose.2 c.2 hex.choose_spec)
    have hφ_out : ∀ (x : Conf (Site L)) (j : Site L), (∀ c ∈ C, j ≠ shift t c) → φ x j = x j := by
      intro x j hj
      have hnex : ¬ ∃ c : C, shift t c.1 = j := by
        rintro ⟨c, hc⟩
        exact hj c.1 c.2 hc.symm
      dsimp only [φ]
      rw [dif_neg hnex]
    have hφ : Function.Involutive φ := by
      intro x
      funext j
      by_cases hex : ∃ c : C, shift t c.1 = j
      · rcases hex with ⟨c, rfl⟩
        rw [hφ_in (φ x) c]
        have hfun : (fun d : C => φ x (shift t d.1)) = f (fun d : C => x (shift t d.1)) := by
          funext d
          exact hφ_in x d
        rw [hfun, hf.1]
      · have hj : ∀ c ∈ C, j ≠ shift t c := fun c hc h => hex ⟨⟨c, hc⟩, h.symm⟩
        rw [hφ_out (φ x) j hj, hφ_out x j hj]
    have hXeq : place (flipOp f) t = fun x y => if y = φ x ∧ φ x ≠ x then (1 : ℂ) else 0 := by
      ext x y
      simp only [place, flipOp]
      by_cases hcond : y = φ x ∧ φ x ≠ x
      · obtain ⟨hyx, hne⟩ := hcond
        rw [hyx]
        have hr : (if φ x = φ x ∧ φ x ≠ x then (1 : ℂ) else 0) = 1 := if_pos ⟨rfl, hne⟩
        rw [hr]
        have hout : ∀ j, (∀ c ∈ C, j ≠ shift t c) → x j = φ x j := fun j hj => (hφ_out x j hj).symm
        have hin : (fun c : C => φ x (shift t c.1)) = f (fun c : C => x (shift t c.1)) := by
          funext c
          exact hφ_in x c
        have hneC : (fun c : C => x (shift t c.1)) ≠ (fun c : C => φ x (shift t c.1)) := by
          intro heq
          apply hne
          funext j
          by_cases hex : ∃ c : C, shift t c.1 = j
          · rcases hex with ⟨c, rfl⟩
            exact (congr_fun heq c).symm
          · exact hφ_out x j (fun c hc h => hex ⟨⟨c, hc⟩, h.symm⟩)
        rw [if_pos hout, if_pos ⟨hin, hneC⟩]
      · rw [if_neg hcond]
        by_cases hout : ∀ j, (∀ c ∈ C, j ≠ shift t c) → x j = y j
        · rw [if_pos hout]
          have hneg : ¬ ((fun c : C => y (shift t c.1)) = f (fun c : C => x (shift t c.1)) ∧
              (fun c : C => x (shift t c.1)) ≠ (fun c : C => y (shift t c.1))) := by
            rintro ⟨hin, hneC⟩
            apply hcond
            have hy : y = φ x := by
              funext j
              by_cases hex : ∃ c : C, shift t c.1 = j
              · rcases hex with ⟨c, rfl⟩
                rw [hφ_in x c]
                exact congr_fun hin c
              · rw [hφ_out x j (fun c hc h => hex ⟨⟨c, hc⟩, h.symm⟩)]
                exact (hout j (fun c hc h => hex ⟨⟨c, hc⟩, h.symm⟩)).symm
            refine ⟨hy, ?_⟩
            intro hfix
            apply hneC
            rw [hy, hfix]
          rw [if_neg hneg]
        · rw [if_neg hout]
    have hPeq : place (activeOp f) t = fun x y => if y = x ∧ φ x ≠ x then (1 : ℂ) else 0 := by
      ext x y
      simp only [place, activeOp]
      by_cases hcond : y = x ∧ φ x ≠ x
      · obtain ⟨hyx, hne⟩ := hcond
        rw [hyx]
        have hr : (if x = x ∧ φ x ≠ x then (1 : ℂ) else 0) = 1 := if_pos ⟨rfl, hne⟩
        rw [hr]
        have hout : ∀ j, (∀ c ∈ C, j ≠ shift t c) → x j = x j := fun _ _ => rfl
        have hneC : f (fun c : C => x (shift t c.1)) ≠ (fun c : C => x (shift t c.1)) := by
          intro heq
          apply hne
          funext j
          by_cases hex : ∃ c : C, shift t c.1 = j
          · rcases hex with ⟨c, rfl⟩
            rw [hφ_in x c]
            exact congr_fun heq c
          · exact hφ_out x j (fun c hc h => hex ⟨⟨c, hc⟩, h.symm⟩)
        rw [if_pos hout, if_pos ⟨rfl, hneC⟩]
      · rw [if_neg hcond]
        by_cases hout : ∀ j, (∀ c ∈ C, j ≠ shift t c) → x j = y j
        · rw [if_pos hout]
          have hneg : ¬ ((fun c : C => x (shift t c.1)) = (fun c : C => y (shift t c.1)) ∧
              f (fun c : C => x (shift t c.1)) ≠ (fun c : C => x (shift t c.1))) := by
            rintro ⟨hin, hfne⟩
            apply hcond
            have hy : y = x := by
              funext j
              by_cases hex : ∃ c : C, shift t c.1 = j
              · rcases hex with ⟨c, rfl⟩
                exact (congr_fun hin c).symm
              · exact (hout j (fun c hc h => hex ⟨⟨c, hc⟩, h.symm⟩)).symm
            refine ⟨hy, ?_⟩
            intro hfix
            apply hfne
            funext c
            rw [← hφ_in x c, hfix]
          rw [if_neg hneg]
        · rw [if_neg hout]
    rw [trace_mul_gauge, trace_mul_gauge]
    exact involutive_flip_act_bounds φ hφ (gauge_isState hρ) hXeq hPeq
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  have h1T : (0 : ℝ) < 1 / (T.card : ℝ) := one_div_pos.mpr hTpos
  refine ⟨?_, ?_, ?_⟩
  · rw [meanOver, abs_le]
    have hsum_le : ∑ t ∈ T, (ρ * gauge (place (flipOp f) t)).trace.re ≤ (T.card : ℝ) := by
      calc ∑ t ∈ T, (ρ * gauge (place (flipOp f) t)).trace.re
          ≤ ∑ _t ∈ T, (1 : ℝ) := Finset.sum_le_sum fun t _ => (abs_le.mp (hbound t).1).2
        _ = (T.card : ℝ) := by simp [nsmul_eq_mul]
    have hsum_ge : -(T.card : ℝ) ≤ ∑ t ∈ T, (ρ * gauge (place (flipOp f) t)).trace.re := by
      calc -(T.card : ℝ) = ∑ _t ∈ T, (-1 : ℝ) := by simp [nsmul_eq_mul]
        _ ≤ ∑ t ∈ T, (ρ * gauge (place (flipOp f) t)).trace.re :=
            Finset.sum_le_sum fun t _ => (abs_le.mp (hbound t).1).1
    constructor
    · calc (-1 : ℝ) = (1 / (T.card : ℝ)) * -(T.card : ℝ) := by
            rw [mul_neg, one_div_mul_cancel hTpos.ne']
        _ ≤ (1 / (T.card : ℝ)) * ∑ t ∈ T, (ρ * gauge (place (flipOp f) t)).trace.re :=
            mul_le_mul_of_nonneg_left hsum_ge h1T.le
    · calc (1 / (T.card : ℝ)) * ∑ t ∈ T, (ρ * gauge (place (flipOp f) t)).trace.re
          ≤ (1 / (T.card : ℝ)) * (T.card : ℝ) := mul_le_mul_of_nonneg_left hsum_le h1T.le
        _ = 1 := one_div_mul_cancel hTpos.ne'
  · rw [meanOver]
    exact mul_nonneg h1T.le (Finset.sum_nonneg fun t _ => (hbound t).2.1)
  · rw [meanOver]
    have hsum_le : ∑ t ∈ T, (ρ * gauge (place (activeOp f) t)).trace.re ≤ (T.card : ℝ) := by
      calc ∑ t ∈ T, (ρ * gauge (place (activeOp f) t)).trace.re
          ≤ ∑ _t ∈ T, (1 : ℝ) := Finset.sum_le_sum fun t _ => (hbound t).2.2
        _ = (T.card : ℝ) := by simp [nsmul_eq_mul]
    calc (1 / (T.card : ℝ)) * ∑ t ∈ T, (ρ * gauge (place (activeOp f) t)).trace.re
        ≤ (1 / (T.card : ℝ)) * (T.card : ℝ) := mul_le_mul_of_nonneg_left hsum_le h1T.le
      _ = 1 := one_div_mul_cancel hTpos.ne'

private theorem real_pow_le_pow {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : ∀ n : ℕ, a ^ n ≤ b ^ n
  | 0 => le_rfl
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact mul_le_mul (real_pow_le_pow ha hab n) hab ha (pow_nonneg (ha.trans hab) n)

private theorem real_prod_le_prod_aux {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    0 ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    rcases ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi)) with ⟨hs0, hps⟩
    exact ⟨mul_nonneg ha0 hs0, mul_le_mul hag hps hs0 (ha0.trans hag)⟩

private theorem lt_four_pow : ∀ n : ℕ, n < 4 ^ n
  | 0 => by norm_num
  | n + 1 => by
    have ih := lt_four_pow n
    rw [pow_succ]
    omega

/-- **The rate.** If (4.3) holds for every `R ≥ 1` with a density of at least `1/B`, then the mean is at least `-K δ (1 + |log δ|)^d` with a constant that depends on
`p`, `d` and `B` only: for `0 < δ ≤ 1` take `R = max(1, ⌈log_4(1/δ)⌉)`, for `δ = 0` let `R → ∞`, for `δ > 1` use `x ≥ -1`. -/
theorem exists_rate_constant (p d : ℕ) (hd : 1 ≤ d) {B : ℝ} (hB : 0 < B) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x δ y dens : ℝ, -1 ≤ x → 0 ≤ δ → 0 ≤ y → 1 / B ≤ dens →
    (∀ R : ℕ, 1 ≤ R → ∀ b : ℝ, b = (1 / 512) ^ d / ∏ j ∈ range d, ((R : ℝ) + j) →
      b / 4 * y - 16 / 3 * 16 ^ (p - 1) * (1 / 4) ^ R - 8 * (1 / 256) * δ / (dens * b) ≤ x) → -(K * δ * (1 + |Real.log δ|) ^ d) ≤ x := by
  let M : ℝ := 16 / 3 * (16 : ℝ) ^ (p - 1)
  let K : ℝ := 1 + M + (1 / 32 : ℝ) * B * (1024 * (d : ℝ)) ^ d
  have hM_pos : 0 < M := by positivity
  have hK_nonneg : 0 ≤ K := by positivity
  refine ⟨K, hK_nonneg, ?_⟩
  intro x δ y dens hx hδ hy hdens hR
  have hdens_pos : 0 < dens := lt_of_lt_of_le (one_div_pos.mpr hB) hdens
  have hBdens : 1 ≤ B * dens := by
    have h1 := mul_le_mul_of_nonneg_left hdens hB.le
    rwa [mul_one_div_cancel hB.ne'] at h1
  have hstep : ∀ R : ℕ, 1 ≤ R →
      -(M * (1 / 4 : ℝ) ^ R + (1 / 32 : ℝ) * B * (512 * (d : ℝ)) ^ d * (R : ℝ) ^ d * δ) ≤ x := by
    intro R hR1
    set P : ℝ := ∏ j ∈ range d, ((R : ℝ) + j)
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    have hP_pos : 0 < P := Finset.prod_pos fun j _ => by positivity
    set b : ℝ := (1 / 512 : ℝ) ^ d / P
    have hb_pos : 0 < b := div_pos (by positivity) hP_pos
    have hP_le : P ≤ (d : ℝ) ^ d * (R : ℝ) ^ d := by
      calc P = ∏ j ∈ range d, ((R : ℝ) + j) := rfl
        _ ≤ ∏ _j ∈ range d, ((d : ℝ) * (R : ℝ)) := by
            refine (real_prod_le_prod_aux (range d) (fun j => (R : ℝ) + j)
              (fun _ => (d : ℝ) * (R : ℝ)) (fun j _ => by positivity) ?_).2
            intro j hj
            have hjd : (j : ℝ) + 1 ≤ (d : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
            have hR1' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
            have hd1' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
            nlinarith
        _ = ((d : ℝ) * (R : ℝ)) ^ d := by rw [Finset.prod_const, Finset.card_range]
        _ = (d : ℝ) ^ d * (R : ℝ) ^ d := mul_pow _ _ _
    have hprod_ge : 1 ≤ (512 * (d : ℝ)) ^ d * (R : ℝ) ^ d * b := by
      have h512 : (512 : ℝ) ^ d * (1 / 512 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
      have hrat : 1 ≤ (d : ℝ) ^ d * (R : ℝ) ^ d / P := (one_le_div hP_pos).mpr hP_le
      calc (1 : ℝ) ≤ (d : ℝ) ^ d * (R : ℝ) ^ d / P := hrat
        _ = ((512 : ℝ) ^ d * (1 / 512 : ℝ) ^ d) * ((d : ℝ) ^ d * (R : ℝ) ^ d / P) := by rw [h512, one_mul]
        _ = (512 * (d : ℝ)) ^ d * (R : ℝ) ^ d * b := by dsimp only [b]; rw [mul_pow]; ring
    have hC_le : 8 * (1 / 256 : ℝ) * δ / (dens * b) ≤
        (1 / 32 : ℝ) * B * (512 * (d : ℝ)) ^ d * (R : ℝ) ^ d * δ := by
      rw [div_le_iff₀ (mul_pos hdens_pos hb_pos)]
      have h1 : 1 ≤ (B * dens) * ((512 * (d : ℝ)) ^ d * (R : ℝ) ^ d * b) := by nlinarith
      have h2 : (1 / 32 : ℝ) * δ ≤
          (1 / 32 : ℝ) * δ * ((B * dens) * ((512 * (d : ℝ)) ^ d * (R : ℝ) ^ d * b)) :=
        le_mul_of_one_le_right (by positivity) h1
      calc 8 * (1 / 256 : ℝ) * δ = (1 / 32 : ℝ) * δ := by ring
        _ ≤ (1 / 32 : ℝ) * δ * ((B * dens) * ((512 * (d : ℝ)) ^ d * (R : ℝ) ^ d * b)) := h2
        _ = (1 / 32 : ℝ) * B * (512 * (d : ℝ)) ^ d * (R : ℝ) ^ d * δ * (dens * b) := by ring
    have hinst := hR R hR1 b rfl
    have hby : 0 ≤ b / 4 * y := by positivity
    dsimp only [M]
    linarith
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · simp only [mul_zero, zero_mul, neg_zero]
    by_contra hlt
    push_neg at hlt
    have hnx : 0 < -x := by linarith
    let R : ℕ := max 1 (Nat.ceil (M / (-x)) + 1)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR_gt : M / (-x) < (R : ℝ) := by
      have h1 : M / (-x) ≤ (Nat.ceil (M / (-x)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (M / (-x)) + 1 : ℕ) ≤ R := le_max_right _ _
      have h2' : (Nat.ceil (M / (-x)) : ℝ) + 1 ≤ (R : ℝ) := by exact_mod_cast h2
      linarith
    have hR_lt_pow : (R : ℝ) < (4 : ℝ) ^ R := by exact_mod_cast lt_four_pow R
    have hM_lt : M < (4 : ℝ) ^ R * (-x) := (div_lt_iff₀ hnx).mp (hR_gt.trans hR_lt_pow)
    have h4inv : (4 : ℝ) ^ R * (1 / 4 : ℝ) ^ R = 1 := by rw [← mul_pow]; norm_num
    have hM_mul : M * (1 / 4 : ℝ) ^ R < -x := by
      have h1 := mul_lt_mul_of_pos_right hM_lt (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ R)
      calc M * (1 / 4 : ℝ) ^ R < (4 : ℝ) ^ R * (-x) * (1 / 4 : ℝ) ^ R := h1
        _ = ((4 : ℝ) ^ R * (1 / 4 : ℝ) ^ R) * (-x) := by ring
        _ = -x := by rw [h4inv, one_mul]
    have hinst := hstep R hR1
    simp only [mul_zero, add_zero] at hinst
    linarith
  · by_cases hδ1 : δ ≤ 1
    · have hlog_nonpos : Real.log δ ≤ 0 := Real.log_nonpos hδ_pos.le hδ1
      have habs_log : |Real.log δ| = -Real.log δ := abs_of_nonpos hlog_nonpos
      have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
        have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹ := by
          have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
          rw [Real.exp_neg] at h
          linarith
        have h2 : Real.exp (1 / 2) ≤ 2 := by
          have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
          have h3 := mul_le_mul_of_nonneg_right h1 hpos.le
          rw [inv_mul_cancel₀ hpos.ne'] at h3
          linarith
        have h3 : Real.exp 1 ≤ 4 := by
          have h12 : (1 : ℝ) = 1 / 2 + 1 / 2 := by norm_num
          rw [h12, Real.exp_add]
          nlinarith [Real.exp_pos (1 / 2)]
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) h3
      set u : ℝ := -Real.log δ / Real.log 4
      have hu_nonneg : 0 ≤ u := div_nonneg (by linarith) (by linarith)
      have hu_le : u ≤ |Real.log δ| := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 4)]
        nlinarith [abs_nonneg (Real.log δ)]
      let R : ℕ := Nat.ceil u + 1
      have hR1 : 1 ≤ R := by omega
      have hu_le_R : u ≤ (R : ℝ) := by
        have h1 : u ≤ (Nat.ceil u : ℝ) := Nat.le_ceil u
        have h2 : (R : ℝ) = (Nat.ceil u : ℝ) + 1 := by simp [R]
        linarith
      have hR_le : (R : ℝ) ≤ 2 * (1 + |Real.log δ|) := by
        have h1 : (Nat.ceil u : ℝ) < u + 1 := Nat.ceil_lt_add_one hu_nonneg
        have h2 : (R : ℝ) = (Nat.ceil u : ℝ) + 1 := by simp [R]
        linarith [abs_nonneg (Real.log δ)]
      have hpow_le : (1 / 4 : ℝ) ^ R ≤ δ := by
        have hlog_le : -Real.log δ ≤ Real.log ((4 : ℝ) ^ R) := by
          rw [Real.log_pow]
          exact (div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 4)).mp hu_le_R
        have hexp : δ⁻¹ ≤ (4 : ℝ) ^ R := by
          have h := Real.exp_le_exp.mpr hlog_le
          rwa [Real.exp_neg, Real.exp_log hδ_pos,
            Real.exp_log (by positivity : (0 : ℝ) < (4 : ℝ) ^ R)] at h
        have h4inv : (4 : ℝ) ^ R * (1 / 4 : ℝ) ^ R = 1 := by rw [← mul_pow]; norm_num
        have h1 : 1 ≤ δ * (4 : ℝ) ^ R := by
          have h := mul_le_mul_of_nonneg_left hexp hδ_pos.le
          rwa [mul_inv_cancel₀ hδ_pos.ne'] at h
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ R)
        rw [one_mul, mul_assoc, h4inv, mul_one] at h2
        exact h2
      have h1log : (1 : ℝ) ≤ (1 + |Real.log δ|) ^ d := by
        simpa using real_pow_le_pow zero_le_one
          (by linarith [abs_nonneg (Real.log δ)] : (1 : ℝ) ≤ 1 + |Real.log δ|) d
      have hRd_le : (R : ℝ) ^ d ≤ (2 : ℝ) ^ d * (1 + |Real.log δ|) ^ d := by
        calc (R : ℝ) ^ d ≤ (2 * (1 + |Real.log δ|)) ^ d :=
              real_pow_le_pow (Nat.cast_nonneg R) hR_le d
          _ = (2 : ℝ) ^ d * (1 + |Real.log δ|) ^ d := mul_pow _ _ _
      have hA : M * (1 / 4 : ℝ) ^ R ≤ M * δ * (1 + |Real.log δ|) ^ d := by
        have h1 : M * (1 / 4 : ℝ) ^ R ≤ M * δ := mul_le_mul_of_nonneg_left hpow_le hM_pos.le
        have h2 : M * δ ≤ M * δ * (1 + |Real.log δ|) ^ d :=
          le_mul_of_one_le_right (by positivity) h1log
        exact h1.trans h2
      have hC : (1 / 32 : ℝ) * B * (512 * (d : ℝ)) ^ d * (R : ℝ) ^ d * δ ≤
          (1 / 32 : ℝ) * B * (1024 * (d : ℝ)) ^ d * δ * (1 + |Real.log δ|) ^ d := by
        have hcoeff : (0 : ℝ) ≤ (1 / 32 : ℝ) * B * (512 * (d : ℝ)) ^ d * δ := by positivity
        have h1 := mul_le_mul_of_nonneg_left hRd_le hcoeff
        have hpow2 : (512 * (d : ℝ)) ^ d * (2 : ℝ) ^ d = (1024 * (d : ℝ)) ^ d := by
          rw [← mul_pow]; congr 1; ring
        calc (1 / 32 : ℝ) * B * (512 * (d : ℝ)) ^ d * (R : ℝ) ^ d * δ
            = (1 / 32 : ℝ) * B * (512 * (d : ℝ)) ^ d * δ * (R : ℝ) ^ d := by ring
          _ ≤ (1 / 32 : ℝ) * B * (512 * (d : ℝ)) ^ d * δ *
                ((2 : ℝ) ^ d * (1 + |Real.log δ|) ^ d) := h1
          _ = (1 / 32 : ℝ) * B * ((512 * (d : ℝ)) ^ d * (2 : ℝ) ^ d) * δ *
                (1 + |Real.log δ|) ^ d := by ring
          _ = (1 / 32 : ℝ) * B * (1024 * (d : ℝ)) ^ d * δ * (1 + |Real.log δ|) ^ d := by
                rw [hpow2]
      have hinst := hstep R hR1
      have hpos_extra : 0 ≤ δ * (1 + |Real.log δ|) ^ d := by positivity
      have hK_eq : K * δ * (1 + |Real.log δ|) ^ d =
          δ * (1 + |Real.log δ|) ^ d + M * δ * (1 + |Real.log δ|) ^ d +
          (1 / 32 : ℝ) * B * (1024 * (d : ℝ)) ^ d * δ * (1 + |Real.log δ|) ^ d := by
        dsimp only [K]; ring
      linarith
    · push_neg at hδ1
      have h1log : (1 : ℝ) ≤ (1 + |Real.log δ|) ^ d := by
        simpa using real_pow_le_pow zero_le_one
          (by linarith [abs_nonneg (Real.log δ)] : (1 : ℝ) ≤ 1 + |Real.log δ|) d
      have hK1 : (1 : ℝ) ≤ K := by
        dsimp only [K]
        linarith [show (0 : ℝ) ≤ M + (1 / 32 : ℝ) * B * (1024 * (d : ℝ)) ^ d by positivity]
      have hprod : 1 ≤ K * δ * (1 + |Real.log δ|) ^ d := by
        have h1 : 1 ≤ K * δ := by nlinarith
        nlinarith
      linarith

end J1J2NeelLRO
