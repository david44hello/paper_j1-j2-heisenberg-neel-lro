-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Strip.Blocks
import all J1J2NeelLRO.Strip.Blocks

/-!
# Rectangles in the torus
-/

public section

open Matrix Finset Complex
open scoped ComplexOrder

namespace J1J2NeelLRO

/-- The coupling of two sites of the plane: `1` for nearest neighbors, `g` for diagonal neighbors, `0` otherwise. -/
noncomputable def planeCoupling (g : ℝ) (u v : ℤ × ℤ) : ℝ :=
  (if v = u + (1, 0) then 1 else 0) + (if v = u + (0, 1) then 1 else 0) + (if u = v + (1, 0) then 1 else 0) +
    (if u = v + (0, 1) then 1 else 0) + g * ((if v = u + (1, 1) then 1 else 0) + (if v = u + (1, -1) then 1 else 0) +
      (if u = v + (1, 1) then 1 else 0) + (if u = v + (1, -1) then 1 else 0))

/-- The coupling in a rectangle of `M` columns and `N` rows. -/
noncomputable def rectCoupling (g : ℝ) (M N : ℕ) (u v : Fin M × Fin N) : ℝ :=
  planeCoupling g ((u.1 : ℕ), (u.2 : ℕ)) ((v.1 : ℕ), (v.2 : ℕ))

/-- The coupling of two sites of the torus: `1` for nearest neighbors, `g` for diagonal neighbors, `0` otherwise. -/
private noncomputable def torusCoupling (L : ℕ) (g : ℝ) (u v : Site L) : ℝ :=
  (if v = u + (1, 0) then 1 else 0) + (if v = u + (0, 1) then 1 else 0) +
    (if u = v + (1, 0) then 1 else 0) + (if u = v + (0, 1) then 1 else 0) +
    g * ((if v = u + (1, 1) then 1 else 0) + (if v = u + (1, -1) then 1 else 0) +
      (if u = v + (1, 1) then 1 else 0) + (if u = v + (1, -1) then 1 else 0))

/-- Summing a symmetric bond indicator for a single shift `d` gives twice the sum over all sites. -/
private lemma sum_if_shift {L : ℕ} [NeZero L] (d : Site L) :
    (∑ u : Site L, ∑ v : Site L,
      (((if v = u + d then (1 : ℝ) else 0) + (if u = v + d then (1 : ℝ) else 0) : ℝ) : ℂ) • exchange u v) =
      (2 : ℂ) • ∑ u : Site L, exchange u (u + d) := by
  have hterm (u v : Site L) :
      (((if v = u + d then (1 : ℝ) else 0) + (if u = v + d then (1 : ℝ) else 0) : ℝ) : ℂ) • exchange u v =
        (if v = u + d then exchange u v else 0) + (if u = v + d then exchange u v else 0) := by
    rw [Complex.ofReal_add, add_smul]
    congr 1 <;> (split_ifs <;> simp)
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ u : Site L, ∑ v : Site L, if v = u + d then exchange u v else 0) =
      ∑ u : Site L, exchange u (u + d) := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : (∑ u : Site L, ∑ v : Site L, if u = v + d then exchange u v else 0) =
      ∑ u : Site L, exchange u (u + d) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun v _ => exchange_comm (v + d) v
  rw [h1, h2, ← one_add_one_eq_two, add_smul, one_smul]

/-- The torus Hamiltonian is `pairHam` of `torusCoupling`. -/
private lemma hamiltonian_eq_pairHam {L : ℕ} [NeZero L] (g : ℝ) :
    hamiltonian L g = pairHam (torusCoupling L g) := by
  unfold hamiltonian pairHam
  let p (d : Site L) (u v : Site L) : ℝ :=
    (if v = u + d then 1 else 0) + (if u = v + d then 1 else 0)
  have hJ (u v : Site L) :
      (torusCoupling L g u v : ℂ) • exchange u v =
        ((p (1, 0) u v : ℂ) • exchange u v + (p (0, 1) u v : ℂ) • exchange u v) +
          (g : ℂ) • ((p (1, 1) u v : ℂ) • exchange u v + (p (1, -1) u v : ℂ) • exchange u v) := by
    have hr : torusCoupling L g u v =
        (p (1, 0) u v + p (0, 1) u v) + g * (p (1, 1) u v + p (1, -1) u v) := by
      simp only [torusCoupling, p]
      ring
    rw [hr]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, add_smul, mul_smul]
  simp_rw [hJ, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_add_distrib]
  dsimp only [p]
  rw [sum_if_shift (1, 0), sum_if_shift (0, 1), sum_if_shift (1, 1), sum_if_shift (1, -1)]
  have hhalf : (1 / 2 : ℂ) * 2 = 1 := by norm_num
  have hhalfg1 : (1 / 2 : ℂ) * ((g : ℂ) * 2) = (g : ℂ) := by ring
  have hhalfg2 : (1 / 2 : ℂ) * (g : ℂ) * 2 = (g : ℂ) := by ring
  simp only [smul_add, smul_smul, hhalf, hhalfg1, hhalfg2, one_smul]

/-- Natural numbers strictly below `L` are equal modulo `L` if and only if they are equal. -/
private lemma natCast_zmod_eq_iff {L a b : ℕ} (ha : a < L) (hb : b < L) :
    ((a : ZMod L) = (b : ZMod L)) ↔ a = b := by
  constructor
  · intro h
    have h' := congr_arg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'
    exact h'
  · rintro rfl
    rfl

/-- For `L ≥ 4` the torus coupling vanishes on the diagonal. -/
private lemma torusCoupling_diag {L : ℕ} (h4 : 4 ≤ L) (g : ℝ) (u : Site L) :
    torusCoupling L g u u = 0 := by
  have h10 : (1 : ZMod L) ≠ 0 := by
    intro h
    have h1 : ((1 : ℕ) : ZMod L) = ((0 : ℕ) : ZMod L) := by simpa using h
    rw [natCast_zmod_eq_iff (by omega) (by omega)] at h1
    omega
  have hne (d : Site L) (hd : d ≠ 0) : u ≠ u + d := by
    intro h
    apply hd
    have hsub := congr_arg (fun x => x - u) h
    simpa using hsub.symm
  have hd10 : ((1, 0) : Site L) ≠ 0 := fun h => h10 (congr_arg Prod.fst h)
  have hd01 : ((0, 1) : Site L) ≠ 0 := fun h => h10 (congr_arg Prod.snd h)
  have hd11 : ((1, 1) : Site L) ≠ 0 := fun h => h10 (congr_arg Prod.fst h)
  have hd1m1 : ((1, -1) : Site L) ≠ 0 := fun h => h10 (congr_arg Prod.fst h)
  simp only [torusCoupling, if_neg (hne _ hd10), if_neg (hne _ hd01),
    if_neg (hne _ hd11), if_neg (hne _ hd1m1), add_zero, mul_zero]

/-- For coordinates in `{0, …, L - 2}` and a step `d ∈ {-1, 0, 1}`, equality modulo `L` agrees with equality in `ℤ`. -/
private lemma zmod_eq_add_step_iff {L a b : ℕ} (ha : a < L - 1) (hb : b < L - 1) {d : ℤ}
    (hd : d = -1 ∨ d = 0 ∨ d = 1) :
    ((b : ZMod L) = (a : ZMod L) + (d : ZMod L)) ↔ ((b : ℤ) = (a : ℤ) + d) := by
  rcases hd with rfl | rfl | rfl
  · have hiff : ((b : ZMod L) = (a : ZMod L) + ((-1 : ℤ) : ZMod L)) ↔
        (((b + 1 : ℕ) : ZMod L) = (a : ZMod L)) := by
      push_cast
      rw [← sub_eq_add_neg, eq_sub_iff_add_eq]
    rw [hiff, natCast_zmod_eq_iff (by omega) (by omega)]
    omega
  · have hiff : ((b : ZMod L) = (a : ZMod L) + ((0 : ℤ) : ZMod L)) ↔
        ((b : ZMod L) = (a : ZMod L)) := by
      simp
    rw [hiff, natCast_zmod_eq_iff (by omega) (by omega)]
    omega
  · have hiff : ((b : ZMod L) = (a : ZMod L) + ((1 : ℤ) : ZMod L)) ↔
        ((b : ZMod L) = ((a + 1 : ℕ) : ZMod L)) := by
      push_cast
      rfl
    rw [hiff, natCast_zmod_eq_iff (by omega) (by omega)]
    omega

/-- Two-dimensional version of `zmod_eq_add_step_iff` on `{0, …, L - 2}²`. -/
private lemma zmod_pair_eq_add_step_iff {L x₁ y₁ x₂ y₂ : ℕ}
    (hx₁ : x₁ < L - 1) (hy₁ : y₁ < L - 1) (hx₂ : x₂ < L - 1) (hy₂ : y₂ < L - 1)
    {d₁ d₂ : ℤ} (hd₁ : d₁ = -1 ∨ d₁ = 0 ∨ d₁ = 1) (hd₂ : d₂ = -1 ∨ d₂ = 0 ∨ d₂ = 1) :
    (((x₂ : ZMod L), (y₂ : ZMod L)) = ((x₁ : ZMod L), (y₁ : ZMod L)) + ((d₁ : ZMod L), (d₂ : ZMod L))) ↔
      (((x₂ : ℤ), (y₂ : ℤ)) = ((x₁ : ℤ), (y₁ : ℤ)) + (d₁, d₂)) := by
  simp only [Prod.mk_add_mk, Prod.mk.injEq,
    zmod_eq_add_step_iff hx₁ hx₂ hd₁, zmod_eq_add_step_iff hy₁ hy₂ hd₂]

/-- On `{0, …, L - 2}²` the torus coupling coincides with the plane coupling. -/
private lemma torusCoupling_eq_planeCoupling {L : ℕ} (g : ℝ) {x₁ y₁ x₂ y₂ : ℕ}
    (hx₁ : x₁ < L - 1) (hy₁ : y₁ < L - 1) (hx₂ : x₂ < L - 1) (hy₂ : y₂ < L - 1) :
    torusCoupling L g ((x₁ : ZMod L), (y₁ : ZMod L)) ((x₂ : ZMod L), (y₂ : ZMod L)) =
      planeCoupling g ((x₁ : ℤ), (y₁ : ℤ)) ((x₂ : ℤ), (y₂ : ℤ)) := by
  unfold torusCoupling planeCoupling
  have h10 := zmod_pair_eq_add_step_iff hx₁ hy₁ hx₂ hy₂ (d₁ := 1) (d₂ := 0) (by omega) (by omega)
  have h01 := zmod_pair_eq_add_step_iff hx₁ hy₁ hx₂ hy₂ (d₁ := 0) (d₂ := 1) (by omega) (by omega)
  have h10' := zmod_pair_eq_add_step_iff hx₂ hy₂ hx₁ hy₁ (d₁ := 1) (d₂ := 0) (by omega) (by omega)
  have h01' := zmod_pair_eq_add_step_iff hx₂ hy₂ hx₁ hy₁ (d₁ := 0) (d₂ := 1) (by omega) (by omega)
  have h11 := zmod_pair_eq_add_step_iff hx₁ hy₁ hx₂ hy₂ (d₁ := 1) (d₂ := 1) (by omega) (by omega)
  have h1m1 := zmod_pair_eq_add_step_iff hx₁ hy₁ hx₂ hy₂ (d₁ := 1) (d₂ := -1) (by omega) (by omega)
  have h11' := zmod_pair_eq_add_step_iff hx₂ hy₂ hx₁ hy₁ (d₁ := 1) (d₂ := 1) (by omega) (by omega)
  have h1m1' := zmod_pair_eq_add_step_iff hx₂ hy₂ hx₁ hy₁ (d₁ := 1) (d₂ := -1) (by omega) (by omega)
  simp only [Int.cast_one, Int.cast_zero, Int.cast_neg] at h10 h01 h10' h01' h11 h1m1 h11' h1m1'
  simp only [h10, h01, h10', h01', h11, h1m1, h11', h1m1']

/-- The plane coupling is invariant under translations. -/
private lemma planeCoupling_add_left (g : ℝ) (t u v : ℤ × ℤ) :
    planeCoupling g (t + u) (t + v) = planeCoupling g u v := by
  unfold planeCoupling
  have h (a b d : ℤ × ℤ) : (t + b = t + a + d) ↔ (b = a + d) := by
    rcases t with ⟨t₁, t₂⟩
    rcases a with ⟨a₁, a₂⟩
    rcases b with ⟨b₁, b₂⟩
    rcases d with ⟨d₁, d₂⟩
    simp only [Prod.mk_add_mk, Prod.mk.injEq]
    omega
  simp only [h]

/-- Each tiled coordinate `M * a + u` with `a < (L - 1) / M` and `u < M` lies strictly below `L - 1`. -/
private lemma coord_lt {L M : ℕ} (a : Fin ((L - 1) / M)) (u : Fin M) : M * a.1 + u.1 < L - 1 := by
  have h1 : M * (a.1 + 1) ≤ M * ((L - 1) / M) := Nat.mul_le_mul_left M a.2
  have h2 := Nat.div_add_mod (L - 1) M
  have h3 : M * a.1 + u.1 < M * (a.1 + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_lt_add_left u.2 (M * a.1)
  omega

/-- Uniqueness of the Euclidean decomposition `M * a + u` with `u < M`. -/
private lemma mul_add_inj {M a₁ a₂ u₁ u₂ : ℕ} (hu₁ : u₁ < M) (hu₂ : u₂ < M)
    (h : M * a₁ + u₁ = M * a₂ + u₂) : a₁ = a₂ ∧ u₁ = u₂ := by
  have ha : a₁ = a₂ := by
    rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
    · have hle : M * (a₁ + 1) ≤ M * a₂ := Nat.mul_le_mul_left M hlt
      rw [Nat.mul_add, Nat.mul_one] at hle
      omega
    · exact heq
    · have hle : M * (a₂ + 1) ≤ M * a₁ := Nat.mul_le_mul_left M hgt
      rw [Nat.mul_add, Nat.mul_one] at hle
      omega
  subst ha
  exact ⟨rfl, by omega⟩

/-- The energy of the torus is at most the energy of the disjoint copies of a rectangle that fit into the square
`{0, …, L - 2}^2`. In this square two sites are neighbors on the torus if and only if they are neighbors in the plane. -/
theorem groundEnergy_torus_le {L : ℕ} [NeZero L] (h4 : 4 ≤ L) (g : ℝ) {M N : ℕ} (hM : 0 < M) (hN : 0 < N) :
    groundEnergy (hamiltonian L g) ≤
      (((L - 1) / M * ((L - 1) / N) : ℕ) : ℝ) * groundEnergy (pairHam (rectCoupling g M N)) := by
  rw [hamiltonian_eq_pairHam]
  let e : Fin ((L - 1) / M * ((L - 1) / N)) ≃ Fin ((L - 1) / M) × Fin ((L - 1) / N) := finProdFinEquiv.symm
  let φ : Fin ((L - 1) / M * ((L - 1) / N)) × (Fin M × Fin N) → Site L := fun p =>
    let ab := e p.1
    (((M * ab.1.1 + p.2.1.1 : ℕ) : ZMod L), ((N * ab.2.1 + p.2.2.1 : ℕ) : ZMod L))
  have hφ : Function.Injective φ := by
    rintro ⟨c₁, u₁, v₁⟩ ⟨c₂, u₂, v₂⟩ h
    have h1 : (((M * (e c₁).1.1 + u₁.1 : ℕ) : ZMod L)) = (((M * (e c₂).1.1 + u₂.1 : ℕ) : ZMod L)) :=
      congr_arg Prod.fst h
    have h2 : (((N * (e c₁).2.1 + v₁.1 : ℕ) : ZMod L)) = (((N * (e c₂).2.1 + v₂.1 : ℕ) : ZMod L)) :=
      congr_arg Prod.snd h
    have hx₁ := coord_lt (e c₁).1 u₁
    have hx₂ := coord_lt (e c₂).1 u₂
    have hy₁ := coord_lt (e c₁).2 v₁
    have hy₂ := coord_lt (e c₂).2 v₂
    rw [natCast_zmod_eq_iff (by omega) (by omega)] at h1
    rw [natCast_zmod_eq_iff (by omega) (by omega)] at h2
    obtain ⟨ha, hu⟩ := mul_add_inj u₁.2 u₂.2 h1
    obtain ⟨hb, hv⟩ := mul_add_inj v₁.2 v₂.2 h2
    have hab : e c₁ = e c₂ := Prod.ext (Fin.ext ha) (Fin.ext hb)
    exact Prod.ext (e.injective hab) (Prod.ext (Fin.ext hu) (Fin.ext hv))
  have hcoup : ∀ c u v, torusCoupling L g (φ (c, u)) (φ (c, v)) = rectCoupling g M N u v := by
    intro c ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
    dsimp only [φ, rectCoupling]
    set ab := e c
    rw [torusCoupling_eq_planeCoupling g (coord_lt ab.1 u₁) (coord_lt ab.2 u₂)
      (coord_lt ab.1 v₁) (coord_lt ab.2 v₂)]
    have hpair (x y a b : ℕ) :
        (((x + a : ℕ) : ℤ), ((y + b : ℕ) : ℤ)) = ((x : ℤ), (y : ℤ)) + ((a : ℤ), (b : ℤ)) := by
      simp only [Nat.cast_add, Prod.mk_add_mk]
    rw [hpair, hpair, planeCoupling_add_left]
  exact groundEnergy_pairHam_packing φ hφ (torusCoupling L g) (torusCoupling_diag h4 g)
    (rectCoupling g M N) hcoup

/-- One-dimensional density limit: `⌊(L - 1) / M⌋ / L → 1 / M` as `L → ∞`. -/
private lemma tendsto_div_nat {M : ℕ} (hM : 0 < M) :
    Filter.Tendsto (fun L : ℕ => (((L - 1) / M : ℕ) : ℝ) / (L : ℝ)) Filter.atTop (nhds (1 / (M : ℝ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  refine ⟨K + 1, fun L hL => ?_⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM0 : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  have hL0 : (L : ℝ) ≠ 0 := ne_of_gt hLpos
  have hLK : (K : ℝ) < (L : ℝ) := Nat.cast_lt.mpr (by omega)
  set q : ℕ := (L - 1) / M
  set r : ℕ := (L - 1) % M
  have hdiv : M * q + (r + 1) = L := by
    have hdm : M * q + r = L - 1 := Nat.div_add_mod (L - 1) M
    omega
  have hmod : r + 1 ≤ M := Nat.mod_lt (L - 1) hM
  have hdivR : (L : ℝ) = (M : ℝ) * (q : ℝ) + ((r : ℝ) + 1) := by
    have h' : ((M * q + (r + 1) : ℕ) : ℝ) = (L : ℝ) := congr_arg Nat.cast hdiv
    push_cast at h'
    exact h'.symm
  have hmodR : (r : ℝ) + 1 ≤ (M : ℝ) := by
    have h' : ((r + 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hmod
    push_cast at h'
    exact h'
  have hdiff : 1 / (M : ℝ) - (q : ℝ) / (L : ℝ) = ((r : ℝ) + 1) / ((M : ℝ) * (L : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hM0 hL0), sub_mul]
    have h1 : (1 / (M : ℝ)) * ((M : ℝ) * (L : ℝ)) = (L : ℝ) := by
      have : (1 / (M : ℝ)) * ((M : ℝ) * (L : ℝ)) = (1 / (M : ℝ) * (M : ℝ)) * (L : ℝ) := by ring
      rw [this, div_mul_cancel₀ _ hM0, one_mul]
    have h2 : ((q : ℝ) / (L : ℝ)) * ((M : ℝ) * (L : ℝ)) = (M : ℝ) * (q : ℝ) := by
      have : ((q : ℝ) / (L : ℝ)) * ((M : ℝ) * (L : ℝ)) = ((q : ℝ) / (L : ℝ) * (L : ℝ)) * (M : ℝ) := by ring
      rw [this, div_mul_cancel₀ _ hL0, mul_comm]
    rw [h1, h2, hdivR]
    ring
  have hle : ((r : ℝ) + 1) / ((M : ℝ) * (L : ℝ)) ≤ 1 / (L : ℝ) := by
    rw [div_le_iff₀ (mul_pos hMpos hLpos)]
    have : (1 / (L : ℝ)) * ((M : ℝ) * (L : ℝ)) = (1 / (L : ℝ) * (L : ℝ)) * (M : ℝ) := by ring
    rw [this, div_mul_cancel₀ _ hL0, one_mul]
    exact hmodR
  have hlt : 1 / (L : ℝ) < ε := by
    have h1 : 1 < (L : ℝ) * ε := (div_lt_iff₀ hε).mp (lt_trans hK hLK)
    exact (div_lt_iff₀ hLpos).mpr (by rw [mul_comm]; exact h1)
  rw [Real.dist_eq, abs_sub_comm, hdiff, abs_of_nonneg (by positivity)]
  exact lt_of_le_of_lt hle hlt

/-- The number of copies per site tends to the inverse of the number of sites of the rectangle. -/
theorem tendsto_copies {M N : ℕ} (hM : 0 < M) (hN : 0 < N) :
    Filter.Tendsto (fun L : ℕ => (((L - 1) / M * ((L - 1) / N) : ℕ) : ℝ) / (L : ℝ) ^ 2) Filter.atTop
      (nhds (1 / ((M : ℝ) * N))) := by
  have h := (tendsto_div_nat hM).mul (tendsto_div_nat hN)
  have heq : (1 / (M : ℝ)) * (1 / (N : ℝ)) = 1 / ((M : ℝ) * N) := by ring
  rw [heq] at h
  refine h.congr fun L => ?_
  rw [Nat.cast_mul]
  ring

end J1J2NeelLRO
