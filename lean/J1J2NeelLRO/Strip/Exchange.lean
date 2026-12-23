-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Spin.Algebra
public import J1J2NeelLRO.Spin.Ground

/-!
# Bounds of one exchange, and the variational principle for density matrices
-/

public section

open Matrix Finset Complex
open scoped ComplexOrder

namespace J1J2NeelLRO

private def quadForm {n : Type*} [Fintype n] (M : Matrix n n ℂ) (v : n → ℂ) : ℂ :=
  ∑ i : n, ∑ j : n, star (v i) * M i j * v j

private theorem complex_add_nonneg {z w : ℂ} (hz : 0 ≤ z) (hw : 0 ≤ w) : 0 ≤ z + w := by
  rw [Complex.le_def] at hz hw ⊢
  simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im] at hz hw ⊢
  exact ⟨by linarith, by linarith⟩

private theorem complex_ofReal_mul_nonneg {c : ℝ} {z : ℂ} (hc : 0 ≤ c) (hz : 0 ≤ z) :
    0 ≤ (c : ℂ) * z := by
  rw [Complex.le_def] at hz ⊢
  simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im] at hz ⊢
  exact ⟨by simp only [zero_mul, sub_zero]; exact mul_nonneg hc hz.1, by rw [← hz.2]; ring⟩

private theorem quadForm_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) (v : n → ℂ) : 0 ≤ quadForm M v := by
  let x : n →₀ ℂ := Finsupp.equivFunOnFinite.symm v
  have h := hM.2 x
  have hx : ∀ i, x i = v i := fun i =>
    congrFun (Finsupp.equivFunOnFinite.apply_symm_apply v) i
  have hsum_eq : ∀ (g : n → ℂ → ℂ), (∀ i, g i 0 = 0) → x.sum g = ∑ i : n, g i (x i) := by
    intro g hg
    unfold Finsupp.sum
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hxi : x i = 0 := by
      by_contra hne
      exact hi (Finsupp.mem_support_iff.mpr hne)
    rw [hxi, hg]
  have hinner : ∀ i (xi : ℂ),
      (x.sum fun j xj => star xi * M i j * xj) = ∑ j : n, star xi * M i j * v j := by
    intro i xi
    rw [hsum_eq _ (fun j => by simp)]
    exact Finset.sum_congr rfl fun j _ => by rw [hx]
  have houter : (x.sum fun i xi => x.sum fun j xj => star xi * M i j * xj) = quadForm M v := by
    rw [hsum_eq _ (fun i => by rw [hinner]; simp)]
    exact Finset.sum_congr rfl fun i _ => by rw [hinner, hx]
  rwa [houter] at h

private theorem quadForm_single {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (i : n) :
    quadForm M (fun a => if a = i then 1 else 0) = M i i := by
  unfold quadForm
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro h; exact (h (Finset.mem_univ i)).elim
  · intro a _ hai
    exact Finset.sum_eq_zero fun j _ => by simp [hai]
  · intro h; exact (h (Finset.mem_univ i)).elim

private theorem sum_eq_add_of_ne {n : Type*} [Fintype n] [DecidableEq n]
    {i j : n} (hij : i ≠ j) (f : n → ℂ) (hf : ∀ a, a ≠ i → a ≠ j → f a = 0) :
    ∑ a : n, f a = f i + f j := by
  have hsub : ∑ a : n, f a = ∑ a ∈ ({i, j} : Finset n), f a := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact hf a ha.1 ha.2
  rw [hsub, Finset.sum_pair hij]

private theorem entry_eq_zero_of_diag_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hBh : B.IsHermitian) (hBq : ∀ v : n → ℂ, 0 ≤ quadForm B v)
    {i : n} (hii : B i i = 0) (j : n) : B i j = 0 := by
  by_cases hij : i = j
  · subst hij; exact hii
  · have hjj : 0 ≤ (B j j).re := by
      have h0 : 0 ≤ B j j := by
        rw [← quadForm_single B j]
        exact hBq _
      simpa using (Complex.le_def.mp h0).1
    have hji : B j i = star (B i j) := by
      have h := congrFun (congrFun hBh.eq j) i
      simpa [Matrix.conjTranspose_apply] using h.symm
    have hquad : ∀ r : ℝ, 0 ≤ 2 * r * ((B i j).re ^ 2 + (B i j).im ^ 2) + (B j j).re := by
      intro r
      let t : ℂ := (r : ℂ) * B i j
      let v : n → ℂ := fun a => if a = i then t else if a = j then 1 else 0
      have hvi : v i = t := by simp [v]
      have hvj : v j = 1 := by simp [v, Ne.symm hij]
      have hvo : ∀ a, a ≠ i → a ≠ j → v a = 0 := fun a hai haj => by simp [v, hai, haj]
      have hq_val : quadForm B v = star t * B i j + star (B i j) * t + B j j := by
        unfold quadForm
        rw [sum_eq_add_of_ne hij _ fun a hai haj =>
          Finset.sum_eq_zero fun b _ => by simp [hvo a hai haj]]
        rw [sum_eq_add_of_ne hij _ fun b hbi hbj => by simp [hvo b hbi hbj]]
        rw [sum_eq_add_of_ne hij _ fun b hbi hbj => by simp [hvo b hbi hbj]]
        rw [hvi, hvj, hii, hji]
        simp only [mul_zero, zero_mul, zero_add, mul_one, star_one, one_mul]
        ring
      have hnonneg : 0 ≤ (quadForm B v).re := by
        simpa using (Complex.le_def.mp (hBq v)).1
      rw [hq_val] at hnonneg
      have hre : (star t * B i j + star (B i j) * t + B j j).re =
          2 * r * ((B i j).re ^ 2 + (B i j).im ^ 2) + (B j j).re := by
        dsimp only [t]
        simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.star_def,
          map_mul, Complex.conj_ofReal, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      rwa [hre] at hnonneg
    by_contra hne
    have hnorm_pos : 0 < (B i j).re ^ 2 + (B i j).im ^ 2 := by
      have hsq1 : 0 ≤ (B i j).re ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (B i j).im ^ 2 := sq_nonneg _
      rcases lt_or_eq_of_le (add_nonneg hsq1 hsq2) with hlt | heq
      · exact hlt
      · exfalso
        apply hne
        have hre0 : (B i j).re = 0 := sq_eq_zero_iff.mp (by linarith)
        have him0 : (B i j).im = 0 := sq_eq_zero_iff.mp (by linarith)
        exact Complex.ext (by simpa using hre0) (by simpa using him0)
    have hneg := hquad (-(((B j j).re + 1) / ((B i j).re ^ 2 + (B i j).im ^ 2)))
    have hcalc : 2 * (-(((B j j).re + 1) / ((B i j).re ^ 2 + (B i j).im ^ 2))) *
        ((B i j).re ^ 2 + (B i j).im ^ 2) + (B j j).re = -(B j j).re - 2 := by
      have hne0 : (B i j).re ^ 2 + (B i j).im ^ 2 ≠ 0 := ne_of_gt hnorm_pos
      field_simp [hne0]
      ring
    linarith

private theorem trace_mul_nonneg_of_quad {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hAq : ∀ v : n → ℂ, 0 ≤ quadForm A v) :
    ∀ m : ℕ, ∀ B : Matrix n n ℂ, B.IsHermitian → (∀ v : n → ℂ, 0 ≤ quadForm B v) →
      (Finset.univ.filter fun i : n => B i i ≠ 0).card ≤ m →
      0 ≤ (A * B).trace := by
  intro m
  induction m with
  | zero =>
    intro B hBh hBq hcard
    have hall : ∀ i : n, B i i = 0 := by
      intro i
      by_contra hne
      have hpos : 0 < (Finset.univ.filter fun a : n => B a a ≠ 0).card :=
        Finset.card_pos.mpr ⟨i, by simp [hne]⟩
      omega
    have hB0 : B = 0 := by
      ext i j
      exact entry_eq_zero_of_diag_eq_zero hBh hBq (hall i) j
    rw [hB0, mul_zero, Matrix.trace_zero]
  | succ m ih =>
    intro B hBh hBq hcard
    by_cases hall : ∀ i : n, B i i = 0
    · have hB0 : B = 0 := by
        ext i j
        exact entry_eq_zero_of_diag_eq_zero hBh hBq (hall i) j
      rw [hB0, mul_zero, Matrix.trace_zero]
    · push_neg at hall
      obtain ⟨k, hkk⟩ := hall
      let d : ℂ := B k k
      have hd0 : 0 ≤ d := by
        change 0 ≤ B k k
        rw [← quadForm_single B k]
        exact hBq _
      have hd_re_nonneg : 0 ≤ d.re := by simpa using (Complex.le_def.mp hd0).1
      have hd_im : d.im = 0 := by simpa using (Complex.le_def.mp hd0).2.symm
      have hd_eq : d = (d.re : ℂ) := Complex.ext (by simp) (by simp [hd_im])
      have hd_re_pos : 0 < d.re := by
        rcases lt_or_eq_of_le hd_re_nonneg with hlt | heq
        · exact hlt
        · exfalso
          apply hkk
          change d = 0
          rw [hd_eq, ← heq]
          simp
      have hd_ne : d ≠ 0 := hkk
      have hd_inv_eq : d⁻¹ = (((d.re)⁻¹ : ℝ) : ℂ) := by
        rw [Complex.ofReal_inv, ← hd_eq]
      have hd_star : star d = d := by rw [hd_eq]; simp
      have hd_inv_star : star d⁻¹ = d⁻¹ := by rw [hd_inv_eq]; simp
      let R : Matrix n n ℂ := fun i j => d⁻¹ * B i k * star (B j k)
      let B' : Matrix n n ℂ := B - R
      have hR_herm : R.IsHermitian := by
        ext i j
        rw [Matrix.conjTranspose_apply]
        dsimp only [R]
        rw [star_mul, star_mul, star_star, hd_inv_star]
        ring
      have hB'_herm : B'.IsHermitian := by
        change (B - R)ᴴ = B - R
        rw [Matrix.conjTranspose_sub, hBh.eq, hR_herm.eq]
      have hBkj : ∀ j : n, B k j = star (B j k) := fun j => by
        have h := congrFun (congrFun hBh.eq k) j
        simpa [Matrix.conjTranspose_apply] using h.symm
      have hB'_quad : ∀ v : n → ℂ, 0 ≤ quadForm B' v := by
        intro v
        let s : ℂ := ∑ j : n, star (B j k) * v j
        let α : ℂ := -d⁻¹ * s
        let e : n → ℂ := fun i => if i = k then α else 0
        let w : n → ℂ := fun i => v i + e i
        have hstar_s : star s = ∑ i : n, star (v i) * B i k := by
          dsimp only [s]
          rw [star_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [star_mul, star_star]
        have hqR : quadForm R v = d⁻¹ * star s * s := by
          unfold quadForm
          calc ∑ i : n, ∑ j : n, star (v i) * R i j * v j
              = ∑ i : n, ∑ j : n, (d⁻¹ * (star (v i) * B i k)) * (star (B j k) * v j) := by
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                  dsimp only [R]; ring
            _ = ∑ i : n, (d⁻¹ * (star (v i) * B i k)) * s := by
                  refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
            _ = (∑ i : n, d⁻¹ * (star (v i) * B i k)) * s := by rw [← Finset.sum_mul]
            _ = d⁻¹ * (∑ i : n, star (v i) * B i k) * s := by rw [← Finset.mul_sum]
            _ = d⁻¹ * star s * s := by rw [hstar_s]
        have hq_sub : quadForm B' v = quadForm B v - quadForm R v := by
          unfold quadForm
          simp only [B', Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
        have hT2 : ∑ i : n, ∑ j : n, star (e i) * B i j * v j = star α * s := by
          rw [Finset.sum_eq_single k]
          · simp only [e, if_pos rfl, s, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by rw [hBkj j]; ring
          · intro i _ hik; exact Finset.sum_eq_zero fun j _ => by simp [e, hik]
          · intro hk; exact (hk (Finset.mem_univ k)).elim
        have hT3 : ∑ i : n, ∑ j : n, star (v i) * B i j * e j = star s * α := by
          calc ∑ i : n, ∑ j : n, star (v i) * B i j * e j
              = ∑ i : n, star (v i) * B i k * α := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_eq_single k]
                  · simp [e]
                  · intro j _ hjk; simp [e, hjk]
                  · intro hk; exact (hk (Finset.mem_univ k)).elim
            _ = (∑ i : n, star (v i) * B i k) * α := by rw [← Finset.sum_mul]
            _ = star s * α := by rw [hstar_s]
        have hT4 : ∑ i : n, ∑ j : n, star (e i) * B i j * e j = star α * d * α := by
          rw [Finset.sum_eq_single k]
          · rw [Finset.sum_eq_single k]
            · simp [e, d]
            · intro j _ hjk; simp [e, hjk]
            · intro hk; exact (hk (Finset.mem_univ k)).elim
          · intro i _ hik; exact Finset.sum_eq_zero fun j _ => by simp [e, hik]
          · intro hk; exact (hk (Finset.mem_univ k)).elim
        have hqW : quadForm B w = quadForm B v + star α * s + star s * α + star α * d * α := by
          unfold quadForm
          have hexp : ∀ i j : n, star (w i) * B i j * w j =
              star (v i) * B i j * v j + star (e i) * B i j * v j +
              star (v i) * B i j * e j + star (e i) * B i j * e j := fun i j => by
            dsimp only [w]
            rw [star_add]
            ring
          simp_rw [hexp, Finset.sum_add_distrib]
          rw [hT2, hT3, hT4]
        have halg : star α * s + star s * α + star α * d * α = -(d⁻¹ * star s * s) := by
          have hstar_α : star α = -d⁻¹ * star s := by
            dsimp only [α]
            rw [star_mul, star_neg, hd_inv_star]
            ring
          have hmul : d⁻¹ * d = 1 := inv_mul_cancel₀ hd_ne
          rw [hstar_α]
          dsimp only [α]
          calc (-d⁻¹ * star s) * s + star s * (-d⁻¹ * s) + (-d⁻¹ * star s) * d * (-d⁻¹ * s)
              = -d⁻¹ * star s * s - d⁻¹ * star s * s + (d⁻¹ * d) * (d⁻¹ * star s * s) := by ring
            _ = -d⁻¹ * star s * s - d⁻¹ * star s * s + 1 * (d⁻¹ * star s * s) := by rw [hmul]
            _ = -(d⁻¹ * star s * s) := by ring
        have hq_eq : quadForm B' v = quadForm B w := by
          rw [hq_sub, hqR, hqW]
          have hreassoc : quadForm B v + star α * s + star s * α + star α * d * α =
              quadForm B v + (star α * s + star s * α + star α * d * α) := by ring
          rw [hreassoc, halg]
          ring
        rw [hq_eq]
        exact hBq w
      have hB'kk : B' k k = 0 := by
        have hmul : d⁻¹ * d = 1 := inv_mul_cancel₀ hd_ne
        change d - d⁻¹ * d * star d = 0
        rw [hd_star, hmul, one_mul, sub_self]
      have hsub : (Finset.univ.filter fun i : n => B' i i ≠ 0) ⊆
          (Finset.univ.filter fun i : n => B i i ≠ 0) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        intro hii
        apply hi
        have hik : B i k = 0 := entry_eq_zero_of_diag_eq_zero hBh hBq hii k
        change B i i - d⁻¹ * B i k * star (B i k) = 0
        rw [hii, hik]
        simp only [mul_zero, zero_mul, sub_self]
      have hss : (Finset.univ.filter fun i : n => B' i i ≠ 0) ⊂
          (Finset.univ.filter fun i : n => B i i ≠ 0) :=
        lt_of_le_of_ne hsub fun heq => by
          have hk_mem : k ∈ Finset.univ.filter fun i : n => B i i ≠ 0 := by simp [hkk]
          rw [← heq] at hk_mem
          simp [hB'kk] at hk_mem
      have hcard' : (Finset.univ.filter fun i : n => B' i i ≠ 0).card ≤ m := by
        have hlt := Finset.card_lt_card hss
        omega
      have hAB' : 0 ≤ (A * B').trace := ih B' hB'_herm hB'_quad hcard'
      have hAR_eq : (A * R).trace = (((d.re)⁻¹ : ℝ) : ℂ) * quadForm A (fun i => B i k) := by
        rw [Matrix.trace, ← hd_inv_eq]
        unfold quadForm
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [R]
        ring
      have hAR : 0 ≤ (A * R).trace := by
        rw [hAR_eq]
        exact complex_ofReal_mul_nonneg (inv_nonneg.mpr (le_of_lt hd_re_pos)) (hAq _)
      have hB_split : B = B' + R := by simp [B']
      rw [hB_split, mul_add, Matrix.trace_add]
      exact complex_add_nonneg hAB' hAR

private theorem trace_mul_nonneg_aux {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace :=
  trace_mul_nonneg_of_quad (quadForm_nonneg hA) (Fintype.card n) B hB.1 (quadForm_nonneg hB)
    ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)

private theorem trace_mul_mono_aux {n : Type*} [Fintype n] [DecidableEq n]
    {ρ A B : Matrix n n ℂ} (hρ : ρ.PosSemidef) (h : (B - A).PosSemidef) :
    (ρ * A).trace.re ≤ (ρ * B).trace.re := by
  have h0 : 0 ≤ (ρ * (B - A)).trace := trace_mul_nonneg_aux hρ h
  have hre : 0 ≤ (ρ * (B - A)).trace.re := by
    simpa using (Complex.le_def.mp h0).1
  rw [mul_sub, Matrix.trace_sub, Complex.sub_re] at hre
  linarith

private theorem trace_mul_smul_one_aux {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsState ρ) (c : ℂ) : (ρ * (c • 1)).trace = c := by
  rw [mul_smul_comm, mul_one, Matrix.trace_smul, hρ.2, smul_eq_mul, mul_one]

section Generic
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `S_i · S_j = 1/4 - P` with the projection `P` on the singlets. -/
theorem exists_singlet_projection {i j : V} (hij : i ≠ j) :
    ∃ P : Op V, P.IsHermitian ∧ P * P = P ∧ exchange i j = (1 / 4 : ℂ) • 1 - P := by
  let S : Op V := permOp (Equiv.swap i j)
  have hS_eq : S = (2 : ℂ) • (exchange i j + (1 / 4 : ℂ) • (1 : Op V)) := by
    rw [exchange_eq_swap hij]
    ext x y
    simp only [S, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hS_herm : S.IsHermitian := by
    change Sᴴ = S
    rw [hS_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, (exchange_isHermitian i j).eq]
    have h2 : star (2 : ℂ) = 2 := by simp
    have hq : star (1 / 4 : ℂ) = 1 / 4 := by simp
    rw [h2, hq]
  have hS_sq : S * S = 1 := by
    have hu := (permOp_unitary (Equiv.swap i j)).1
    rwa [hS_herm.eq] at hu
  let P : Op V := (1 / 2 : ℂ) • ((1 : Op V) - S)
  refine ⟨P, ?_, ?_, ?_⟩
  · change ((1 / 2 : ℂ) • ((1 : Op V) - S))ᴴ = (1 / 2 : ℂ) • ((1 : Op V) - S)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hS_herm.eq]
    have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [hhalf]
  · dsimp only [P]
    rw [smul_mul_smul_comm]
    simp only [sub_mul, mul_sub, one_mul, mul_one, hS_sq]
    ext x y
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  · rw [exchange_eq_swap hij]
    ext x y
    simp only [P, S, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring

theorem quarter_sub_exchange_posSemidef {i j : V} (hij : i ≠ j) : ((1 / 4 : ℂ) • 1 - exchange i j).PosSemidef := by
  obtain ⟨P, hPh, hPp, hEx⟩ := exists_singlet_projection hij
  have h : (1 / 4 : ℂ) • 1 - exchange i j = P := by
    rw [hEx, sub_sub_cancel]
  have hP : Pᴴ * P = P := by
    rw [hPh.eq, hPp]
  rw [h, ← hP]
  exact Matrix.posSemidef_conjTranspose_mul_self P

theorem exchange_add_posSemidef {i j : V} (hij : i ≠ j) : (exchange i j + (3 / 4 : ℂ) • 1).PosSemidef := by
  obtain ⟨P, hPh, hPp, hEx⟩ := exists_singlet_projection hij
  let Q : Op V := 1 - P
  have h : exchange i j + (3 / 4 : ℂ) • 1 = Q := by
    rw [hEx]
    ext x y
    simp only [Q, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hQh : Qᴴ = Q := by
    simp [Q, hPh.eq]
  have hQp : Q * Q = Q := by
    dsimp only [Q]
    simp only [sub_mul, mul_sub, one_mul, mul_one, hPp, sub_self, sub_zero]
  have hQ : Qᴴ * Q = Q := by
    rw [hQh, hQp]
  rw [h, ← hQ]
  exact Matrix.posSemidef_conjTranspose_mul_self Q

theorem trace_spin_mul_spin {i j : V} (hij : i ≠ j) (a b : Fin 3) : (spin a i * spin b j : Op V).trace = 0 := by
  let g : Conf V → ℂ := fun x => pauli a (x i) (x i) * pauli b (x j) (x j)
  have hdiag : ∀ x : Conf V, (siteOp i (pauli a) * siteOp j (pauli b)) x x = g x := by
    intro x
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · simp [siteOp, g]
    · intro z _ hzx
      by_cases hzi : z i = x i
      · have h0 : siteOp i (pauli a) x z = 0 := by
          simp only [siteOp]
          apply if_neg
          intro h
          apply hzx
          ext k
          by_cases hki : k = i
          · rw [hki, hzi]
          · exact (h k hki).symm
        rw [h0, zero_mul]
      · have h0 : siteOp j (pauli b) z x = 0 := by
          simp only [siteOp]
          exact if_neg fun h => hzi (h i hij)
        rw [h0, mul_zero]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  let f : Conf V → Conf V := fun x => Function.update x i (!x i)
  have hf_inv : Function.Involutive f := by
    intro x
    ext k
    by_cases hki : k = i
    · subst hki; simp [f]
    · simp [f, hki]
  let e : Conf V ≃ Conf V := ⟨f, f, hf_inv, hf_inv⟩
  have hpauli : ∀ (c : Fin 3) (s : Bool), pauli c (!s) (!s) = -pauli c s s := by
    intro c s
    fin_cases c <;> cases s <;> simp [pauli]
  have hg : ∀ x, g (f x) = -g x := by
    intro x
    simp [g, f, Function.update_apply, hij.symm, hpauli]
  have hsum : ∑ x : Conf V, g x = 0 := by
    have h1 : ∑ x : Conf V, g (e x) = ∑ x : Conf V, g x :=
      Fintype.sum_equiv e (fun x => g (e x)) g (fun _ => rfl)
    have h2 : ∑ x : Conf V, g (e x) = -∑ x : Conf V, g x := by
      calc ∑ x : Conf V, g (e x)
          = ∑ x : Conf V, -g x := Finset.sum_congr rfl fun x _ => hg x
        _ = -∑ x : Conf V, g x := by simp only [Finset.sum_neg_distrib]
    have h3 : ∑ x : Conf V, g x = -∑ x : Conf V, g x := h1.symm.trans h2
    have h4 : (2 : ℂ) * (∑ x : Conf V, g x) = 0 := by
      have hadd : (∑ x : Conf V, g x) + -(∑ x : Conf V, g x) = 0 := add_neg_cancel _
      rw [← h3] at hadd
      rw [two_mul, hadd]
    exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
  rw [spin, spin, smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul]
  have htr : (siteOp i (pauli a) * siteOp j (pauli b)).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, hdiag]
    exact hsum
  rw [htr, smul_zero, smul_zero]

theorem trace_exchange {i j : V} (hij : i ≠ j) : (exchange i j : Op V).trace = 0 := by
  simp only [exchange, Matrix.trace_sum]
  exact Finset.sum_eq_zero fun a _ => trace_spin_mul_spin hij a a

/-- The energy of a bond in a state lies between `-3/4` and `1/4`. -/
theorem bond_bounds {ρ : Op V} (hρ : IsState ρ) {i j : V} (hij : i ≠ j) :
    -(3 / 4) ≤ (ρ * exchange i j).trace.re ∧ (ρ * exchange i j).trace.re ≤ 1 / 4 := by
  constructor
  · have hsub : (exchange i j - (-(3 / 4 : ℂ)) • 1).PosSemidef := by
      rw [neg_smul, sub_neg_eq_add]
      exact exchange_add_posSemidef hij
    have hle := trace_mul_mono_aux hρ.1 hsub
    rw [trace_mul_smul_one_aux hρ] at hle
    have hc : (-(3 / 4 : ℂ)).re = -(3 / 4) := by
      have hcast : -(3 / 4 : ℂ) = ((-(3 / 4 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    rwa [hc] at hle
  · have hle := trace_mul_mono_aux hρ.1 (quarter_sub_exchange_posSemidef hij)
    rw [trace_mul_smul_one_aux hρ] at hle
    have hc : (1 / 4 : ℂ).re = 1 / 4 := by
      have hcast : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    rwa [hc] at hle

end Generic

section States
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The trace of the product of two positive semidefinite matrices is nonnegative. -/
theorem trace_mul_nonneg {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace :=
  trace_mul_nonneg_aux hA hB

theorem trace_mul_mono {ρ A B : Matrix n n ℂ} (hρ : ρ.PosSemidef) (h : (B - A).PosSemidef) :
    (ρ * A).trace.re ≤ (ρ * B).trace.re :=
  trace_mul_mono_aux hρ h

/-- The variational principle: the energy of every state is at least the ground energy. -/
theorem groundEnergy_le_trace [Nonempty n] {H ρ : Matrix n n ℂ} (hH : H.IsHermitian) (hρ : IsState ρ) :
    groundEnergy H ≤ (ρ * H).trace.re := by
  have hle := trace_mul_mono hρ.1 (sub_groundEnergy_posSemidef hH)
  rw [trace_mul_smul_one_aux hρ, Complex.ofReal_re] at hle
  exact hle

/-- A unitary matrix carries states to states. -/
theorem IsState.conj {ρ U : Matrix n n ℂ} (hρ : IsState ρ) (hU : Uᴴ * U = 1) : IsState (U * ρ * Uᴴ) := by
  refine ⟨hρ.1.mul_mul_conjTranspose_same U, ?_⟩
  calc (U * ρ * Uᴴ).trace
      = (Uᴴ * (U * ρ)).trace := Matrix.trace_mul_comm (U * ρ) Uᴴ
    _ = (Uᴴ * U * ρ).trace := by rw [← mul_assoc]
    _ = (1 * ρ).trace := by rw [hU]
    _ = ρ.trace := by rw [one_mul]
    _ = 1 := hρ.2

theorem IsState.trace_mul_smul_one {ρ : Matrix n n ℂ} (hρ : IsState ρ) (c : ℂ) : (ρ * (c • 1)).trace = c :=
  trace_mul_smul_one_aux hρ c

end States

end J1J2NeelLRO
