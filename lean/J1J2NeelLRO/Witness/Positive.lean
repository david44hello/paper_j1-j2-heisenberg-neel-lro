-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Witness.Null
import all J1J2NeelLRO.Witness.Null

/-!
# The ground state expectation of the operators of the box: positivity
-/

public section

set_option maxRecDepth 4096
set_option linter.constructorNameAsVariable false

open Matrix Finset Complex
open scoped ComplexOrder

namespace J1J2NeelLRO

variable {L : ℕ} [NeZero L] {g : ℝ}

/-- The box mean is the ground trace of the placed operator. -/
private theorem boxMean_eq_groundMean_aux (A : Op Box) :
    boxMean L g A = groundMean (hamiltonian L g) (place A 0) := by
  rfl

/-- Moving the Hamiltonian around the trace identifies the excitation energy with a positive quadratic form. -/
private theorem groundMean_energy_nonneg_aux {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] (H X : Matrix n n ℂ) (hH : H.IsHermitian) :
    0 ≤ groundMean H (Xᴴ * (H * X - X * H)) := by
  have ht :
      (groundProj H * (Xᴴ * (X * H))).trace =
        (groundEnergy H : ℂ) * (groundProj H * (Xᴴ * X)).trace := by
    calc
      _ = ((groundProj H * (Xᴴ * X)) * H).trace := by
        simp only [mul_assoc]
      _ = (H * (groundProj H * (Xᴴ * X))).trace :=
        Matrix.trace_mul_comm _ _
      _ = ((H * groundProj H) * (Xᴴ * X)).trace := by
        rw [mul_assoc]
      _ = _ := by
        rw [mul_groundProj hH, smul_mul_assoc, Matrix.trace_smul]
        rfl
  have heq :
      groundMean H (Xᴴ * (H * X - X * H)) =
        groundMean H (Xᴴ * (H - (groundEnergy H : ℂ) • 1) * X) := by
    unfold groundMean
    congr 1
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      one_mul, mul_one, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, mul_assoc]
    rw [ht]
  rw [heq]
  apply groundMean_nonneg hH
  simpa only [mul_assoc] using
    (sub_groundEnergy_posSemidef hH).conjTranspose_mul_mul_same X

/-- `⟨X Ω, (H - E) X Ω⟩ ≥ 0`. -/
theorem boxMean_energy_nonneg (h42 : 42 ≤ L) {O : Op Box}
    (hO : SupportedOn {c : Box | c.1 ∈ Finset.Icc (-19, -19) (20, 20)} O) :
    0 ≤ boxMean L g (Oᴴ * boxAd g O) := by
  rw [boxMean_eq_groundMean_aux, place_box_mul h42, place_box_conjTranspose,
    ← commutator_place h42 g hO]
  exact groundMean_energy_nonneg_aux _ _ (hamiltonian_isHermitian g)

/-- The normalized ground trace vanishes on commutators with its Hamiltonian. -/
private theorem groundMean_commutator_aux {n : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] (H X : Matrix n n ℂ) (hH : H.IsHermitian) :
    groundMean H (H * X - X * H) = 0 := by
  have hcomm : groundProj H * H = H * groundProj H :=
    (groundProj_mul hH).trans (mul_groundProj hH).symm
  have ht : (groundProj H * (H * X)).trace =
      (groundProj H * (X * H)).trace := by
    calc
      _ = ((groundProj H * H) * X).trace := by rw [mul_assoc]
      _ = ((H * groundProj H) * X).trace := by rw [hcomm]
      _ = (H * (groundProj H * X)).trace := by rw [mul_assoc]
      _ = ((groundProj H * X) * H).trace := Matrix.trace_mul_comm _ _
      _ = (groundProj H * (X * H)).trace := by rw [mul_assoc]
  unfold groundMean
  rw [mul_sub, Matrix.trace_sub, ht, sub_self, zero_div]

/-- The ground state is stationary. -/
theorem boxMean_boxAd (h42 : 42 ≤ L) {S : Op Box}
    (hS : SupportedOn {c : Box | c.1 ∈ Finset.Icc (-19, -19) (20, 20)} S) :
    boxMean L g (boxAd g S) = 0 := by
  rw [boxMean_eq_groundMean_aux, ← commutator_place h42 g hS]
  exact groundMean_commutator_aux _ _ (hamiltonian_isHermitian g)

/-- Reflection positivity at the mirror of the box. -/
theorem boxMean_reflection_nonneg (hL : Even L) (h42 : 42 ≤ L)
    (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) {B : Op Box}
    (hB : SupportedOn {c : Box | c.1.1 ≤ 0} B) :
    0 ≤ boxMean L g (B * boxReflection B) := by
  rw [boxMean_eq_groundMean_aux, place_box_mul h42, place_boxReflection hL h42]
  by_cases hzero : place B (0 : Site L) = 0
  · rw [hzero, zero_mul]
    simp [groundMean]
  · exact le_of_lt
      ((theorem_1_1_unique_ground_state_proof hL (by omega) hg hg').2.2.2
        false (-((L / 2 : ℕ) : ZMod L)) (place B 0)
        (place_left_supportedOn hL h42 hB) hzero)

/-- Placing the site energy gives the four outgoing bonds at the chosen torus site. -/
private theorem place_siteEnergy_aux (h42 : 42 ≤ L) (t : Site L) :
    place (siteEnergy g) t =
      (exchange t (t + (1, 0)) + exchange t (t + (0, 1))) +
        (g : ℂ) •
          (exchange t (t + (1, 1)) + exchange t (t + (1, -1))) := by
  classical
  have h00 : (0, 0) ∈ Box := by
    norm_num [Box, Finset.mem_Icc, Prod.le_def]
  have h10 : (1, 0) ∈ Box := by
    norm_num [Box, Finset.mem_Icc, Prod.le_def]
  have h01 : (0, 1) ∈ Box := by
    norm_num [Box, Finset.mem_Icc, Prod.le_def]
  have h11 : (1, 1) ∈ Box := by
    norm_num [Box, Finset.mem_Icc, Prod.le_def]
  have h1n1 : (1, -1) ∈ Box := by
    norm_num [Box, Finset.mem_Icc, Prod.le_def]
  have he (c d : ℤ × ℤ) (hc : c ∈ Box) (hd : d ∈ Box) :
      embed (fun q : Box => shift t q) (boxExchange c d) =
        exchange (shift t c) (shift t d) := by
    rw [boxExchange,
      dif_pos (show c ∈ Box ∧ d ∈ Box from ⟨hc, hd⟩)]
    exact embed_exchange (shift_box_injective h42 t) ⟨c, hc⟩ ⟨d, hd⟩
  have hst (c : ℤ × ℤ) :
      shift t c = t + ((c.1 : ZMod L), (c.2 : ZMod L)) := by
    rfl
  have ht0 : t + ((0 : ZMod L), (0 : ZMod L)) = t := by
    apply Prod.ext
    · change t.1 + 0 = t.1
      exact add_zero _
    · change t.2 + 0 = t.2
      exact add_zero _
  rw [place_eq_embed]
  simp only [siteEnergy, embed_add, embed_smul]
  rw [he _ _ h00 h10, he _ _ h00 h01,
    he _ _ h00 h11, he _ _ h00 h1n1]
  simp [hst, ht0]

/-- Translation invariance makes the mean of the placed site energy independent of its site. -/
private theorem groundMean_place_siteEnergy_aux (h42 : 42 ≤ L) (t : Site L) :
    groundMean (hamiltonian L g) (place (siteEnergy g) t) =
      boxMean L g (siteEnergy g) := by
  classical
  have hshift :
      (Equiv.addRight t : Site L → Site L) ∘
          (fun c : Box => shift (0 : Site L) c) =
        fun c : Box => shift t c := by
    funext c
    change shift (0 : Site L) c + t = shift t c
    ext <;> simp [shift, add_comm]
  have hconj :
      permOp (Equiv.addRight t) * place (siteEnergy g) (0 : Site L) *
          (permOp (Equiv.addRight t))ᴴ =
        place (siteEnergy g) t := by
    simpa only [place_eq_embed, hshift] using
      (permOp_embed (Equiv.addRight t)
        (shift_box_injective h42 (0 : Site L)) (siteEnergy g))
  rw [← hconj, boxMean_eq_groundMean_aux]
  exact groundMean_conj (permOp_unitary (Equiv.addRight t)).1
    (hamiltonian_translation g t) (hamiltonian_isHermitian g) _

/-- Summing the mean site energy over all torus sites gives the ground energy. -/
private theorem boxMean_siteEnergy_total_aux (h42 : 42 ≤ L) :
    (L : ℂ) ^ 2 * boxMean L g (siteEnergy g) =
      (groundEnergy (hamiltonian L g) : ℂ) := by
  classical
  let H : Op (Site L) := hamiltonian L g
  have hH : H.IsHermitian := hamiltonian_isHermitian g
  have hsum :
      (∑ t : Site L, place (siteEnergy g) t) = H := by
    simp only [place_siteEnergy_aux h42, H, hamiltonian,
      Finset.sum_add_distrib, ← Finset.smul_sum]
  have henergy : groundMean H H = (groundEnergy H : ℂ) := by
    calc
      _ = (groundEnergy H : ℂ) * groundMean H 1 := by
        simp only [groundMean, groundProj_mul hH, Matrix.trace_smul,
          mul_one, smul_eq_mul, mul_div_assoc]
      _ = _ := by rw [groundMean_one hH, mul_one]
  have hmeanSum :
      groundMean H (∑ t : Site L, place (siteEnergy g) t) =
        ∑ t : Site L, groundMean H (place (siteEnergy g) t) := by
    simp only [groundMean, Finset.mul_sum, Matrix.trace_sum,
      div_eq_mul_inv, Finset.sum_mul]
  have hcard : Fintype.card (Site L) = L * L := by
    simp [Site]
  calc
    (L : ℂ) ^ 2 * boxMean L g (siteEnergy g) =
        ∑ t : Site L, boxMean L g (siteEnergy g) := by
      simp [hcard, nsmul_eq_mul, pow_two]
    _ = ∑ t : Site L, groundMean H (place (siteEnergy g) t) := by
      apply Finset.sum_congr rfl
      intro t ht
      exact (groundMean_place_siteEnergy_aux h42 t).symm
    _ = groundMean H (∑ t : Site L, place (siteEnergy g) t) :=
      hmeanSum.symm
    _ = groundMean H H := by rw [hsum]
    _ = _ := henergy

/-- The mean of the four bonds at one site is the energy per site, by translation invariance. -/
theorem boxMean_siteEnergy (h42 : 42 ≤ L) :
    boxMean L g (siteEnergy g) =
      ((groundEnergy (hamiltonian L g) / (L : ℝ) ^ 2 : ℝ) : ℂ) := by
  have htotal := boxMean_siteEnergy_total_aux (g := g) h42
  have hL0 : (L : ℂ) ≠ 0 := by
    exact_mod_cast (NeZero.ne L)
  push_cast
  apply (eq_div_iff (pow_ne_zero 2 hL0)).2
  simpa only [mul_comm] using htotal

theorem word_none : word (fun _ => none) = 1 := by
  classical
  ext x y
  change (∏ c : Box, (1 : Matrix Bool Bool ℂ) (x c) (y c)) =
    (1 : Op Box) x y
  by_cases hxy : x = y
  · subst y
    simp [Matrix.one_apply]
  · have hsite : ∃ c : Box, x c ≠ y c := by
      by_contra h
      apply hxy
      funext c
      by_contra hc
      exact h ⟨c, hc⟩
    obtain ⟨c, hc⟩ := hsite
    have hp : (∏ i : Box, (1 : Matrix Bool Bool ℂ) (x i) (y i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ c) (by
        simp [Matrix.one_apply, hc])
    rw [hp]
    simp [Matrix.one_apply, hxy]

/-- Each Pauli matrix, and the identity matrix, has orthonormal columns. -/
private theorem pauliOption_gram_aux (w : Option (Fin 3)) (s t : Bool) :
    (∑ b : Bool,
      star ((w.elim (1 : Matrix Bool Bool ℂ) pauli) b s) *
        (w.elim (1 : Matrix Bool Bool ℂ) pauli) b t) =
      (1 : Matrix Bool Bool ℂ) s t := by
  match w with
  | none => cases s <;> cases t <;> simp [Matrix.one_apply]
  | some 0 => cases s <;> cases t <;> simp [pauli, Matrix.one_apply]
  | some 1 => cases s <;> cases t <;> simp [pauli, Matrix.one_apply]
  | some 2 => cases s <;> cases t <;> simp [pauli, Matrix.one_apply]

/-- Summing a product of independent one-site factors over configurations factors into one-site sums. -/
private theorem sum_conf_prod_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Bool → ℂ) :
    (∑ u : Conf ι, ∏ c : ι, f c (u c)) =
      ∏ c : ι, ∑ b : Bool, f c b := by
  classical
  exact (Fintype.prod_sum f).symm

/-- The Gram matrix entries of a tensor product factor into one-site Gram entries. -/
private theorem tensor_gram_entry_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Op ι) (m : ι → Matrix Bool Bool ℂ)
    (hT : ∀ x y : Conf ι, T x y = ∏ c : ι, m c (x c) (y c))
    (x y : Conf ι) :
    (Tᴴ * T) x y =
      ∏ c : ι, ∑ b : Bool, star (m c b (x c)) * m c b (y c) := by
  classical
  have hs (f : ι → ℂ) :
      star (∏ c : ι, f c) = ∏ c : ι, star (f c) := by
    exact map_prod (starRingEnd ℂ) _ _
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, hT]
  calc
    _ = ∑ u : Conf ι, ∏ c : ι,
        star (m c (u c) (x c)) * m c (u c) (y c) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [hs, Finset.prod_mul_distrib]
    _ = ∏ c : ι, ∑ b : Bool,
        star (m c b (x c)) * m c b (y c) :=
      sum_conf_prod_aux
        (fun (c : ι) (b : Bool) =>
          star (m c b (x c)) * m c b (y c))

/-- A tensor product of Pauli matrices and identities is unitary. -/
private theorem word_conjTranspose_mul_self_aux (W : Box → Option (Fin 3)) :
    (word W)ᴴ * word W = 1 := by
  classical
  let m : Box → Matrix Bool Bool ℂ :=
    fun c => (W c).elim (1 : Matrix Bool Bool ℂ) pauli
  have hword (x y : Conf Box) :
      word W x y = ∏ c : Box, m c (x c) (y c) := by
    rfl
  ext x y
  calc
    _ = ∏ c : Box, ∑ b : Bool,
        star (m c b (x c)) * m c b (y c) :=
      tensor_gram_entry_aux (word W) m hword x y
    _ = ∏ c : Box, (1 : Matrix Bool Bool ℂ) (x c) (y c) := by
      apply Finset.prod_congr rfl
      intro c hc
      exact pauliOption_gram_aux (W c) (x c) (y c)
    _ = (1 : Op Box) x y := by
      exact congrFun (congrFun word_none x) y

/-- A Pauli word `W` is Hermitian with `W² = 1`, so its expectation is a real number between `-1` and `1`. -/
theorem abs_boxMean_word_le (h42 : 42 ≤ L)
    (W : Box → Option (Fin 3)) :
    |(boxMean L g (word W)).re| ≤ 1 := by
  have hu :
      (place (word W) (0 : Site L))ᴴ * place (word W) 0 = 1 := by
    rw [← place_box_conjTranspose, ← place_box_mul h42,
      word_conjTranspose_mul_self_aux, place_box_one]
  have hp :
      (1 - (place (word W) (0 : Site L))ᴴ *
        place (word W) 0).PosSemidef := by
    rw [hu, sub_self]
    exact Matrix.PosSemidef.zero
  rw [boxMean_eq_groundMean_aux]
  exact (Complex.abs_re_le_norm _).trans
    (norm_groundMean_le (hamiltonian_isHermitian g) hp)

/-- The expectation of the zero operator vanishes. -/
private theorem boxMean_zero_aux : boxMean L g (0 : Op Box) = 0 := by
  simpa only [zero_smul, zero_mul] using
    (boxMean_smul (L := L) (g := g) (0 : ℂ) (0 : Op Box))

/-- Real parts of expectations commute with finite sums. -/
private theorem boxMean_sum_re_aux {κ : Type*} (s : Finset κ)
    (A : κ → Op Box) :
    (boxMean L g (∑ k ∈ s, A k)).re =
      ∑ k ∈ s, (boxMean L g (A k)).re := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [boxMean_zero_aux]
  | @insert k s hk ih =>
      simp only [Finset.sum_insert hk, boxMean_add, Complex.add_re, ih]

/-- The charge bounds the expectation of a residual. -/
theorem boxMean_residual_le (h42 : 42 ≤ L)
    (ρ : (Box → Option (Fin 3)) →₀ ℝ) (z : ℝ) (hz : 0 ≤ z) :
    (boxMean L g
      (ρ.sum fun V a => ((z * a : ℝ) : ℂ) • word V)).re ≤
        z * charge ρ := by
  classical
  have hmean :
      (boxMean L g
        (ρ.sum fun V a => ((z * a : ℝ) : ℂ) • word V)).re =
      z * ∑ V ∈ ρ.support, ρ V * (boxMean L g (word V)).re := by
    change
      (boxMean L g
        (∑ V ∈ ρ.support, ((z * ρ V : ℝ) : ℂ) • word V)).re =
      z * ∑ V ∈ ρ.support, ρ V * (boxMean L g (word V)).re
    rw [boxMean_sum_re_aux, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro V hV
    rw [boxMean_smul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  have hterm (V : Box → Option (Fin 3)) :
      ρ V * (boxMean L g (word V)).re ≤ |ρ V| := by
    calc
      _ ≤ |ρ V * (boxMean L g (word V)).re| := le_abs_self _
      _ = |ρ V| * |(boxMean L g (word V)).re| := abs_mul _ _
      _ ≤ |ρ V| * 1 :=
        mul_le_mul_of_nonneg_left
          (abs_boxMean_word_le h42 V) (abs_nonneg _)
      _ = |ρ V| := mul_one _
  let W₀ : Box → Option (Fin 3) := fun _ => none
  have hnone : (boxMean L g (word W₀)).re = 1 := by
    simp [W₀, word_none, boxMean_one]
  have hsplit :
      (∑ V ∈ ρ.support, ρ V * (boxMean L g (word V)).re) =
      ρ W₀ +
        ∑ V ∈ ρ.support.erase W₀,
          ρ V * (boxMean L g (word V)).re := by
    by_cases hmem : W₀ ∈ ρ.support
    · calc
        _ = (∑ V ∈ ρ.support.erase W₀,
              ρ V * (boxMean L g (word V)).re) +
            ρ W₀ * (boxMean L g (word W₀)).re :=
          (Finset.sum_erase_add _ _ hmem).symm
        _ = _ := by rw [hnone, mul_one, add_comm]
    · have hzero : ρ W₀ = 0 := by
        by_contra hn
        exact hmem (Finsupp.mem_support_iff.mpr hn)
      have herase : ρ.support.erase W₀ = ρ.support := by
        ext V
        simp only [Finset.mem_erase]
        constructor
        · intro hV
          exact hV.2
        · intro hV
          refine ⟨?_, hV⟩
          intro heq
          subst V
          exact hmem hV
      rw [herase, hzero, zero_add]
  rw [hmean]
  refine mul_le_mul_of_nonneg_left ?_ hz
  rw [hsplit]
  unfold charge
  exact add_le_add (le_refl (ρ W₀))
    (Finset.sum_le_sum fun V _ => hterm V)

/-- A patch operator that commutes with the total spin and is nonnegative in the lowest sector has a nonnegative expectation. -/
theorem boxMean_patchOp_nonneg (h42 : 42 ≤ L) (j : Fin 4)
    {A : Op (patch j)} (hA : A.IsHermitian)
    (hc : ∀ a, totalSpin a * A = A * totalSpin a)
    (h : NonnegOnSector A ((patch j).card / 2)) :
    0 ≤ boxMean L g (patchOp j A) := by
  apply boxMean_nonneg h42
  unfold patchOp
  refine embed_posSemidef ?_ (posSemidef_of_nonnegOnSector hA hc ?_)
  · intro c d hcd
    apply Subtype.ext
    exact congrArg (fun x : Box => (x : ℤ × ℤ)) hcd
  · simpa only [Fintype.card_coe] using h

end J1J2NeelLRO
