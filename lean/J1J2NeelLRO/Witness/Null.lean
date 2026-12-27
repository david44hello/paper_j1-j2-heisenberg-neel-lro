-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Witness.Box
public import J1J2NeelLRO.Main.T1Unique
public import J1J2NeelLRO.Spin.LowestSector

/-!
# The ground state expectation of the operators of the box: symmetries
-/

public section

open Matrix Finset Complex
open scoped ComplexOrder

namespace J1J2NeelLRO

variable {L : ℕ} [NeZero L] {g : ℝ}

/-- The expectation of an operator of the box in the ground state of the torus. -/
noncomputable def boxMean (L : ℕ) [NeZero L] (g : ℝ) (A : Op Box) : ℂ := groundMean (hamiltonian L g) (place A 0)

theorem boxMean_add (A B : Op Box) : boxMean L g (A + B) = boxMean L g A + boxMean L g B := by
  unfold boxMean groundMean
  rw [place_box_add, mul_add, Matrix.trace_add, add_div]

theorem boxMean_smul (z : ℂ) (A : Op Box) : boxMean L g (z • A) = z * boxMean L g A := by
  unfold boxMean groundMean
  rw [place_box_smul, mul_smul_comm, Matrix.trace_smul]
  simp only [smul_eq_mul, mul_div_assoc]

/-- The box expectation is a complex linear functional. -/
private noncomputable def boxMeanLinear (L : ℕ) [NeZero L] (g : ℝ) :
    Op Box →ₗ[ℂ] ℂ where
  toFun := boxMean L g
  map_add' := fun A B => boxMean_add (L := L) (g := g) A B
  map_smul' := by
    intro z A
    simpa using (boxMean_smul (L := L) (g := g) z A)

theorem boxMean_sum {κ : Type*} (s : Finset κ) (A : κ → Op Box) : boxMean L g (∑ k ∈ s, A k) = ∑ k ∈ s, boxMean L g (A k) := by
  change (boxMeanLinear L g) (∑ k ∈ s, A k) =
    ∑ k ∈ s, (boxMeanLinear L g) (A k)
  simp only [map_sum]

theorem boxMean_one : boxMean L g 1 = 1 := by
  unfold boxMean
  rw [place_box_one]
  exact groundMean_one (hamiltonian_isHermitian (L := L) g)

theorem boxMean_nonneg (h42 : 42 ≤ L) {A : Op Box} (hA : A.PosSemidef) : 0 ≤ boxMean L g A := by
  unfold boxMean
  apply groundMean_nonneg (hamiltonian_isHermitian (L := L) g)
  rw [place_eq_embed]
  exact embed_posSemidef (shift_box_injective h42 0) hA

/-- The Hamiltonian is real, so its ground projection is a symmetric matrix. -/
theorem boxMean_transpose (A : Op Box) : boxMean L g Aᵀ = boxMean L g A := by
  have hP : (groundProj (hamiltonian L g))ᵀ = groundProj (hamiltonian L g) :=
    (real_groundProj_and_resolvent
      (hamiltonian_isHermitian (L := L) g)
      (hamiltonian_real (L := L) g)).1
  unfold boxMean
  rw [place_box_transpose]
  unfold groundMean
  apply congrArg (fun z : ℂ => z / (groundProj (hamiltonian L g)).trace)
  calc
    (groundProj (hamiltonian L g) * (place A (0 : Site L))ᵀ).trace =
        ((groundProj (hamiltonian L g) * (place A (0 : Site L))ᵀ)ᵀ).trace := by
      rw [Matrix.trace_transpose]
    _ = (place A (0 : Site L) * groundProj (hamiltonian L g)).trace := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hP]
    _ = (groundProj (hamiltonian L g) * place A (0 : Site L)).trace :=
      Matrix.trace_mul_comm _ _

/-- Embedding preserves commutators with total spin, since the exterior spins commute. -/
private theorem embed_totalSpin_commutator
    {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {f : U → V} (hf : Function.Injective f) (a : Fin 3) (A : Op U) :
    embed f (totalSpin a * A - A * totalSpin a) =
      totalSpin a * embed f A - embed f A * totalSpin a := by
  classical
  have heS : embed f (totalSpin a : Op U) = ∑ i : U, spin a (f i) := by
    rw [totalSpin, embed_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact embed_spin hf a i
  have hsum :
      (∑ j : V, (spin a j * embed f A - embed f A * spin a j)) =
        ∑ i : U, (spin a (f i) * embed f A - embed f A * spin a (f i)) := by
    calc
      (∑ j : V, (spin a j * embed f A - embed f A * spin a j)) =
          ∑ j ∈ Finset.univ.image f,
            (spin a j * embed f A - embed f A * spin a j) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have hnot : ∀ i : U, f i ≠ j := by
          intro i hi
          exact hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
        exact sub_eq_zero.mpr (embed_commute_spin hf A hnot a).symm
      _ = ∑ i : U,
          (spin a (f i) * embed f A - embed f A * spin a (f i)) :=
        Finset.sum_image (fun i _ j _ hij => hf hij)
  calc
    embed f (totalSpin a * A - A * totalSpin a) =
        (∑ i : U, spin a (f i)) * embed f A -
          embed f A * (∑ i : U, spin a (f i)) := by
      rw [embed_sub, ← embed_mul hf, ← embed_mul hf]
      simp only [heS]
    _ = ∑ i : U,
        (spin a (f i) * embed f A - embed f A * spin a (f i)) := by
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
    _ = ∑ j : V, (spin a j * embed f A - embed f A * spin a j) :=
      hsum.symm
    _ = totalSpin a * embed f A - embed f A * totalSpin a := by
      simp only [totalSpin, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

/-- The ground state is a singlet, and the spins outside of the box commute with the operator. -/
theorem boxMean_totalSpin_commutator (hL : Even L) (h42 : 42 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) (a : Fin 3) (A : Op Box) :
    boxMean L g (totalSpin a * A - A * totalSpin a) = 0 := by
  classical
  have hH := hamiltonian_isHermitian (L := L) g
  have hsinglet :=
    (theorem_1_1_unique_ground_state_proof hL (by omega : 4 ≤ L) hg hg').2.1
  have hSP :
      (totalSpin a : Op (Site L)) * groundProj (hamiltonian L g) = 0 := by
    apply Matrix.ext
    intro x y
    have hv :
        (totalSpin a : Op (Site L)) *ᵥ
          (groundProj (hamiltonian L g) *ᵥ
            (fun z => if z = y then (1 : ℂ) else 0)) = 0 :=
      hsinglet _ (groundProj_mulVec_mem hH _) a
    have hm :
        ((totalSpin a : Op (Site L)) * groundProj (hamiltonian L g)) *ᵥ
          (fun z => if z = y then (1 : ℂ) else 0) = 0 := by
      simpa only [Matrix.mulVec_mulVec] using hv
    simpa [Matrix.mulVec, dotProduct, mul_ite] using congrFun hm x
  have hS : (totalSpin a : Op (Site L))ᴴ = totalSpin a := by
    unfold totalSpin
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact spin_isHermitian a i
  have hP :
      (groundProj (hamiltonian L g))ᴴ = groundProj (hamiltonian L g) :=
    groundProj_isHermitian hH
  have hPS :
      groundProj (hamiltonian L g) * (totalSpin a : Op (Site L)) = 0 := by
    simpa [Matrix.conjTranspose_mul, hP, hS] using
      congrArg (fun M : Op (Site L) => Mᴴ) hSP
  have hplace :
      place (totalSpin a * A - A * totalSpin a) (0 : Site L) =
        totalSpin a * place A 0 - place A 0 * totalSpin a := by
    simp only [place_eq_embed]
    exact embed_totalSpin_commutator
      (shift_box_injective h42 (0 : Site L)) a A
  have hleft :
      (groundProj (hamiltonian L g) *
        (totalSpin a * place A (0 : Site L))).trace = 0 := by
    rw [← mul_assoc, hPS, zero_mul, Matrix.trace_zero]
  have hright :
      (groundProj (hamiltonian L g) *
        (place A (0 : Site L) * totalSpin a)).trace = 0 := by
    rw [← mul_assoc]
    rw [Matrix.trace_mul_comm
      (groundProj (hamiltonian L g) * place A (0 : Site L))
      (totalSpin a)]
    rw [← mul_assoc, hSP, zero_mul, Matrix.trace_zero]
  unfold boxMean groundMean
  rw [hplace, mul_sub, Matrix.trace_sub, hleft, hright, sub_self, zero_div]

/-- A site permutation preserves the means of all injectively embedded finite operators. -/
private def embedMeanInvariant (L : ℕ) [NeZero L] (g : ℝ)
    (π : Equiv.Perm (Site L)) : Prop :=
  ∀ (n : ℕ) (b : Op (Fin n)) (f : Fin n → Site L), Function.Injective f →
    groundMean (hamiltonian L g) (embed (π ∘ f) b) =
      groundMean (hamiltonian L g) (embed f b)

/-- The identity site permutation preserves embedded means. -/
private theorem embedMeanInvariant_refl :
    embedMeanInvariant L g (Equiv.refl (Site L)) := by
  intro n b f hf
  rfl

/-- Compositions of permutations preserving embedded means also preserve them. -/
private theorem embedMeanInvariant_trans
    {π ρ : Equiv.Perm (Site L)}
    (hπ : embedMeanInvariant L g π) (hρ : embedMeanInvariant L g ρ) :
    embedMeanInvariant L g (π.trans ρ) := by
  intro n b f hf
  change groundMean (hamiltonian L g) (embed (ρ ∘ (π ∘ f)) b) =
    groundMean (hamiltonian L g) (embed f b)
  exact (hρ n b (π ∘ f) (π.injective.comp hf)).trans (hπ n b f hf)

/-- A permutation commuting with the Hamiltonian preserves embedded means. -/
private theorem embedMeanInvariant_of_commute
    (π : Equiv.Perm (Site L))
    (hπ : permOp π * hamiltonian L g = hamiltonian L g * permOp π) :
    embedMeanInvariant L g π := by
  intro n b f hf
  rw [← permOp_embed π hf b]
  exact groundMean_conj (permOp_unitary π).1 hπ
    (hamiltonian_isHermitian (L := L) g) (embed f b)

/-- The symmetries of the lattice act on the torus and leave the ground state invariant. -/
theorem boxMean_isometry (h42 : 42 ≤ L) {n : ℕ} (b : Op (Fin n)) (φ ψ : Fin n → Box) (t : ℤ × ℤ) (e₁ e₂ : ℤˣ) (s : Bool)
    (hφ : Function.Injective φ)
    (h : ∀ i, let c := if s then (φ i).1.swap else (φ i).1
      (ψ i).1 = (t.1 + e₁ * c.1, t.2 + e₂ * c.2)) : boxMean L g (embed φ b) = boxMean L g (embed ψ b) := by
  classical
  let σ : Equiv.Perm (Site L) := Equiv.prodComm (ZMod L) (ZMod L)
  let ρ : Equiv.Perm (Site L) :=
    (Equiv.neg (ZMod L)).prodCongr (Equiv.refl (ZMod L))
  let ρ₂ : Equiv.Perm (Site L) := σ.trans (ρ.trans σ)
  have hσ : embedMeanInvariant L g σ :=
    embedMeanInvariant_of_commute σ (hamiltonian_swap (L := L) g)
  have hρ : embedMeanInvariant L g ρ :=
    embedMeanInvariant_of_commute ρ (hamiltonian_reflection (L := L) g)
  have hρ₂ : embedMeanInvariant L g ρ₂ :=
    embedMeanInvariant_trans hσ (embedMeanInvariant_trans hρ hσ)
  let d₁ : Equiv.Perm (Site L) :=
    if (e₁ : ℤ) = 1 then Equiv.refl (Site L) else ρ
  let d₂ : Equiv.Perm (Site L) :=
    if (e₂ : ℤ) = 1 then Equiv.refl (Site L) else ρ₂
  have hd₁ : embedMeanInvariant L g d₁ := by
    by_cases he : (e₁ : ℤ) = 1
    · simpa only [d₁, if_pos he] using
        (embedMeanInvariant_refl (L := L) (g := g))
    · simpa only [d₁, if_neg he] using hρ
  have hd₂ : embedMeanInvariant L g d₂ := by
    by_cases he : (e₂ : ℤ) = 1
    · simpa only [d₂, if_pos he] using
        (embedMeanInvariant_refl (L := L) (g := g))
    · simpa only [d₂, if_neg he] using hρ₂
  have hd₁_apply (j : Site L) :
      d₁ j = (((e₁ : ℤ) : ZMod L) * j.1, j.2) := by
    rcases Int.units_eq_one_or e₁ with he | he
    · simp [d₁, he]
    · rcases j with ⟨x, y⟩
      simp [d₁, he, ρ]
  have hd₂_apply (j : Site L) :
      d₂ j = (j.1, ((e₂ : ℤ) : ZMod L) * j.2) := by
    rcases Int.units_eq_one_or e₂ with he | he
    · simp [d₂, he]
    · rcases j with ⟨x, y⟩
      simp [d₂, he, ρ₂, σ, ρ]
  let sw : Equiv.Perm (Site L) := if s then σ else Equiv.refl (Site L)
  have hsw : embedMeanInvariant L g sw := by
    cases s
    · exact embedMeanInvariant_refl
    · exact hσ
  have hsw_apply (j : Site L) : sw j = if s then j.swap else j := by
    cases s <;> rfl
  let u : Site L := ((t.1 : ZMod L), (t.2 : ZMod L))
  let τ : Equiv.Perm (Site L) := Equiv.addRight u
  have hτ : embedMeanInvariant L g τ :=
    embedMeanInvariant_of_commute τ (hamiltonian_translation (L := L) g u)
  let π : Equiv.Perm (Site L) := sw.trans (d₁.trans (d₂.trans τ))
  have hπ : embedMeanInvariant L g π :=
    embedMeanInvariant_trans hsw
      (embedMeanInvariant_trans hd₁ (embedMeanInvariant_trans hd₂ hτ))
  have hπ_apply (j : Site L) :
      π j =
        (u.1 + ((e₁ : ℤ) : ZMod L) * (if s then j.2 else j.1),
         u.2 + ((e₂ : ℤ) : ZMod L) * (if s then j.1 else j.2)) := by
    change d₂ (d₁ (sw j)) + u = _
    simp only [hd₂_apply, hd₁_apply, hsw_apply]
    cases s <;> apply Prod.ext <;> simp [add_comm]
  let f : Fin n → Site L := fun i => shift 0 (φ i)
  let k : Fin n → Site L := fun i => shift 0 (ψ i)
  have hf : Function.Injective f :=
    (shift_box_injective h42 (0 : Site L)).comp hφ
  have hsites : π ∘ f = k := by
    funext i
    change π (shift 0 (φ i)) = shift 0 (ψ i)
    rw [hπ_apply]
    have hi := h i
    cases s
    · change (ψ i).1 =
        (t.1 + e₁ * (φ i).1.1, t.2 + e₂ * (φ i).1.2) at hi
      simp [shift, u, hi, Int.cast_add, Int.cast_mul]
    · change (ψ i).1 =
        (t.1 + e₁ * (φ i).1.2, t.2 + e₂ * (φ i).1.1) at hi
      simp [shift, u, hi, Int.cast_add, Int.cast_mul]
  have hk : Function.Injective k := by
    rw [← hsites]
    exact π.injective.comp hf
  have hψ : Function.Injective ψ := by
    intro i j hij
    exact hk (congrArg (fun c : Box => shift (0 : Site L) c) hij)
  have hplaceφ :
      place (embed φ b) (0 : Site L) = embed f b := by
    rw [place_eq_embed]
    exact embed_embed (shift_box_injective h42 (0 : Site L)) hφ b
  have hplaceψ :
      place (embed ψ b) (0 : Site L) = embed k b := by
    rw [place_eq_embed]
    exact embed_embed (shift_box_injective h42 (0 : Site L)) hψ b
  unfold boxMean
  rw [hplaceφ, hplaceψ]
  simpa only [hsites] using (hπ n b f hf).symm

/-- **The expectation of every member of `nullOps` is zero.** -/
theorem boxMean_nullOps (hL : Even L) (h42 : 42 ≤ L) (hg : 0 ≤ g) (hg' : g ≤ 1 / 2) {A : Op Box} (hA : A ∈ nullOps) :
    boxMean L g A = 0 := by
  have hspan : nullOps ≤ LinearMap.ker (boxMeanLinear L g) := by
    unfold nullOps
    apply Submodule.span_le.mpr
    intro X hX
    change boxMean L g X = 0
    rcases hX with (hX | hX) | hX
    · rcases hX with ⟨B, rfl⟩
      change (boxMeanLinear L g) (B - Bᵀ) = 0
      rw [map_sub]
      change boxMean L g B - boxMean L g Bᵀ = 0
      rw [boxMean_transpose, sub_self]
    · rcases hX with ⟨a, B, rfl⟩
      exact boxMean_totalSpin_commutator hL h42 hg hg' a B
    · rcases hX with ⟨n, b, φ, ψ, t, e₁, e₂, s, hφ, h, rfl⟩
      change (boxMeanLinear L g) (embed φ b - embed ψ b) = 0
      rw [map_sub]
      change boxMean L g (embed φ b) - boxMean L g (embed ψ b) = 0
      rw [boxMean_isometry h42 b φ ψ t e₁ e₂ s hφ h, sub_self]
  exact hspan hA

end J1J2NeelLRO
