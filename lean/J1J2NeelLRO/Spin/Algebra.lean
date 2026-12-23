-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import J1J2NeelLRO.Defs

/-!
# Spin operators: products, exchanges as swaps, symmetries of the Hamiltonian
-/

public section

open Matrix Finset Complex

namespace J1J2NeelLRO

section Generic
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem siteOp_one (i : V) : siteOp i (1 : Matrix Bool Bool ℂ) = 1 := by
  classical
  ext x y
  by_cases hxy : x = y
  · subst y
    simp [siteOp]
  · by_cases hrest : ∀ j, j ≠ i → x j = y j
    · have hi : x i ≠ y i := by
        intro hi
        apply hxy
        funext j
        by_cases hj : j = i
        · simpa [hj] using hi
        · exact hrest j hj
      simp [siteOp, hrest, Matrix.one_apply, hi, hxy]
    · simp [siteOp, hrest, Matrix.one_apply, hxy]

private theorem siteOp_smul (i : V) (z : ℂ) (m : Matrix Bool Bool ℂ) :
    siteOp i (z • m) = z • siteOp i m := by
  ext x y
  by_cases h : ∀ j, j ≠ i → x j = y j <;> simp [siteOp, h]

private theorem siteOp_neg (i : V) (m : Matrix Bool Bool ℂ) :
    siteOp i (-m) = -siteOp i m := by
  ext x y
  change
    (if ∀ j, j ≠ i → x j = y j then -m (x i) (y i) else 0) =
      -(if ∀ j, j ≠ i → x j = y j then m (x i) (y i) else 0)
  by_cases h : ∀ j, j ≠ i → x j = y j
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, neg_zero]

/-- A one-site operator connects only configurations differing at that site. -/
private theorem siteOp_row (i : V) (m : Matrix Bool Bool ℂ) (x y : Conf V) :
    siteOp i m x y =
      ∑ s : Bool, if y = Function.update x i s then m (x i) s else 0 := by
  classical
  by_cases hrest : ∀ j, j ≠ i → x j = y j
  · have hiff (s : Bool) :
        y = Function.update x i s ↔ y i = s := by
      constructor
      · intro hy
        simpa using congrFun hy i
      · intro hs
        funext j
        by_cases hj : j = i
        · subst j
          simpa using hs
        · simpa [Function.update_apply, hj] using (hrest j hj).symm
    rw [siteOp, if_pos hrest]
    simp only [hiff]
    simp
  · have hne (s : Bool) : y ≠ Function.update x i s := by
      intro hy
      apply hrest
      intro j hj
      have hj' := congrFun hy j
      simpa [Function.update_apply, hj] using hj'.symm
    rw [siteOp, if_neg hrest]
    simp [hne]

/-- Left multiplication by a one-site operator is a sum over the spin at that site. -/
private theorem siteOp_mul_apply (i : V) (m : Matrix Bool Bool ℂ)
    (B : Op V) (x y : Conf V) :
    (siteOp i m * B) x y =
      ∑ s : Bool, m (x i) s * B (Function.update x i s) y := by
  classical
  rw [Matrix.mul_apply]
  simp_rw [siteOp_row i m x, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem siteOp_mul (i : V) (m m' : Matrix Bool Bool ℂ) :
    siteOp i m * siteOp i m' = siteOp i (m * m') := by
  classical
  ext x y
  rw [siteOp_mul_apply]
  by_cases hrest : ∀ j, j ≠ i → x j = y j
  · have hs (s : Bool) :
        ∀ j, j ≠ i → Function.update x i s j = y j := by
      intro j hj
      simpa [Function.update_apply, hj] using hrest j hj
    calc
      (∑ s : Bool, m (x i) s * siteOp i m' (Function.update x i s) y) =
          ∑ s : Bool, m (x i) s * m' s (y i) := by
        apply Finset.sum_congr rfl
        intro s hs'
        rw [siteOp, if_pos (hs s)]
        simp
      _ = siteOp i (m * m') x y := by
        rw [siteOp, if_pos hrest, Matrix.mul_apply]
  · have hs (s : Bool) :
        ¬ ∀ j, j ≠ i → Function.update x i s j = y j := by
      intro hh
      apply hrest
      intro j hj
      simpa [Function.update_apply, hj] using hh j hj
    have hzero : siteOp i (m * m') x y = 0 := if_neg hrest
    rw [hzero]
    apply Finset.sum_eq_zero
    intro s hs'
    rw [siteOp, if_neg (hs s), mul_zero]

theorem siteOp_conjTranspose (i : V) (m : Matrix Bool Bool ℂ) :
    (siteOp i m)ᴴ = siteOp i mᴴ := by
  ext x y
  have hrest :
      (∀ j, j ≠ i → y j = x j) ↔ (∀ j, j ≠ i → x j = y j) := by
    constructor <;> intro h j hj <;> exact (h j hj).symm
  simp only [Matrix.conjTranspose_apply, siteOp]
  simp only [hrest]
  split_ifs <;> simp

theorem siteOp_commute {i j : V} (hij : i ≠ j) (m m' : Matrix Bool Bool ℂ) :
    siteOp i m * siteOp j m' = siteOp j m' * siteOp i m := by
  classical
  ext x y
  have hup (s t : Bool) :
      Function.update (Function.update x i s) j t =
        Function.update (Function.update x j t) i s := by
    funext k
    by_cases hki : k = i
    · subst k
      simp [Function.update_apply, hij, hij.symm]
    · by_cases hkj : k = j
      · subst k
        simp [Function.update_apply, hij, hij.symm]
      · simp [Function.update_apply, hki, hkj]
  rw [siteOp_mul_apply, siteOp_mul_apply]
  simp_rw [siteOp_row, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro s hs
  rw [hup s t]
  by_cases h : y = Function.update (Function.update x j t) i s
  · rw [if_pos h, if_pos h]
    simp [Function.update_apply, hij, hij.symm, mul_comm]
  · rw [if_neg h, if_neg h]

private theorem pauli_conjTranspose (a : Fin 3) : (pauli a)ᴴ = pauli a := by
  fin_cases a <;> ext s t <;> cases s <;> cases t <;>
    norm_num [pauli, Matrix.conjTranspose_apply]

private theorem pauli_sq (a : Fin 3) :
    pauli a * pauli a = (1 : Matrix Bool Bool ℂ) := by
  fin_cases a <;> ext s t <;> cases s <;> cases t <;>
    norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply,
      Complex.I_mul_I]

private theorem pauli_mul_cyclic (a : Fin 3) :
    pauli a * pauli (a + 1) = I • pauli (a + 2) := by
  fin_cases a <;> ext s t <;> cases s <;> cases t <;>
    norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Complex.I_mul_I]

private theorem pauli_anticommute {a b : Fin 3} (hab : a ≠ b) :
    pauli a * pauli b = -(pauli b * pauli a) := by
  fin_cases a <;> fin_cases b <;> try exact (hab rfl).elim
  all_goals
    ext s t
    cases s <;> cases t <;>
      norm_num [pauli, Matrix.mul_apply, Fintype.sum_bool, Complex.I_mul_I]

theorem spin_isHermitian (a : Fin 3) (i : V) : (spin a i).IsHermitian := by
  change (spin a i)ᴴ = spin a i
  simp [spin, Matrix.conjTranspose_smul, siteOp_conjTranspose, pauli_conjTranspose]

theorem spin_sq (a : Fin 3) (i : V) : spin a i * spin a i = (1 / 4 : ℂ) • 1 := by
  simp only [spin, smul_mul_assoc, mul_smul_comm, smul_smul,
    siteOp_mul, pauli_sq, siteOp_one]
  norm_num

theorem spin_commute {i j : V} (hij : i ≠ j) (a b : Fin 3) :
    spin a i * spin b j = spin b j * spin a i := by
  simp only [spin, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [siteOp_commute hij]

/-- `S^a S^b = (i/2) S^c` for cyclic `(a, b, c)`. -/
theorem spin_mul_cyclic (a : Fin 3) (i : V) :
    spin a i * spin (a + 1) i = (I / 2) • spin (a + 2) i := by
  simp only [spin, smul_mul_assoc, mul_smul_comm, smul_smul,
    siteOp_mul, pauli_mul_cyclic, siteOp_smul]
  congr 1
  ring

theorem spin_anticommute {a b : Fin 3} (hab : a ≠ b) (i : V) :
    spin a i * spin b i = -(spin b i * spin a i) := by
  simp only [spin, smul_mul_assoc, mul_smul_comm, smul_smul, siteOp_mul]
  rw [pauli_anticommute hab, siteOp_neg, smul_neg]

/-- The permutation matrix of a permutation of the sites: `(permOp π ψ)(x) = ψ(x ∘ π)`. -/
def permOp (π : Equiv.Perm V) : Op V := fun x y => if y = x ∘ π then 1 else 0

private theorem conf_comp_eq_iff (π : Equiv.Perm V) (x y : Conf V) :
    x ∘ π = y ∘ π ↔ x = y := by
  constructor
  · intro h
    funext i
    have hi := congrFun h (π.symm i)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi
  · rintro rfl
    rfl

private theorem conf_eq_comp_iff (π : Equiv.Perm V) (x z : Conf V) :
    x = z ∘ π ↔ z = x ∘ π.symm := by
  constructor
  · intro h
    funext i
    have hi := congrFun h (π.symm i)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi.symm
  · intro h
    funext i
    have hi := congrFun h (π i)
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hi.symm

theorem permOp_unitary (π : Equiv.Perm V) :
    permOp π * (permOp π)ᴴ = 1 ∧ (permOp π)ᴴ * permOp π = 1 := by
  classical
  constructor
  · ext x y
    simp [permOp, Matrix.mul_apply, Matrix.conjTranspose_apply, ite_mul,
      Matrix.one_apply, conf_comp_eq_iff, eq_comm]
  · ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permOp]
    simp_rw [conf_eq_comp_iff π]
    simp [ite_mul, Matrix.one_apply, conf_comp_eq_iff, eq_comm]

private theorem permOp_conjugate_apply (π : Equiv.Perm V) (B : Op V)
    (x y : Conf V) :
    (permOp π * B * (permOp π)ᴴ) x y = B (x ∘ π) (y ∘ π) := by
  classical
  simp [Matrix.mul_apply, permOp, Matrix.conjTranspose_apply, ite_mul, mul_ite]

theorem permOp_spin (π : Equiv.Perm V) (a : Fin 3) (i : V) :
    permOp π * spin a i * (permOp π)ᴴ = spin a (π i) := by
  ext x y
  have hrest :
      (∀ j, j ≠ i → x (π j) = y (π j)) ↔
        (∀ j, j ≠ π i → x j = y j) := by
    constructor
    · intro h j hj
      have hji : π.symm j ≠ i := by
        intro hji
        apply hj
        simpa only [Equiv.apply_symm_apply] using congrArg π hji
      simpa only [Equiv.apply_symm_apply] using h (π.symm j) hji
    · intro h j hj
      exact h (π j) (fun hji => hj (π.injective hji))
  rw [permOp_conjugate_apply]
  simp only [spin, Matrix.smul_apply, siteOp, Function.comp_apply]
  simp only [hrest]

/-- A site permutation intertwines the corresponding one-site spin operators. -/
private theorem permOp_mul_spin (π : Equiv.Perm V) (a : Fin 3) (i : V) :
    permOp π * spin a i = spin a (π i) * permOp π := by
  calc
    permOp π * spin a i =
        (permOp π * spin a i * (permOp π)ᴴ) * permOp π := by
      simp only [mul_assoc, (permOp_unitary π).2, mul_one]
    _ = spin a (π i) * permOp π := by
      rw [permOp_spin]

/-- A site permutation intertwines the exchanges on the corresponding pairs. -/
theorem permOp_mul_exchange (π : Equiv.Perm V) (i j : V) :
    permOp π * exchange i j = exchange (π i) (π j) * permOp π := by
  classical
  simp only [exchange, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  calc
    permOp π * (spin a i * spin a j) =
        (permOp π * spin a i) * spin a j := (mul_assoc _ _ _).symm
    _ = (spin a (π i) * permOp π) * spin a j := by
      rw [permOp_mul_spin]
    _ = spin a (π i) * (permOp π * spin a j) := mul_assoc _ _ _
    _ = spin a (π i) * (spin a (π j) * permOp π) := by
      rw [permOp_mul_spin]
    _ = (spin a (π i) * spin a (π j)) * permOp π :=
      (mul_assoc _ _ _).symm

/-- Conjugation by a site permutation preserves the total spin. -/
private theorem permOp_totalSpin (π : Equiv.Perm V) (a : Fin 3) :
    permOp π * totalSpin a * (permOp π)ᴴ = totalSpin a := by
  classical
  simp only [totalSpin, Finset.mul_sum, Finset.sum_mul, permOp_spin]
  apply Finset.sum_bij (fun i _ => π i)
  · intro i hi
    exact Finset.mem_univ _
  · intro i hi j hj hij
    exact π.injective hij
  · intro j hj
    exact ⟨π.symm j, Finset.mem_univ _, π.apply_symm_apply j⟩
  · intro i hi
    rfl

/-- Products at distinct sites have entries given by the two local matrix entries. -/
private theorem siteOp_mul_distinct_apply {i j : V} (hij : i ≠ j)
    (m n : Matrix Bool Bool ℂ) (x y : Conf V) :
    (siteOp i m * siteOp j n) x y =
      if ∀ k, k ≠ i → k ≠ j → x k = y k then
        m (x i) (y i) * n (x j) (y j)
      else 0 := by
  classical
  rw [siteOp_mul_apply]
  by_cases hrest : ∀ k, k ≠ i → k ≠ j → x k = y k
  · have hsupport (s : Bool) :
        (∀ k, k ≠ j → Function.update x i s k = y k) ↔ s = y i := by
      constructor
      · intro h
        simpa using h i hij
      · intro hs k hkj
        by_cases hki : k = i
        · subst k
          simpa using hs
        · simpa [Function.update_apply, hki] using hrest k hki hkj
    have hval (s : Bool) : Function.update x i s j = x j := by
      simp [Function.update_apply, hij.symm]
    simp only [siteOp, hsupport, hval, if_pos hrest]
    simp [mul_ite]
  · have hsupport (s : Bool) :
        ¬ ∀ k, k ≠ j → Function.update x i s k = y k := by
      intro h
      apply hrest
      intro k hki hkj
      simpa [Function.update_apply, hki] using h k hkj
    simp [siteOp, hsupport, hrest]

/-- The exchange is a swap of the two spins: `S_i · S_j = (1/2) (swap) - 1/4`. -/
theorem exchange_eq_swap {i j : V} (hij : i ≠ j) :
    exchange i j = (1 / 2 : ℂ) • permOp (Equiv.swap i j) - (1 / 4 : ℂ) • 1 := by
  classical
  ext x y
  have hswap :
      y = x ∘ Equiv.swap i j ↔
        (∀ k, k ≠ i → k ≠ j → x k = y k) ∧
          y i = x j ∧ y j = x i := by
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · intro k hki hkj
        have hk := congrFun h k
        simpa only [Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne hki hkj] using hk.symm
      · simpa [Function.comp_apply, Equiv.swap_apply_def, hij, hij.symm] using
          congrFun h i
      · simpa [Function.comp_apply, Equiv.swap_apply_def, hij, hij.symm] using
          congrFun h j
    · rintro ⟨hrest, hi, hj⟩
      funext k
      by_cases hki : k = i
      · subst k
        simpa [Function.comp_apply, Equiv.swap_apply_def, hij, hij.symm] using hi
      · by_cases hkj : k = j
        · subst k
          simpa [Function.comp_apply, Equiv.swap_apply_def, hij, hij.symm] using hj
        · simpa only [Function.comp_apply,
            Equiv.swap_apply_of_ne_of_ne hki hkj] using (hrest k hki hkj).symm
  have heq :
      x = y ↔
        (∀ k, k ≠ i → k ≠ j → x k = y k) ∧
          x i = y i ∧ x j = y j := by
    constructor
    · intro h
      subst y
      exact ⟨by intro k _ _; rfl, rfl, rfl⟩
    · rintro ⟨hrest, hi, hj⟩
      funext k
      by_cases hki : k = i
      · simpa only [hki] using hi
      · by_cases hkj : k = j
        · simpa only [hkj] using hj
        · exact hrest k hki hkj
  simp only [exchange, spin, smul_mul_assoc, mul_smul_comm, smul_smul,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    siteOp_mul_distinct_apply hij, permOp, Matrix.sub_apply,
    Matrix.one_apply, hswap, heq, Fin.sum_univ_three]
  by_cases hrest : ∀ k, k ≠ i → k ≠ j → x k = y k
  · cases hxi : x i <;> cases hyi : y i <;>
      cases hxj : x j <;> cases hyj : y j <;>
      norm_num [hrest, hxi, hyi, hxj, hyj, pauli, Complex.I_mul_I] <;>
      split_ifs <;> norm_num
  · simp [hrest]

theorem exchange_comm (i j : V) : exchange i j = exchange j i := by
  by_cases hij : i = j
  · subst j
    rfl
  · unfold exchange
    apply Finset.sum_congr rfl
    intro a ha
    exact spin_commute hij a a

theorem exchange_isHermitian (i j : V) : (exchange i j).IsHermitian := by
  change (exchange i j)ᴴ = exchange i j
  calc
    (exchange i j)ᴴ = ∑ a : Fin 3, (spin a i * spin a j)ᴴ := by
      simp only [exchange, Matrix.conjTranspose_sum]
    _ = exchange j i := by
      unfold exchange
      apply Finset.sum_congr rfl
      intro a ha
      rw [Matrix.conjTranspose_mul,
        show (spin a j)ᴴ = spin a j from spin_isHermitian a j,
        show (spin a i)ᴴ = spin a i from spin_isHermitian a i]
    _ = exchange i j := exchange_comm j i

/-- The exchange has real entries. -/
theorem exchange_real (i j : V) (x y : Conf V) : (exchange i j x y).im = 0 := by
  classical
  by_cases hij : i = j
  · subst j
    have hdiag :
        exchange i i = ∑ _a : Fin 3, (1 / 4 : ℂ) • (1 : Op V) := by
      simp only [exchange, spin_sq]
    rw [hdiag]
    by_cases hxy : x = y <;>
      norm_num [Fin.sum_univ_three, Matrix.one_apply, hxy]
  · rw [exchange_eq_swap hij]
    simp only [Matrix.sub_apply, Matrix.smul_apply, permOp, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> norm_num

theorem totalSpin_commute_exchange (a : Fin 3) (i j : V) :
    totalSpin a * exchange i j = exchange i j * totalSpin a := by
  classical
  by_cases hij : i = j
  · subst j
    simp only [exchange, spin_sq, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  · have hp :
        permOp (Equiv.swap i j) * totalSpin a =
          totalSpin a * permOp (Equiv.swap i j) := by
      calc
        permOp (Equiv.swap i j) * totalSpin a =
            (permOp (Equiv.swap i j) * totalSpin a *
                (permOp (Equiv.swap i j))ᴴ) * permOp (Equiv.swap i j) := by
          simp only [mul_assoc, (permOp_unitary (Equiv.swap i j)).2, mul_one]
        _ = totalSpin a * permOp (Equiv.swap i j) := by
          rw [permOp_totalSpin]
    simp only [exchange_eq_swap hij, mul_sub, sub_mul, mul_smul_comm,
      smul_mul_assoc, mul_one, one_mul]
    rw [hp]

/-- `[S^a, S^b] = i S^c` for the total spin and cyclic `(a, b, c)`. -/
theorem totalSpin_commutator (a : Fin 3) :
    totalSpin a * totalSpin (a + 1) - totalSpin (a + 1) * totalSpin a =
      I • (totalSpin (a + 2) : Op V) := by
  classical
  have hab : a ≠ a + 1 := by
    fin_cases a <;> decide
  have hlocal (i : V) :
      spin a i * spin (a + 1) i - spin (a + 1) i * spin a i =
        I • spin (a + 2) i := by
    have hrev :
        spin (a + 1) i * spin a i = -(spin a i * spin (a + 1) i) :=
      spin_anticommute hab.symm i
    calc
      spin a i * spin (a + 1) i - spin (a + 1) i * spin a i =
          (I / 2 : ℂ) • spin (a + 2) i +
            (I / 2 : ℂ) • spin (a + 2) i := by
        rw [hrev, sub_neg_eq_add, spin_mul_cyclic]
      _ = ((I / 2 : ℂ) + I / 2) • spin (a + 2) i := by
        rw [add_smul]
      _ = I • spin (a + 2) i := by
        congr 1
        ring
  have hone (j : V) :
      totalSpin a * spin (a + 1) j - spin (a + 1) j * totalSpin a =
        I • spin (a + 2) j := by
    change
      (∑ k : V, spin a k) * spin (a + 1) j -
          spin (a + 1) j * (∑ k : V, spin a k) =
        I • spin (a + 2) j
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j]
    · exact hlocal j
    · intro k hk hkj
      rw [spin_commute hkj a (a + 1), sub_self]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  change
    totalSpin a * (∑ j : V, spin (a + 1) j) -
        (∑ j : V, spin (a + 1) j) * totalSpin a =
      I • (∑ j : V, spin (a + 2) j)
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp_rw [hone]
  rw [Finset.smul_sum]

/-- The one-spin rotation by angle `2π/3` about the axis `(1,1,1)`. -/
private noncomputable def axisRotationMatrix : Matrix Bool Bool ℂ :=
  ((1 / 2 : ℝ) : ℂ) •
    ((1 : Matrix Bool Bool ℂ) - I • (pauli 0 + pauli 1 + pauli 2))

/-- The one-spin axis rotation is unitary. -/
private theorem axisRotationMatrix_unitary :
    axisRotationMatrix * axisRotationMatrixᴴ = 1 ∧
      axisRotationMatrixᴴ * axisRotationMatrix = 1 := by
  constructor <;> funext s t <;> cases s <;> cases t <;>
    apply Complex.ext <;>
    norm_num [axisRotationMatrix, pauli, Matrix.mul_apply, Fintype.sum_bool,
      Matrix.conjTranspose_apply, Matrix.one_apply, smul_eq_mul]

/-- The one-spin rotation sends each Pauli matrix to the next one cyclically. -/
private theorem axisRotationMatrix_cycle (a : Fin 3) :
    axisRotationMatrix * pauli a * axisRotationMatrixᴴ = pauli (a + 1) := by
  fin_cases a <;> funext s t <;> cases s <;> cases t <;>
    apply Complex.ext <;>
    norm_num [axisRotationMatrix, pauli, Matrix.mul_apply, Fintype.sum_bool,
      Matrix.conjTranspose_apply, Matrix.one_apply, smul_eq_mul]

/-- A rotation of all spins that moves the axes cyclically and commutes with every exchange. -/
theorem exists_axis_rotation : ∃ U : Op V, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
    (∀ (a : Fin 3) (i : V), U * spin a i * Uᴴ = spin (a + 1) i) ∧
    ∀ i j : V, U * exchange i j = exchange i j * U := by
  classical
  have hunit (i : V) :
      siteOp i axisRotationMatrix * (siteOp i axisRotationMatrix)ᴴ = 1 ∧
        (siteOp i axisRotationMatrix)ᴴ * siteOp i axisRotationMatrix = 1 := by
    constructor
    · rw [siteOp_conjTranspose, siteOp_mul, axisRotationMatrix_unitary.1,
        siteOp_one]
    · rw [siteOp_conjTranspose, siteOp_mul, axisRotationMatrix_unitary.2,
        siteOp_one]
  have hcyclic (a : Fin 3) (i : V) :
      siteOp i axisRotationMatrix * spin a i * (siteOp i axisRotationMatrix)ᴴ =
        spin (a + 1) i := by
    simp only [spin, mul_smul_comm, smul_mul_assoc, siteOp_conjTranspose,
      siteOp_mul, axisRotationMatrix_cycle]
  have haway (a : Fin 3) {i j : V} (hij : i ≠ j) :
      siteOp i axisRotationMatrix * spin a j * (siteOp i axisRotationMatrix)ᴴ =
        spin a j := by
    have hc :
        siteOp i axisRotationMatrix * spin a j =
          spin a j * siteOp i axisRotationMatrix := by
      simp only [spin, mul_smul_comm, smul_mul_assoc]
      rw [siteOp_commute hij]
    rw [hc, mul_assoc, (hunit i).1, mul_one]
  have hpartial (s : Finset V) :
      ∃ U : Op V, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
        ∀ (a : Fin 3) (i : V),
          U * spin a i * Uᴴ = if i ∈ s then spin (a + 1) i else spin a i := by
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨1, ?_, ?_, ?_⟩
        · simp
        · simp
        · intro a i
          simp
    | @insert k s hk ih =>
        rcases ih with ⟨U, hU1, hU2, hUspin⟩
        refine ⟨siteOp k axisRotationMatrix * U, ?_, ?_, ?_⟩
        · calc
            (siteOp k axisRotationMatrix * U) *
                (siteOp k axisRotationMatrix * U)ᴴ =
                siteOp k axisRotationMatrix * (U * Uᴴ) *
                  (siteOp k axisRotationMatrix)ᴴ := by
              simp only [Matrix.conjTranspose_mul, mul_assoc]
            _ = 1 := by
              rw [hU1, mul_one, (hunit k).1]
        · calc
            (siteOp k axisRotationMatrix * U)ᴴ *
                (siteOp k axisRotationMatrix * U) =
                Uᴴ * ((siteOp k axisRotationMatrix)ᴴ *
                  siteOp k axisRotationMatrix) * U := by
              simp only [Matrix.conjTranspose_mul, mul_assoc]
            _ = 1 := by
              rw [(hunit k).2, mul_one, hU2]
        · intro a i
          calc
            (siteOp k axisRotationMatrix * U) * spin a i *
                (siteOp k axisRotationMatrix * U)ᴴ =
                siteOp k axisRotationMatrix * (U * spin a i * Uᴴ) *
                  (siteOp k axisRotationMatrix)ᴴ := by
              simp only [Matrix.conjTranspose_mul, mul_assoc]
            _ = if i ∈ insert k s then spin (a + 1) i else spin a i := by
              rw [hUspin a i]
              by_cases hik : i = k
              · subst i
                rw [if_neg hk, if_pos (Finset.mem_insert_self k s)]
                exact hcyclic a k
              · by_cases his : i ∈ s
                · rw [if_pos his, if_pos (Finset.mem_insert_of_mem his)]
                  exact haway (a + 1) (Ne.symm hik)
                · have hnot : i ∉ insert k s := by
                    simp only [Finset.mem_insert]
                    exact not_or.mpr ⟨hik, his⟩
                  rw [if_neg his, if_neg hnot]
                  exact haway a (Ne.symm hik)
  rcases hpartial Finset.univ with ⟨U, hU1, hU2, hUs⟩
  have hUspin (a : Fin 3) (i : V) :
      U * spin a i * Uᴴ = spin (a + 1) i := by
    simpa only [Finset.mem_univ, if_true] using hUs a i
  refine ⟨U, hU1, hU2, hUspin, ?_⟩
  have hinter (a : Fin 3) (i : V) :
      U * spin a i = spin (a + 1) i * U := by
    calc
      U * spin a i = (U * spin a i * Uᴴ) * U := by
        simp only [mul_assoc, hU2, mul_one]
      _ = spin (a + 1) i * U := by
        rw [hUspin]
  intro i j
  have hsum :
      (∑ a : Fin 3, spin (a + 1) i * spin (a + 1) j) = exchange i j := by
    simp only [exchange, Fin.sum_univ_three]
    change
      spin 1 i * spin 1 j + spin 2 i * spin 2 j + spin 0 i * spin 0 j =
        spin 0 i * spin 0 j + spin 1 i * spin 1 j + spin 2 i * spin 2 j
    ac_rfl
  calc
    U * exchange i j =
        (∑ a : Fin 3, spin (a + 1) i * spin (a + 1) j) * U := by
      simp only [exchange, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      calc
        U * (spin a i * spin a j) =
            (U * spin a i) * spin a j := (mul_assoc _ _ _).symm
        _ = (spin (a + 1) i * U) * spin a j := by
          rw [hinter]
        _ = spin (a + 1) i * (U * spin a j) := mul_assoc _ _ _
        _ = spin (a + 1) i * (spin (a + 1) j * U) := by
          rw [hinter]
        _ = (spin (a + 1) i * spin (a + 1) j) * U :=
          (mul_assoc _ _ _).symm
    _ = exchange i j * U := by
      rw [hsum]

/-- An extended operator connects configurations with the same complement restriction. -/
private theorem extend_row (A : Set V) [DecidablePred (· ∈ A)]
    (b : Op A) (x y : Conf V) :
    extend A b x y =
      ∑ z : Conf A,
        if y = join A z (fun j => x j) then b (fun j => x j) z else 0 := by
  classical
  by_cases hrest : ∀ j, j ∉ A → x j = y j
  · have hiff (z : Conf A) :
        y = join A z (fun j => x j) ↔ (fun j : A => y j) = z := by
      constructor
      · intro hy
        funext j
        simpa [join, j.property] using congrFun hy (j : V)
      · intro hz
        funext j
        by_cases hj : j ∈ A
        · simpa [join, hj] using congrFun hz ⟨j, hj⟩
        · simpa [join, hj] using (hrest j hj).symm
    rw [extend, if_pos hrest]
    simp only [hiff]
    simp
  · have hne (z : Conf A) : y ≠ join A z (fun j => x j) := by
      intro hy
      apply hrest
      intro j hj
      have hj' := congrFun hy j
      simpa [join, hj] using hj'.symm
    rw [extend, if_neg hrest]
    simp [hne]

/-- Left multiplication by an extended operator sums over configurations on its support. -/
private theorem extend_mul_apply (A : Set V) [DecidablePred (· ∈ A)]
    (b : Op A) (B : Op V) (x y : Conf V) :
    (extend A b * B) x y =
      ∑ z : Conf A,
        b (fun j => x j) z * B (join A z (fun j => x j)) y := by
  classical
  rw [Matrix.mul_apply]
  simp_rw [extend_row A b x, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

/-- An operator on `A` commutes with every spin outside `A`. -/
theorem SupportedOn.commute_spin {A : Set V} [DecidablePred (· ∈ A)] {B : Op V}
    (hB : SupportedOn A B) {i : V} (hi : i ∉ A) (a : Fin 3) :
    B * spin a i = spin a i * B := by
  classical
  rcases hB with ⟨b, rfl⟩
  simp only [spin, mul_smul_comm, smul_mul_assoc]
  congr 1
  ext x y
  have hup (z : Conf A) (s : Bool) :
      Function.update (join A z (fun k => x k)) i s =
        join A z (fun k => Function.update x i s k) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [join, hi]
    · by_cases hjA : j ∈ A
      · simp [join, hjA, Function.update_apply, hji]
      · simp [join, hjA, Function.update_apply, hji]
  have hrestrict (s : Bool) :
      (fun k : A => Function.update x i s k) = (fun k : A => x k) := by
    funext k
    have hki : (k : V) ≠ i := by
      intro hki
      apply hi
      simpa only [hki] using k.property
    simp [Function.update_apply, hki]
  have hval (z : Conf A) : join A z (fun k => x k) i = x i := by
    simp [join, hi]
  rw [extend_mul_apply, siteOp_mul_apply]
  simp_rw [siteOp_row, extend_row, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro z hz
  rw [hup z s, hrestrict s, hval z]
  by_cases h : y = join A z (fun k => Function.update x i s k)
  · rw [if_pos h, if_pos h]
    exact mul_comm _ _
  · rw [if_neg h, if_neg h]

private theorem extend_smul (A : Set V) [DecidablePred (· ∈ A)]
    (z : ℂ) (b : Op A) :
    extend A (z • b) = z • extend A b := by
  ext x y
  change
    (if ∀ j, j ∉ A → x j = y j then
      z • b (fun i => x i) (fun i => y i) else 0) =
      z • (if ∀ j, j ∉ A → x j = y j then
        b (fun i => x i) (fun i => y i) else 0)
  by_cases h : ∀ j, j ∉ A → x j = y j
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, smul_zero]

/-- Extending a one-site operator gives the same one-site operator on the full system. -/
private theorem extend_siteOp (A : Set V) [DecidablePred (· ∈ A)]
    {i : V} (hi : i ∈ A) (m : Matrix Bool Bool ℂ) :
    extend A (siteOp (⟨i, hi⟩ : A) m) = siteOp i m := by
  ext x y
  have hall :
      (∀ j, j ≠ i → x j = y j) ↔
        ((∀ j, j ∉ A → x j = y j) ∧
          (∀ j : A, j ≠ ⟨i, hi⟩ → x j = y j)) := by
    constructor
    · intro h
      constructor
      · intro j hj
        apply h j
        intro hji
        exact hj (hji.symm ▸ hi)
      · intro j hj
        apply h j
        intro hji
        apply hj
        exact Subtype.ext hji
    · intro h j hj
      by_cases hjA : j ∈ A
      · apply h.2 ⟨j, hjA⟩
        intro heq
        exact hj (congrArg (fun k : A => (k : V)) heq)
      · exact h.1 j hjA
  change
    (if ∀ j, j ∉ A → x j = y j then
      (if ∀ j : A, j ≠ ⟨i, hi⟩ → x j = y j then
        m (x i) (y i) else 0) else 0) =
      (if ∀ j, j ≠ i → x j = y j then m (x i) (y i) else 0)
  by_cases hout : ∀ j, j ∉ A → x j = y j
  · by_cases hin : ∀ j : A, j ≠ ⟨i, hi⟩ → x j = y j
    · rw [if_pos hout, if_pos hin, if_pos (hall.mpr ⟨hout, hin⟩)]
    · rw [if_pos hout, if_neg hin, if_neg (fun h => hin (hall.mp h).2)]
  · rw [if_neg hout, if_neg (fun h => hout (hall.mp h).1)]

theorem spin_supportedOn {A : Set V} [DecidablePred (· ∈ A)] {i : V}
    (hi : i ∈ A) (a : Fin 3) : SupportedOn A (spin a i) := by
  refine ⟨spin a (⟨i, hi⟩ : A), ?_⟩
  simp only [spin, extend_smul, extend_siteOp]

/-- `extend A` is a unital star homomorphism. -/
theorem extend_mul (A : Set V) [DecidablePred (· ∈ A)] (b c : Op A) :
    extend A b * extend A c = extend A (b * c) := by
  classical
  ext x y
  rw [extend_mul_apply]
  by_cases hrest : ∀ j, j ∉ A → x j = y j
  · have hz (z : Conf A) :
        ∀ j, j ∉ A → join A z (fun k => x k) j = y j := by
      intro j hj
      simpa [join, hj] using hrest j hj
    have hzA (z : Conf A) :
        (fun j : A => join A z (fun k => x k) j) = z := by
      funext j
      simp [join, j.property]
    calc
      (∑ z : Conf A,
          b (fun j => x j) z * extend A c (join A z (fun j => x j)) y) =
          ∑ z : Conf A, b (fun j => x j) z * c z (fun j => y j) := by
        apply Finset.sum_congr rfl
        intro z hz'
        rw [extend, if_pos (hz z), hzA z]
      _ = extend A (b * c) x y := by
        rw [extend, if_pos hrest, Matrix.mul_apply]
  · have hz (z : Conf A) :
        ¬ ∀ j, j ∉ A → join A z (fun k => x k) j = y j := by
      intro hh
      apply hrest
      intro j hj
      simpa [join, hj] using hh j hj
    have hzero : extend A (b * c) x y = 0 := if_neg hrest
    rw [hzero]
    apply Finset.sum_eq_zero
    intro z hz'
    rw [extend, if_neg (hz z), mul_zero]

theorem extend_one (A : Set V) [DecidablePred (· ∈ A)] :
    extend A (1 : Op A) = 1 := by
  classical
  ext x y
  by_cases hxy : x = y
  · subst y
    simp [extend]
  · by_cases hrest : ∀ j, j ∉ A → x j = y j
    · have hin :
          (fun k : A => x k) ≠ (fun k : A => y k) := by
        intro hin
        apply hxy
        funext j
        by_cases hj : j ∈ A
        · exact congrFun hin ⟨j, hj⟩
        · exact hrest j hj
      simp [extend, hrest, Matrix.one_apply, hin, hxy]
    · simp [extend, hrest, Matrix.one_apply, hxy]

end Generic

private theorem sum_im_zero {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∀ k ∈ s, (f k).im = 0) → (∑ k ∈ s, f k).im = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert k s hk ih =>
      intro hf
      have hs : (∑ j ∈ s, f j).im = 0 :=
        ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      simp only [Finset.sum_insert hk, Complex.add_im,
        hf k (Finset.mem_insert_self k s), hs, add_zero]

section Torus
variable {L : ℕ} [NeZero L] {g : ℝ}

theorem hamiltonian_isHermitian (g : ℝ) : (hamiltonian L g).IsHermitian := by
  change (hamiltonian L g)ᴴ = hamiltonian L g
  have hex (i j : Site L) : (exchange i j)ᴴ = exchange i j :=
    exchange_isHermitian i j
  simp [hamiltonian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum, hex]

/-- The Hamiltonian has real entries. -/
theorem hamiltonian_real (g : ℝ) (x y : Conf (Site L)) :
    (hamiltonian L g x y).im = 0 := by
  have hn :
      (∑ i : Site L,
        (exchange i (i + (1, 0)) x y + exchange i (i + (0, 1)) x y)).im = 0 := by
    apply sum_im_zero
    intro i hi
    simp only [Complex.add_im, exchange_real, add_zero]
  have hd :
      (∑ i : Site L,
        (exchange i (i + (1, 1)) x y + exchange i (i + (1, -1)) x y)).im = 0 := by
    apply sum_im_zero
    intro i hi
    simp only [Complex.add_im, exchange_real, add_zero]
  simp only [hamiltonian, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, hn, hd, mul_zero, zero_mul, add_zero, zero_add]

theorem totalSpin_commute_hamiltonian (a : Fin 3) (g : ℝ) :
    totalSpin a * hamiltonian L g = hamiltonian L g * totalSpin a := by
  simp only [hamiltonian, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc, totalSpin_commute_exchange]

/-- The sum of exchanges over all translates of a fixed displacement. -/
private noncomputable def bondSum (d : Site L) : Op (Site L) :=
  ∑ i : Site L, exchange i (i + d)

/-- Reversing a displacement does not change its exchange sum. -/
private theorem bondSum_neg (d : Site L) : bondSum (-d) = bondSum d := by
  classical
  unfold bondSum
  apply Finset.sum_bij (fun i _ => i + -d)
  · intro i hi
    exact Finset.mem_univ _
  · intro i hi j hj hij
    exact add_right_cancel hij
  · intro j hj
    refine ⟨j + d, Finset.mem_univ _, ?_⟩
    simp only [add_assoc, add_neg_cancel, add_zero]
  · intro i hi
    simpa only [add_assoc, neg_add_cancel, add_zero] using
      (exchange_comm i (i + -d))

/-- Simultaneous negation of the two displacement coordinates preserves the exchange sum. -/
private theorem bondSum_neg_coords (a b : ZMod L) :
    bondSum (-a, -b) = bondSum (a, b) :=
  bondSum_neg (a, b)

/-- A site permutation carrying one displacement to another intertwines their exchange sums. -/
private theorem permOp_bondSum (π : Equiv.Perm (Site L)) (d e : Site L)
    (hπ : ∀ i : Site L, π (i + d) = π i + e) :
    permOp π * bondSum d = bondSum e * permOp π := by
  classical
  simp only [bondSum, Finset.mul_sum, Finset.sum_mul, permOp_mul_exchange]
  simp_rw [hπ]
  apply Finset.sum_bij (fun i _ => π i)
  · intro i hi
    exact Finset.mem_univ _
  · intro i hi j hj hij
    exact π.injective hij
  · intro j hj
    exact ⟨π.symm j, Finset.mem_univ _, π.apply_symm_apply j⟩
  · intro i hi
    rfl

/-- The Hamiltonian is the sum of its four displacement exchange sums. -/
private theorem hamiltonian_eq_bondSum (g : ℝ) :
    hamiltonian L g =
      bondSum (1, 0) + bondSum (0, 1) +
        (g : ℂ) • (bondSum (1, 1) + bondSum (1, -1)) := by
  simp only [hamiltonian, bondSum, Finset.sum_add_distrib]

/-- The Hamiltonian is invariant under translations. -/
theorem hamiltonian_translation (g : ℝ) (t : Site L) :
    permOp (Equiv.addRight t) * hamiltonian L g =
      hamiltonian L g * permOp (Equiv.addRight t) := by
  have hb (d : Site L) :
      permOp (Equiv.addRight t) * bondSum d =
        bondSum d * permOp (Equiv.addRight t) := by
    apply permOp_bondSum
    intro i
    change (i + d) + t = (i + t) + d
    ac_rfl
  rw [hamiltonian_eq_bondSum]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hb]

/-- The Hamiltonian is invariant under the reflection of the first coordinate. -/
theorem hamiltonian_reflection (g : ℝ) :
    permOp ((Equiv.neg (ZMod L)).prodCongr (Equiv.refl (ZMod L))) * hamiltonian L g =
      hamiltonian L g *
        permOp ((Equiv.neg (ZMod L)).prodCongr (Equiv.refl (ZMod L))) := by
  let π : Equiv.Perm (Site L) :=
    (Equiv.neg (ZMod L)).prodCongr (Equiv.refl (ZMod L))
  change permOp π * hamiltonian L g = hamiltonian L g * permOp π
  have hb (d : Site L) :
      permOp π * bondSum d =
        bondSum (-d.1, d.2) * permOp π := by
    apply permOp_bondSum
    intro i
    change (-(i.1 + d.1), i.2 + d.2) =
      (-i.1, i.2) + (-d.1, d.2)
    apply Prod.ext
    · change -(i.1 + d.1) = -i.1 + -d.1
      simp only [neg_add]
    · rfl
  have h10 : bondSum (L := L) (-1, 0) = bondSum (1, 0) := by
    simpa only [neg_zero] using
      (bondSum_neg_coords (L := L) 1 0)
  have h11 : bondSum (L := L) (-1, -1) = bondSum (1, 1) :=
    bondSum_neg_coords 1 1
  have hdiag : bondSum (L := L) (-1, 1) = bondSum (1, -1) := by
    simpa only [neg_neg] using
      (bondSum_neg_coords (L := L) 1 (-1))
  rw [hamiltonian_eq_bondSum]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hb, neg_zero]
  rw [h10, hdiag, h11]
  rw [add_comm (bondSum (L := L) (1, -1) * permOp π)
    (bondSum (L := L) (1, 1) * permOp π)]

/-- The Hamiltonian is invariant under the exchange of the two coordinates. -/
theorem hamiltonian_swap (g : ℝ) :
    permOp (Equiv.prodComm (ZMod L) (ZMod L)) * hamiltonian L g =
      hamiltonian L g * permOp (Equiv.prodComm (ZMod L) (ZMod L)) := by
  let π : Equiv.Perm (Site L) := Equiv.prodComm (ZMod L) (ZMod L)
  change permOp π * hamiltonian L g = hamiltonian L g * permOp π
  have hb (d : Site L) :
      permOp π * bondSum d =
        bondSum (d.2, d.1) * permOp π := by
    apply permOp_bondSum
    intro i
    rfl
  have hdiag : bondSum (L := L) (-1, 1) = bondSum (1, -1) := by
    simpa only [neg_neg] using
      (bondSum_neg_coords (L := L) 1 (-1))
  rw [hamiltonian_eq_bondSum]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hb]
  rw [hdiag]
  rw [add_comm (bondSum (L := L) (0, 1) * permOp π)
    (bondSum (L := L) (1, 0) * permOp π)]

end Torus

end J1J2NeelLRO
