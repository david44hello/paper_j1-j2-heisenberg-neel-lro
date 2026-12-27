# The external computer checks, and what Lean proves from them

Three hypotheses of the compared Lean theorems are statements about finite external numerical and exact algebraic data. External programs (the published replay archive together with the supplemental exact Pauli normal-form checker in `b3_supplement/`) have checked them, and Lean does not re-execute or authenticate those programs.

| Hypothesis in Lean | What it states about external numerical data | Used in |
| --- | --- | --- |
| `RoundedNarrowStrip` | There are rounded matrix product tensors of bond dimension 512, probability vectors, a seam gate, per-site Gram/weighted-drift/trace-norm bounds, and rounded bond evaluations satisfying the two upper energy ceilings (`13_check_cuts_512.txt`) | the ceiling of Section 4.2 in `theorem_energy_ceilings`; `theorem_1_3_diagonal_ferromagnetism` |
| `RoundedRotatedStrip` | The same for bond dimension 3072, with sharper numbers and rounded crossing bond lower bounds (`16_check_cuts_3072.txt`) | both Table 2 ceilings in `theorem_energy_ceilings`; `theorem_1_3_diagonal_ferromagnetism`; `theorem_1_4_neel_order` |
| `NormalFormCoupledWitness` | There are an outer table passing the finite Bernstein, integral, central-charge, and normalization tests (`OuterTable.IsValid`) and a dual witness passing the six finite Pauli normal-form coefficient identities (`DualWitness.IsValidNormalForm`) and residual charge bounds | `theorem_1_4_neel_order` |

This page says which external program checks what (Part 1), summarizes the two bridges that are **now formalized and proved in Lean** (Parts 2 and 3, in `J1J2NeelLRO/Strip/MatrixNorms.lean`, `ContractionError.lean`, `RoundedCert.lean`, and `J1J2NeelLRO/Witness/SpinInvariants.lean`, `NormalForm.lean`), and lists what remains external or holds by construction of the external programs (Part 4).

What remains external to Lean are the scientific runs themselves: the stored rounded tensors, probability vectors, seam gate, per-site Gram/weighted-drift/trace-norm enclosures, rounded contraction evaluations, outer-table Bernstein control-polynomial and interval-integral tests, finite operator certificates, exact Pauli coefficient expansions (into retained words of at most six sites and omitted words with odd axis count), and residual charge bounds. Lean proves every mathematical step from those finite check inputs to the paper's conclusions, including polar normalization, contraction rounding-error propagation, universal `-3/8` and `-3/4` crossing lower bounds for bond dimension 512, and the Pauli normal-form reduction to `nullOps`.

The bound $K' \ge -0.531764$ of the $3 \times 3$ patch, which the paper also checks by computer, is proved directly in Lean (`theorem_3_by_3_anchor`).

## Part 1. The programs and their output

The [supplemental comparison](b3_supplement/README.md) in this repository uses the original replay archive. [Zenodo v3](https://doi.org/10.5281/zenodo.25451459) supplies the following two files.

| File | SHA-256 |
| --- | --- |
| `j1j2-neel-lro-replay-v1.tar.gz` (programs, certificates) | `b1389057756b9bb90065652b462c081a0adea96b4c765a5506464d4fafd97d6e` |
| `tensors.tar` (the four tensor files) | `afe51631678b811b59ebcf5eacdf6a87abb82d2a80feb7ee6bf3b09c769cf559` |

The folder `logs` has the output of a complete run from these two files on December 23, 2026. `logs/SHA256SUMS` lists the files.

| Hypothesis | Program | Output |
| --- | --- | --- |
| `RoundedNarrowStrip` | `lemmas/row_replay.py`, `lemmas/check_cuts.py --size 512` | `cuts512_done.txt`, `12_row_replay_512.txt`, `13_check_cuts_512.txt` |
| `RoundedRotatedStrip` | `lemmas/row_replay.py`, `lemmas/drift80.py`, `lemmas/check_cuts.py --size 3072` | `cuts3072_done.txt`, `drift_3072_total.json`, `15_drift80_3072.txt`, `16_check_cuts_3072.txt` |
| `NormalFormCoupledWitness` | `five_certificate.py --test --full`, `lemmas/five_operators.py`, and supplemental `b3_supplement/check.sh` | `07_five_certificate_full.txt`, `08_five_operators.txt`, `b3_supplement/logs/{ord1,prim2,rect1,rho2,id1}.log` |

### Four-row comparison of `NormalFormCoupledWitness` inputs against the external checks

Identifiers below refer to `../RegistryChallenge.lean` (`NormalFormCoupledWitness` with `h = 2^-17` and `I = 0.018905342`; `theorem_1_4_neel_order` takes that witness together with `RoundedRotatedStrip`). `07` and `08` refer to `logs/07_five_certificate_full.txt` and `logs/08_five_operators.txt`. The supplemental exact normal-form check in `b3_supplement/` (`README.md`, `B3_sources.sha256`, `rows.sha256`, `check.sh`) runs against the exact same published replay archive (`SHA256SUMS` digest `6fabcb0f0b3d29b0849ac93f3ef68cf946c238b7962204768efc52c771f5c283`); the four generated intermediate row files (~32 MiB) stay outside Git with pinned digests in `b3_supplement/rows.sha256` and are reproduced from scratch by `bash check.sh --full "$PYTHON" "$ARCHIVE" "$PWD/rows"` (with absolute paths and Python 3.11+ with assertions enabled; see `b3_supplement/README.md`).

| Input in Lean | Program, archived output and safe rounding | What still connects the output to the input |
| --- | --- | --- |
| **B1** (`OuterTable.IsValid`, `integral` (565)): normalized integral of price 0 divided by twice the dispersion at `g = 0` over the outer zone `<= I` | `reciprocal.py` (13–93), `five_integrals.py` (19–37, 43–46), and `five_physical.py` (22, 104–106, 152). `07` (78–79) gives the sum using upper endpoints and nonnegative weights as `0.0189053417938703706437 +/- 4.82e-23`, upper end `< I`. | Reflection to the positive quadrant and division of coordinates by `pi` cancel the normalization, and off-diagonal cells count twice while grid edges have zero area. |
| **B2** (`OuterTable.IsValid`, `positive` (562–564)): all price-0 controls `>= 0` and every degree `<= 11` control with price added and error subtracted `>= 0` for every `omega >= 0` | `five_cold_boxes.py` (20–45, 61–90, 93–137) and `outer_replay.py` (20–74). `07` (64–75) passes `18,492 x 16` controls, `5,785,910` leaves, depth `<= 25`. `five_cold_boxes.py` checks the dyadic prices; after subtracting the loss, it rounds the lower endpoint down in units of `2^-160` after dividing by the binomial coefficient. Every integer leaf coefficient is nonnegative. | The code's loss `a + b + 2 min(a, b)/3` equals `OuterTable.error` (544) in `RegistryChallenge.lean`, and `t = omega/(1 + omega)` covers every finite nonnegative frequency with a positive clearing factor. |
| **B3** (`DualWitness.IsValidNormalForm`, `identity_normalForm` and `residual` (653)): for `d = 0, …, 5`, the exact defect `W.defectCoeff T h d` expands into words of `<= 6` sites with zero pairing sums plus odd-axis words, and the same six residuals satisfy the charge bounds | Supplemental `b3_supplement/check.sh` and `b3_supplement/identity.py`, `b3_supplement/logs/id1.log`. All 321 ordered displacements give 61,253,293 products (including 50,742,644 seven-site products and all odd disjoint terms). All six expansions pass with **zero** nonzero pairing sums over exact rationals and 56 separate ordered integral symbols, and 12 negative controls (`2^-160` perturbations) are rejected. `b3_supplement/logs/rho2.log` checks 18,492 boxes at 640-bit Arb precision on those exact same residuals; every upper endpoint lies strictly below the Lean charge ceiling, including `-0.0190296136` at degree zero. | Nothing beyond identifying the input files of the supplemental run (`b3_supplement/B3_sources.sha256` and `b3_supplement/rows.sha256`). |
| **B4** (`DualWitness.IsValidNormalForm`, `patches`): four Hermitian operators commuting with all three total spins, nonnegative on the sector with `floor(N/2)` up | `lemmas/five_operators.py` (25–61, 89–92), `lemmas/overlap_exact.py` (78–146), and `lemmas/signed_shift.py` (65–82). `08` (5, 8, 11, 21, 31, 41, 51–52) gives seven positive sets of eight reserves on the 12,870-dimensional `4 x 4` sector, subtracting exact or upward-rounded shifts. `07` (95–98), `five_physical.py` (61–86), and `eliminate_patches.py` (33–74) give the other three sectors of dimensions 70, 126, 252, subtracting 54169, 36753, 61911 in units of `2^-54` with downward Schur rounding and diagonal allowance. | The first operator is the nonnegative weighted sum of the seven shifted cuts, the others are the three shifted rectangles, and each is a real sum of identities and products of disjoint swaps, hence Hermitian and commuting with total spin. |

The original d12ritz run in `records/d12ritz.log` reports a minimum integer reserve of 8,386,435. The later replay in `logs/08_five_operators.txt` gives 8,386,431. The reserves depend on the rounded Gram factors. Both runs certify the same strict bound 0.00116230.

The numbers of `NormalFormCoupledWitness` against the output:

| Quantity | Bound in Lean | Computed |
| --- | --- | --- |
| inverse-stiffness integral $I$ | 0.018905342 | 0.0189053417939 |
| $-\,$charge of $\rho_0$, minus the constant $0.018905342$ (at least) | 0.0001242716 | 0.0001242716890 |
| charges of $\rho_1, \dots, \rho_5$ | 2.196078, 28.792174, 5.447308, 1.384304, 0.134373 | 2.196077194, 28.792173169, 5.447307754, 1.384303930, 0.134372730 |
| multipliers $\mu_0, \mu_1$ | 1.615, 4.962 | 1.614617891, 4.961750203 |
| charge of the central square | $3.028 \cdot 10^{-6}$ | $3.027720311 \cdot 10^{-6}$ |
| $s + \alpha_0$ | 1.000002 | 1.000001469 |
| control polynomials | 16 on each of 18,492 boxes | 295,872 |

## Part 2. From rounded tensors to exact tensors (proved in Lean)

**The bridge (`Strip/MatrixNorms.lean`, `Strip/ContractionError.lean`, `Strip/RoundedCert.lean`).** The internal intermediate predicate `StripCertificate` speaks about exact tensors $B_i^s$ with $\sum_s B_i^s (B_i^s)^* = 1$, a unitary gate, and exact traces. The external programs work with fixed-point integers: the entries of the tensors are multiples of $u = 2^{-58}$, the entries of the gate are multiples of $2^{-44}$, and each product of the matrices of the chain is rounded to the nearest multiple of $u$ (`lemmas/fixed.cpp`, sums in 128-bit integers; the program stops if a number leaves its range). The products with the gates are exact. Both left- and right-associated rounded triple products are permitted (`IsRoundedTripleProd`), so both the archived triangular prefix reuse (`lemmas/cut.py`) and direct ordered contractions fit the Lean hypothesis `RoundedBondEval`. Lean proves that `RoundedRotatedStrip` implies both `RotatedStrip` and the weaker `AveragedStrip`, and that `RoundedNarrowStrip` (which requires only the two upper ceilings) implies `NarrowStrip` using universal exact-state crossing bounds `-3/8` and `-3/4`.

**Notation.** $D$ is the bond dimension, $i = 0, \dots, 23$ numbers the sites of a cell, and the index $i+1$ is taken modulo 24. $\tilde B_i^s$ and $\tilde G$ are the stored real matrices, and $\sigma_i = \mathrm{diag}(p_i)$, where $p_i$ is an exact probability vector. $\|\cdot\|$, $\|\cdot\|_F$, $\|\cdot\|_1$ are the operator norm, the Frobenius norm and the trace norm. Put

$$R_i = \sum_s \tilde B_i^s (\tilde B_i^s)^T - 1, \qquad T_i = (1 + R_i)^{-1/2}, \qquad B_i^s = T_i \tilde B_i^s, \qquad G = \tilde G (\tilde G^T \tilde G)^{-1/2}.$$

Then $\sum_s B_i^s (B_i^s)^T = 1$ and $G^T G = 1$. If a bond has fewer than $D$ states, we add zeros to $p_i$ and rows to the tensor of the site that keep the rows of $(B_i^0 \,|\, B_i^1)$ orthonormal. There is room for them, because these rows have length $2D$. They change no expectation, because the state never reaches them.

Let $\beta$ be the bound of all $\|R_i\|_F$ in the program, and $d$ its bound of $\|\tilde G^T \tilde G - 1\|_F$.

**Step 1, the drift.** We bound $\|\sum_s (B_i^s)^T \sigma_i B_i^s - \sigma_{i+1}\|_1$. Let $K = T_i - 1$ and $w = \|R_i \sigma_i^{1/2}\|_F \le \beta$.

1. For $|r| \le 1/10$ we have $|(1+r)^{-1/2} - 1| \le \frac12 |r| (1 + |r|)$. So $\|K \sigma_i^{1/2}\|_F \le \frac12 (1+\beta) w$.
2. $T_i \sigma_i T_i - \sigma_i = K\sigma_i + \sigma_i K + K \sigma_i K$ and $\|\sigma_i^{1/2}\|_F = 1$. So the trace norm of this difference is at most $2\|K\sigma_i^{1/2}\|_F + \|K\sigma_i^{1/2}\|_F^2 \le (1+2\beta) w$.
3. $\sum_s (B_i^s)^T \sigma_i B_i^s - \sum_s (\tilde B_i^s)^T \sigma_i \tilde B_i^s = \sum_s (\tilde B_i^s)^T (T_i \sigma_i T_i - \sigma_i) \tilde B_i^s$. The map $X \mapsto \sum_s (\tilde B_i^s)^T X \tilde B_i^s$ increases the trace norm of a symmetric matrix at most by the factor $1 + \beta$.
4. So the drift of the exact tensors is at most $(1+\beta)(1+2\beta) w + \|\sum_s (\tilde B_i^s)^T \sigma_i \tilde B_i^s - \sigma_{i+1}\|_1$.

For $D = 3072$ the program `drift80.py` bounds $w$ (`weighted`) and the last trace norm, as a sum of column norms (`trace`). It computes the matrices with `lemmas/weighted80.cpp`, whose entries have an error below $2^{-80}$, and it includes these errors. It adds the two bounds with the factor 1.000002 in front of $w$. This factor covers $(1+\beta)(1+2\beta)$, because the recorded norms $\|R_i\|_F$ (`gram`) are at most $2.02 \cdot 10^{-13}$. For $D = 512$ the program `channels.py` uses $w \le \beta$, the correction $3\beta$, and $3Du$ for the rounding of its products, times $\sqrt D$ for the step from the Frobenius norm to the trace norm. The sum of the 24 drifts is $\delta$.

**Step 2, the entries of the reduced density matrices.** The program contracts the tensors from the left and from the right and gets the reduced density matrix of the state on the sites of a bond, with its gates. We compare each entry with the one of the exact tensors.

1. One step from the left is $X \mapsto (B^a)^T X B^b$, or the sum over $a = b$. Neither increases the trace norm, because $\sum_s B^s (B^s)^T = 1$. One step from the right is $Z \mapsto B^a Z (B^b)^T$, or the sum over $a = b$, and neither increases the operator norm.
2. $\tilde B = T_i^{-1} B$ and $\|T_i^{-1} - 1\| \le 0.51 \beta$. So the use of $\tilde B$ in place of $B$ costs at most $1.03 \beta$ in one step.
3. One step has at most four rounded products, and each has an error of at most $u/2$ in each entry. The Frobenius norm of the error is at most $2D(1+\beta)u$, so the trace norm is at most $2 D^{3/2} (1+\beta) u$.
4. So one step costs less than $e_1 = 6\beta + 3D(1 + \lfloor \sqrt D \rfloor)u$. A window of two cells and its neighbors needs at most 60 steps. The last pairing of the left and the right part adds less than $D^2 u$.
5. So each entry has an error of at most $\varepsilon = 183\, e_1 + D^2 u$. The factor $183 = 3 \cdot 61$ leaves room for the products of small errors.

**Step 3, from the entries to the bonds.** A matrix of size $n$ with entries of at most $\varepsilon$ has a trace norm of at most $n^{3/2} \varepsilon$. This gives $8\varepsilon$, $64\varepsilon$, $182\varepsilon$ and $4096\varepsilon$ for 2, 4, 5 and 8 sites. The two strips are independent, so for a bond at the seam the density matrix is a product of two. The norm of $S_u \cdot S_v$ is $3/4$. The gate costs at most $\frac34 \cdot 12 d$, because $\|\tilde G - G\| \le 0.51 d$ and at most two gates act on a bond, each from both sides. So the energy of a bond has an error of at most $\frac34 (n_b \varepsilon + 12 d)$, without the last term for a bond that meets no gate:

| Bond | nearest | diagonal | $n_b$ |
| --- | --- | --- | --- |
| meets no gate | 30 | 28 | 8 |
| both sites in one gate | 10 | 6 | 192 |
| one site in a gate | 4 | 8 | 546 |
| sites in two gates | 4 | 6 | 12288 |

**Step 4, the start of the chain.** In Lean the state of the window starts with $\sigma_0$ at the left end. The program starts with $\sigma_i$ at the first site $i$ that it needs. By Step 1 the two differ by at most $2\delta$ in trace norm. $S_u \cdot S_v + \frac14$ has norm $\frac12$ and the traces agree. So this costs at most $\delta$ for each strip that the bond meets with its gates. There are $t_0 = 30 + 2 \cdot 18 = 66$ such pairs of a nearest bond and a strip, and $t_1 = 28 + 2 \cdot 20 = 68$ for the diagonal bonds.

**Result.** The energies in Lean are sums over the 48 bonds of a kind, divided by 24. So with the values `reference` of the program

$$r_i = \text{reference}_i + \ell_i + \tfrac{t_i \delta}{24}, \qquad \ell_i = \tfrac{3}{96} \Big( \varepsilon \sum_b n_b + 12 d \cdot \#\{\text{bonds that meet a gate}\} \Big).$$

The energies $c_i$ of the crossing bonds are a part of these sums. They are at least the computed value minus $\ell_i$ and minus $t_i \delta / 24$. For $D = 512$ we use the cruder $\ell = \frac32 (12288\, \varepsilon + 12 d)$ of the program for both kinds.

The decimals in the next table are rounded. The exact fractions of $\varepsilon$, $12d$, $\delta$ and the reference values stand in `logs/cuts512_done.txt`, `logs/cuts3072_done.txt`, `logs/drift_3072_total.json` and `logs/16_check_cuts_3072.txt`, and the comparison with the numbers in Lean was made with these fractions. Among the energies the smallest reserve is $3.7 \cdot 10^{-12}$, for $r_1$ of `RotatedStrip`. The reserve of its $\delta$ is $6.1 \cdot 10^{-18}$.

| | $D = 512$ (`NarrowStrip`) | $D = 3072$ (`RotatedStrip`) |
| --- | --- | --- |
| $\beta$ | $5.33 \cdot 10^{-14}$ | $2.12 \cdot 10^{-13}$ |
| $\varepsilon$ (`entry_error`) | $8.1776 \cdot 10^{-11}$ | $5.9297 \cdot 10^{-10}$ |
| $12 d$ (`gate_loss`) | $3.2123 \cdot 10^{-11}$ | $3.1428 \cdot 10^{-11}$ |
| $\delta$, computed | $6.29852 \cdot 10^{-12}$ | $2.988339 \cdot 10^{-13}$ |
| **$\delta$ in Lean** | $10^{-11}$ | $2.9884 \cdot 10^{-13}$ |
| $\ell_0$, $\ell_1$ | $1.50735 \cdot 10^{-6}$, the same | $9.91302 \cdot 10^{-7}$, $1.472641 \cdot 10^{-6}$ |
| reference, nearest | $-0.6649789449637$ | $-0.6679223022468$ |
| with the allowance | $-0.6649774376043$ | $-0.6679213109441$ |
| **$r_0$ in Lean** | $-0.664975$ | $-0.66792131094$ |
| reference, diagonal | $0.3965419238012$ | $0.4061544226747$ |
| with the allowance | $0.3965434311611$ | $0.4061558953163$ |
| **$r_1$ in Lean** | $0.396545$ | $0.40615589532$ |
| crossing, nearest, with the allowance | not needed | $-0.1663037541$ |
| **$c_0$ in Lean** | $-3/8$ (holds in every state) | $-0.16630376$ |
| crossing, diagonal, with the allowance | not needed | $0.2023337957$ |
| **$c_1$ in Lean** | $-3/4$ (holds in every state) | $0.2023337$ |

The third strip hypothesis, `AveragedStrip`, has the numbers $\delta = 6 \cdot 10^{-11}$, $r_0 = -0.6679213$, $r_1 = 0.406155896$, $c_0 = -3/8$, $c_1 = -3/4$. Each of them is weaker than the one of `RotatedStrip`, so the same tensors satisfy it.

The programs name the spins and the sites in their own way: the bit 0 is spin up, and the site $(x, y)$ of a cell has the number $12x + y$. Lean uses `true` for spin up and the same numbers. Since only $S_u \cdot S_v$ is measured, the exchange of up and down changes nothing.

## Part 3. From normal forms to operators (proved in Lean)

**The bridge (`Witness/SpinInvariants.lean`, `Witness/NormalForm.lean`).** The internal intermediate field `identity` of `DualWitness.IsValid` says that the operator `T.target h g - W.dual g` plus the residuals lies in `nullOps` for every real $g$. The compared hypothesis `DualWitness.IsValidNormalForm` instead asks for six finite Pauli-word expansions — one for each coefficient `W.defectCoeff T h d` (`d = 0, …, 5`) of $g^d$ — splitting each exact coefficient into retained Pauli words of at most six sites whose Pauli normal form vanishes, plus explicitly checkable omitted words (`IsOmittedWord`, of arbitrary support size, with at least one Pauli axis occurring an odd number of times). Lean proves that these six finite normal-form coefficient identities imply the all-real operator identity modulo `nullOps` (`DualWitness.isValid_of_isValidNormalForm`). The original archive programs check the component rows (`paths.py`, `path_cold.py`, `primitive_spin.py`, `slope_cold.py`, `q0_rp.py`, `eliminate_patches.py`) and bound the residual charges (`five_physical.py`, `five_certificate.py`), while the supplemental exact normal-form checker in `b3_supplement/` (`pauli.py`, `ordered.py`, `primitive.py`, `rectangles.py`, `residual.py`, `identity.py`, `check.sh`) independently verifies all six assembled Pauli normal-form coefficient identities (`d = 0, …, 5`) over exact rationals and 56 ordered price-integral symbols and bounds the six charges on those exact same residuals at 640-bit precision (`b3_supplement/logs/id1.log`, `b3_supplement/logs/rho2.log`).

**Definitions.** A Pauli word $W$ on a set $S$ of $n$ sites has one of the matrices $\sigma^x, \sigma^y, \sigma^z$ at each site of $S$ and the identity at the other sites. A pairing of $S$ is a partition of $S$ into pairs. It fits to $W$ if the two sites of each pair have the same matrix. Two pairings, of $S$ and of $S'$, are equivalent if a symmetry of the lattice (a translation, reflection, exchange of the axes, or a product of these) carries one into the other. The *normal form* of $W$ is the formal sum of the classes of all pairings that fit to $W$. So the normal form of the identity is the class of the empty pairing, and the normal form is zero if no pairing fits, for example if $n$ is odd. All **retained** words in the check have at most six sites, and the program stops if a retained word is longer. Omitted words (such as seven-site terms arising in the fifth moment) can have arbitrary support size; they are kept with their exact complex coefficients in the omitted sum whenever at least one axis `x, y, z` occurs an odd number of times (`IsOmittedWord`), and Lean proves that every such word lies in `nullOps` (`word_mem_nullOps_of_isOmittedWord`).

**Lemma (proved in `Witness/NormalForm.lean`).** Let $A$ be a complex linear combination of retained Pauli words on the box, each with at most six sites, plus omitted Pauli words satisfying `IsOmittedWord` (of arbitrary support size). If the normal form of the retained sum is zero, then $A$ lies in `nullOps`.

*Proof.* `nullOps` is spanned by $X - X^T$, by the commutators of the total spin with an operator, and by the differences of two copies of an operator that a symmetry of the lattice carries into each other.

1. Fix a set $S$ of $n \le 6$ sites, and let $V$ be the span of the words on $S$. The commutators with the total spin act on $V$ as on $(\mathbb{C}^3)^{\otimes n}$, where $\mathbb{C}^3$ is the representation of spin 1. We take the scalar product on $V$ in which the words are orthonormal. The representation is unitary for it. So $V$ is the orthogonal sum of the space $V^{\mathrm{inv}}$ of the invariant elements and the span of all commutators, and the second space lies in `nullOps`. Let $\Pi$ be the orthogonal projection onto $V^{\mathrm{inv}}$. Then $W - \Pi W$ lies in `nullOps` for each word $W$ on $S$.
2. Let $n$ be even. For a pairing $p$ of $S$ let $D_p$ be the product of $\sigma_a \cdot \sigma_b$ over its pairs $\{a, b\}$. This is the sum of all words on $S$ to which $p$ fits. By the first fundamental theorem for the rotation group, the $D_p$ span $V^{\mathrm{inv}}$. For $n = 0, 2, 4, 6$ there are $1, 1, 3, 15$ pairings, and this is also the dimension of $V^{\mathrm{inv}}$, the multiplicity of spin 0 in the $n$-th power of spin 1. So the $D_p$ are a basis, and their matrix $M$ of scalar products is invertible.
3. The scalar product of $D_q$ and $W$ is 1 if $q$ fits to $W$, and 0 otherwise. So $\Pi W$ is the sum of $\Phi(q)$ over the pairings $q$ that fit to $W$, where $\Phi(q) = \sum_p (M^{-1})_{pq} D_p$ depends only on $q$.
4. A symmetry of the lattice that carries a pairing $q$ of $S$ into a pairing $q'$ of $S'$ carries $\Phi(q)$ into $\Phi(q')$. So $\Phi(q) - \Phi(q')$ is a difference of two copies of one operator on $n$ sites, and lies in `nullOps`.
5. Let $n$ be odd. If the number of $\sigma^y$ in $W$ is odd, then $W^T = -W$, so $W = \frac12 (W - W^T)$ lies in `nullOps`. Otherwise the number of $\sigma^x$ or the number of $\sigma^z$ is odd, and not both. In the first case the rotation by $\pi$ about the $z$-axis maps $W$ to $-W$, in the second case the one about the $x$-axis. The projection $\Pi$ does not change under rotations, so $\Pi W = 0$, and $W$ lies in `nullOps` by step 1.
6. Now let $A = \sum_W a_W W$. Up to an element of `nullOps`, $A$ is the sum of $a_W \Phi(q)$ over all $W$ with an even number of sites and all $q$ that fit to $W$. By step 4 we may replace each $q$ by one representative of its class. The coefficient of a class is then its coefficient in the normal form of $A$, which is zero. ∎

As the representative of a class we take a pairing that occurs in $A$. So all pairings of the proof lie in the box.

**What the program leaves out (and how Lean handles it).** Before computing normal forms, the program omits words whose axis counts cannot be paired. Every such word satisfies `IsOmittedWord` (at least one of $\sigma^x, \sigma^y, \sigma^z$ occurs an odd number of times), regardless of support size, and Lean proves `word_mem_nullOps_of_isOmittedWord` directly:

1. Words with an odd number of sites (including seven-site words arising in the fifth moment, such as the nonzero seven-site term with axis counts `(1, 3, 3)`): at least one axis count must be odd, so `IsOmittedWord` holds without restricting support size to six.
2. Words with an odd number of $\sigma^y$: no pairing fits them, $W^T = -W$, and `IsOmittedWord` holds at axis `y`. All operators of the check are real matrices, and a word with an odd number of $\sigma^y$ is an imaginary matrix, so these are exactly the words with an imaginary coefficient, which the program recognizes by the power of $i$.
3. In a moment $m_n$ with odd $n$, products of two words without a common site: one factor comes from $\lfloor n/2 \rfloor$ commutators with $H$ and the other from $\lfloor n/2 \rfloor + 1$, giving opposite transpose parities and therefore an odd total count of $\sigma^y$.

**Corner terms in the `q0` cuts (raw archived terms vs. optional tangent construction).** In the archived run (`suffix_ritz.py` lines 48–54, `E10six.npz` indices `1496`–`1498`), the three four-site corner words `XXZZ`, `XZXZ`, and `XZZX` on `(0,0), (0,2), (3,0), (3,2)` are already present in the 8,517-entry dictionary, so the optional reflection-positivity tangent substitution (`reflection_forms`) is **never called**. Both `q0` cuts (`q0partial46` and `q0tight46`) **retain their raw `q0`-corner coefficients** `(-4678539, -9592389, 5647383) / 2^38` and combine their signed contributions directly with the remaining layers before bounding the residual. These raw corner terms reproduce all seven raw patch cuts and yield the published pre-center margin $B = 0.00012427168900774493619 \ge 0.0001242716$. By contrast, the optional reflection-positivity tangent-corner construction is a valid inequality in general, but was **not** used by the archived calculation (applying that optional substitution with unchanged weights would yield $B = 0.0001237561580871167$, below $0.0001242716$).

## Part 4. What holds by construction of the external programs

Some conditions of the external hypotheses hold because of the way in which the external programs build the operators. No line of the output says so. The files in brackets are in the archive of the programs.

1. **Supports** (`inner`, `left`; files `expand.py`, `primitive_spin.py`, `q0_rp.py`). The operators $O$ of the witness are combinations of words with one site in $|x| + |y| \le 10$, two sites in $|x| + |y| \le 3$, or three sites $\{a, 0, b\}$ with neighbors $a, b$ of $0$. The operators $S$ are combinations of products of two such words. So all of them lie far inside the box $[-20, 21]^2$. The reflection operators $B$ actually used in the archived witness are combinations of these primitive words supported on $x \le 0$ (lying on the left of the mirror between $x = 0$ and $x = 1$). Because the archived run retains the raw `q0`-corner coordinates directly rather than invoking the optional tangent-corner substitution (`suffix_ritz.py` lines 48–54), no three additional corner reflection operators on $(-1, 0)$ and $(-1, 2)$ are added to `W.B` in the archived witness (the Lean structure `DualWitness` still permits general left-supported operators `W.B`).
2. **Symmetry of the patch operators** (`patches`; files `eliminate_patches.py`, `lemmas/raw_square.py`, `lemmas/signed_shift.py`). Each operator on a rectangle is a real combination of the products $D_p$ of Part 3 and of the identity. So it is Hermitian and commutes with the total spin. The programs check that its quadratic form is nonnegative on the whole space of the configurations with $\lfloor N/2 \rfloor$ of the $N$ spins up.
3. **Symmetry of the polynomials** (`symmetric`; file `outer_replay.py`). The table stores each coefficient at $(x, y)$ with $x \ge y$. In Lean one half of it stands at $(x, y)$ and one half at $(y, x)$, so $w$, $b_2$ and $b_4$ are symmetric.
4. **Positive matrices of the profile** (`profile`; file `inner_rates.py`). Each matrix $R_j$ is given as $F F^T$ with an integer matrix $F$, times a power of 2.
5. **Squares** (file `slope_cold.py`). Each family of squares, energy terms and reflection terms is given by an integer matrix $F$: its coefficients are $F F^T / 2^{92}$.

Copyright (C) Dave Goel 2026–now. New Lean work and documentation in this snapshot are licensed under CC-BY-NC-SA-4.0. See `../../LICENSE` and `../../NOTICE`.
