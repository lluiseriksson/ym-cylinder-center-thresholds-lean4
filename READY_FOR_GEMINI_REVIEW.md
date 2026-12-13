# READY FOR GEMINI REVIEW: 3D-2 GLOBAL CENTER-STABILIZATION THRESHOLDS

**Title:** Exact Global Double-Trace Center-Stabilization Thresholds for Deformed SU(N) Yang-Mills on R^3 x S^1_L
**Headline:** SU(2): `c_1* = pi^4/48`. SU(3): `c_1* = 5 pi^4/162`. Both strictly above the Hessian thresholds `pi^2/6`, `2 pi^2/9`.
**Status:** STAGED and HELD at the Rule #10 Gemini review gate. Nothing was pushed to GitHub, nothing was deposited on airr.science, `airr-publish` was not run.
**Workdir:** `/srv/work/msi/paper-3d2-center-thresholds/`
**Source (read-only, unmodified):** `/srv/work/msi/ym-wall3d-unsal-adiabatic/`
**Node / date:** msi, 2026-12-13
**Scope tag:** `ONE-LOOP / WEAK-COUPLING / R^3 x S^1_L`. Exact statements about the explicit one-loop holonomy potential, plus exact algebra. **Not a proof of a mass gap at any L. The 4D continuum mass gap remains open and no quantitative continuum bound is moved.**
**Local result:** `./run_all.sh` prints `RUN_ALL_PASS` (log: `logs/run_all.log`, 3 min 54 s).

## Layer summary

| Layer | Artifact | Result |
|---|---|---|
| (a) exact | `verify/verify_zero_float.py` + `su3_global_certificate.py` + `su3_analytic_bernstein.py` | **137 / 137 checks PASS** (111 carried over, 26 new); AST audit of all three files: no float literal, no `float()`, no numeric library import |
| (b) 50-digit | `verify/numerics_mp50.py` (mpmath, `mp.dps = 50`) | sections N1 to N7 run; residuals at the 1e-50 level; N7 is new (analytic route) |
| (c) tests | `verify/test_verify.py` under `pytest -W error` | **19 passed** (12 carried over, 7 new) |
| (d) Lean | `lean/Wall3D2Spec.lean` + `lean/Wall3D2/*.lean`, Lean 4.36.0 + Mathlib v4.36.0 | **0 sorry, 0 custom axioms, 0 native_decide, 0 warnings.** 82 named theorems (46 in the spec file, 36 helper lemmas). `AuditAxioms.lean`: 215 declarations in `YM.Wall3D2`, every axiom closure within `[propext, Classical.choice, Quot.sound]`; 31 headline theorems listed in `lean/AXIOMS.txt` |
| (e) paper | `paper/main.tex`, `paper/main.pdf` | 10 pages, 0 LaTeX warnings, 0 overfull or underfull boxes, no `--`, en or em dashes in the source |

Mathlib was reused from the prebuilt `SpineR9/.lake/packages` through the symlink `lean/.lake/packages`; zero download. A clean build of this development takes about one minute (`logs/lean_build.log`).

## Results

All statements concern `V_GPY = -(2/(pi^2 L^4)) sum_n |Tr W^n|^2/n^4` and `Delta V = (1/(pi^2 L^4)) sum_k c_k |Tr W^k|^2`.

* **Thm 3.1** Bernoulli form `V_GPY = (pi^2/L^4) P`, `P = (2/3) sum_ij B4({x_i - x_j})`; `P(center) = -N^2/45`, `P(Z_N) = -1/(45 N^2)`.
* **Lemma 3.2** `sum_{k<N} B2(k/N) z^k = -2z/(N (z-1)^2)` for a nontrivial N-th root of unity.
* **Thm 3.3** all N: GPY Hessian eigenvalues at the Z_N point `-(2/N)(csc^2(pi p/N) - 1/3) < 0`; double-trace Hessian eigenvalues `N k^2 #{+-k = p mod N}`; `sum csc^2(pi p/N) = (N^2 - 1)/3`.
* **Cor 3.4** sharp local thresholds for all N; `1/6`, `2/9`, `(5/24, 1/96)`, `(11/54, 1/72, 1/486)` in units of `pi^2` for N = 2, 3, 4, 6.
* **Thm 4.2** SU(2): Z_2 point is the unique global minimum iff `c_1 > pi^4/48`. Key lemma 4.1: `sin^2(pi s) >= 16 s^2 (1/2 - s^2)` on `[0, 1/2]`.
* **Thm 5.1** SU(3): Z_3 point is the unique global minimum iff `c_1 > 5 pi^4/162`. Competitor: split holonomy `diag(1,-1,-1)`. Proof: sector decomposition (Lemma 5.2), line lemma (5.3), bracket lemma (5.4).
* **Prop 6.1** `|Tr W|^2 = chi_adj(W) + 1`; naive continuum limit of the mixed plaquette action, `beta_eff = beta_F + 2 beta_A`.
* **Thm 7.1** cycle Laplacian = affine Cartan matrix: eigenvalues `4 sin^2(pi p/N)`, product `N^2`, monopole fractions `1/N`, spectra for N = 3, 4, 6.
* **Conditional statement 7.3** mass gap and string tension at small L, **conditional** on Hypothesis 7.2 (existence of the continuum theory and reduction to a Debye-screened Coulomb gas). Not proved.
* **Prop 8.1** `b_0/N = 11/3`, `b_1/(2 N b_0) = 17/11`; the two-loop map is stationary exactly at `S_0 = 17/11`.
* **Open problem 9.1** no gap closure along L. Stated, not approached.

## Theorem to artifact map

| Statement | Paper | Lean | Exact check | 50-digit |
|---|---|---|---|---|
| Bernoulli form, values | Thm 3.1 | `cos_series_B4`, `Pgpy_center`, `Pgpy_zn`, `B4_deriv2`, `B4_eq_sq`, `B4_symm` | Bernoulli block, N <= 12 | N1 |
| Finite Fourier identity | Lemma 3.2 | `Aux.sum_B2_root`, `Aux.exp_sub_one_sq`, `Aux.sum_B2_cos` | rational Fourier basis N = 2, 3, 4, 6 | N2 |
| Hessian spectrum | Thm 3.3 | `hessGPY_eigen`, `hessGPY_neg_def`, `hessDT_eigen`, `sum_csc_sq` | eigenvector and trace checks, N <= 16 | N2 |
| Local thresholds | Cor 3.4 | `local_threshold`, `gammaLoc_su2`, `gammaLoc_su3` | threshold table | N3 |
| SU(2) lemma and theorem | Lemma 4.1, Thm 4.2 | `sin_sq_lower`, `su2_global_threshold`, `su2_local_lt_global` | `su2_global_certificate` (7 lines) and 6 Bernstein lines of the Lean route | N7 |
| SU(3) decomposition and lemmas | Lemmas 5.2 to 5.4 | `Aux.Dgap_decomp`, `Aux.Pgap_decomp`, `Aux.su3_line`, `Aux.su3_bracket`, `Aux.cos_chord_third`, `Aux.cos_chord_quarter_third` | `su3_analytic_bernstein.py` | N7 |
| SU(3) theorem | Thm 5.1 | `su3_certificate`, `su3_split_value`, `su3_global_threshold`, `su3_local_lt_global`, `Aux.gap_D_zero` | `su3_global_certificate.certify` (1489 boxes) | N4 |
| Adjoint identities | Prop 6.1 | `abs_tr_sq_eq_adj`, `mixed_action_quadratic` | Laurent identity N <= 6 | |
| Affine Cartan spectrum | Thm 7.1 | `cycleLap_eigen`, `prod_mass_sq`, `monopole_fractions`, `massSq_su3`, `massSq_su4`, `massSq_su6` | dual-photon block N <= 8 | |
| Conditional gap | Cond. 7.3 | `DebyeScreening` (definition only) | none | none |
| Resurgence toy | Sec 7.3 | not formalised | exact series to order 30 | N5 |
| RG constants, marker | Prop 8.1 | `rg_exponent`, `rg_two_loop_exponent`, `twoLoopMap_hasDerivAt`, `twoLoop_breakdown`, `twoLoop_deriv_neg` | `rg_constants` | N6 |
| Open problem | Open 9.1 | `NoGapClosureAlongL` (a `def : Prop`, never an axiom) | | |

## What is and is not machine-checked (read this before judging the Lean count)

* All 22 `sorry`s of the source specification are proved. The theorem statements and definitions of the original file occur **verbatim** in `lean/Wall3D2Spec.lean`; this is enforced by `test_original_statements_are_preserved_verbatim` against `source/lean/Wall3D2Spec.original_22_sorry.lean`. No hypothesis was strengthened and no conclusion weakened.
* The audit command in `AuditAxioms.lean` iterates over every declaration of the namespace and fails the build on any non-standard axiom. It was tested negatively: a planted `sorry` in `PowerSums.lean` made the build fail with `sorryAx` reported for the dependent theorems, and was then removed.
* **The Lean matrices are definitions.** `hessGPY` and `hessDT` are explicit matrices. Lean proves their spectra. Lean does **not** prove that they are the second derivatives of `Pgpy` and of `|Tr W^k|^2`; that identification is the two-line computation in the proof of Thm 3.3 and in Section 2 of the source report. Likewise `V2`, `D3`, `P3` are the reduced one-loop potentials written out by hand; the reduction from `Pgpy` on the alcove is checked exactly in Python (51 rational points for SU(2), product grids for SU(3)), not in Lean.
* Not formalised: the one-loop path-integral computation of GPY, monopole-instantons, the Coulomb gas, any QFT statement, the resurgence toy, the general-N remarks.
* Several of the 82 theorems are small (closed-form values, `ring` identities). The count is not a measure of depth.

## Deviations from the mission brief (deliberate, for honesty)

1. **"Exact global Bernstein-polynomial certificates" in Lean.** The Lean proofs of the two global thresholds are **analytic**, not a replay of a Bernstein or box certificate. For SU(3) I found a reduction (Weyl sector with the smallest gap singled out) that turns the two-variable inequality with four degenerate zeros into three one-variable facts; Lean discharges the resulting polynomial inequalities with `nlinarith` and explicit hints. The Bernstein certificates exist in the exact Python layer: `su3_analytic_bernstein.py` re-proves each polynomial inequality of the Lean route by Bernstein coefficients over Q, and the source's SU(2) Bernstein certificate and SU(3) interval branch-and-bound are kept as independent second proofs. So "Bernstein certificate" is accurate for layer (a), and should not be read as describing layer (d).
2. **The 1489-box certificate is not replayed in the Lean kernel.** It is not needed for the theorem any more. It remains a zero-float Python proof and additionally establishes that the zero set at the threshold is exactly four points, which Lean does not state.
3. **Lean additions beyond the specification:** `su3_local_lt_global`, `massSq_su3/4/6`, `twoLoopMap`, `twoLoopMap_hasDerivAt`, `twoLoop_breakdown`, `twoLoop_deriv_neg`, plus helper lemmas. The brief's "2-loop breakdown S_0 = 17/11" is covered by the last three; the source specification only had the exponent identities.
4. **Lake module header.** `lean/Wall3D2/PowerSums.lean` starts with `module` / `public import Mathlib` / `@[expose] public section`. This is only there to silence Lake's advisory about importing Mathlib from a non-module file, so that the build log has zero warnings. The other files import it normally.
5. **Resurgence.** The paper contains only the exact periodic quantum-mechanics toy (carried over from the source). There is no resurgence result for gauge theory here and the paper says so.
6. **Counts.** 137 exact checks (brief: "111+"), 19 tests, 82 Lean theorems.
7. **Source edits in the copies.** File and module names were changed (`verify_3d2_exact` to `verify_zero_float`, and so on), docstring references updated, new checks appended to the ledger, N7 appended to the numerics. No carried-over check was altered or removed. The source workspace was not modified.

## Gate checklist for the reviewer

* **G1 References.** All bibliographic data were written from memory. Please verify every entry: Gross-Pisarski-Yaffe (RMP 53, 1981, 43), Weiss (PRD 24, 1981, 475), Unsal-Yaffe (PRD 78, 2008, 065035), Shifman-Unsal (PRD 78, 2008, 065004), Myers-Ogilvie (PRD 77, 2008, 125030), Dunne-Unsal (JHEP 11 (2012) 170), Argyres-Unsal (JHEP 08 (2012) 063), Gopfert-Mack (CMP 82, 1982, 545), Brydges-Federbush (CMP 73, 1980, 197), Polyakov (NPB 120, 1977, 429), Lee-Yi (PRD 56, 1997, 3711), Kraan-van Baal (NPB 533, 1998, 627), Bogomolny (PLB 91, 1980, 431), Zinn-Justin (NPB 192, 1981, 125), Lee-Yang (Phys. Rev. 87, 1952, 410), Stroock-Zegarlinski (CMP 149, 1992, 175), Bonati-Cardinali-D'Elia (PRD 98, 2018, 054508), Jaffe-Witten (Clay).
* **G2 Novelty.** Not established. Check whether `pi^4/48`, `5 pi^4/162`, or the statement "global threshold strictly above the Hessian threshold" appear in Myers-Ogilvie 2008, Unsal-Yaffe 2008, Ogilvie's reviews, or the trace-deformed lattice literature. Check whether the general-N Hessian spectrum is already published. The paper flags this as unverified.
* **G3 Normalisation dictionary.** The paper states `c_k = 2 a_k` only conditionally ("if the deformation is written as ..."). Confirm the Unsal-Yaffe normalisation of `a_k` before any comparison with their stated ranges.
* **G4 Myers-Ogilvie identification.** The claim that the split holonomy `diag(1,-1,-1)` is their phase with real negative trace is flagged as unchecked. Verify or delete.
* **G5 Audit the SU(3) analytic proof by hand** (Lemmas 5.2 to 5.4, half a page). Independent of Lean it is checked by Bernstein certificates and by the branch-and-bound; a human read is still worthwhile because it is the main new argument. Sanity numbers: bracket minimum `0.0247` at `(t, d) = (1/3, 0)`; line-lemma piece 1 has margin `0.146` at `t = 1/4`.
* **G6 Definitions versus derivations.** Decide whether it is acceptable that `hessGPY`, `hessDT`, `V2`, `D3`, `P3` are hand-written definitions in Lean (see above), or whether the derivative computation should be formalised before deposit.
* **G7 Conditional statement 7.3 and Hypothesis 7.2.** Confirm the wording does not overclaim. In particular check the description of what Gopfert-Mack and Brydges-Federbush prove, and the remark that the small-L gap vanishes in units of Lambda as L goes to 0.
* **G8 Section 8.** The marker `S_0 = 17/11` is scheme dependent in meaning (two-loop truncation, a particular definition of Lambda). The exact statement is only about the function `h`. Confirm the paper is clear enough about this.
* **G9 General N.** Remark 5.6 gives only lower bounds for N = 4, 5, 6 and mentions non-certified numerics without quoting them. Consider whether to keep it.
* **G10 Rerun.** `./run_all.sh` (needs Lean 4.36.0 and the prebuilt Mathlib; `SKIP_LEAN=1` otherwise).

## Honest calibre note

Self-assessed calibre: **about 6.5/10**. Strengths: two clean closed-form thresholds with sharpness on both sides; the local-versus-global gap is a concrete, checkable correction to the usual Hessian criterion; the SU(3) proof is short and human-readable; every exact claim is machine checked with a verbatim-statement test and a namespace-wide axiom audit. Weaknesses: everything is one-loop and about an explicit finite-dimensional function; novelty against Myers-Ogilvie is unverified; N >= 4 is open; Sections 7 to 9 contain no new theorem beyond elementary algebra; the paper does not touch the continuum problem and says so.

## Integrity

`SHA256SUMS` lists every deliverable (verify with `sha256sum -c SHA256SUMS`). Key files:

| File | SHA-256 |
|---|---|
| `paper/main.pdf` | `51729afdaa245b2522c004a1a3f1c81a562c674fe551cd20cce711c9eff8cfc2` |
| `paper/main.tex` | `d267c4ffc6d822217deea6820f8caad008f7e77012671d1ba7412b2da563ef9b` |
| `lean/Wall3D2Spec.lean` | `aa074677da4927598135bb2eb433bcb6c4c8dfb9d93ce602f0d43ab2c170d8a2` |
| `lean/Wall3D2/PowerSums.lean` | `4b1c108bb756bfad085e68c61b621ae9295f93b49b933aa44c8a8c0cbf196a83` |
| `lean/Wall3D2/TrigSums.lean` | `e74774aee7cde41a799b05fc9b87883350d3e82ac2f61988b6947a806d9ac4fd` |
| `lean/Wall3D2/TrigBounds.lean` | `2efa6e2d122a730aeeecd15bf0328953ddf2e07d7d974181690abf53a53001fb` |
| `lean/AuditAxioms.lean` | `13c9f3f5c45feb76f28cce983aa18d5098c4f9849e8a209fa51e890a2c26ff18` |
| `lean/AXIOMS.txt` | `7a7bc25d6b0915a4be137fb4b0a8491b09cdb811b5873eaf8daf1ca3554f5648` |
| `verify/verify_zero_float.py` | `91ba78c3217d2740210b287925154ac5e37acf2a6f49485ff8572876e23276de` |
| `verify/su3_global_certificate.py` | `a5e57022ceee0aaedddd75965b73ddedf512cac4fdc5a2eec23c90b0514e33e8` |
| `verify/su3_analytic_bernstein.py` | `8445ff04bc13cf8ab825ea6561196f2279c40d1854dc229b416f977c456aa36c` |
| `verify/numerics_mp50.py` | `663d63457efc242d8c2ca161169a594b80017dfe6f4729625cf21f34ce6b6bff` |
| `verify/test_verify.py` | `6d751850ebedf20490b77e673ef344d533f1b1566f3c63aee0172b8473e75e1f` |
| `run_all.sh` | `5c6e2b5e74d14bec874da391a4bc8944b8c300a7b1771dc3813dfdf1f546febe` |

Not listed in `SHA256SUMS`: the harness files `PROMPT.md`, `run.sh`, `job.log`, the Lean build directory `lean/.lake/` (a symlink to the shared prebuilt Mathlib plus local build products), and LaTeX auxiliary files.

Rerunning `./run_all.sh` rebuilds `paper/main.pdf` (new embedded timestamp, so its hash changes), rewrites `lean/AXIOMS.txt` (content identical) and leaves LaTeX auxiliary files in `paper/`. `SHA256SUMS` describes the staged state.
