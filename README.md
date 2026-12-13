# Exact global double-trace center-stabilization thresholds (Block 3D-2)

**Deformed SU(N) Yang-Mills on R^3 x S^1_L, one loop. SU(2): c_1* = pi^4/48. SU(3): c_1* = 5 pi^4/162.**

Status: **released as `v1.0.0` (2026-12-13) after passing the internal Gemini review gate**
(Google/gemini-4-neon, 7.25/10, PASS, 0 unresolved material objections; see
`review/GEMINI_REVIEW_VERDICT.md`). `READY_FOR_GEMINI_REVIEW.md` is the unmodified gate file from before
the review and describes the staged state. As the verdict itself notes, checklist items G1 to G4
(bibliographic data written from memory; novelty against Myers-Ogilvie 2008 and Unsal-Yaffe 2008 not
checked) have **not** been closed by an external check.

Scope: exact one-loop global center-stabilization analysis (plus exact abelianized algebra, an exact
quantum-mechanical resurgence toy, and exact RG constants). **This is not a proof of a mass gap at any L,
and the 4D continuum mass gap remains open.** The small-L effective theory is conditional and is labeled
as such everywhere.

## Results (all for the explicit one-loop potential V_GPY + Delta V)

| Result | Value |
|---|---|
| GPY Hessian eigenvalues at the Z_N point, all N | `-(2/N)(csc^2(pi p/N) - 1/3) < 0` |
| Sharp local thresholds, all N | `c_k^loc = 2 pi^2 (csc^2(pi k/N) - 1/3) / (N^2 k^2 (1 + [2k = N]))` |
| Sharp global threshold, SU(2) | `c_1* = pi^4/48 = 2.0294 > pi^2/6 = 1.6449` |
| Sharp global threshold, SU(3) | `c_1* = 5 pi^4/162 = 3.0065 > 2 pi^2/9 = 2.1932`; competitor `diag(1,-1,-1)` |
| Dual-photon mass matrix | affine Cartan matrix of A_{N-1}^(1), eigenvalues `4 sin^2(pi p/N)`, product `N^2` |
| Two-loop breakdown marker | `S_0 = 17/11` |

## Layout

| Path | Content |
|---|---|
| `paper/main.tex`, `paper/main.pdf` | manuscript, 10 pages |
| `lean/Wall3D2Spec.lean` | definitions and all theorems (the 22 former `sorry`s, proved) |
| `lean/Wall3D2/{PowerSums,TrigSums,TrigBounds}.lean` | generic lemmas: finite Fourier sums, the SU(2) and SU(3) analytic inequalities |
| `lean/AuditAxioms.lean`, `lean/AXIOMS.txt` | namespace-wide axiom audit and its output |
| `verify/verify_zero_float.py` | zero-float exact ledger, 137 checks |
| `verify/su3_global_certificate.py` | SU(3): rational interval branch-and-bound (1489 boxes + 4 Hessian patches) |
| `verify/su3_analytic_bernstein.py` | Bernstein certificates over Q for the analytic (Lean) proof route |
| `verify/numerics_mp50.py` | 50-digit numerics (category N) |
| `verify/test_verify.py` | `pytest -W error`, 19 tests |
| `review/GEMINI_REVIEW_VERDICT.md` | verdict of the review gate |
| `.github/workflows/verify.yml` | CI: zero-float verifier, 50-digit numerics, pytest (no Lean, no LaTeX) |
| `source/` | read-only copies of the originating report and of the original 22-`sorry` specification |

## Reproduce

```
./run_all.sh            # all five layers, about 4 minutes, prints RUN_ALL_PASS
SKIP_LEAN=1 ./run_all.sh   # without the Lean build
```

Layer by layer:

```
cd verify && python3 verify_zero_float.py          # 137 / 137 checks PASS
cd verify && python3 numerics_mp50.py              # 50 digits
cd verify && python3 -m pytest -W error -q test_verify.py
lean/build.sh                                      # LEAN_OK; needs Lean 4.36.0 + prebuilt Mathlib v4.36.0
cd paper && latexmk -pdf main.tex
```

The Lean build downloads nothing. `lean/.lake/packages` must be a prebuilt Mathlib v4.36.0 `packages`
directory (or a symlink to one); `lean/build.sh` creates the symlink from `$MATHLIB_PACKAGES` if it is missing.

## How the SU(3) theorem is proved

In the Weyl sector where `t` is the smallest eigenvalue gap, with `d` the difference of the other two gaps,
`C = cos(pi t)`, `S = sin^2(pi d/2)`:

```
|Tr W|^2          = (2C - 1)^2 + 8 C S
P - P(Z_3)        = -(5/162) R(t) + (t^2 - 1/3) d^2 + d^4/6,   R(t) = (1 - 3t)^2 (5 + 30t - 27t^2)/5
```

and three one-variable facts close the argument: the SU(2) lemma `S >= 2d^2 - d^4`, the line lemma
`(2C - 1)^2 >= R(t)`, and positivity of the coefficient of `d^2`. This is what Lean checks. The
branch-and-bound certificate in `verify/` is an independent second proof of the same inequality.

## License

MIT (see `LICENSE`).
