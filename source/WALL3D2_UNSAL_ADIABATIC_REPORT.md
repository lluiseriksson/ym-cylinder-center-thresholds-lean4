# WALL 3D-2: Ünsal–Yaffe / Ünsal–Dunne deformed Yang–Mills on ℝ³ × S¹_L

**Center stabilization thresholds, the monopole/bion gap, and where the L → ∞ obstruction sits**

*Status: STAGED ONLY. Not pushed to airr.science. Waiting on Rule #10 Gemini Gate.*
*Node: msi · worker `ym-wall3d-unsal-adiabatic` · 2026-12-13 · Wall tag: **3D-2** (Wall 3, third line)*

---

## 0. Bottom line (Honesty Gate, §1 of the map)

| # | Claim | Category | Moves the 4D continuum gap? |
|---|---|---|---|
| T1a | Exact one-loop GPY potential in Bernoulli form, exact Hessian spectrum at the Z_N point for **all N** | (i) rigorous, exact-Q verified | No (one-loop, weak coupling) |
| T1b | **Sharp local** double-trace thresholds c_k^loc for all N, rational for N = 2, 3, 4, 6 | (i) | No |
| T1c | **Sharp global** threshold for **SU(2): c₁* = π⁴/48**, which is strictly above the local π²/6 | (i), rigorous Bernstein certificate over Q | No |
| T1d | **Sharp global** threshold for **SU(3): c₁* = 5π⁴/162**, strictly above the local 2π²/9. The competitor is the "skewed" holonomy diag(1,−1,−1) | (i), rigorous rational-interval branch-and-bound certificate | No |
| T1e | Bridge to Block 3B: the double trace is a **negative adjoint Polyakov-LINE** coupling. The β_A < 0 **plaquette** term is **not** that coupling (falsified at tree level and at leading strong coupling) | (i) for the algebra | No (negative bridge result) |
| T2 | Affine root system, monopole fractions 1/N, dual-photon mass matrix = affine Cartan matrix, masses ∝ 2 sin(πp/N), magnetic and neutral bion charges | (i) algebra | No |
| T2′ | Mass gap and string tension at small L | **CONDITIONAL**: rigorous only *for the effective 3D Coulomb gas* (Brydges–Federbush / Göpfert–Mack type). The reduction from 4D YM is not rigorous | No |
| T2″ | Resurgence: exact perturbative series of the periodic-potential QM toy. Borel singularity at 2S_I (the I–Ī "neutral bion" action) | (i) coefficients, (ii) large-order fit | No (QM toy, not gauge theory) |
| T3 | Breakdown scale. Exact 1- and 2-loop fugacity exponents (11/3, 17/11). The 2-loop map L ↦ S₀ cannot be inverted below **S₀ = 17/11** (N·L·Λ ≈ 3.836). Precise list of the open conditions | (i) constants, (ii) numbers, (iii) obstruction | **No. This is where the problem lives.** |

**What this block establishes.** At one loop, the Z_N-symmetric holonomy is the unique strict global minimum of V_GPY + ΔV exactly when c₁ > π⁴/48 for SU(2), and exactly when c₁ > 5π⁴/162 for SU(3). Both thresholds are sharp and proved by computer-assisted proofs in exact rational arithmetic. Neither of them is the naive Hessian threshold. In between there is a metastability window, i.e. a first-order transition.

**What it does not establish.** Nothing here proves a mass gap for 4D YM on ℝ³ × S¹_L at any L. Even the small-L gap rests on an effective-theory reduction that is not rigorous: constructing YM on ℝ³ × S¹_L has the same UV problem as on ℝ⁴ (Wall 1). Adiabatic continuity to ℝ⁴ is **open**. §5 pins down exactly which estimate is missing. Completion against the 4D gap is unchanged.

Deliverables:
- `verify_3d2_exact.py`: zero-float ledger, **111/111 PASS** (`verify_3d2_exact.log`).
- `su3_global_certificate.py`: the SU(3) global proof, zero-float.
- `test_verify_3d2.py`: `pytest -W error`, 12 tests.
- `numerics_3d2_mp50.py`: category (ii), mp.dps = 50 (`numerics_3d2_mp50.log`).
- `lean/Wall3D2Spec.lean`: typechecks against Mathlib, 0 errors, 22 `sorry`s.
- `LEAN4_SPEC_3D2_FOR_PCMAIN.md`.

---

## 1. Setup and conventions

- Holonomy Ω = diag(e^{2πi x_j}), j = 0..N−1, Σx_j ∈ ℤ. Eigen-angles are θ_j = 2πx_j.
- All Hessians are taken with respect to θ, restricted to the traceless subspace Σδθ_j = 0, and multiplied by L⁴.
- The Z_N point is x_j = j/N − (N−1)/(2N). It is the **unique** conjugacy class with Tr Ωᵏ = 0 for 1 ≤ k ≤ N−1. Proof: for SU(N) the elementary symmetric functions satisfy e_{N−k} = conj(e_k). So e_1..e_{⌊N/2⌋} = 0 forces e_1..e_{N−1} = 0, and the eigenvalues are then the roots of λᴺ = (−1)^{N−1}. Consequently the zero set of Σ_{k ≤ ⌊N/2⌋} |TrΩᵏ|² is exactly that one point.
- Normalizations, exactly as in the mission:
  - V_GPY = −(2/(π²L⁴)) Σ_{n≥1} |TrΩⁿ|²/n⁴. This differs from the adjoint-representation form, which uses |TrΩⁿ|² − 1, by a constant.
  - ΔV = (1/(π²L⁴)) Σ_{k=1}^{⌊N/2⌋} c_k |TrΩᵏ|².
  - Write **c_k = π²γ_k** for local questions and **c_k = π⁴η_k** for global ones. If you use the Ünsal–Yaffe convention (2/(π²L⁴)) a_k|TrΩᵏ|², then c_k = 2a_k.

---

## 2. Theorem 1: GPY potential, the double-trace threshold, and the 3B bridge

### 2.1 Bernoulli form (rigorous)

Σ_{n≥1} cos(2πnx)/n⁴ = −(π⁴/3) B₄({x}), with B₄(x) = x⁴ − 2x³ + x² − 1/30. Hence

  **V_GPY = (π²/L⁴) · P(x),  P(x) = (2/3) Σ_{i,j} B₄({x_i − x_j}).**

*Correction to the mission text.* x²(1−x)² equals B₄(x) + 1/30, not B₄. The difference is an additive constant, so all Hessians and thresholds are unaffected (exact check). B₄ extended periodically is C² but not C³, since B₄‴ jumps at integers. That is enough for every Hessian statement here.

Exact values, checked for N = 2..12:
- P(centre) = −N²/45, i.e. V = −π²N²/(45L⁴), the free Stefan–Boltzmann value.
- P(Z_N) = −1/(45N²), via Raabe: Σ_k B₄(k/N) = N⁻³B₄(0).

### 2.2 Hessian spectrum at the Z_N point, all N (rigorous)

The Hessian is L⁴·Hess V_GPY = 4·Lap[w_ab = B₂({x_a − x_b})], where B₄″ = 12B₂. This is a rational circulant graph Laplacian. Diagonalizing it on Fourier modes p = 1..N−1:

  **h_p^GPY = −(2/N) (csc²(πp/N) − 1/3) < 0** for every p.

So the Z_N point is a strict local **maximum** of V_GPY: deconfinement at one loop, as expected.

The Hessian of |TrΩᵏ|² is 2k²(C_k − N[N|k]·I). On mode p, for N ∤ k, its eigenvalue is N k² · #{±k ≡ p mod N}.

Exact checks:
- For N = 2, 3, 4, 6 the Fourier modes have rational bases. They are verified to be exact eigenvectors of both Hessians, and to span ℝᴺ.
- For general N ≤ 16 the exact trace identities hold:
  - Tr = −2(N−1)/3, using Σcsc² = (N²−1)/3.
  - Tr H² matches the closed form, using Σcsc⁴ = (N²−1)(N²+11)/45.
- 50-digit numerics for N = 2..9 agree to about 1e−50, both against the matrix spectrum and against the raw n-series (`numerics_3d2_mp50.log`, N2).

### 2.3 Sharp LOCAL threshold, all N (rigorous)

The mode-p eigenvalue of the total Hessian, with k = min(p, N−p), is N k² (1 + [2k = N]) γ_k + h_k^GPY. It is positive if and only if

  **γ_k > γ_k^loc = 2 (csc²(πk/N) − 1/3) / (N² k² (1 + [2k=N])),**  c_k^loc = π² γ_k^loc.

| N | γ_k^loc (exact) | c_k^loc (decimal) |
|---|---|---|
| 2 | 1/6 | 1.6449340668 |
| 3 | 2/9 | 2.1932454225 |
| 4 | 5/24, 1/96 | 2.0561675836, 0.1028083792 |
| 6 | 11/54, 1/72, 1/486 | 2.0104749706, 0.1370778389, 0.0203078280 |

For N = 5, 7, 8 the values are algebraic and given in N3 of the log. For N = 2, 3, 4, 6 the full exact Hessian matrices at γ_k^loc + 10⁻³ are verified positive definite on the traceless subspace.

### 2.4 Sharp GLOBAL threshold: SU(2), c₁* = π⁴/48 (rigorous)

Write s = 1/2 − θ/π. Then exactly:

- P(x₀) − P(s) = (4/3) s²(1/2 − s²), verified at 51 rational points as a polynomial identity.
- |TrΩ|² = 4 sin²(πs).

So global stability is equivalent to η > sup_{0<s≤1/2} s²(1/2 − s²) / (3 sin²(πs)).

**Lemma (proved over Q):** sin²(πs) ≥ 16 s²(1/2 − s²) on [0, 1/2]. Equality holds only at s = 0 and s = 1/2. The certificate (`su2_global_certificate`) works in two pieces:
- On (0, 2/5]: sin y ≥ S₇(y) (Taylor to y⁷), which is increasing there, so it can be evaluated at π > 3.141592.
- On r = 1/2 − s ∈ (0, 1/10]: cos y ≥ C₆(y), which is decreasing, so it can be evaluated at π < 3.141593. After exact division by r², the leading coefficient is 16 − π² > 0.
- In both pieces positivity is shown by Bernstein coefficients with bisection, all in Q.

The supremum is therefore attained at the **centre element** (s = 1/2), with value 1/48.

**Theorem 1-SU(2).** The Z₂ point is the unique strict global minimum of V_GPY + ΔV **iff c₁ > π⁴/48 = 2.02935606320838410909…**

The local threshold π²/6 = 1.6449… is strictly smaller, since π² > 8. For **π²/6 < c₁ < π⁴/48** the confining point is only metastable: the deconfined centre is lower. That is a one-loop first-order transition at c₁ = π⁴/48.

### 2.5 Sharp GLOBAL threshold: SU(3), c₁* = 5π⁴/162 (rigorous, computer-assisted)

Parametrize the Weyl alcove by T = {(a, b): a, b ≥ 0, a + b ≤ 1}, with gaps (a, b, 1−a−b). On T, P is a **single polynomial**, so

  F(a, b) = η|TrΩ|² + P − P(x₀)

is C^∞ on T.

**Exact competitor (rigorous lower bound).** Take the "skewed" holonomy diag(1, −1, −1), with Tr = −1. There (P(x₀) − P)/|TrΩ|² = **5/162**. At the centre element the same ratio is 16/729, which is smaller.

**Certificate (rigorous upper bound)** (`su3_global_certificate.py`, zero-float):
- π is enclosed by a Machin series to about 1e−24.
- Trig functions use rational Taylor forms with Lagrange remainders.
- All rounding is outward to dyadics of size 2⁻⁸⁰.
- Zeros: F = 0 and ∇F = 0 hold *exactly* at the Z₃ point and at the three split points (exact values).
- Around each zero, the interval Hessian over a box of half-width 1/1024 is positive definite. This gives F > 0 on (T ∩ box) minus the zero itself.
- Everywhere else, branch-and-bound uses mean-value and second-order Taylor forms. **1489 boxes, all certified F > 0.**

**Theorem 1-SU(3).** With ΔV = (c₁/(π²L⁴))|TrΩ|², the Z₃ point is the unique strict global minimum **iff c₁ > 5π⁴/162 = 3.00645342697538386532…**

For c₁ < 5π⁴/162 the skewed phase diag(1, −1, −1) and its Z₃ images are strictly lower. The local threshold is 2π²/9 = 2.193…, so the metastability window is (2π²/9, 5π⁴/162). The 50-digit sweep over the alcove (N4 in the log) puts the supremum at the split points, equal to 5/162 to all 50 digits.

The skewed phase with negative Tr P appears consistent with the phase seen in Myers–Ogilvie, PRD 77 (2008) 125030. This identification has not been checked in detail.

### 2.6 General N, global (partial)

- **Rigorous:** with equal c_k = c, a global threshold c_N* < ∞ exists. Reason: the numerator is ≤ C|δθ|² near Ω₀ because Ω₀ is critical and V is C²; the denominator is ≥ c′|δθ|² because its Hessian eigenvalues are ≥ N; and away from Ω₀ compactness applies. Also c_N* ≥ the rational competitor maxima:
  - N = 4: 1/48 (on the ¼ℤ grid)
  - N = 5: 3281/168000
  - N = 6: 107/6480
- **Preliminary numerics, not 50-digit:** η_N* ≈ 0.02122 (N = 4), 0.02333 (N = 5), 0.020577 (N = 6). The global threshold is again ≥ the local one. For N ≥ 4 the true object is a region in (c₁, …, c_{⌊N/2⌋}) space, not a single number. Mapping it is left open.

### 2.7 Bridge to Block 3B (β_A < 0): honest algebra

1. **Identity:** |TrΩᵏ|² = χ_adj(Ωᵏ) + 1, verified as a Laurent polynomial for N ≤ 6. So the double-trace deformation **is exactly a negative-coefficient adjoint Polyakov-line coupling**: S ⊃ −h_A Σ_x χ_adj(P_x) with h_A = −c < 0. In this sense center stabilization is "negative adjoint". Note that χ_adj(Ω₀) = −1, its minimum possible value.
2. **The β_A < 0 plaquette term is a different operator.**
   - *Naive continuum limit, exact.* (1/N²)|TrU_p|² has exactly twice the O(a⁴) coefficient of (1/N)ReTr U_p, so β_eff = β_F + 2β_A. The term only renormalizes 1/g²; it produces no holonomy potential at tree level.
   - *N_t = 1, leading strong coupling.* ∫dU χ_r(P U P′† U†) = χ_r(P)χ_r(P′†)/d_r turns the adjoint temporal plaquette into an **adjoint–adjoint nearest-neighbour** Polyakov coupling (β_A/(N²(N²−1))) χ_A(P_x) χ_A(P_y). For β_A < 0 its uniform-sector minimizer is χ_A = 0, not χ_A = −1. For SU(2) that is θ = π/3, not the Z₂ point θ = π/2 (exact check).
   - **Verdict:** "β_A < 0 ⇒ center stabilization" is **false** at these orders. To connect 3D-2 with 3B, Block 3B would need a **temporal adjoint link/line term** h_A < 0, not a plaquette term.
   - Such single-spatial-site Polyakov-line terms should keep OS reflection positivity for reflections in ℝ³ directions (the standard Osterwalder–Seiler argument). That is plausible but not checked here.
3. **Bridge to Block 3C.** At the Z_N vacuum, center symmetry acts as the cyclic rotation of the affine Dynkin diagram, α_i ↦ α_{i+1}. Both Hess V_GPY and the dual-photon mass matrix commute with it (exact, N ≤ 8). The k-string / 't Hooft electric-flux link is structural only. No new inequality is claimed.

---

## 3. Theorem 2: the abelianized regime, dual photons, bions

### 3.1 Algebra (rigorous, exact)

- At the Z_N holonomy, SU(N) → U(1)^{N−1}.
- There are N monopole-instantons: N−1 BPS ones with charges α_i = e_i − e_{i+1}, and the KK one with α_N = e_N − e_1 = −Σα_i.
- Action fractions are the eigenvalue gaps. At Z_N every gap is 1/N, so S₀ = 8π²/(Ng²) and Q_top = 1/N. Their sum is the BPST instanton (exact, N ≤ 8).
- The Gram matrix of the affine roots is the affine Cartan matrix of A_{N−1}^{(1)}, i.e. the Laplacian of the N-cycle.
- Effective potential of dYM. There are **no fermion zero modes**, so monopoles act directly (Polyakov mechanism):

  V(σ) = −ζ Σ_{i=1}^{N} cos(α_i·σ + θ/N),  ζ ∝ m_W³ S₀^{#} e^{−S₀},  m_W = 2π/(NL).

- Mass matrix at σ = 0: M = Σα_iα_iᵀ = cycle Laplacian, with eigenvalues **4 sin²(πp/N)**, p = 1..N−1. Exact checks:
  - characteristic polynomial: product of the nonzero eigenvalues = N² (matrix-tree theorem);
  - Tr M = 2N, and Tr M² = 6N for N ≥ 3 (16 for N = 2);
  - rational eigenvectors for N = 2, 3, 4, 6.

  | N | m_p² ∝ | mass ratios m_p²/m_1² |
  |---|---|---|
  | 2 | {4} | — |
  | 3 | {3, 3} (degenerate) | 1 |
  | 4 | {2, 4, 2} | 1, 2, 1 |
  | 6 | {1, 3, 4, 3, 1} | 1, 3, 4, 3, 1 |

  In general m_p/m_1 = sin(πp/N)/sin(π/N). The absolute normalization m_p² = κ·4sin²(πp/N), with κ ∝ ζL/g², depends on conventions. Only the ratios are claimed exactly.
- **Bions** (subleading in dYM, order e^{−2S₀}):
  - magnetic [M_i M̄_{i+1}]: charge α_i − α_{i+1}, |·|² = 6, Q_top = 0;
  - neutral [M_i M̄_i]: charge 0.
  - *Correction to the mission text:* in **pure dYM the gap comes from monopoles, not bions**. Bions dominate in QCD(adj) and N = 1 SYM, where monopoles carry fermion zero modes.

### 3.2 Gap and string tension: what is actually provable

- **Rigorous, for the effective theory:** in a 3D multi-component lattice Coulomb gas at small fugacity / Debye-screening regime, correlations of charge-neutral observables decay exponentially. See Brydges–Federbush, CMP 73 (1980) 197. Göpfert–Mack, CMP 82 (1982) 545 prove confinement (area law) and a mass gap in 3D U(1) lattice gauge theory at all couplings. The sine-Gordon masses above are the leading Debye masses, and m_γ > 0 ⇒ σ > 0 (Polyakov 1977).
- **Not rigorous:** the step from 4D SU(N) YM on ℝ³ × S¹_L to that Coulomb gas. It uses the one-loop holonomy potential, a semiclassical monopole measure, and dilute-gas resummation. Each step needs a constructive 4D UV theory on ℝ³ × S¹. That is open, and it is the same Wall-1 problem as on ℝ⁴.
- So **Theorem 2 is conditional**: *if* long-distance dYM_L is in the domain of a Debye-screening theorem with fugacity ζ(L), *then* Δ(L) ≥ c·m_γ(L) > 0 and σ(L) > 0.
- Scaling, to be used honestly: m_γ ∼ Λ (LΛ)^{5/6} × (logs). **The small-L gap vanishes as L → 0 in units of Λ.** "Uniform in L" therefore has to be phrased as "no closure at any finite L plus a lower bound at large L" (`NoGapClosureAlongL` in the Lean spec).

### 3.3 Resurgence: exact toy, honest scope

Toy model: H = −½∂² + sin²(gx)/(2g²), the small-L reduction of the Dunne–Ünsal CP^{N−1} type.

- Exact Bender–Wu recursion over Q gives E₀ = 1/2 − g²/8 − g⁴/32 − 3g⁶/128 − 53g⁸/2048 − … This matches DLMF 28.8.1 for Mathieu.
- All e_n < 0 for n ≤ 30 (exact), and (n−1)/4 < e_{n+1}/e_n < (n+2)/4 for 8 ≤ n < 30 (exact).
- A 50-digit Richardson fit gives e_n ∼ −K Γ(n+β)/4ⁿ with **β = 1.000000 (±4e−6)**.
- The Borel singularity is therefore at t = 4 = 2S_I·g², where S_I = 2/g². That is the **instanton–anti-instanton (neutral-bion) action, not S_I**. Its ±iπ e^{−2S_I} ambiguity is the one the Bogomolny–Zinn-Justin [IĪ] prescription cancels.
- In gauge theory (Argyres–Ünsal 2012) the corresponding cancellation is **conjectural / semiclassical**. Nothing here proves it.

---

## 4. Theorem 3: the breakdown scale (exact constants and numbers)

- **One loop:** e^{−S₀} = e^{−8π²/(Ng²(m_W))} = (Λ/m_W)^{b₀/N} with **b₀/N = 11/3** for every N. So e^{−S₀} = (NLΛ/2π)^{11/3}.
- **Two loops:** e^{−S₀} = (Λ/m_W)^{11/3} · (11/(6S₀))^{17/11}, with exact exponents b₁/(2Nb₀) = 17/11 and b₀g²/16π² = (11/6)/S₀.
- **Exact breakdown marker:** h(S) = S + (17/11) ln(11/(6S)) has h′ = 1 − 17/(11S). So the 2-loop relation between L and S₀ is **not invertible for S₀ < 17/11**. That gives
  - **N·L·Λ < 3.8358532738**;
  - **SU(2): LΛ < 1.9179**; **SU(3): LΛ < 1.2786**.

  This is the value of L beyond which the semiclassical coupling is no longer defined, not a phase transition.
- Diluteness:

  | S₀ | e^{−S₀} | SU(3) LΛ (1-loop / 2-loop) |
  |---|---|---|
  | 16 | 1.1e−7 | 0.027 / 0.066 |
  | 8 | 3.4e−4 | 0.24 / 0.44 |
  | 4 | 1.8e−2 | 0.70 / 0.98 |
  | 2 | 0.135 | 1.21 / 1.26 |

  Monopoles overlap (m_W⁻¹ ≈ ζ^{−1/3}) once S₀ = O(1), i.e. once **NLΛ = O(1–4)**. All O(1) cut-offs are scheme dependent. The window where nothing is controlled is roughly **S₀ ∈ (1, 8) ⇔ NLΛ ∈ (≈0.5, ≈4)**.
- **One-loop thresholds expire in the same window.** c₁* = π⁴/48 and c₁* = 5π⁴/162 are weak-coupling statements. At LΛ ∼ 1 the holonomy effective potential is non-perturbative, and pure YM itself deconfines at L = 1/T_c. Whether *any* fixed c_k keeps Ω₀ stable through the window is unknown.

---

## 5. What exact condition would close the gap (open)

Write 𝒢 = {L > 0 : continuum dYM_L exists and has spectral gap > 0}. Here is what is known and what would be needed.

1. **Even 𝒢 ⊇ (0, L_s) is not proven.** That needs a constructive UV theory on ℝ³ × S¹_L (Wall 1) together with a rigorous reduction to a Debye-screened Coulomb gas. The reduction would be a multiscale cluster expansion in the spirit of Brydges–Federbush / Göpfert–Mack, uniform in the cutoff, with non-abelian W-bosons integrated out at scale m_W.
2. **No thermodynamic transition along L** would follow from a Lee–Yang strip: a complex neighbourhood U ⊃ (0, ∞) of the L-axis, or of the coupling or deformation parameters along the path, such that
   - Z_V(z) ≠ 0 on U for every finite volume V, and
   - (1/|V|) log|Z_V| is locally bounded on U, uniformly in V.

   Vitali–Montel then gives a real-analytic free energy f(L). **This is necessary for no transition, but not sufficient for a gap.**
3. **Gap persistence** would follow from Dobrushin–Shlosman complete analyticity, i.e. strong spatial mixing uniform in volume, at every L, with the rate continuous in L and bounded below for L ≥ L₀. For finite-range lattice systems with compact single-site space this is **equivalent to a uniform log-Sobolev inequality** (Stroock–Zegarlinski, CMP 149 (1992) 175). That is **exactly Block 3B's object**: we need γ_LSI(L, a) ≥ γ₀(L) > 0 **uniformly as a → 0**, with γ₀ continuous on (0, ∞) and inf_{L ≥ L₀} γ₀ > 0. At fixed a and strong coupling this is known. Uniformity as a → 0 is the Millennium problem.
4. **Sharpest localization of what is missing:** one estimate that carries a uniform LSI or mixing constant, or a Lee–Yang zero-free region, across S₀(L) ∈ (17/11, ≈8), i.e. NLΛ ∈ (≈0.5, 3.84). That has to hold with c_k above the true, non-perturbative stabilization threshold, which nobody can currently compute. There is lattice evidence for continuity, e.g. Bonati–Cardinali–D'Elia 2018 on θ-dependence in trace-deformed SU(3). Lattice evidence is not proof.

**Net:** 3D-2 replaces the β-crossover by an L-crossover, but it does not remove the crossover. The obstruction moves to (O(1) < S₀ < O(10)). There the same uniform-LSI / mixing estimate is needed that Block 3B is chasing in β. No new mechanism for crossing it has been found here.

---

## 6. Reproduce

```
python3 verify_3d2_exact.py          # 111/111 PASS (~1 min; includes the SU(3) certificate)
python3 su3_global_certificate.py    # SU(3) proof alone
python3 -m pytest -W error -q test_verify_3d2.py
python3 numerics_3d2_mp50.py         # category (ii), 50 digits
cd <mathlib workspace> && lake env lean .../lean/Wall3D2Spec.lean   # 0 errors, 22 sorry
```

**References:**
- Gross–Pisarski–Yaffe, RMP 53 (1981) 43; Weiss, PRD 24 (1981) 475.
- Ünsal–Yaffe, PRD 78 (2008) 065035; Shifman–Ünsal, PRD 78 (2008) 065004.
- Myers–Ogilvie, PRD 77 (2008) 125030.
- Poppitz–Schäfer–Ünsal, JHEP 10 (2012) 115; Argyres–Ünsal, PRL 109 (2012) 121601; Dunne–Ünsal, JHEP 11 (2012) 170.
- Polyakov, NPB 120 (1977) 429.
- Brydges–Federbush, CMP 73 (1980) 197; Göpfert–Mack, CMP 82 (1982) 545.
- Bogomolny, PLB 91 (1980) 431; Zinn-Justin, NPB 192 (1981) 125.
- Lee–Yang, Phys. Rev. 87 (1952) 410.
- Dobrushin–Shlosman, J. Stat. Phys. 46 (1987) 983; Stroock–Zegarlinski, CMP 149 (1992) 175.
- Svetitsky–Yaffe, NPB 210 (1982) 423; Bhanot–Creutz, PRD 24 (1981) 3212.
- DLMF §28.8.
- Bonati–Cardinali–D'Elia, PRD 98 (2018) 054508.

*Citation details were written from memory. Gate reviewers should spot-check them.*
