"""pytest -W error suite for the Block 3D-2 exact verifier (zero-float).

Run:  python3 -m pytest -W error -q test_verify.py
"""
import os
from fractions import Fraction as Fr

import verify_zero_float as V
import su3_global_certificate as C
import su3_analytic_bernstein as A

HERE = os.path.dirname(os.path.abspath(__file__))


def test_ast_zero_float_all_exact_files():
    for name in ("verify_zero_float.py", "su3_global_certificate.py", "su3_analytic_bernstein.py"):
        assert V.ast_audit(os.path.join(HERE, name)) == []


def test_ast_audit_detects_floats(tmp_path):
    bad = tmp_path / "bad.py"
    bad.write_text("import math\nx = 0.5\ny = float(1)\nz = 1 / 2\n", encoding="utf-8")
    kinds = sorted(k for k, _ in V.ast_audit(str(bad)))
    assert kinds == ["float()/complex() call", "float/complex literal", "forbidden import math",
                     "int/int true division"]


def test_analytic_bernstein_certificates():
    res = A.analytic_certificates()
    assert len(res) >= 25
    assert all(res.values()), [k for k, v in res.items() if not v]


def test_analytic_route_agrees_with_branch_and_bound_on_grid():
    """the decomposition used by the Lean proof reproduces F exactly at rational-cosine points"""
    R = lambda t: (1 - 3 * t) ** 2 * (5 + 30 * t - 27 * t * t) / 5
    for (a, b) in [(Fr(1, 3), Fr(1, 3)), (Fr(0), Fr(1, 2)), (Fr(1, 2), Fr(1, 2)), (Fr(1, 2), Fr(0)),
                   (Fr(0), Fr(1, 4)), (Fr(0), Fr(1, 3)), (Fr(1, 3), Fr(2, 3)), (Fr(0), Fr(0))]:
        c = 1 - a - b
        t = min(a, b, c)
        rest = sorted([a, b, c])[1:]
        d = rest[1] - rest[0]
        Fdirect = (Fr(5, 162) * (3 + 2 * (V.cos2pi(a) + V.cos2pi(b) + V.cos2pi(a + b)))
                   + V.P_gpy([Fr(0), -a, -a - b]) + Fr(1, 405))
        C_ = V.cos2pi(t / 2)
        S_ = (1 - V.cos2pi(d / 2)) / 2
        Fdec = (Fr(5, 162) * ((2 * C_ - 1) ** 2 + 8 * C_ * S_) - Fr(5, 162) * R(t)
                + (t * t - Fr(1, 3)) * d * d + d ** 4 / 6)
        assert Fdirect == Fdec >= 0


def test_bernoulli_identities():
    assert V.B4 == [Fr(-1, 30), 0, 1, -2, 1]
    assert V.p_mul([0, 0, 1], V.p_pow([1, -1], 2)) == V.p_add(V.B4, [Fr(1, 30)])
    assert V.p_der(V.p_der(V.B4)) == V.p_scale(V.B2, 12)


def test_gpy_values_and_traces():
    for N in range(2, 13):
        assert V.P_gpy([Fr(0)] * N) == Fr(-N * N, 45)
        assert V.P_gpy(V.zn_point(N)) == Fr(-1, 45 * N * N)
        H = V.hess_gpy(N)
        assert V.m_trace(H) == Fr(-2 * (N - 1), 3)


def test_local_thresholds():
    assert V.gamma_loc(2, 1) == Fr(1, 6)
    assert V.gamma_loc(3, 1) == Fr(2, 9)
    assert (V.gamma_loc(4, 1), V.gamma_loc(4, 2)) == (Fr(5, 24), Fr(1, 96))
    assert (V.gamma_loc(6, 1), V.gamma_loc(6, 2), V.gamma_loc(6, 3)) == (Fr(11, 54), Fr(1, 72), Fr(1, 486))


def test_su2_global_certificate():
    cert = V.su2_global_certificate()
    assert all(cert.values()), cert
    assert (V.P_gpy(V.zn_point(2)) - V.P_gpy([Fr(0), Fr(0)])) / 4 == Fr(1, 48)


def test_su3_split_competitor():
    split = [Fr(0), Fr(1, 2), Fr(1, 2)]
    assert (V.P_gpy(V.zn_point(3)) - V.P_gpy(split)) / V.abs_tr_sq(split, 1) == Fr(5, 162)


def test_su3_exact_zero_structure():
    assert all(all(t) for t in C.exact_zero_checks())


def test_su3_global_certificate():
    ok, stats, msg = C.certify()
    assert ok, (stats, msg)


def test_su3_threshold_sharp_below():
    assert C.certify_negative_below(Fr(5, 162) - Fr(1, 10 ** 9))


def test_bridge_and_dual_photons():
    assert all(V.adjoint_character_identity(N) for N in range(2, 7))
    assert all(V.naive_continuum_quadratic_forms(N) for N in range(2, 9))
    for N in range(2, 9):
        cp = V.charpoly(V.dual_photon_mass_matrix(N))
        assert cp[0] == 0 and abs(cp[1]) == N * N


def test_resurgence_series():
    e = V.sine_gordon_qm_series(20)
    assert e[:4] == [Fr(1, 2), Fr(-1, 8), Fr(-1, 32), Fr(-3, 128)]
    assert all(x < 0 for x in e[1:])


def test_full_ledger():
    ledger = V.run_all(verbose=False)
    assert len(ledger) >= 111
    assert all(c for _, c in ledger), [n for n, c in ledger if not c]


# ----------------------------------------------------------------------------
# package-level integrity tests (Lean sources, axiom ledger, manuscript prose)
# ----------------------------------------------------------------------------
import re

ROOT = os.path.dirname(HERE)
LEAN_FILES = ["lean/Wall3D2Spec.lean", "lean/AuditAxioms.lean", "lean/Wall3D2/PowerSums.lean",
              "lean/Wall3D2/TrigSums.lean", "lean/Wall3D2/TrigBounds.lean"]
SPEC_TARGETS = ["B4_deriv2", "cos_series_B4", "Pgpy_center", "Pgpy_zn", "hessGPY_eigen", "hessGPY_neg_def",
                "hessDT_eigen", "gammaLoc_su2", "gammaLoc_su3", "local_threshold", "sum_csc_sq", "sin_sq_lower",
                "su2_global_threshold", "su2_local_lt_global", "su3_certificate", "su3_split_value",
                "su3_global_threshold", "abs_tr_sq_eq_adj", "mixed_action_quadratic", "cycleLap_eigen",
                "prod_mass_sq", "monopole_fractions"]


def _strip_lean_comments(src):
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return "\n".join(line.split("--")[0] for line in src.splitlines())


def test_lean_sources_have_no_sorry_axiom_or_native_decide():
    for rel in LEAN_FILES:
        with open(os.path.join(ROOT, rel), encoding="utf-8") as fh:
            code = _strip_lean_comments(fh.read())
        if rel.endswith("AuditAxioms.lean"):
            code = re.sub(r'"[^"]*"', '""', code)      # the audit's own message strings
        assert not re.search(r"\bsorry\b|\badmit\b|native_decide|ofReduceBool", code), rel
        assert not re.search(r"^\s*(private\s+|protected\s+)?axiom\b", code, flags=re.M), rel


def test_all_22_spec_targets_are_proved_and_audited():
    with open(os.path.join(ROOT, "lean/Wall3D2Spec.lean"), encoding="utf-8") as fh:
        spec = fh.read()
    with open(os.path.join(ROOT, "lean/AXIOMS.txt"), encoding="utf-8") as fh:
        axioms = fh.read()
    assert len(SPEC_TARGETS) == 22
    for name in SPEC_TARGETS:
        assert re.search(r"^theorem %s\b" % re.escape(name), spec, flags=re.M), name
        line = "'YM.Wall3D2.%s' depends on axioms: [propext, Classical.choice, Quot.sound]" % name
        assert line in axioms, name
    for line in axioms.splitlines():
        if "depends on axioms" in line:
            assert line.endswith("depends on axioms: [propext, Classical.choice, Quot.sound]"), line
    assert "AUDIT OK" in axioms and "0 sorry, 0 custom axioms, 0 native_decide" in axioms


def test_original_statements_are_preserved_verbatim():
    """every theorem statement of the original 22-sorry specification occurs verbatim in the proved file"""
    with open(os.path.join(ROOT, "source/lean/Wall3D2Spec.original_22_sorry.lean"), encoding="utf-8") as fh:
        orig = fh.read()
    with open(os.path.join(ROOT, "lean/Wall3D2Spec.lean"), encoding="utf-8") as fh:
        spec = fh.read()
    norm = lambda s: " ".join(s.split())
    spec_n = norm(spec)
    stmts = re.findall(r"^(theorem .*?:=)", orig, flags=re.S | re.M)
    assert len(stmts) >= 26
    for st in stmts:
        assert norm(st) in spec_n, st[:60]
    for d in re.findall(r"^((?:def|structure) .*?)\n\n", orig, flags=re.S | re.M):
        assert norm(d) in spec_n, d[:60]


def test_manuscript_has_no_dashes_and_states_scope():
    with open(os.path.join(ROOT, "paper/main.tex"), encoding="utf-8") as fh:
        tex = fh.read()
    assert "--" not in tex
    assert "–" not in tex and "—" not in tex
    assert "continuum mass gap problem \\cite{JW} remains open" in tex
    for key in ("GPY", "UY", "DU", "GM"):
        assert "\\bibitem{%s}" % key in tex and "\\cite{" in tex
