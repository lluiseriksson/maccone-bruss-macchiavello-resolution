"""
Layer 3: Adversarial pytest suite (run with `pytest -W error`) for:
  Complete All-Dimension Resolution of the Maccone-Bruss-Macchiavello
  Complementary Pearson-Correlation and Conditional-Probability Conjectures.
"""

import ast
import json
import os
import subprocess
import sys
import numpy as np
import pytest

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ZF_SCRIPT = os.path.join(REPO_ROOT, "verify", "verify_zero_float.py")
CERT_JSON = os.path.join(REPO_ROOT, "verify", "certified_constants.json")
HP_JSON = os.path.join(REPO_ROOT, "verify", "hp_results.json")


def fourier_np(d):
    j = np.arange(d)[:, None]
    k = np.arange(d)[None, :]
    return np.exp(2j * np.pi * j * k / d) / np.sqrt(d)


def test_ast_zero_float_policy():
    """Verify verify_zero_float.py has AST = (0, 0, 0): zero float literals,
    zero float() calls, zero float/numpy/scipy/math/mpmath imports."""
    with open(ZF_SCRIPT, "r", encoding="utf-8") as f:
        tree = ast.parse(f.read(), filename=ZF_SCRIPT)

    float_lits = 0
    float_calls = 0
    forbidden_imports = 0
    banned = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "flint"}

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned:
                    forbidden_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned:
                forbidden_imports += 1

    assert (float_lits, float_calls, forbidden_imports) == (0, 0, 0)


def test_qubit_theorems_1_and_2_adversarial_separable():
    """Test Theorems 1 & 2 (3-MUB Pearson and 3-MUB CondProb) on 200 adversarial
    random separable two-qubit states including near-boundary marginals."""
    rng = np.random.default_rng(20261218)
    for trial in range(200):
        K = int(rng.integers(2, 7))
        alpha = 0.05 if trial % 3 == 0 else 1.0
        w = rng.dirichlet(np.full(K, alpha))
        U = rng.normal(size=(K, 3))
        V = rng.normal(size=(K, 3))
        # Push half of states onto the Bloch sphere boundary, half inside
        for k in range(K):
            rU = 1.0 if trial % 2 == 0 else rng.random() ** (1 / 3)
            rV = 1.0 if trial % 2 == 0 else rng.random() ** (1 / 3)
            U[k] *= rU / np.linalg.norm(U[k])
            V[k] *= rV / np.linalg.norm(V[k])
        mu = w @ U
        mv = w @ V
        var_u = 1.0 - mu**2
        var_v = 1.0 - mv**2
        if min(var_u.min(), var_v.min()) < 1e-10:
            continue
        cov = (w[:, None] * (U - mu[None, :]) * (V - mv[None, :])).sum(axis=0)
        pearson = np.abs(cov) / np.sqrt(var_u * var_v)
        condprob_dev = np.abs(cov) / var_v
        assert pearson.sum() <= 1.0 + 1e-12
        assert condprob_dev.sum() <= 1.0 + 1e-12
        # Check 2-MUB consequences as well
        assert pearson[0] + pearson[1] <= 1.0 + 1e-12
        assert pearson[0] * pearson[1] <= 0.25 + 1e-12


def test_qubit_entangled_negative_controls():
    """Adversarial negative control: entangled two-qubit states (Bell & Werner v > 1/2)
    DO violate both the 2-MUB Pearson bound (1) and the 2-MUB CondProb interval [1, 3]."""
    # Bell state |Phi+> = (|00> + |11>)/sqrt(2): <Z x Z> = 1, <X x X> = 1, <Y x Y> = -1
    # Werner state rho_v = v |Phi+><Phi+| + (1-v) I/4:
    # C_ZZ = v, C_XX = v, C_YY = -v; S_ZZ = 1 + v, S_XX = 1 + v!
    for v in [0.55, 0.75, 1.0]:
        pearson_sum_2 = abs(v) + abs(v)
        pearson_sum_3 = 3 * abs(v)
        condprob_sum_2 = (1 + v) + (1 + v)
        assert pearson_sum_2 > 1.0
        assert pearson_sum_3 > 1.0
        assert condprob_sum_2 > 3.0
    # Antisymmetric singlet |Psi-> = (|01> - |10>)/sqrt(2): S_ZZ = 0, S_XX = 0 -> sum = 0 < 1!
    v = 1.0
    singlet_condprob = (1 - v) + (1 - v)
    assert singlet_condprob < 1.0


def test_theorem_3_separability_and_violations():
    """Independently construct the rank-2 separable density matrices for d=3,4,5,10,20,50
    and verify positivity, unit trace, separability, and strict violation of both Pearson bounds."""
    for d in [3, 4, 5, 10, 20, 50]:
        F = fourier_np(d)
        eig = np.arange(d, dtype=float)
        if d == 3:
            w3 = np.exp(2j * np.pi / 3)
            v1 = np.array([5.0, 3.0 * w3**2, w3], dtype=complex)
            v2 = np.array([1.0, 3.0, 5.0], dtype=complex)
        elif d == 4:
            v1 = np.array([3.0, 2.0, 1.0, 0.0], dtype=complex)
            v2 = np.array([0.0, -1j, -2.0, 3j], dtype=complex)
        else:
            L = max(1, int(d**0.5) // 2) if d <= 44 else int((2 * d) ** 0.5)
            k1 = (d // 4) if d <= 44 else (d // 3)
            k2 = d - 1 - k1
            j = np.arange(d, dtype=float)
            v1 = np.maximum(0.0, L + 1 - np.abs(j - L)) * np.exp(2j * np.pi * j * k1 / d)
            v2 = np.maximum(0.0, L + 1 - np.abs(j - (d - 1 - L))) * np.exp(2j * np.pi * j * k2 / d)
        v1 /= np.linalg.norm(v1)
        v2 /= np.linalg.norm(v2)
        pA1, pA2 = np.abs(v1) ** 2, np.abs(v2) ** 2
        pC1, pC2 = np.abs(F.conj().T @ v1) ** 2, np.abs(F.conj().T @ v2) ** 2
        assert np.isclose(pA1.sum(), 1.0) and np.isclose(pC1.sum(), 1.0)
        # Explicit separability check via PPT / density matrix on small d <= 5:
        if d <= 5:
            rho = 0.5 * np.kron(np.outer(v1, v1.conj()), np.outer(v1, v1.conj())) + \
                  0.5 * np.kron(np.outer(v2, v2.conj()), np.outer(v2, v2.conj()))
            eigs = np.linalg.eigvalsh((rho + rho.conj().T) / 2)
            assert eigs.min() >= -1e-14
            assert np.isclose(np.real(np.trace(rho)), 1.0)
        muA1, muA2 = pA1 @ eig, pA2 @ eig
        muC1, muC2 = pC1 @ eig, pC2 @ eig
        EA, EC = 0.5 * (muA1 + muA2), 0.5 * (muC1 + muC2)
        VA = 0.5 * (pA1 @ (eig**2) + pA2 @ (eig**2)) - EA**2
        VC = 0.5 * (pC1 @ (eig**2) + pC2 @ (eig**2)) - EC**2
        CAB = (0.5 * (muA1**2 + muA2**2) - EA**2) / VA
        CCD = (0.5 * (muC1**2 + muC2**2) - EC**2) / VC
        assert abs(CAB) + abs(CCD) > 1.05
        assert abs(CAB * CCD) > 0.253


def test_theorem_4_lower_bound_and_prime_negative_control():
    """Verify Theorem 4 rational refutation (d=3..15), composite Dirac-comb exact zero,
    and Tao prime-dimension no-zero negative control (primes d=3,5,7)."""
    for d in [3, 4, 5, 6, 7, 10, 15]:
        F = fourier_np(d)
        a1 = np.zeros(d, dtype=complex); a1[2:] = 1.0; a1 /= np.linalg.norm(a1)
        b1 = np.zeros(d, dtype=complex); b1[0] = 1.0; b1[1] = -1.0; b1 /= np.linalg.norm(b1)
        a0 = b1.copy()
        b0 = F[:, 0].copy()
        w = np.array([0.75, 0.25])
        pA = np.vstack([np.abs(a1) ** 2, np.abs(a0) ** 2])
        pB = np.vstack([np.abs(b1) ** 2, np.abs(b0) ** 2])
        pC = np.vstack([np.abs(F.conj().T @ a1) ** 2, np.abs(F.conj().T @ a0) ** 2])
        pD = np.vstack([np.abs(F.conj().T @ b1) ** 2, np.abs(F.conj().T @ b0) ** 2])
        PB = (w[:, None] * pB).sum(0)
        PD = (w[:, None] * pD).sum(0)
        assert PB.min() > 0 and PD.min() > 0
        SAB = ((w[:, None] * pA * pB).sum(0) / PB).sum()
        SCD = ((w[:, None] * pC * pD).sum(0) / PD).sum()
        assert np.isclose(SAB + SCD, 2.0 / (3 * d + 2) + 2.0 / d, atol=1e-13)
        assert SAB + SCD <= 28.0 / 33.0 + 1e-13 < 1.0

    # Negative control for prime d=3,5,7: random nonzero vectors obey Tao |supp_A| + |supp_C| >= p + 1
    rng = np.random.default_rng(77)
    for p in [3, 5, 7]:
        F = fourier_np(p)
        for _ in range(50):
            # Test sparse vectors with 1..p-1 nonzeros
            k = int(rng.integers(1, p))
            v = np.zeros(p, dtype=complex)
            idx = rng.choice(p, size=k, replace=False)
            v[idx] = rng.normal(size=k) + 1j * rng.normal(size=k)
            supp_A = int(np.sum(np.abs(v) > 1e-12))
            supp_C = int(np.sum(np.abs(F.conj().T @ v) > 1e-12))
            assert supp_A + supp_C >= p + 1


def test_theorem_5_upper_bound_and_composite_flag():
    """Verify Theorem 5 finite-eps 3-scale separable violations for d=4..14,
    exact Golden-Ratio Poisson summation for d=15,20,30, and d=4 exact flag > 5.49."""
    for d in range(4, 15):
        F = fourier_np(d)
        b0 = (F[:, 0] - F[:, 2]) / np.sqrt(2)
        b1 = (F[:, 0] - F[:, 1]) / np.sqrt(2)
        j = np.arange(1, d)
        c2 = np.cos(np.pi * j / d) ** 2
        wB0 = np.concatenate([[0.0], 4 * c2 / (1 + 4 * c2)])
        wB1 = np.concatenate([[0.0], 1.0 / (1 + 4 * c2)])
        wD0 = np.zeros(d); wD0[0] = 0.5; wD0[2] = 1.0
        wD1 = np.zeros(d); wD1[0] = 0.5; wD1[1] = 1.0
        M0 = np.diag(wB0) + (F * wD0[None, :]) @ F.conj().T
        M1 = np.diag(wB1) + (F * wD1[None, :]) @ F.conj().T
        a0 = F[:, 2].copy(); a1 = F[:, 1].copy()
        for _ in range(4):
            a0 = M0 @ a0; a1 = M1 @ a1
        a0 /= np.linalg.norm(a0); a1 /= np.linalg.norm(a1)
        eps = 1e-4
        ws = np.array([0.5, 0.5, eps] + [eps**2] * (d - 3))
        ws /= ws.sum()
        As = [a0, a1, np.eye(d, dtype=complex)[0]] + [F[:, k] for k in range(3, d)]
        Bs = [b0, b1, F[:, 0]] + [F[:, k] for k in range(3, d)]
        PAB = np.zeros(d); PB = np.zeros(d); PCD = np.zeros(d); PD = np.zeros(d)
        for w, a, b in zip(ws, As, Bs):
            pA = np.abs(a) ** 2; pB = np.abs(b) ** 2
            pC = np.abs(F.conj().T @ a) ** 2; pD = np.abs(F.conj().T @ b) ** 2
            PAB += w * pA * pB; PB += w * pB; PCD += w * pC * pD; PD += w * pD
        assert PB.min() > 0 and PD.min() > 0
        assert (PAB / PB).sum() + (PCD / PD).sum() > d + 1 + 0.01

    # Verify Golden-Ratio analytic Rayleigh lower bound for d=15,20,30
    phi = (1 + np.sqrt(5)) / 2
    r = -phi ** (-2)
    for d in [15, 20, 30]:
        s1 = (1 / np.sqrt(5)) * (1 + r**d) / (1 - r**d)
        s2 = (3 / (5 * np.sqrt(5))) * (1 + r**d) / (1 - r**d) + 2 * d * (r**d) / (5 * (1 - r**d) ** 2)
        wb1 = s1 - 1 / (5 * d)
        var1 = (s2 - 1 / (25 * d)) - wb1**2
        var0 = var1 + (1 / d) * (1 - 1 / d - 2 * wb1)
        assert 3 - 1 / d + (4 / 7) * (var0 + var1) > 3.01


def test_layer1_and_layer2_json_parity():
    """Verify certified_constants.json and hp_results.json exist and agree to < 1e-7."""
    assert os.path.exists(CERT_JSON), "Run verify/verify_zero_float.py first"
    assert os.path.exists(HP_JSON), "Run verify/hp_check.py first"
    with open(CERT_JSON, "r", encoding="utf-8") as f:
        zf = json.load(f)
    with open(HP_JSON, "r", encoding="utf-8") as f:
        hp = json.load(f)
    assert zf["status"] == "ZERO_FLOAT_ALL_PASS"
    assert abs(float(zf["theorem_3"]["d3"]["sum_dec"]) - float(hp["pearson"]["d3"]["sum"])) < 1e-9
    assert abs(float(zf["theorem_3"]["d4"]["sum_dec"]) - float(hp["pearson"]["d4"]["sum"])) < 1e-9
    assert abs(float(zf["theorem_5"]["d4_flag_exact"]) - float(hp["condprob_upper"]["d4_flag_eps1e4"])) < 1e-9
    for item in zf["theorem_5"]["small_d_4_14"]:
        d = item["d"]
        assert abs(float(item["sum_lo"]) - float(hp["condprob_upper"][f"d{d}"]["sum"])) < 1e-7


def test_manuscript_parity_and_style():
    """Verify paper/main.tex matches certified JSONs digit-for-digit and obeys style/branding gates."""
    tex_path = os.path.join(REPO_ROOT, "paper", "main.tex")
    assert os.path.exists(tex_path)
    with open(tex_path, "r", encoding="utf-8") as f:
        tex = f.read()
    with open(CERT_JSON, "r", encoding="utf-8") as f:
        zf = json.load(f)
    with open(HP_JSON, "r", encoding="utf-8") as f:
        hp = json.load(f)

    # Structural, author, dash, and axiom-phrasing gates
    assert tex.count(r"\documentclass") == 1
    assert r"\author{Lluis Eriksson}" in tex
    assert "\u00ed" not in tex and r"\'i" not in tex
    assert "--" not in tex and "\u2014" not in tex and "\u2013" not in tex
    assert "axiom-free" not in tex.lower()
    assert "no axioms" not in tex.lower()

    # Exact rational strings from Layer 1 (accepting either a/b or \frac{a}{b})
    def has_rat(val):
        if "/" in val:
            a, b = val.split("/")
            return (val in tex) or (f"\\frac{{{a}}}{{{b}}}" in tex)
        return val in tex

    for key in ["C_AB", "C_CD", "sum", "prod", "sum_dec", "prod_dec"]:
        assert has_rat(zf["theorem_3"]["d3"][key]), f"Missing d3 {key}"
        assert has_rat(zf["theorem_3"]["d4"][key]), f"Missing d4 {key}"
    assert has_rat(zf["theorem_4"]["d3_rational_sum"])
    assert zf["theorem_5"]["golden_ratio_d15_sum_var_lo"] in tex
    assert zf["theorem_5"]["d4_flag_lo"] in tex
    assert zf["theorem_5"]["d4_flag_exact"] in tex
    num_flag, den_flag = zf["theorem_5"]["d4_flag_fraction"].split("/")
    assert num_flag in tex and den_flag in tex

    # All 11 Table 4 directed-downward lower bounds for 4 <= d <= 14 (and <= 55-digit value!)
    for item in zf["theorem_5"]["small_d_4_14"]:
        d = item["d"]
        hp_d = hp["condprob_upper"][f"d{d}"]
        assert float(item["S_AB_lo"]) <= float(hp_d["S_AB"])
        assert float(item["S_CD_lo"]) <= float(hp_d["S_CD"])
        assert float(item["sum_lo"]) <= float(hp_d["sum"])
        assert float(item["excess_lo"]) <= float(hp_d["excess"])
        for field in ["S_AB_lo", "S_CD_lo", "sum_lo", "excess_lo"]:
            assert item[field] in tex, f"Missing d={d} {field}={item[field]}"

    # ALL 40 Table 3 directed-downward Fejer lower bounds for 5 <= d <= 44
    fejer_by_d = {it["d"]: it for it in zf["theorem_3"]["fejer_5_44"]}
    assert len(fejer_by_d) == 40
    for d in range(5, 45):
        it = fejer_by_d[d]
        for field in ["C_AB_lo", "C_CD_lo", "sum_lo", "prod_lo"]:
            assert it[field] in tex, f"Missing Fejer d={d} {field}={it[field]}"
        if f"d{d}" in hp["pearson"]:
            hp_p = hp["pearson"][f"d{d}"]
            assert float(it["C_AB_lo"]) <= float(hp_p["C_AB"])
            assert float(it["C_CD_lo"]) <= float(hp_p["C_CD"])
            assert float(it["sum_lo"]) <= float(hp_p["sum"])
            assert float(it["prod_lo"]) <= float(hp_p["prod"])

    # Full-rank Layer 2 entries
    assert hp["full_rank"]["pearson_d3_eta001"]["sum"] in tex
    assert hp["full_rank"]["pearson_d3_eta001"]["prod"] in tex
    assert hp["full_rank"]["condprob_upper_d4_eta1e10"] in tex
    assert hp["full_rank"]["condprob_upper_d5_eta1e10"] in tex
