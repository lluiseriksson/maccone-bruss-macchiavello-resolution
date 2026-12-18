"""
Layer 2: 55-digit mpmath independent verification for:
  Complete All-Dimension Resolution of the Maccone-Bruss-Macchiavello
  Complementary Pearson-Correlation and Conditional-Probability Conjectures.

Independently recomputes all certified quantities from matrix definitions at
mp.dps = 55, verifies agreement with Layer 1 (verify_zero_float.py) intervals,
and verifies full-rank depolarized separable perturbations and asymptotic benchmarks.
"""

import json
import os
import mpmath as mp

mp.mp.dps = 55


def fourier_matrix(d):
    F = mp.matrix(d, d)
    inv_sd = mp.mpf(1) / mp.sqrt(d)
    for j in range(d):
        for k in range(d):
            F[j, k] = inv_sd * mp.exp(2j * mp.pi * j * k / d)
    return F


def eval_pearson_from_states(d, weights, psis_A, psis_B, F, depol_eta=mp.mpf(0)):
    """Compute (C_AB, C_CD) directly from density-matrix diagonal marginals with
    A = B = diag(0,...,d-1), C = D = F A F^*, optionally mixed with depol_eta * I/d^2."""
    pA_mix = [mp.mpf(0)] * d
    pB_mix = [mp.mpf(0)] * d
    pC_mix = [mp.mpf(0)] * d
    pD_mix = [mp.mpf(0)] * d
    PAB = [[mp.mpf(0)] * d for _ in range(d)]
    PCD = [[mp.mpf(0)] * d for _ in range(d)]

    one_m_eta = mp.mpf(1) - depol_eta
    for w, a, b in zip(weights, psis_A, psis_B):
        na2 = sum(abs(a[j]) ** 2 for j in range(d))
        nb2 = sum(abs(b[j]) ** 2 for j in range(d))
        pA = [abs(a[j]) ** 2 / na2 for j in range(d)]
        pB = [abs(b[j]) ** 2 / nb2 for j in range(d)]
        ca = F.H * a
        cb = F.H * b
        pC = [abs(ca[k]) ** 2 / na2 for k in range(d)]
        pD = [abs(cb[k]) ** 2 / nb2 for k in range(d)]
        for i in range(d):
            pA_mix[i] += one_m_eta * w * pA[i]
            pB_mix[i] += one_m_eta * w * pB[i]
            pC_mix[i] += one_m_eta * w * pC[i]
            pD_mix[i] += one_m_eta * w * pD[i]
            for j in range(d):
                PAB[i][j] += one_m_eta * w * pA[i] * pB[j]
                PCD[i][j] += one_m_eta * w * pC[i] * pD[j]

    if depol_eta > 0:
        for i in range(d):
            pA_mix[i] += depol_eta / d
            pB_mix[i] += depol_eta / d
            pC_mix[i] += depol_eta / d
            pD_mix[i] += depol_eta / d
            for j in range(d):
                PAB[i][j] += depol_eta / (d * d)
                PCD[i][j] += depol_eta / (d * d)

    def pearson(P, p1, p2):
        e1 = sum(i * p1[i] for i in range(d))
        e2 = sum(j * p2[j] for j in range(d))
        v1 = sum(i * i * p1[i] for i in range(d)) - e1 * e1
        v2 = sum(j * j * p2[j] for j in range(d)) - e2 * e2
        cov = sum(i * j * P[i][j] for i in range(d) for j in range(d)) - e1 * e2
        return cov / mp.sqrt(v1 * v2)

    return pearson(PAB, pA_mix, pB_mix), pearson(PCD, pC_mix, pD_mix)


def eval_condprob_from_states(d, weights, psis_A, psis_B, F, depol_eta=mp.mpf(0)):
    """Compute (S_AB, S_CD) directly from joint/marginal probabilities, optionally
    depolarized by depol_eta * I/d^2."""
    PAB_diag = [mp.mpf(0)] * d
    PB = [mp.mpf(0)] * d
    PCD_diag = [mp.mpf(0)] * d
    PD = [mp.mpf(0)] * d
    one_m_eta = mp.mpf(1) - depol_eta

    for w, a, b in zip(weights, psis_A, psis_B):
        na2 = sum(abs(a[j]) ** 2 for j in range(d))
        nb2 = sum(abs(b[j]) ** 2 for j in range(d))
        pA = [abs(a[j]) ** 2 / na2 for j in range(d)]
        pB = [abs(b[j]) ** 2 / nb2 for j in range(d)]
        ca = F.H * a
        cb = F.H * b
        pC = [abs(ca[k]) ** 2 / na2 for k in range(d)]
        pD = [abs(cb[k]) ** 2 / nb2 for k in range(d)]
        for i in range(d):
            PAB_diag[i] += one_m_eta * w * pA[i] * pB[i]
            PB[i] += one_m_eta * w * pB[i]
            PCD_diag[i] += one_m_eta * w * pC[i] * pD[i]
            PD[i] += one_m_eta * w * pD[i]

    if depol_eta > 0:
        for i in range(d):
            PAB_diag[i] += depol_eta / (d * d)
            PB[i] += depol_eta / d
            PCD_diag[i] += depol_eta / (d * d)
            PD[i] += depol_eta / d

    assert min(PB) > 0 and min(PD) > 0
    SAB = sum(PAB_diag[i] / PB[i] for i in range(d))
    SCD = sum(PCD_diag[i] / PD[i] for i in range(d))
    return SAB, SCD


def main():
    print("=== 55-DIGIT MPMATH INDEPENDENT VERIFICATION ===")
    base_dir = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(base_dir, "certified_constants.json"), "r", encoding="utf-8") as f:
        zf = json.load(f)

    hp_out = {"dps": 55, "pearson": {}, "condprob_lower": {}, "condprob_upper": {}, "full_rank": {}}

    # 1. Theorem 3: d=3, d=4 exact-Q states + 5 <= d <= 44 Fejer states + d=50, 100 asymptotic benchmark
    print("[1/4] Checking Theorem 3 Pearson counterexamples at 55 digits...")
    F3 = fourier_matrix(3)
    w3 = mp.exp(2j * mp.pi / 3)
    v1_3 = mp.matrix([5, 3 * w3**2, w3])
    v2_3 = mp.matrix([1, 3, 5])
    c1, c2 = eval_pearson_from_states(3, [mp.mpf(1) / 2, mp.mpf(1) / 2], [v1_3, v2_3], [v1_3, v2_3], F3)
    assert abs(c1 - mp.mpf(288) / 455) < mp.mpf("1e-50")
    assert abs(c2 - mp.mpf(529) / 1085) < mp.mpf("1e-50")
    hp_out["pearson"]["d3"] = {
        "C_AB": mp.nstr(c1, 15),
        "C_CD": mp.nstr(c2, 15),
        "sum": mp.nstr(c1 + c2, 15),
        "prod": mp.nstr(c1 * c2, 15),
    }

    # Full-rank depolarized d=3 check (eta = 1/100)
    c1_fr, c2_fr = eval_pearson_from_states(3, [mp.mpf(1) / 2, mp.mpf(1) / 2], [v1_3, v2_3], [v1_3, v2_3], F3, mp.mpf("0.01"))
    assert abs(c1_fr) + abs(c2_fr) > 1 and abs(c1_fr * c2_fr) > mp.mpf("0.25")
    hp_out["full_rank"]["pearson_d3_eta001"] = {"sum": mp.nstr(c1_fr + c2_fr, 12), "prod": mp.nstr(c1_fr * c2_fr, 12)}

    F4 = fourier_matrix(4)
    v1_4 = mp.matrix([3, 2, 1, 0])
    v2_4 = mp.matrix([0, -1j, -2, 3j])
    c1_4, c2_4 = eval_pearson_from_states(4, [mp.mpf(1) / 2, mp.mpf(1) / 2], [v1_4, v2_4], [v1_4, v2_4], F4)
    assert abs(c1_4 - mp.mpf(225) / 301) < mp.mpf("1e-50")
    assert abs(c2_4 - mp.mpf(121) / 357) < mp.mpf("1e-50")
    hp_out["pearson"]["d4"] = {
        "C_AB": mp.nstr(c1_4, 15),
        "C_CD": mp.nstr(c2_4, 15),
        "sum": mp.nstr(c1_4 + c2_4, 15),
        "prod": mp.nstr(c1_4 * c2_4, 15),
    }

    # Verify all 5 <= d <= 44 Fejer states match Layer 1 intervals + check d = 50, 100
    zf_map = {item["d"]: item for item in zf["theorem_3"]["fejer_5_44"]}
    for d in list(range(5, 45)) + [50, 100]:
        F = fourier_matrix(d)
        if d <= 44:
            L = max(1, int(d**0.5) // 2)
            if 2 * L >= d:
                L = (d - 1) // 2
            k1 = d // 4
        else:
            L = int((2 * d) ** 0.5)
            k1 = d // 3
        k2 = d - 1 - k1
        v1 = mp.matrix([max(0, L + 1 - abs(j - L)) * mp.exp(2j * mp.pi * j * k1 / d) for j in range(d)])
        v2 = mp.matrix([max(0, L + 1 - abs(j - (d - 1 - L))) * mp.exp(2j * mp.pi * j * k2 / d) for j in range(d)])
        cab, ccd = eval_pearson_from_states(d, [mp.mpf(1) / 2, mp.mpf(1) / 2], [v1, v2], [v1, v2], F)
        assert cab + ccd > 1 and cab * ccd > mp.mpf("0.25")
        if d in zf_map:
            assert 0 <= cab - mp.mpf(zf_map[d]["C_AB_lo"]) < mp.mpf("2e-8")
            assert 0 <= ccd - mp.mpf(zf_map[d]["C_CD_lo"]) < mp.mpf("2e-8")
            assert 0 <= (cab + ccd) - mp.mpf(zf_map[d]["sum_lo"]) < mp.mpf("2e-8")
            assert 0 <= (cab * ccd) - mp.mpf(zf_map[d]["prod_lo"]) < mp.mpf("2e-8")
        if d in (5, 6, 8, 10, 12, 20, 44, 50, 100):
            hp_out["pearson"][f"d{d}"] = {
                "L": L,
                "k1": k1,
                "C_AB": mp.nstr(cab, 12),
                "C_CD": mp.nstr(ccd, 12),
                "sum": mp.nstr(cab + ccd, 12),
                "prod": mp.nstr(cab * ccd, 12),
            }
    print("  PASS: Theorem 3 verified at 55 digits across d=3..44, 50, 100 + full-rank d=3.")

    # 2. Theorem 4: CondProb lower bound (d=3..12 exact formula + composite Dirac-comb exact zero + d=3 optimal)
    print("[2/4] Checking Theorem 4 CondProb lower bound at 55 digits...")
    for d in [3, 4, 5, 6, 7, 10, 12]:
        F = fourier_matrix(d)
        a1 = mp.matrix([0, 0] + [1] * (d - 2))
        b1 = mp.matrix([1, -1] + [0] * (d - 2))
        a0 = mp.matrix([1, -1] + [0] * (d - 2))
        b0 = mp.matrix([1] * d)
        sab, scd = eval_condprob_from_states(d, [mp.mpf(3) / 4, mp.mpf(1) / 4], [a1, a0], [b1, b0], F)
        assert abs(sab - mp.mpf(2) / (3 * d + 2)) < mp.mpf("1e-50")
        assert abs(scd - mp.mpf(2) / d) < mp.mpf("1e-50")
        hp_out["condprob_lower"][f"d{d}"] = {
            "S_AB": mp.nstr(sab, 12),
            "S_CD": mp.nstr(scd, 12),
            "sum": mp.nstr(sab + scd, 12),
        }

    # Optimal d=3 state achieving 1 - 1/sqrt(3) + O(eps):
    # a1 = top eigenvector of |2><2| + |~0><~0| = |2> + |~0> (normalized)
    a1_opt = mp.matrix([0, 0, 1]) + F3[:, 0]
    b1_opt = mp.matrix([1, -1, 0])
    a0_opt = mp.matrix([1, -1, 0])
    b0_opt = mp.matrix([1, 1, 1])
    eps_opt = mp.mpf("1e-12")
    sab_o, scd_o = eval_condprob_from_states(3, [1 - eps_opt, eps_opt], [a1_opt, a0_opt], [b1_opt, b0_opt], F3)
    target_d3 = 1 - 1 / mp.sqrt(3)
    assert abs((sab_o + scd_o) - target_d3) < mp.mpf("1e-10")
    hp_out["condprob_lower"]["d3_opt_limit"] = mp.nstr(target_d3, 15)

    # Composite exact zero for (2,2), (2,3), (3,3)
    for a, b in [(2, 2), (2, 3), (3, 3)]:
        d = a * b
        F = fourier_matrix(d)
        K = max(a, b)
        As, Bs = [], []
        for t in range(K):
            r1, s1 = t % b, t % a
            r2, s2 = (r1 + 1) % b, (s1 + 1) % a
            bv = mp.matrix(d, 1)
            av = mp.matrix(d, 1)
            for u in range(a):
                bv[r1 + u * b] = mp.exp(2j * mp.pi * s1 * u / a)
                av[r2 + u * b] = mp.exp(2j * mp.pi * s2 * u / a)
            As.append(av)
            Bs.append(bv)
        sab_z, scd_z = eval_condprob_from_states(d, [mp.mpf(1) / K] * K, As, Bs, F)
        assert abs(sab_z + scd_z) < mp.mpf("1e-50")
    print("  PASS: Theorem 4 verified at 55 digits (universal rational family + d=3 opt + composite zero).")

    # 3. Theorem 5: CondProb upper bound (4 <= d <= 14 finite-eps 3-scale + d=15,20,50 Golden-Ratio + d=4 exact flag)
    print("[3/4] Checking Theorem 5 CondProb upper bound at 55 digits...")
    zf5_map = {item["d"]: item for item in zf["theorem_5"]["small_d_4_14"]}
    for d in range(4, 15):
        F = fourier_matrix(d)
        b0 = (F[:, 0] - F[:, 2]) / mp.sqrt(2)
        b1 = (F[:, 0] - F[:, 1]) / mp.sqrt(2)
        wB0 = [mp.mpf(0)] + [4 * mp.cos(mp.pi * j / d) ** 2 / (1 + 4 * mp.cos(mp.pi * j / d) ** 2) for j in range(1, d)]
        wB1 = [mp.mpf(0)] + [1 / (1 + 4 * mp.cos(mp.pi * j / d) ** 2) for j in range(1, d)]
        M0 = mp.diag(wB0) + mp.mpf("0.5") * (F[:, 0] * F[:, 0].H) + (F[:, 2] * F[:, 2].H)
        M1 = mp.diag(wB1) + mp.mpf("0.5") * (F[:, 0] * F[:, 0].H) + (F[:, 1] * F[:, 1].H)
        a0 = F[:, 2]
        a1 = F[:, 1]
        for _ in range(4):
            a0 = M0 * a0
            a1 = M1 * a1
        eps = mp.mpf(1) / 10000
        ws = [mp.mpf("0.5"), mp.mpf("0.5"), eps] + [eps**2] * (d - 3)
        Z = sum(ws)
        ws = [w / Z for w in ws]
        e0 = mp.matrix([1] + [0] * (d - 1))
        As = [a0, a1, e0] + [F[:, k] for k in range(3, d)]
        Bs = [b0, b1, F[:, 0]] + [F[:, k] for k in range(3, d)]
        sab, scd = eval_condprob_from_states(d, ws, As, Bs, F)
        assert sab + scd > d + 1
        assert 0 <= sab - mp.mpf(zf5_map[d]["S_AB_lo"]) < mp.mpf("2e-8")
        assert 0 <= scd - mp.mpf(zf5_map[d]["S_CD_lo"]) < mp.mpf("2e-8")
        assert 0 <= (sab + scd) - mp.mpf(zf5_map[d]["sum_lo"]) < mp.mpf("2e-8")
        assert 0 <= (sab + scd - (d + 1)) - mp.mpf(zf5_map[d]["excess_lo"]) < mp.mpf("2e-8")
        hp_out["condprob_upper"][f"d{d}"] = {
            "S_AB": mp.nstr(sab, 12),
            "S_CD": mp.nstr(scd, 12),
            "sum": mp.nstr(sab + scd, 12),
            "excess": mp.nstr(sab + scd - (d + 1), 12),
        }
        # Full-rank depolarized verification for d = 4, 5
        if d in (4, 5):
            sab_fr, scd_fr = eval_condprob_from_states(d, ws, As, Bs, F, mp.mpf("1e-10"))
            assert sab_fr + scd_fr > d + 1
            hp_out["full_rank"][f"condprob_upper_d{d}_eta1e10"] = mp.nstr(sab_fr + scd_fr, 12)

    # Golden-Ratio Poisson summation verification at 55 digits for d = 15, 20, 50
    phi = (1 + mp.sqrt(5)) / 2
    r = -phi ** (-2)
    for d in [15, 20, 50]:
        vals = [1 / (3 + 2 * mp.cos(2 * mp.pi * j / d)) for j in range(d)]
        m1_num = sum(vals) / d
        m2_num = sum(v * v for v in vals) / d
        m1_ex = (1 / mp.sqrt(5)) * (1 + r**d) / (1 - r**d)
        m2_ex = (3 / (5 * mp.sqrt(5))) * (1 + r**d) / (1 - r**d) + 2 * d * (r**d) / (5 * (1 - r**d) ** 2)
        assert abs(m1_num - m1_ex) < mp.mpf("1e-50")
        assert abs(m2_num - m2_ex) < mp.mpf("1e-50")

    # Exact d=4 Dirac-comb flag at 55 digits:
    # Level 0: (|0>+|2>)/sqrt(2) x (|0>+|2>)/sqrt(2)
    # Level 1: a1 = (-i/2, 3/2, i/2, -1/2), b1 = (1, i, 0, 0)
    # Level 2: a2 = |3>, b2 = (1, 0, 0, -i)
    # Level 3: a3 = |~3>, b3 = |~3>
    a0_f = mp.matrix([1, 0, 1, 0])
    b0_f = mp.matrix([1, 0, 1, 0])
    a1_f = mp.matrix([-0.5j, 1.5, 0.5j, -0.5])
    b1_f = mp.matrix([1, 1j, 0, 0])
    a2_f = mp.matrix([0, 0, 0, 1])
    b2_f = mp.matrix([1, 0, 0, -1j])
    a3_f = F4[:, 3]
    b3_f = F4[:, 3]
    eps = mp.mpf(1) / 10000
    ws_f = [mp.mpf(1), eps, eps**2, eps**3]
    ws_f = [w / sum(ws_f) for w in ws_f]
    sab_f, scd_f = eval_condprob_from_states(4, ws_f, [a0_f, a1_f, a2_f, a3_f], [b0_f, b1_f, b2_f, b3_f], F4)
    assert abs((sab_f + scd_f) - mp.mpf(zf["theorem_5"]["d4_flag_exact"])) < mp.mpf("1e-9")
    hp_out["condprob_upper"]["d4_flag_eps1e4"] = mp.nstr(sab_f + scd_f, 15)
    print("  PASS: Theorem 5 verified at 55 digits (d=4..14, Golden-Ratio d=15,20,50, d=4 exact flag).")

    out_path = os.path.join(base_dir, "hp_results.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(hp_out, f, indent=2)
    print("[4/4] HP_ALL_PASS -- Wrote", out_path)


if __name__ == "__main__":
    main()
