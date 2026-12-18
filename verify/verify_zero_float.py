"""
Layer 1: Zero-float exact rational & pure-Q interval verification for:
  Complete All-Dimension Resolution of the Maccone-Bruss-Macchiavello
  Complementary Pearson-Correlation and Conditional-Probability Conjectures.

AST policy: (0, 0, 0) -- zero float literals, zero float() calls, zero
float/numpy/scipy/math/mpmath imports. Uses ONLY Python int, fractions.Fraction,
and self-contained rigorous rational interval arithmetic (QInterval).
"""

import json
import os
from fractions import Fraction


# ============================================================================
# 1. Self-contained exact rational interval arithmetic (QInterval & CInterval)
# ============================================================================

class QInterval:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        lo_f = lo if isinstance(lo, Fraction) else Fraction(lo)
        hi_f = lo_f if hi is None else (hi if isinstance(hi, Fraction) else Fraction(hi))
        assert lo_f <= hi_f, f"Invalid interval [{lo_f}, {hi_f}]"
        self.lo = lo_f
        self.hi = hi_f

    def __add__(self, other):
        o = other if isinstance(other, QInterval) else QInterval(other)
        return QInterval(self.lo + o.lo, self.hi + o.hi)

    def __radd__(self, other):
        return self.__add__(other)

    def __sub__(self, other):
        o = other if isinstance(other, QInterval) else QInterval(other)
        return QInterval(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, other):
        o = other if isinstance(other, QInterval) else QInterval(other)
        return o.__sub__(self)

    def __neg__(self):
        return QInterval(-self.hi, -self.lo)

    def __mul__(self, other):
        o = other if isinstance(other, QInterval) else QInterval(other)
        p1 = self.lo * o.lo
        p2 = self.lo * o.hi
        p3 = self.hi * o.lo
        p4 = self.hi * o.hi
        return QInterval(min(p1, p2, p3, p4), max(p1, p2, p3, p4))

    def __rmul__(self, other):
        return self.__mul__(other)

    def sqr(self):
        if self.lo <= 0 <= self.hi:
            m = max(-self.lo, self.hi)
            return QInterval(Fraction(0), m * m)
        a = self.lo * self.lo
        b = self.hi * self.hi
        return QInterval(min(a, b), max(a, b))

    def inv(self):
        assert self.lo > 0 or self.hi < 0, f"Interval contains zero: [{self.lo}, {self.hi}]"
        return QInterval(Fraction(1, 1) / self.hi, Fraction(1, 1) / self.lo)

    def __truediv__(self, other):
        o = other if isinstance(other, QInterval) else QInterval(other)
        return self * o.inv()

    def compress(self, bits=120):
        """Outward-rounded dyadic compression to prevent denominator blowup."""
        scale = 1 << bits
        lo_num = (self.lo.numerator * scale) // self.lo.denominator
        hi_num = -((-self.hi.numerator * scale) // self.hi.denominator)
        return QInterval(Fraction(lo_num, scale), Fraction(hi_num, scale))


class CInterval:
    __slots__ = ("re", "im")

    def __init__(self, re, im=None):
        self.re = re if isinstance(re, QInterval) else QInterval(re)
        self.im = QInterval(0) if im is None else (im if isinstance(im, QInterval) else QInterval(im))

    def __add__(self, o):
        return CInterval(self.re + o.re, self.im + o.im)

    def __sub__(self, o):
        return CInterval(self.re - o.re, self.im - o.im)

    def __mul__(self, o):
        if isinstance(o, (QInterval, Fraction, int)):
            oq = o if isinstance(o, QInterval) else QInterval(o)
            return CInterval(self.re * oq, self.im * oq)
        return CInterval(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def conj(self):
        return CInterval(self.re, -self.im)

    def abs2(self):
        return self.re.sqr() + self.im.sqr()

    def compress(self, bits=120):
        return CInterval(self.re.compress(bits), self.im.compress(bits))


def isqrt_exact(n):
    assert n >= 0
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


def q_sqrt_interval(q, bits=120):
    """Rigorous rational interval enclosing sqrt(q) for Fraction q >= 0."""
    qf = q if isinstance(q, Fraction) else Fraction(q)
    assert qf >= 0
    if qf == 0:
        return QInterval(0)
    scale = 1 << bits
    num_scaled = qf.numerator * scale * scale
    den = qf.denominator
    lo_int = isqrt_exact(num_scaled // den)
    hi_int = lo_int if lo_int * lo_int * den == num_scaled else lo_int + 1
    assert lo_int * lo_int * den <= num_scaled
    assert hi_int * hi_int * den >= num_scaled
    return QInterval(Fraction(lo_int, scale), Fraction(hi_int, scale))


def atan_recip_interval(m, terms=35):
    """Rigorous alternating Taylor enclosure for arctan(1/m), integer m >= 2."""
    assert m >= 2
    s = Fraction(0)
    inv_m = Fraction(1, m)
    pow_x = inv_m
    inv_m2 = inv_m * inv_m
    for k in range(terms):
        term = pow_x / (2 * k + 1)
        if k % 2 == 0:
            s += term
        else:
            s -= term
        pow_x *= inv_m2
    rem = pow_x / (2 * terms + 1)
    if terms % 2 == 0:
        return QInterval(s, s + rem).compress(160)
    else:
        return QInterval(s - rem, s).compress(160)


# Machin formula: pi = 16*atan(1/5) - 4*atan(1/239)
PI_IV = (atan_recip_interval(5, 45) * 16 - atan_recip_interval(239, 25) * 4).compress(160)


def cos_sin_interval(x_iv, terms=18):
    """Rigorous Taylor enclosure for (cos(x), sin(x)) for any QInterval x_iv.
    Reduces modulo 2*pi, then halves angle until |y| <= 1/2 (< 1) before Taylor evaluation."""
    two_pi = PI_IV * 2
    mid = (x_iv.lo + x_iv.hi) / 2
    two_pi_mid = (two_pi.lo + two_pi.hi) / 2
    q_approx = mid / two_pi_mid
    k = q_approx.numerator // q_approx.denominator
    if q_approx - k > Fraction(1, 2):
        k += 1
    y = x_iv - two_pi * k
    halvings = 0
    while max(abs(y.lo), abs(y.hi)) > Fraction(1, 2):
        y = y * Fraction(1, 2)
        halvings += 1
    assert abs(y.lo) < 1 and abs(y.hi) < 1, "Angle reduction must satisfy |y| < 1"

    y2 = y.sqr()
    c_sum = QInterval(1)
    s_sum = y
    y_pow_even = QInterval(1)
    y_pow_odd = y
    fact_even = 1
    fact_odd = 1
    for n in range(1, terms):
        y_pow_even = (y_pow_even * y2).compress(150)
        fact_even *= (2 * n - 1) * (2 * n)
        t_even = y_pow_even * Fraction(1, fact_even)
        c_sum = c_sum + t_even if n % 2 == 0 else c_sum - t_even

        y_pow_odd = (y_pow_odd * y2).compress(150)
        fact_odd *= (2 * n) * (2 * n + 1)
        t_odd = y_pow_odd * Fraction(1, fact_odd)
        s_sum = s_sum + t_odd if n % 2 == 0 else s_sum - t_odd

    ymax = max(abs(y.lo), abs(y.hi))
    f_c = 1
    for i in range(1, 2 * terms + 1):
        f_c *= i
    f_s = f_c * (2 * terms + 1)
    rem_c = (ymax ** (2 * terms)) / f_c
    rem_s = (ymax ** (2 * terms + 1)) / f_s
    c = QInterval(c_sum.lo - rem_c, c_sum.hi + rem_c).compress(140)
    s = QInterval(s_sum.lo - rem_s, s_sum.hi + rem_s).compress(140)

    for _ in range(halvings):
        c_new = (c.sqr() * 2 - 1).compress(130)
        s_new = (s * c * 2).compress(130)
        c, s = c_new, s_new
    return c, s


def root_of_unity_table(d):
    """Return list [omega^0, ..., omega^{d-1}] as CInterval for omega = exp(2*pi*i/d)."""
    tbl = [CInterval(QInterval(1), QInterval(0))]
    for r in range(1, d):
        ang = PI_IV * Fraction(2 * r, d)
        c, s = cos_sin_interval(ang)
        tbl.append(CInterval(c, s))
    return tbl


def q_floor_str(q, digits=10):
    """Exact directed-downward decimal string s satisfying Fraction(s) <= q."""
    qf = q.lo if isinstance(q, QInterval) else Fraction(q)
    scale = 10 ** digits
    scaled = (qf.numerator * scale) // qf.denominator
    neg = scaled < 0
    mag = -scaled if neg else scaled
    s = f"{'-' if neg else ''}{mag // scale}.{mag % scale:0{digits}d}"
    assert Fraction(s) <= qf, f"Floor violation: {s} > {qf}"
    return s


def q_ceil_str(q, digits=10):
    """Exact directed-upward decimal string s satisfying Fraction(s) >= q."""
    qf = q.hi if isinstance(q, QInterval) else Fraction(q)
    scale = 10 ** digits
    scaled = -((-qf.numerator * scale) // qf.denominator)
    neg = scaled < 0
    mag = -scaled if neg else scaled
    s = f"{'-' if neg else ''}{mag // scale}.{mag % scale:0{digits}d}"
    assert Fraction(s) >= qf, f"Ceil violation: {s} < {qf}"
    return s


def iv_to_dec_str(iv, digits=12):
    """Convert QInterval midpoint to nearest-rounded decimal string without float."""
    mid = (iv.lo + iv.hi) / 2
    neg = mid < 0
    if neg:
        mid = -mid
    scale = 10 ** digits
    scaled = (mid.numerator * scale + mid.denominator // 2) // mid.denominator
    int_part = scaled // scale
    frac_part = scaled % scale
    return f"{'-' if neg else ''}{int_part}.{frac_part:0{digits}d}"


# ============================================================================
# 2. Theorem 1 & Theorem 2: Exact-Q checks for d = 2 (Qubits, 2-MUB & 3-MUB)
# ============================================================================

def verify_theorems_1_2():
    print("[1/5] Verifying Theorems 1 & 2 (Qubits d=2 exact-Q identities)...")
    grid = [Fraction(a, 10) for a in range(10)]
    for s in grid + [Fraction(1)]:
        for m in grid:
            if m <= s:
                assert (s - m) / (1 - m) <= s

    u_list_2 = [
        (Fraction(3, 5), Fraction(4, 5)),
        (Fraction(5, 13), Fraction(-12, 13)),
        (Fraction(8, 17), Fraction(15, 17)),
    ]
    m_list_2 = [
        (Fraction(1, 2), Fraction(1, 3)),
        (Fraction(7, 10), Fraction(-1, 5)),
        (Fraction(-4, 5), Fraction(2, 5)),
    ]
    for u in u_list_2:
        assert sum(x * x for x in u) == 1
        for m in m_list_2:
            s_rhs = Fraction(1) + sum(m[j] * (u[j] + m[j]) / (1 - m[j] * m[j]) for j in range(2))
            s_lhs = sum((u[j] + m[j]) ** 2 / ((1 - m[j] * m[j]) ** 2) for j in range(2))
            rhs_sos = ((m[1] * u[0] + m[0] * u[1] + m[0] * m[1]) ** 2) / ((1 - m[0] ** 2) * (1 - m[1] ** 2))
            assert s_rhs * s_rhs - s_lhs == rhs_sos
            assert s_rhs > 0 and rhs_sos >= 0

    u_list_3 = [
        (Fraction(2, 3), Fraction(2, 3), Fraction(1, 3)),
        (Fraction(2, 7), Fraction(-3, 7), Fraction(6, 7)),
        (Fraction(1, 9), Fraction(4, 9), Fraction(-8, 9)),
    ]
    m_list_3 = [
        (Fraction(1, 2), Fraction(1, 3), Fraction(1, 4)),
        (Fraction(3, 5), Fraction(-2, 5), Fraction(1, 5)),
        (Fraction(-1, 2), Fraction(-1, 2), Fraction(1, 2)),
    ]
    for u in u_list_3:
        assert sum(x * x for x in u) == 1
        for m in m_list_3:
            s_rhs = Fraction(1) + sum(m[j] * (u[j] + m[j]) / (1 - m[j] * m[j]) for j in range(3))
            s_lhs = sum((u[j] + m[j]) ** 2 / ((1 - m[j] * m[j]) ** 2) for j in range(3))
            pairs = Fraction(0)
            for i in range(3):
                for j in range(i + 1, 3):
                    num = (m[j] * u[i] + m[i] * u[j] + m[i] * m[j]) ** 2 + (m[i] * m[j]) ** 2 * (1 - u[i] ** 2 - u[j] ** 2)
                    pairs += num / ((1 - m[i] ** 2) * (1 - m[j] ** 2))
            assert s_rhs * s_rhs - s_lhs == pairs
            assert s_rhs > 0 and pairs >= 0
    print("  PASS: Theorems 1 & 2 exact-Q identities verified (n=2 and n=3).")


# ============================================================================
# 3. Theorem 3: Pearson Refutation (all d >= 3) & Asymptotic Saturation -> 2
# ============================================================================

def eval_pearson_exact_d3():
    """Exact-Q certificate at d = 3:
    |psi1~> = (5, 3*w^2, w), |psi2~> = (1, 3, 5), weight (1/2, 1/2),
    A = B = diag(0, 1, 2), C = D = F_3 A F_3^*."""
    pA1 = [Fraction(25, 35), Fraction(9, 35), Fraction(1, 35)]
    pA2 = [Fraction(1, 35), Fraction(9, 35), Fraction(25, 35)]
    pC1 = [Fraction(4, 35), Fraction(4, 35), Fraction(27, 35)]
    pC2 = [Fraction(27, 35), Fraction(4, 35), Fraction(4, 35)]
    assert sum(pA1) == 1 and sum(pA2) == 1 and sum(pC1) == 1 and sum(pC2) == 1

    def cyc3_norm2(a, b, c):
        return a * a + b * b + c * c - a * b - b * c - c * a

    assert cyc3_norm2(5, 1, 3) == 12
    assert cyc3_norm2(5, 3, 1) == 12
    assert (5 + 3 + 1) ** 2 == 81
    assert cyc3_norm2(1, 5, 3) == 12
    assert cyc3_norm2(1, 3, 5) == 12

    muA1 = sum(j * pA1[j] for j in range(3))
    muA2 = sum(j * pA2[j] for j in range(3))
    EA = (muA1 + muA2) / 2
    VA = (sum(j * j * pA1[j] for j in range(3)) + sum(j * j * pA2[j] for j in range(3))) / 2 - EA * EA
    CAB = ((muA1 * muA1 + muA2 * muA2) / 2 - EA * EA) / VA

    muC1 = sum(j * pC1[j] for j in range(3))
    muC2 = sum(j * pC2[j] for j in range(3))
    EC = (muC1 + muC2) / 2
    VC = (sum(j * j * pC1[j] for j in range(3)) + sum(j * j * pC2[j] for j in range(3))) / 2 - EC * EC
    CCD = ((muC1 * muC1 + muC2 * muC2) / 2 - EC * EC) / VC

    assert CAB == Fraction(288, 455)
    assert CCD == Fraction(529, 1085)
    assert CAB + CCD == Fraction(3161, 2821)
    assert CAB * CCD == Fraction(152352, 493675)
    assert CAB + CCD > 1
    assert CAB * CCD > Fraction(1, 4)
    return {
        "d": 3,
        "C_AB": str(CAB),
        "C_CD": str(CCD),
        "sum": str(CAB + CCD),
        "prod": str(CAB * CCD),
        "sum_dec": iv_to_dec_str(QInterval(CAB + CCD), 10),
        "prod_dec": iv_to_dec_str(QInterval(CAB * CCD), 10),
    }


def eval_pearson_exact_d4():
    """Exact-Q certificate at d = 4:
    |psi1~> = (3, 2, 1, 0), |psi2~> = (0, -i, -2, 3i),
    A = B = diag(0, 1, 2, 3), C = D = F_4 A F_4^*."""
    m_i = [(1, 0), (0, -1), (-1, 0), (0, 1)]

    def cmul(z1, z2):
        return (z1[0] * z2[0] - z1[1] * z2[1], z1[0] * z2[1] + z1[1] * z2[0])

    v1 = [(3, 0), (2, 0), (1, 0), (0, 0)]
    v2 = [(0, 0), (0, -1), (-2, 0), (0, 3)]
    norm1 = sum(z[0] ** 2 + z[1] ** 2 for z in v1)
    norm2 = sum(z[0] ** 2 + z[1] ** 2 for z in v2)
    assert norm1 == 14 and norm2 == 14
    pA1 = [Fraction(z[0] ** 2 + z[1] ** 2, norm1) for z in v1]
    pA2 = [Fraction(z[0] ** 2 + z[1] ** 2, norm2) for z in v2]

    def fourier_probs_d4(v, norm):
        ps = []
        for k in range(4):
            s_re, s_im = 0, 0
            for j in range(4):
                w = m_i[(k * j) % 4]
                pr = cmul(w, v[j])
                s_re += pr[0]
                s_im += pr[1]
            ps.append(Fraction(s_re * s_re + s_im * s_im, 4 * norm))
        assert sum(ps) == 1
        return ps

    pC1 = fourier_probs_d4(v1, norm1)
    pC2 = fourier_probs_d4(v2, norm2)
    muA1 = sum(j * pA1[j] for j in range(4))
    muA2 = sum(j * pA2[j] for j in range(4))
    EA = (muA1 + muA2) / 2
    VA = (sum(j * j * pA1[j] for j in range(4)) + sum(j * j * pA2[j] for j in range(4))) / 2 - EA * EA
    CAB = ((muA1 * muA1 + muA2 * muA2) / 2 - EA * EA) / VA

    muC1 = sum(j * pC1[j] for j in range(4))
    muC2 = sum(j * pC2[j] for j in range(4))
    EC = (muC1 + muC2) / 2
    VC = (sum(j * j * pC1[j] for j in range(4)) + sum(j * j * pC2[j] for j in range(4))) / 2 - EC * EC
    CCD = ((muC1 * muC1 + muC2 * muC2) / 2 - EC * EC) / VC

    assert CAB + CCD > 1
    assert CAB * CCD > Fraction(1, 4)
    return {
        "d": 4,
        "C_AB": str(CAB),
        "C_CD": str(CCD),
        "sum": str(CAB + CCD),
        "prod": str(CAB * CCD),
        "sum_dec": iv_to_dec_str(QInterval(CAB + CCD), 10),
        "prod_dec": iv_to_dec_str(QInterval(CAB * CCD), 10),
    }


def eval_fejer_pearson_interval(d):
    """Rigorous QInterval certification of the Fejer-triangle rank-2 separable state
    for integer d >= 5 with L = min((d-1)//2, max(1, isqrt(d)//2)) and k1 = d//4."""
    L = max(1, isqrt_exact(d) // 2)
    if 2 * L >= d:
        L = (d - 1) // 2
    k1 = d // 4
    k2 = d - 1 - k1

    r1 = [max(0, L + 1 - abs(j - L)) for j in range(d)]
    r2 = [max(0, L + 1 - abs(j - (d - 1 - L))) for j in range(d)]
    norm2 = sum(x * x for x in r1)
    assert norm2 == (L + 1) * (2 * (L + 1) ** 2 + 1) // 3
    assert sum(x * x for x in r2) == norm2

    pA1 = [Fraction(x * x, norm2) for x in r1]
    pA2 = [Fraction(x * x, norm2) for x in r2]
    muA1 = sum(j * pA1[j] for j in range(d))
    muA2 = sum(j * pA2[j] for j in range(d))
    assert muA1 == Fraction(L) and muA2 == Fraction(d - 1 - L)
    EA = Fraction(d - 1, 2)
    VA = (sum(j * j * pA1[j] for j in range(d)) + sum(j * j * pA2[j] for j in range(d))) / 2 - EA * EA
    CAB = ((muA1 * muA1 + muA2 * muA2) / 2 - EA * EA) / VA

    cos_tbl = [QInterval(1)]
    for s in range(1, d):
        c, _ = cos_sin_interval(PI_IV * Fraction(2 * s, d))
        cos_tbl.append(c)

    pC1 = []
    for k in range(d):
        amp = QInterval(L + 1)
        for t in range(1, L + 1):
            idx = (t * (k - k1)) % d
            amp = amp + cos_tbl[idx] * (2 * (L + 1 - t))
        pk = (amp.sqr() * Fraction(1, d * norm2)).compress(120)
        pC1.append(pk)

    pC2 = [pC1[d - 1 - k] for k in range(d)]
    sum_pC1 = QInterval(0)
    for pk in pC1:
        sum_pC1 = sum_pC1 + pk
    assert sum_pC1.lo <= 1 <= sum_pC1.hi, f"d={d}: sum_pC1={sum_pC1.lo}..{sum_pC1.hi}"

    muC1 = QInterval(0)
    eC1_2 = QInterval(0)
    eC2_2 = QInterval(0)
    for k in range(d):
        muC1 = muC1 + pC1[k] * k
        eC1_2 = eC1_2 + pC1[k] * (k * k)
        eC2_2 = eC2_2 + pC2[k] * (k * k)
    muC2 = QInterval(d - 1) - muC1
    EC = (muC1 + muC2) * Fraction(1, 2)
    VC = (eC1_2 + eC2_2) * Fraction(1, 2) - EC.sqr()
    covC = (muC1.sqr() + muC2.sqr()) * Fraction(1, 2) - EC.sqr()
    CCD = (covC / VC).compress(100)
    total = QInterval(CAB) + CCD
    prod = CCD * CAB
    assert total.lo > 1, f"d={d}: sum lower bound {total.lo} <= 1"
    assert prod.lo > Fraction(1, 4), f"d={d}: prod lower bound {prod.lo} <= 1/4"
    return {
        "d": d,
        "L": L,
        "k1": k1,
        "C_AB": str(CAB),
        "C_AB_lo": q_floor_str(CAB, 8),
        "C_CD_lo": q_floor_str(CCD, 8),
        "C_CD_hi": q_ceil_str(CCD, 8),
        "sum_lo": q_floor_str(total, 8),
        "prod_lo": q_floor_str(prod, 8),
    }


def verify_theorem_3():
    print("[2/5] Verifying Theorem 3 (Pearson all d >= 3)...")
    c3 = eval_pearson_exact_d3()
    c4 = eval_pearson_exact_d4()
    print(f"  d=3 EXACT Q: C_AB={c3['C_AB']}, C_CD={c3['C_CD']}, sum={c3['sum']} ({c3['sum_dec']}), prod={c3['prod']} ({c3['prod_dec']})")
    print(f"  d=4 EXACT Q: C_AB={c4['C_AB']}, C_CD={c4['C_CD']}, sum={c4['sum']} ({c4['sum_dec']}), prod={c4['prod']} ({c4['prod_dec']})")

    for L in range(1, 51):
        m = L + 1
        norm2 = sum((m - abs(t)) ** 2 for t in range(-L, L + 1))
        num = sum((t * t) * ((m - abs(t)) ** 2) for t in range(-L, L + 1))
        assert norm2 == m * (2 * m * m + 1) // 3
        assert num == m * (m * m - 1) * (m * m + 1) // 15
        assert Fraction(num, norm2) < Fraction(m * m, 10)

    fejer_certs = []
    for d in range(5, 45):
        fejer_certs.append(eval_fejer_pearson_interval(d))
    print(f"  PASS: Certified all 5 <= d <= 44 via pure-Q interval arithmetic (d=5 sum_lo={fejer_certs[0]['sum_lo']}, d=44 sum_lo={fejer_certs[-1]['sum_lo']}).")

    s2d = q_sqrt_interval(90)
    dA_45 = QInterval(22) - s2d
    varA_45 = (s2d + 1).sqr() * Fraction(1, 10)
    CAB_45 = dA_45.sqr() / (dA_45.sqr() + varA_45)
    assert CAB_45.lo > Fraction(93, 100)
    ec_45 = Fraction(3 * 45, 8)
    gap_45 = QInterval(7) - q_sqrt_interval(ec_45)
    assert gap_45.lo > 0
    CCD_45 = gap_45.sqr() / (gap_45.sqr() + ec_45)
    assert CCD_45.lo > Fraction(33, 100)
    assert (CAB_45 + CCD_45).lo > Fraction(5, 4)
    assert (CAB_45 * CCD_45).lo > Fraction(3, 10)
    print(f"  PASS: Analytic tail d >= 45 certified at boundary (C_AB_lb={iv_to_dec_str(CAB_45, 6)}, C_CD_lb={iv_to_dec_str(CCD_45, 6)}).")
    return {"d3": c3, "d4": c4, "fejer_5_44": fejer_certs}


# ============================================================================
# 4. Theorem 4: CondProb Lower-Bound Refutation (all d >= 3) & Composite Zero
# ============================================================================

def verify_theorem_4():
    print("[3/5] Verifying Theorem 4 (CondProb lower bound all d >= 3 & composite zero)...")
    for d in range(3, 101):
        val = Fraction(2, 3 * d + 2) + Fraction(2, d)
        assert val <= Fraction(28, 33) < 1

    for d in range(3, 13):
        omegas = root_of_unity_table(d)
        inv_2 = Fraction(1, 2)
        inv_dm2 = Fraction(1, d - 2)
        inv_d = Fraction(1, d)
        pA1 = [Fraction(0), Fraction(0)] + [inv_dm2] * (d - 2)
        pB1 = [inv_2, inv_2] + [Fraction(0)] * (d - 2)
        pA0 = [inv_2, inv_2] + [Fraction(0)] * (d - 2)
        pB0 = [inv_d] * d
        w1, w0 = Fraction(3, 4), Fraction(1, 4)
        SAB = Fraction(0)
        for j in range(d):
            pb = w1 * pB1[j] + w0 * pB0[j]
            assert pb > 0
            SAB += (w1 * pA1[j] * pB1[j] + w0 * pA0[j] * pB0[j]) / pb
        assert SAB == Fraction(2, 3 * d + 2)

        SCD = QInterval(0)
        for k in range(d):
            s_a1 = CInterval(0)
            for j in range(2, d):
                s_a1 = s_a1 + omegas[(-j * k) % d]
            pC1_k = s_a1.abs2() * Fraction(1, d * (d - 2))
            diff_k = CInterval(1) - omegas[(-k) % d]
            pD1_k = diff_k.abs2() * Fraction(1, 2 * d)
            if k == 0:
                assert diff_k.re.lo <= 0 <= diff_k.re.hi and diff_k.im.lo <= 0 <= diff_k.im.hi
            else:
                assert pD1_k.lo > 0
                SCD = SCD + pC1_k
        expected_scd = Fraction(2, d)
        assert SCD.lo <= expected_scd <= SCD.hi, f"d={d}: SCD={SCD.lo}..{SCD.hi}"

    for a, b in [(2, 2), (2, 3), (3, 3), (2, 5), (3, 4)]:
        d = a * b
        K = max(a, b)
        b_cov = set()
        d_cov = set()
        for t in range(K):
            r1, s1 = t % b, t % a
            r2, s2 = (r1 + 1) % b, (s1 + 1) % a
            supp_B = {r1 + u * b for u in range(a)}
            supp_A = {r2 + u * b for u in range(a)}
            supp_D = {s1 + v * a for v in range(b)}
            supp_C = {s2 + v * a for v in range(b)}
            assert supp_A.isdisjoint(supp_B)
            assert supp_C.isdisjoint(supp_D)
            b_cov |= supp_B
            d_cov |= supp_D
        assert len(b_cov) == d and len(d_cov) == d

    opt_d3 = QInterval(1) - q_sqrt_interval(Fraction(1, 3))
    assert opt_d3.hi < Fraction(43, 100)
    print(f"  PASS: Theorem 4 verified (d=3..100 exact formula, d=3..12 direct QInterval, composite exact zero, d=3 opt={iv_to_dec_str(opt_d3, 10)}).")
    return {"d3_rational_sum": str(Fraction(28, 33)), "d3_opt_limit": iv_to_dec_str(opt_d3, 12)}


# ============================================================================
# 5. Theorem 5: CondProb Upper-Bound Refutation (all d >= 4) & Composite Flag
# ============================================================================

def verify_theorem_5_small_d(d):
    """Rigorous QInterval certification of the explicit 3-scale separable state
    rho_d(eps) at eps = 1/10000 with explicit M^4-power-iteration trial vectors."""
    omegas = root_of_unity_table(d)
    wB0 = [QInterval(0)]
    wB1 = [QInterval(0)]
    for j in range(1, d):
        c2_4 = QInterval(2) + omegas[j].re * 2
        denom = QInterval(1) + c2_4
        wB0.append((c2_4 / denom).compress(110))
        wB1.append((QInterval(1) / denom).compress(110))

    def apply_M(v, wB, ks):
        s0 = CInterval(0)
        sk = CInterval(0)
        for l in range(d):
            s0 = s0 + v[l]
            sk = sk + v[l] * omegas[(-l * ks) % d]
        s0 = s0 * Fraction(1, 2 * d)
        sk = sk * Fraction(1, d)
        out = []
        for j in range(d):
            val = v[j] * wB[j] + s0 + sk * omegas[(j * ks) % d]
            out.append(val.compress(100))
        return out

    a0 = [omegas[(2 * j) % d] for j in range(d)]
    a1 = [omegas[(1 * j) % d] for j in range(d)]
    for _ in range(4):
        a0 = apply_M(a0, wB0, 2)
        a1 = apply_M(a1, wB1, 1)

    def state_probs(v):
        n2 = QInterval(0)
        for j in range(d):
            n2 = n2 + v[j].abs2()
        inv_n2 = n2.inv().compress(100)
        pA = [(v[j].abs2() * inv_n2).compress(100) for j in range(d)]
        pC = []
        inv_dn2 = (inv_n2 * Fraction(1, d)).compress(100)
        for k in range(d):
            s = CInterval(0)
            for j in range(d):
                s = s + v[j] * omegas[(-j * k) % d]
            pC.append((s.abs2() * inv_dn2).compress(100))
        return pA, pC

    pA0, pC0 = state_probs(a0)
    pA1, pC1 = state_probs(a1)

    pB0 = [((QInterval(1) - omegas[(2 * j) % d].re) * Fraction(1, d)).compress(100) for j in range(d)]
    pB1 = [((QInterval(1) - omegas[j].re) * Fraction(1, d)).compress(100) for j in range(d)]
    pB0[0] = QInterval(0)
    pB1[0] = QInterval(0)
    pD0 = [QInterval(Fraction(1, 2)) if k in (0, 2) else QInterval(0) for k in range(d)]
    pD1 = [QInterval(Fraction(1, 2)) if k in (0, 1) else QInterval(0) for k in range(d)]

    eps = Fraction(1, 10000)
    eps2 = eps * eps
    inv_d = Fraction(1, d)

    SAB = QInterval(0)
    for j in range(d):
        num = pA0[j] * pB0[j] * Fraction(1, 2) + pA1[j] * pB1[j] * Fraction(1, 2)
        den = pB0[j] * Fraction(1, 2) + pB1[j] * Fraction(1, 2)
        den = den + eps * inv_d
        if j == 0:
            num = num + eps * inv_d
        den = den + (d - 3) * eps2 * inv_d
        num = num + (d - 3) * eps2 * inv_d * inv_d
        assert den.lo > 0
        SAB = SAB + (num / den).compress(90)

    SCD = QInterval(0)
    for k in range(d):
        if k >= 3:
            SCD = SCD + QInterval(1)
        else:
            num = pC0[k] * pD0[k] * Fraction(1, 2) + pC1[k] * pD1[k] * Fraction(1, 2)
            den = pD0[k] * Fraction(1, 2) + pD1[k] * Fraction(1, 2)
            if k == 0:
                num = num + eps * inv_d
                den = den + eps
            assert den.lo > 0
            SCD = SCD + (num / den).compress(90)

    tot = (SAB + SCD).compress(80)
    assert tot.lo > d + 1, f"d={d}: tot.lo={tot.lo} <= {d+1}"
    return {
        "d": d,
        "eps": "1/10000",
        "S_AB_lo": q_floor_str(SAB, 8),
        "S_CD_lo": q_floor_str(SCD, 8),
        "sum_lo": q_floor_str(tot, 8),
        "sum_hi": q_ceil_str(tot, 8),
        "excess_lo": q_floor_str(tot.lo - (d + 1), 8),
    }


def verify_theorem_5():
    print("[4/5] Verifying Theorem 5 (CondProb upper bound all d >= 4 & composite flag)...")
    certs = []
    for d in range(4, 15):
        certs.append(verify_theorem_5_small_d(d))
    print(f"  PASS: Certified all 4 <= d <= 14 finite-eps separable states (d=4 sum_lo={certs[0]['sum_lo']}, d=5 sum_lo={certs[1]['sum_lo']}, d=14 sum_lo={certs[-1]['sum_lo']}).")

    sqrt5 = q_sqrt_interval(5, 140)
    abs_r = (QInterval(3) - sqrt5) * Fraction(1, 2)
    r15_hi = abs_r.hi ** 15
    assert r15_hi < Fraction(1, 1000000)
    eps_r = QInterval(-r15_hi, r15_hi)
    ratio_r = (QInterval(1) + eps_r) / (QInterval(1) - eps_r)
    s1_iv = (QInterval(1) / sqrt5) * ratio_r
    assert Fraction(16, 15) * abs_r.hi < 1
    tail2_hi = Fraction(2 * 15, 5) * r15_hi / ((1 - r15_hi) ** 2)
    s2_iv = (QInterval(Fraction(3, 5)) / sqrt5) * ratio_r + QInterval(-tail2_hi, tail2_hi)
    inv_d_iv = QInterval(0, Fraction(1, 15))
    wb1_iv = s1_iv - inv_d_iv * Fraction(1, 5)
    ew1_2_iv = s2_iv - inv_d_iv * Fraction(1, 25)
    var1_iv = ew1_2_iv - wb1_iv.sqr()
    diff_v0 = QInterval(1) - inv_d_iv - wb1_iv * 2
    assert diff_v0.lo > 0, f"diff_v0.lo={diff_v0.lo}"
    sum_var_lo = 2 * var1_iv.lo
    assert sum_var_lo > Fraction(13, 100), f"sum_var_lo={sum_var_lo}"
    wb0_iv = QInterval(1) - inv_d_iv - wb1_iv
    a0_hi = 1 + wb0_iv.hi
    a1_hi = 1 + wb1_iv.hi
    var0_hi = var1_iv.hi + Fraction(1, 15) * diff_v0.hi
    assert a0_hi < Fraction(8, 5) and a1_hi < Fraction(3, 2)
    assert var0_hi < Fraction(3, 25) and var1_iv.hi < Fraction(3, 25)
    assert a0_hi * a0_hi + 4 * var0_hi < (Fraction(7, 2) - a0_hi) ** 2
    assert a1_hi * a1_hi + 4 * var1_iv.hi < (Fraction(7, 2) - a1_hi) ** 2
    assert Fraction(4, 7) * sum_var_lo > Fraction(1, 15)
    print(f"  PASS: Golden-Ratio analytic tail certified for ALL d >= 15 (var0+var1 >= {iv_to_dec_str(QInterval(sum_var_lo), 6)}, (4/7)*(v0+v1) > 1/15).")

    # Exact-Q finite-eps composite Dirac-comb flag at d = 4 achieving > 5.49 > 5 (limit 11/2):
    eps = Fraction(1, 10000)
    ws = [Fraction(1), eps, eps ** 2, eps ** 3]
    pA_4 = [
        [Fraction(1, 2), Fraction(0), Fraction(1, 2), Fraction(0)],
        [Fraction(1, 12), Fraction(3, 4), Fraction(1, 12), Fraction(1, 12)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4)],
    ]
    pB_4 = [
        [Fraction(1, 2), Fraction(0), Fraction(1, 2), Fraction(0)],
        [Fraction(1, 2), Fraction(1, 2), Fraction(0), Fraction(0)],
        [Fraction(1, 2), Fraction(0), Fraction(0), Fraction(1, 2)],
        [Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4)],
    ]
    pC_4 = [
        [Fraction(1, 2), Fraction(0), Fraction(1, 2), Fraction(0)],
        [Fraction(1, 12), Fraction(3, 4), Fraction(1, 12), Fraction(1, 12)],
        [Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
    ]
    pD_4 = [
        [Fraction(1, 2), Fraction(0), Fraction(1, 2), Fraction(0)],
        [Fraction(1, 4), Fraction(1, 2), Fraction(1, 4), Fraction(0)],
        [Fraction(1, 4), Fraction(1, 2), Fraction(1, 4), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
    ]
    for lst in [pA_4, pB_4, pC_4, pD_4]:
        for row in lst:
            assert sum(row) == 1
    SAB_4 = sum(
        sum(ws[r] * pA_4[r][j] * pB_4[r][j] for r in range(4)) / sum(ws[r] * pB_4[r][j] for r in range(4))
        for j in range(4)
    )
    SCD_4 = sum(
        sum(ws[r] * pC_4[r][k] * pD_4[r][k] for r in range(4)) / sum(ws[r] * pD_4[r][k] for r in range(4))
        for k in range(4)
    )
    flag_d4 = SAB_4 + SCD_4
    assert flag_d4 > Fraction(549, 100)
    print(f"  PASS: Exact-Q d=4 Dirac-comb flag at eps=1/10000 achieves S_AB+S_CD = {iv_to_dec_str(QInterval(flag_d4), 10)} > 5.49 > 5 (limit 11/2).")
    return {
        "small_d_4_14": certs,
        "golden_ratio_d15_sum_var_lo": q_floor_str(sum_var_lo, 8),
        "d4_flag_lo": q_floor_str(flag_d4, 10),
        "d4_flag_exact": iv_to_dec_str(QInterval(flag_d4), 10),
        "d4_flag_fraction": str(flag_d4),
    }


def main():
    print("=== ZERO-FLOAT VERIFICATION SUITE (AST 0,0,0) ===")
    verify_theorems_1_2()
    res3 = verify_theorem_3()
    res4 = verify_theorem_4()
    res5 = verify_theorem_5()
    out = {
        "status": "ZERO_FLOAT_ALL_PASS",
        "theorem_3": res3,
        "theorem_4": res4,
        "theorem_5": res5,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certified_constants.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print("[5/5] ALL ZERO-FLOAT CHECKS PASSED. Wrote", out_path)


if __name__ == "__main__":
    main()
