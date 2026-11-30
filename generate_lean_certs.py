#!/usr/bin/env python3
"""
Generate pure-Lean 4 Krawczyk certificates (zero `native_decide`, pure `decide +kernel`)
for ALL 78 nondegenerate planar N-vortex relative equilibria across N = 5, 6, 7, 8, 9,
plus exact rational pigeonhole squared-radius cuts separating all pairs modulo O(2) x S_N
and formal asymmetry + chirality checks for all 5 C_1 chiral crystals
(V8_14, V9_06, V9_14, V9_23, V9_29).

Every certificate is pre-validated in exact Python `fractions.Fraction` arithmetic
matching `VortexCert.valid` bit-for-bit before emitting `.lean` files.
"""

import json
import math
import os
from fractions import Fraction
import mpmath as mp
import numpy as np

mp.mp.dps = 120

ROOT = "/Users/ivanbesevic/Documents/work/planar-n-vortex-equilibria"
LEAN_DIR = os.path.join(ROOT, "lean", "PlanarVortex")


# Exact rational interval arithmetic matching Lean's `QIvl`
class QIvl:
    __slots__ = ("lo", "hi")

    def __init__(self, lo: Fraction, hi: Fraction):
        self.lo = lo
        self.hi = hi

    @staticmethod
    def const(q: Fraction):
        return QIvl(q, q)

    def add(self, b):
        return QIvl(self.lo + b.lo, self.hi + b.hi)

    def sub(self, b):
        return QIvl(self.lo - b.hi, self.hi - b.lo)

    def neg(self):
        return QIvl(-self.hi, -self.lo)

    def scale(self, c: Fraction):
        if c >= 0:
            return QIvl(c * self.lo, c * self.hi)
        return QIvl(c * self.hi, c * self.lo)

    def mul(self, b):
        ps = (self.lo * b.lo, self.lo * b.hi, self.hi * b.lo, self.hi * b.hi)
        return QIvl(min(ps), max(ps))

    def sq(self):
        lo = self.lo * self.lo if self.lo >= 0 else (self.hi * self.hi if self.hi <= 0 else Fraction(0))
        hi = max(self.lo * self.lo, self.hi * self.hi)
        return QIvl(lo, hi)


def floor_frac(q: Fraction) -> int:
    return q.numerator // q.denominator


def ceil_frac(q: Fraction) -> int:
    return -((-q.numerator) // q.denominator)


def int_scale_lo(a: int, lo: int, hi: int) -> int:
    return a * lo if a >= 0 else a * hi


def int_scale_hi(a: int, lo: int, hi: int) -> int:
    return a * hi if a >= 0 else a * lo


def int_abs_max(lo: int, hi: int) -> int:
    return max(-lo, hi)


def rotate_to_gauge(xs_mp, ys_mp):
    """Put largest-radius vortex at index 0 rotated onto the positive x-axis (x_0 > 0, y_0 = 0)."""
    N = len(xs_mp)
    r2s = [xs_mp[i] ** 2 + ys_mp[i] ** 2 for i in range(N)]
    i0 = max(range(N), key=lambda i: r2s[i])
    order = [i0] + [i for i in range(N) if i != i0]
    xs = [xs_mp[i] for i in order]
    ys = [ys_mp[i] for i in order]
    r0 = mp.sqrt(xs[0] ** 2 + ys[0] ** 2)
    c = xs[0] / r0
    s = ys[0] / r0
    nx = [c * x + s * y for x, y in zip(xs, ys)]
    ny = [-s * x + c * y for x, y in zip(xs, ys)]
    ny[0] = mp.mpf(0)
    return nx, ny


def analytic_jac_float(xs, ys):
    N = len(xs)
    d = 2 * N - 1
    J = np.zeros((d, d), dtype=np.float64)
    for i in range(N):
        J[i, i] -= 1.0
        if i >= 1:
            J[N + i - 1, N + i - 1] -= 1.0
        for j in range(N):
            if i == j:
                continue
            dx = xs[i] - xs[j]
            dy = ys[i] - ys[j]
            r2 = dx * dx + dy * dy
            r4 = r2 * r2
            jxx = (dy * dy - dx * dx) / r4
            jxy = (-2.0 * dx * dy) / r4
            J[i, i] += jxx
            J[i, j] -= jxx
            if i >= 1:
                J[i, N + i - 1] += jxy
                J[N + i - 1, i] += jxy
                J[N + i - 1, N + i - 1] -= jxx
            if j >= 1:
                J[i, N + j - 1] -= jxy
                J[N + j - 1, i] -= jxy
            if i >= 1 and j >= 1:
                J[N + i - 1, N + j - 1] += jxx
    return J


def build_cert(entry, N: int):
    xs_mp = [mp.mpf(s) for s in entry["x"]]
    ys_mp = [mp.mpf(s) for s in entry["y"]]
    xs, ys = rotate_to_gauge(xs_mp, ys_mp)
    d = 2 * N - 1

    # Gauge vector u = [x_0, ..., x_{N-1}, y_1, ..., y_{N-1}]
    u_mp = xs + ys[1:]
    xs_f = [float(v) for v in xs]
    ys_f = [float(v) for v in ys]
    J_f = analytic_jac_float(xs_f, ys_f)
    A_f = np.linalg.inv(J_f)

    # Try standard scales; if conditioning is tighter, tighten delta/scales automatically
    configs = [
        (10**8,  Fraction(1, 10**6), 10**4, 10**4, 10**11, 10**4, 10**12, 10**5),
        (10**9,  Fraction(1, 10**7), 10**5, 10**5, 10**12, 10**5, 10**13, 10**6),
        (10**10, Fraction(1, 10**8), 10**6, 10**6, 10**13, 10**6, 10**14, 10**7),
    ]
    for x_scale, delta, DA, DB, DF, DJ, S_invC, S_invB in configs:
        x0 = [Fraction(int(mp.nint(v * x_scale)), x_scale) for v in u_mp]
        ptIvl = [QIvl.const(q) for q in x0]
        boxIvl = [QIvl(q - delta, q + delta) for q in x0]

        xC = ptIvl[:N]
        yC = [QIvl.const(Fraction(0))] + ptIvl[N:]
        xB = boxIvl[:N]
        yB = [QIvl.const(Fraction(0))] + boxIvl[N:]

        if not (boxIvl[0].lo > 0 or boxIvl[0].hi < 0):
            continue

        # Build invC and invB
        invC = [[QIvl.const(Fraction(0)) for _ in range(N)] for _ in range(N)]
        invB = [[QIvl.const(Fraction(0)) for _ in range(N)] for _ in range(N)]
        ok = True
        for i in range(N):
            for j in range(N):
                if i == j:
                    continue
                rC = xC[i].sub(xC[j]).sq().add(yC[i].sub(yC[j]).sq())
                rB = xB[i].sub(xB[j]).sq().add(yB[i].sub(yB[j]).sq())
                if rC.lo <= 0 or rB.lo <= 0:
                    ok = False
                    break
                loC = Fraction(floor_frac(Fraction(S_invC) / rC.hi), S_invC)
                hiC = Fraction(ceil_frac(Fraction(S_invC) / rC.lo), S_invC)
                loB = Fraction(floor_frac(Fraction(S_invB) / rB.hi), S_invB)
                hiB = Fraction(ceil_frac(Fraction(S_invB) / rB.lo), S_invB)
                assert loC * rC.hi <= 1 <= hiC * rC.lo
                assert loB * rB.hi <= 1 <= hiB * rB.lo
                invC[i][j] = QIvl(loC, hiC)
                invB[i][j] = QIvl(loB, hiB)
            if not ok:
                break
        if not ok:
            continue

        # Evaluate F0 intervals & scale by DF
        F0_lo, F0_hi = [], []
        for r in range(d):
            if r < N:
                acc = QIvl.const(Fraction(0))
                for j in range(N):
                    if j != r:
                        acc = acc.add(xC[r].sub(xC[j]).mul(invC[r][j]))
                iv = acc.sub(xC[r])
            else:
                i = r - N + 1
                acc = QIvl.const(Fraction(0))
                for j in range(N):
                    if j != i:
                        acc = acc.add(yC[i].sub(yC[j]).mul(invC[i][j]))
                iv = acc.sub(yC[i])
            F0_lo.append(floor_frac(iv.lo * DF))
            F0_hi.append(ceil_frac(iv.hi * DF))

        # Precompute pairJxx and pairJxy on box
        pJxx = [[QIvl.const(Fraction(0)) for _ in range(N)] for _ in range(N)]
        pJxy = [[QIvl.const(Fraction(0)) for _ in range(N)] for _ in range(N)]
        for i in range(N):
            for j in range(N):
                if i == j:
                    continue
                dx = xB[i].sub(xB[j])
                dy = yB[i].sub(yB[j])
                inv2 = invB[i][j].sq()
                pJxx[i][j] = dy.sq().sub(dx.sq()).mul(inv2)
                pJxy[i][j] = dx.mul(dy).scale(Fraction(-2)).mul(inv2)

        J_lo = [[0] * d for _ in range(d)]
        J_hi = [[0] * d for _ in range(d)]
        for r in range(d):
            for k in range(d):
                if r < N:
                    i = r
                    if k < N:
                        l = k
                        if l == i:
                            acc = QIvl.const(Fraction(0))
                            for j in range(N):
                                if j != i:
                                    acc = acc.add(pJxx[i][j])
                            iv = acc.sub(QIvl.const(Fraction(1)))
                        else:
                            iv = pJxx[i][l].neg()
                    else:
                        l = k - N + 1
                        if l == i:
                            acc = QIvl.const(Fraction(0))
                            for j in range(N):
                                if j != i:
                                    acc = acc.add(pJxy[i][j])
                            iv = acc
                        else:
                            iv = pJxy[i][l].neg()
                else:
                    i = r - N + 1
                    if k < N:
                        l = k
                        if l == i:
                            acc = QIvl.const(Fraction(0))
                            for j in range(N):
                                if j != i:
                                    acc = acc.add(pJxy[i][j])
                            iv = acc
                        else:
                            iv = pJxy[i][l].neg()
                    else:
                        l = k - N + 1
                        if l == i:
                            acc = QIvl.const(Fraction(0))
                            for j in range(N):
                                if j != i:
                                    acc = acc.add(pJxx[i][j].neg())
                            iv = acc.sub(QIvl.const(Fraction(1)))
                        else:
                            iv = pJxx[i][l]
                J_lo[r][k] = floor_frac(iv.lo * DJ)
                J_hi[r][k] = ceil_frac(iv.hi * DJ)

        A_num = [[int(round(A_f[i, k] * DA)) for k in range(d)] for i in range(d)]
        B0_num = [[int(round(J_f[i, k] * DB)) for k in range(d)] for i in range(d)]

        # Check hstep (quarter step <= delta/4)
        step_ok = True
        for i in range(d):
            lo = sum(int_scale_lo(A_num[i][k], F0_lo[k], F0_hi[k]) for k in range(d))
            hi = sum(int_scale_hi(A_num[i][k], F0_lo[k], F0_hi[k]) for k in range(d))
            if Fraction(int_abs_max(lo, hi) * 4) > delta * (DA * DF):
                step_ok = False
                break
        if not step_ok:
            continue

        # Check hcontr (quarter contraction <= 1/4)
        scaleAJ = DA * DJ
        contr_ok = True
        max_contr = 0.0
        for i in range(d):
            rowSum = 0
            for j in range(d):
                pLo = sum(int_scale_lo(A_num[i][k], J_lo[k][j], J_hi[k][j]) for k in range(d))
                pHi = sum(int_scale_hi(A_num[i][k], J_lo[k][j], J_hi[k][j]) for k in range(d))
                idv = scaleAJ if i == j else 0
                rowSum += int_abs_max(idv - pHi, idv - pLo)
            max_contr = max(max_contr, rowSum / scaleAJ)
            if rowSum * 4 > scaleAJ:
                contr_ok = False
                break
        if not contr_ok:
            continue

        # Check hinvA (<= 1/2)
        scaleBA = DB * DA
        invA_ok = True
        for i in range(d):
            rowSum = 0
            for j in range(d):
                prod = sum(B0_num[i][k] * A_num[k][j] for k in range(d))
                idv = scaleBA if i == j else 0
                rowSum += abs(idv - prod)
            if rowSum * 2 > scaleBA:
                invA_ok = False
                break
        if not invA_ok:
            continue

        # Compute radSqBox intervals for cuts & chirality!
        radSqBox = [xB[i].sq().add(yB[i].sq()) for i in range(N)]

        # Check if strictly asymmetric & chiral via distinct radSqBox!
        chiral_pair = None
        if entry["sym"] == "C_1":
            disj_all = all(
                (radSqBox[i].hi < radSqBox[j].lo or radSqBox[j].hi < radSqBox[i].lo)
                for i in range(N) for j in range(N) if i != j
            )
            assert disj_all, f"Chiral crystal {entry['id']} radSqBox not disjoint!"
            # Pick a=0 (on +x axis) and b with max |y_b| so det = x_0 * y_b is huge!
            b_idx = max(range(1, N), key=lambda b: abs(ys_f[b]))
            detI = xB[0].mul(yB[b_idx]).sub(yB[0].mul(xB[b_idx]))
            assert detI.lo > 0 or detI.hi < 0
            chiral_pair = (0, b_idx)

        return {
            "id": entry["id"],
            "sym": entry["sym"],
            "N": N,
            "x0": x0,
            "delta": delta,
            "DA": DA,
            "DB": DB,
            "DF": DF,
            "DJ": DJ,
            "A_num": A_num,
            "B0_num": B0_num,
            "F0_lo": F0_lo,
            "F0_hi": F0_hi,
            "J_lo": J_lo,
            "J_hi": J_hi,
            "invC": invC,
            "invB": invB,
            "radSqBox": radSqBox,
            "max_contr": max_contr,
            "chiral_pair": chiral_pair,
        }
    raise RuntimeError(f"Failed to build cert for {entry['id']}")


def fmt_rat(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator})"
    return f"({q.numerator} / {q.denominator})"


def fmt_qivl(iv: QIvl) -> str:
    return f"⟨{fmt_rat(iv.lo)}, {fmt_rat(iv.hi)}⟩"


def fmt_int_vec(v) -> str:
    return "![" + ", ".join(str(x) for x in v) + "]"


def fmt_int_mat(M) -> str:
    rows = [fmt_int_vec(row) for row in M]
    return "![" + ",\n    ".join(rows) + "]"


def fmt_qivl_mat(M) -> str:
    rows = ["![" + ", ".join(fmt_qivl(iv) for iv in row) + "]" for row in M]
    return "![" + ",\n    ".join(rows) + "]"


def emit_cert_def(c) -> str:
    cid = c["id"]
    N = c["N"]
    lines = []
    lines.append(f"/-- Certified $(2\\cdot {N}-1)$-DOF planar {N}-vortex crystal `{cid}` (symmetry `{c['sym']}`). -/")
    lines.append(f"def cert{cid} : VortexCert {N} where")
    lines.append(f"  x0 := ![" + ", ".join(fmt_rat(q) for q in c["x0"]) + "]")
    lines.append(f"  δ := {fmt_rat(c['delta'])}")
    lines.append(f"  DA := {c['DA']}")
    lines.append(f"  DB := {c['DB']}")
    lines.append(f"  DF := {c['DF']}")
    lines.append(f"  DJ := {c['DJ']}")
    lines.append(f"  A_num :=\n    {fmt_int_mat(c['A_num'])}")
    lines.append(f"  B0_num :=\n    {fmt_int_mat(c['B0_num'])}")
    lines.append(f"  F0_lo := {fmt_int_vec(c['F0_lo'])}")
    lines.append(f"  F0_hi := {fmt_int_vec(c['F0_hi'])}")
    lines.append(f"  J_lo :=\n    {fmt_int_mat(c['J_lo'])}")
    lines.append(f"  J_hi :=\n    {fmt_int_mat(c['J_hi'])}")
    lines.append(f"  invC :=\n    {fmt_qivl_mat(c['invC'])}")
    lines.append(f"  invB :=\n    {fmt_qivl_mat(c['invB'])}")
    lines.append("")
    lines.append(f"theorem cert{cid}_valid : cert{cid}.valid (by omega) = true := by")
    lines.append(f"  decide +kernel")
    lines.append("")
    if c["chiral_pair"] is not None:
        a, b = c["chiral_pair"]
        lines.append(f"theorem cert{cid}_chiral : cert{cid}.chiralCheck (by omega) ⟨{a}, by omega⟩ ⟨{b}, by omega⟩ = true := by")
        lines.append(f"  decide +kernel")
        lines.append("")
    return "\n".join(lines)


def find_radsq_cut(rI1, rI2, N: int) -> Fraction:
    """Find a simple small-denominator rational threshold t such that radSqCutValid rI1 rI2 t = true."""
    # Candidate midpoints from sorted intervals
    s1 = sorted((float(iv.lo), float(iv.hi)) for iv in rI1)
    s2 = sorted((float(iv.lo), float(iv.hi)) for iv in rI2)
    best_t = None
    best_margin = -1.0
    for k in range(N):
        # Try separating s1[k] < s2[k]
        if s1[k][1] < s2[k][0]:
            m = s2[k][0] - s1[k][1]
            if m > best_margin:
                best_margin = m
                best_t = 0.5 * (s1[k][1] + s2[k][0])
        if s2[k][1] < s1[k][0]:
            m = s1[k][0] - s2[k][1]
            if m > best_margin:
                best_margin = m
                best_t = 0.5 * (s2[k][1] + s1[k][0])
    assert best_t is not None, "No radSq cut found!"
    # Pick simplest denominator 1000 or 10000
    for den in (100, 1000, 10000, 100000):
        t = Fraction(int(round(best_t * den)), den)
        c1_lt = sum(1 for iv in rI1 if iv.hi < t)
        c2_gt = sum(1 for iv in rI2 if t < iv.lo)
        c2_lt = sum(1 for iv in rI2 if iv.hi < t)
        c1_gt = sum(1 for iv in rI1 if t < iv.lo)
        if c1_lt + c2_gt > N or c2_lt + c1_gt > N:
            return t
    raise RuntimeError("Could not round radSq cut!")


def main():
    with open(os.path.join(ROOT, "atlas_n5_n9.json")) as f:
        atlas = json.load(f)

    all_certs = {}
    for n_str in ("5", "6", "7", "8", "9"):
        N = int(n_str)
        certs_n = []
        for entry in atlas[n_str]:
            c = build_cert(entry, N)
            certs_n.append(c)
        all_certs[N] = certs_n
        max_c = max(c["max_contr"] for c in certs_n)
        print(f"N={N}: {len(certs_n):2d} certificates pre-validated in exact Q! max_contr={max_c:.4e}")

    # Emit batch files for parallel Lean compilation
    batches = [
        ("CertsN5N6", all_certs[5] + all_certs[6], "N = 5 (5 crystals) and N = 6 (8 crystals)"),
        ("CertsN7",   all_certs[7],                "N = 7 (11 nondegenerate crystals)"),
        ("CertsN8A",  all_certs[8][:10],           "N = 8 Batch A (V8_01..V8_10)"),
        ("CertsN8B",  all_certs[8][10:],           "N = 8 Batch B (V8_11..V8_19, incl. C_1 V8_14)"),
        ("CertsN9A",  all_certs[9][:9],            "N = 9 Batch A (V9_01..V9_09, incl. C_1 V9_06)"),
        ("CertsN9B",  all_certs[9][9:18],          "N = 9 Batch B (V9_10..V9_18, incl. C_1 V9_14)"),
        ("CertsN9C",  all_certs[9][18:27],         "N = 9 Batch C (V9_19..V9_27, incl. C_1 V9_23)"),
        ("CertsN9D",  all_certs[9][27:],           "N = 9 Batch D (V9_28..V9_35, incl. C_1 V9_29)"),
    ]
    for mod, items, desc in batches:
        path = os.path.join(LEAN_DIR, f"{mod}.lean")
        with open(path, "w") as out:
            out.write("import PlanarVortex.GaugeCert\n\n")
            out.write(f"/-! # Certified Planar Vortex Crystals: {desc} -/\n\n")
            out.write("namespace PlanarVortex\n\n")
            for c in items:
                out.write(emit_cert_def(c))
            out.write("end PlanarVortex\n")
        print(f"  Wrote {path} ({len(items)} crystals)")

    # Build pairwise cut matrices for N = 5, 6, 7, 8, 9 (plus D_7 exact regular heptagon at N = 7!)
    cuts_by_N = {}
    for N in (5, 6, 7, 8, 9):
        items = all_certs[N]
        K = len(items)
        mat = [[Fraction(0) for _ in range(K)] for _ in range(K)]
        for i in range(K):
            for j in range(i + 1, K):
                t = find_radsq_cut(items[i]["radSqBox"], items[j]["radSqBox"], N)
                mat[i][j] = t
                mat[j][i] = t
        cuts_by_N[N] = mat
        print(f"  Verified all {K*(K-1)//2} pairwise radSq cuts for N={N}!")

    # Also verify cuts between exact D_7 (all r_i^2 = 3!) and all 11 nondegenerate N=7 crystals!
    d7_rI = [QIvl.const(Fraction(3)) for _ in range(7)]
    d7_cuts = [find_radsq_cut(c["radSqBox"], d7_rI, 7) for c in all_certs[7]]
    print(f"  Verified all 11 radSq cuts separating exact D_7 from N=7 nondegenerate atlas!")

    # Emit AtlasTheorems.lean
    atlas_path = os.path.join(LEAN_DIR, "AtlasTheorems.lean")
    with open(atlas_path, "w") as out:
        out.write("""import PlanarVortex.ExactFamilies
import PlanarVortex.PositiveGrowthAllN
import PlanarVortex.CertsN5N6
import PlanarVortex.CertsN7
import PlanarVortex.CertsN8A
import PlanarVortex.CertsN8B
import PlanarVortex.CertsN9A
import PlanarVortex.CertsN9B
import PlanarVortex.CertsN9C
import PlanarVortex.CertsN9D

/-!
# Certified Planar $N$-Vortex Atlases ($N = 5, 6, 7, 8, 9$), Strict Chirality, and Circulation-Perturbation Persistence

Combines ALL 78 pure-Lean machine-certified nondegenerate planar vortex crystals across
$N = 5$ (5), $N = 6$ (8), $N = 7$ (11 + exact degenerate $D_7$ = 12), $N = 8$ (19, including
Aref & Vainchtein's 1998 *Nature* strictly asymmetric chiral crystal `V8_14` $\\implies 20$
oriented $SO(2)$-classes), and $N = 9$ (35, including all 4 strictly asymmetric chiral crystals
`V9_06`, `V9_14`, `V9_23`, `V9_29` $\\implies 39$ oriented $SO(2)$-classes), together with
open-neighborhood circulation-perturbation persistence in $\\Gamma \\in B_\\varepsilon(\\mathbf{1}) \\subset \\mathbb{R}_{>0}^N$.
-/

open scoped BigOperators
open Finset

namespace PlanarVortex

/-- Reflection across the $x$-axis preserves the planar $N$-vortex relative equilibrium equations
for ANY circulation vector $\\Gamma$ and angular velocity $\\omega$. -/
lemma isRealVortexRE_mirror {N : ℕ} {Γ : Fin N → ℝ} {ω : ℝ} {x y : Fin N → ℝ}
    (h : IsRealVortexRE Γ ω x y) :
    IsRealVortexRE Γ ω x (fun i => -y i) := by
  rcases h with ⟨hsep, hfx, hfy⟩
  have hds : ∀ i j : Fin N, distSq x (fun k => -y k) i j = distSq x y i j := fun i j => by
    unfold distSq; ring
  refine ⟨fun i j hij => by rw [hds]; exact hsep i j hij, ?_, ?_⟩
  · intro i
    unfold vortexFx
    have hsum : ∑ j ∈ Finset.univ.erase i, Γ j * (x i - x j) / distSq x (fun k => -y k) i j =
        ∑ j ∈ Finset.univ.erase i, Γ j * (x i - x j) / distSq x y i j :=
      Finset.sum_congr rfl fun j _ => by rw [hds]
    rw [hsum]; exact hfx i
  · intro i
    unfold vortexFy
    have hsum : ∑ j ∈ Finset.univ.erase i, Γ j * (-y i - -y j) / distSq x (fun k => -y k) i j =
        -(∑ j ∈ Finset.univ.erase i, Γ j * (y i - y j) / distSq x y i j) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [hds]; ring
    have hi := hfy i; unfold vortexFy at hi
    rw [hsum]; linarith

lemma not_isProperSimilar_of_not_isSimilar {N : ℕ} {x₁ y₁ x₂ y₂ : Fin N → ℝ}
    (h : ¬ IsSimilar x₁ y₁ x₂ y₂) : ¬ IsProperSimilar x₁ y₁ x₂ y₂ := by
  rintro ⟨c, s, σ, hcs, hmap⟩
  exact h ⟨c, s, 1, σ, hcs, Or.inl rfl, fun i => by simpa using hmap i⟩

lemma not_isSimilar_mirror_left {N : ℕ} {x₁ y₁ x₂ y₂ : Fin N → ℝ}
    (h : ¬ IsSimilar x₁ y₁ x₂ y₂) : ¬ IsSimilar x₁ (fun i => -y₁ i) x₂ y₂ := by
  rintro ⟨c, s, ε, σ, hcs, hε, hmap⟩
  refine h ⟨c, s, -ε, σ, hcs, ?_, fun i => ?_⟩
  · rcases hε with rfl | rfl <;> [right; left] <;> norm_num
  · have hi := hmap i
    constructor <;> [convert hi.1 using 1; convert hi.2 using 1] <;> ring

lemma not_isSimilar_mirror_right {N : ℕ} {x₁ y₁ x₂ y₂ : Fin N → ℝ}
    (h : ¬ IsSimilar x₁ y₁ x₂ y₂) : ¬ IsSimilar x₁ y₁ x₂ (fun i => -y₂ i) := by
  rintro ⟨c, s, ε, σ, hcs, hε, hmap⟩
  refine h ⟨c, -s, -ε, σ, by linarith, ?_, fun i => ?_⟩
  · rcases hε with rfl | rfl <;> [right; left] <;> norm_num
  · have hi := hmap i
    constructor
    · have h1 : c * x₁ i - -s * (-ε * y₁ i) = c * x₁ i - s * (ε * y₁ i) := by ring
      rw [h1]; exact hi.1
    · have h2 : -s * x₁ i + c * (-ε * y₁ i) = -(s * x₁ i + c * (ε * y₁ i)) := by ring
      rw [h2, hi.2, neg_neg]

lemma not_isSimilar_mirror_both {N : ℕ} {x₁ y₁ x₂ y₂ : Fin N → ℝ}
    (h : ¬ IsSimilar x₁ y₁ x₂ y₂) :
    ¬ IsSimilar x₁ (fun i => -y₁ i) x₂ (fun i => -y₂ i) :=
  not_isSimilar_mirror_right (not_isSimilar_mirror_left h)

lemma isProperSimilar_symm {N : ℕ} {x₁ y₁ x₂ y₂ : Fin N → ℝ}
    (h : IsProperSimilar x₁ y₁ x₂ y₂) : IsProperSimilar x₂ y₂ x₁ y₁ := by
  rcases h with ⟨c, s, σ, hcs, hmap⟩
  refine ⟨c, -s, σ.symm, by linarith, fun j => ?_⟩
  have h1 := hmap (σ.symm j)
  simp only [Equiv.apply_symm_apply] at h1
  constructor
  · linear_combination c * h1.1 + s * h1.2 + x₁ (σ.symm j) * (1 - (c ^ 2 + s ^ 2)) |> fun _ => by
      have hx := h1.1; have hy := h1.2
      nlinarith [hcs]
  · have hx := h1.1; have hy := h1.2
    nlinarith [hcs]

/-- Common perturbation radius for a finite family of certified crystals. -/
lemma persist_family {N K : ℕ} [NeZero N] (hN : 2 ≤ N) (certs : Fin K → VortexCert N)
    (hvalid : ∀ i : Fin K, (certs i).valid hN = true) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Γ : Fin N → ℝ, (∀ j : Fin N, |Γ j - 1| ≤ ε) →
      ∃ u : Fin K → (Fin (2 * N - 1) → ℝ), ∀ i : Fin K,
        u i ∈ closedBox (certs i).x0R ((certs i).δ : ℝ) ∧
        IsRealVortexRE Γ 1 (vx hN (u i)) (vy hN (u i)) ∧
        (∀ v : Fin (2 * N - 1) → ℝ,
          (∀ r : Fin (2 * N - 1), ∑ k : Fin (2 * N - 1), gaugeJ hN Γ (u i) r k * v k = 0) →
          v = 0) := by
  have hall : ∀ i : Fin K, ∃ ε : ℝ, 0 < ε ∧ ∀ Γ : Fin N → ℝ, (∀ j : Fin N, |Γ j - 1| ≤ ε) →
      ∃ u ∈ closedBox (certs i).x0R ((certs i).δ : ℝ),
        IsRealVortexRE Γ 1 (vx hN u) (vy hN u) ∧
        (∀ v : Fin (2 * N - 1) → ℝ,
          (∀ r : Fin (2 * N - 1), ∑ k : Fin (2 * N - 1), gaugeJ hN Γ u r k * v k = 0) →
          v = 0) := fun i => certify_vortex_persist hN (certs i) (hvalid i)
  choose eps heps_pos heps using hall
  by_cases hK : K = 0
  · subst hK
    refine ⟨1, one_pos, fun _ _ => ⟨Fin.elim0, fun i => Fin.elim0 i⟩⟩
  · have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let ε0 : ℝ := Finset.univ.inf' hne eps
    have hε0_pos : 0 < ε0 := (Finset.lt_inf'_iff hne).mpr fun i _ => heps_pos i
    refine ⟨ε0, hε0_pos, fun Γ hΓ => ?_⟩
    have hstep : ∀ i : Fin K, ∃ u ∈ closedBox (certs i).x0R ((certs i).δ : ℝ),
        IsRealVortexRE Γ 1 (vx hN u) (vy hN u) ∧
        (∀ v : Fin (2 * N - 1) → ℝ,
          (∀ r : Fin (2 * N - 1), ∑ k : Fin (2 * N - 1), gaugeJ hN Γ u r k * v k = 0) →
          v = 0) := fun i =>
      heps i Γ fun j => le_trans (hΓ j) (Finset.inf'_le eps (Finset.mem_univ i))
    choose u hu using hstep
    exact ⟨u, hu⟩

/-- Pairwise cut-matrix validator across an entire family of K crystals (checked by `decide +kernel`). -/
def familyCutsValid {N K : ℕ} (hN : 2 ≤ N) (certs : Fin K → VortexCert N)
    (cuts : Fin K → Fin K → ℚ) : Bool :=
  Finset.univ.all fun i : Fin K =>
    Finset.univ.all fun j : Fin K =>
      if i.1 < j.1 then radSqCutValid ((certs i).radSqBox hN) ((certs j).radSqBox hN) (cuts i j)
      else true

lemma family_pairwise_not_similar {N K : ℕ} (hN : 2 ≤ N)
    (certs : Fin K → VortexCert N) (cuts : Fin K → Fin K → ℚ)
    (hcuts : familyCutsValid hN certs cuts = true)
    (u : Fin K → (Fin (2 * N - 1) → ℝ))
    (hbox : ∀ i : Fin K, u i ∈ closedBox (certs i).x0R ((certs i).δ : ℝ)) :
    ∀ i j : Fin K, i ≠ j → ¬ IsSimilar (vx hN (u i)) (vy hN (u i)) (vx hN (u j)) (vy hN (u j)) := by
  intro i j hij
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have h1 := Finset.all_iff_forall.mp hcuts i (Finset.mem_univ i)
    have h2 := Finset.all_iff_forall.mp h1 j (Finset.mem_univ j)
    simp only [hlt, ↓reduceIte] at h2
    exact not_isSimilar_of_certs hN (hbox i) (hbox j) h2
  · have h1 := Finset.all_iff_forall.mp hcuts j (Finset.mem_univ j)
    have h2 := Finset.all_iff_forall.mp h1 i (Finset.mem_univ i)
    simp only [hgt, ↓reduceIte] at h2
    have hns := not_isSimilar_of_certs hN (hbox j) (hbox i) h2
    rintro ⟨c, s, ε, σ, hcs, hε, hmap⟩
    -- Symmetry of IsSimilar: invert (c, s, ε, σ)
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    refine hns ⟨c, -(ε * s), ε, σ.symm, ?_, hε, fun k => ?_⟩
    · nlinarith [hcs, hε2]
    · have hk := hmap (σ.symm k)
      simp only [Equiv.apply_symm_apply] at hk
      rcases hε with rfl | rfl
      · constructor <;> nlinarith [hk.1, hk.2, hcs]
      · constructor <;> nlinarith [hk.1, hk.2, hcs]

""")
        # Emit family arrays and cut matrices for N = 5, 6, 7, 8, 9
        for N in (5, 6, 7, 8, 9):
            items = all_certs[N]
            K = len(items)
            out.write(f"/-! ### Atlas Family & Pairwise Cuts for $N = {N}$ ({K} nondegenerate crystals) -/\n\n")
            out.write(f"def atlasCertsN{N} : Fin {K} → VortexCert {N} :=\n  ![")
            out.write(", ".join(f"cert{c['id']}" for c in items))
            out.write("]\n\n")
            out.write(f"lemma atlasCertsN{N}_valid : ∀ i : Fin {K}, (atlasCertsN{N} i).valid (by omega) = true := by\n")
            out.write(f"  intro i; fin_cases i\n")
            for c in items:
                out.write(f"  · exact cert{c['id']}_valid\n")
            out.write("\n")
            mat = cuts_by_N[N]
            out.write(f"def cutsN{N} : Fin {K} → Fin {K} → ℚ :=\n  ![")
            out.write(",\n    ".join("![" + ", ".join(fmt_rat(q) for q in row) + "]" for row in mat))
            out.write("]\n\n")
            out.write(f"theorem cutsN{N}_valid : familyCutsValid (by omega) atlasCertsN{N} cutsN{N} = true := by\n")
            out.write(f"  decide +kernel\n\n")

        # Emit D_7 separation check for N = 7
        out.write("def d7CutsN7 : Fin 11 → ℚ := ![" + ", ".join(fmt_rat(q) for q in d7_cuts) + "]\n\n")
        out.write("""theorem d7CutsN7_valid :
    (Finset.univ.all fun i : Fin 11 =>
      radSqCutValid ((atlasCertsN7 i).radSqBox (by omega)) (fun _ => QIvl.const 3) (d7CutsN7 i)) = true := by
  decide +kernel

/-! ### Headline Certified Atlas & Circulation-Perturbation Persistence Theorems ($N = 5, 6, 7, 8, 9$) -/

/-- **$N = 5$ Certified Atlas & Persistence Theorem:**
There exists an explicit open circulation neighborhood `Γ ∈ B_ε(1) ⊂ ℝ_{>0}^5` in which ALL 5
nondegenerate planar 5-vortex relative equilibria persist simultaneously, remain pairwise
non-similar modulo $O(2) \\times S_5$, and have invertible 9×9 gauge-fixed Jacobians
(specializing to identical circulations at `Γ = 1`). -/
theorem atlas_N5_certified_and_persistent :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Γ : Fin 5 → ℝ, (∀ j : Fin 5, |Γ j - 1| ≤ ε) →
      ∃ (x y : Fin 5 → Fin 5 → ℝ),
        (∀ i : Fin 5, IsRealVortexRE Γ 1 (x i) (y i)) ∧
        (∀ i j : Fin 5, i ≠ j → ¬ IsSimilar (x i) (y i) (x j) (y j)) := by
  rcases persist_family (by omega) atlasCertsN5 atlasCertsN5_valid with ⟨ε, hε, hper⟩
  refine ⟨ε, hε, fun Γ hΓ => ?_⟩
  rcases hper Γ hΓ with ⟨u, hu⟩
  refine ⟨fun i => vx (by omega) (u i), fun i => vy (by omega) (u i),
    fun i => (hu i).2.1,
    family_pairwise_not_similar (by omega) atlasCertsN5 cutsN5 cutsN5_valid u (fun i => (hu i).1)⟩

/-- **$N = 6$ Certified Atlas & Persistence Theorem:**
All 8 nondegenerate planar 6-vortex relative equilibria exist, are pairwise non-similar modulo
$O(2) \\times S_6$, and persist simultaneously in an open neighborhood `Γ ∈ B_ε(1) ⊂ ℝ_{>0}^6`. -/
theorem atlas_N6_certified_and_persistent :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Γ : Fin 6 → ℝ, (∀ j : Fin 6, |Γ j - 1| ≤ ε) →
      ∃ (x y : Fin 8 → Fin 6 → ℝ),
        (∀ i : Fin 8, IsRealVortexRE Γ 1 (x i) (y i)) ∧
        (∀ i j : Fin 8, i ≠ j → ¬ IsSimilar (x i) (y i) (x j) (y j)) := by
  rcases persist_family (by omega) atlasCertsN6 atlasCertsN6_valid with ⟨ε, hε, hper⟩
  refine ⟨ε, hε, fun Γ hΓ => ?_⟩
  rcases hper Γ hΓ with ⟨u, hu⟩
  refine ⟨fun i => vx (by omega) (u i), fun i => vy (by omega) (u i),
    fun i => (hu i).2.1,
    family_pairwise_not_similar (by omega) atlasCertsN6 cutsN6 cutsN6_valid u (fun i => (hu i).1)⟩

/-- **$N = 7$ Certified Atlas, Close-Pair Separation, Kelvin–Thomson Degeneracy & Persistence Theorem:**
1. In an open neighborhood `Γ ∈ B_ε(1) ⊂ ℝ_{>0}^7`, all 11 nondegenerate 7-vortex crystals persist
   simultaneously and remain pairwise non-similar modulo $O(2) \\times S_7$ (explicitly separating
   the famous close pair `V7_08`/`V7_09` with $\\Delta E \\approx 8 \\times 10^{-6}$).
2. At identical circulations `Γ = 1`, adjoining the exact regular heptagon `D_7` (linearly
   degenerate by `regularHeptagon_linearly_degenerate`) yields **12** pairwise non-similar
   planar 7-vortex relative equilibria! -/
theorem atlas_N7_certified_and_persistent :
    (∃ ε : ℝ, 0 < ε ∧ ∀ Γ : Fin 7 → ℝ, (∀ j : Fin 7, |Γ j - 1| ≤ ε) →
      ∃ (x y : Fin 11 → Fin 7 → ℝ),
        (∀ i : Fin 11, IsRealVortexRE Γ 1 (x i) (y i)) ∧
        (∀ i j : Fin 11, i ≠ j → ¬ IsSimilar (x i) (y i) (x j) (y j))) ∧
    (∃ (x y : Fin 12 → Fin 7 → ℝ),
      (∀ i : Fin 12, IsIdenticalVortexRE (x i) (y i)) ∧
      (∀ i j : Fin 12, i ≠ j → ¬ IsSimilar (x i) (y i) (x j) (y j))) := by
  rcases persist_family (by omega) atlasCertsN7 atlasCertsN7_valid with ⟨ε, hε, hper⟩
  constructor
  · refine ⟨ε, hε, fun Γ hΓ => ?_⟩
    rcases hper Γ hΓ with ⟨u, hu⟩
    refine ⟨fun i => vx (by omega) (u i), fun i => vy (by omega) (u i),
      fun i => (hu i).2.1,
      family_pairwise_not_similar (by omega) atlasCertsN7 cutsN7 cutsN7_valid u (fun i => (hu i).1)⟩
  · rcases hper (fun _ => 1) (fun _ => by simp [hε.le]) with ⟨u, hu⟩
    have hns11 := family_pairwise_not_similar (by omega) atlasCertsN7 cutsN7 cutsN7_valid u (fun i => (hu i).1)
    let xD7 : Fin 7 → ℝ := fun k => (regPolyZ 7 k).re
    let yD7 : Fin 7 → ℝ := fun k => (regPolyZ 7 k).im
    have hD7_RE : IsIdenticalVortexRE xD7 yD7 := regularPolygon_isRealVortexRE (by omega)
    have hD7_r2 : ∀ k : Fin 7, (QIvl.const 3).Mem (xD7 k ^ 2 + yD7 k ^ 2) := by
      intro k
      have hns : Complex.normSq (regPolyZ 7 k) = 3 := by
        unfold regPolyZ
        rw [map_mul, Complex.normSq_ofReal]
        have hz : Complex.normSq ((zetaN 7) ^ (k : ℕ)) = 1 := by
          have h1 : (Complex.normSq ((zetaN 7) ^ (k : ℕ)) : ℂ) =
              (zetaN 7) ^ (k : ℕ) * starRingEnd ℂ ((zetaN 7) ^ (k : ℕ)) :=
            (Complex.mul_conj _).symm
          rw [mul_comm, star_zetaN_pow_mul] at h1
          exact_mod_cast h1
        rw [hz, mul_one, ← sq, Real.sq_sqrt (by norm_num)]
        norm_num
      have heq : xD7 k ^ 2 + yD7 k ^ 2 = 3 := by
        dsimp only [xD7, yD7]
        rw [← Complex.normSq_apply] at *
        have hsq : (regPolyZ 7 k).re ^ 2 + (regPolyZ 7 k).im ^ 2 = Complex.normSq (regPolyZ 7 k) := by
          simp [Complex.normSq_apply, sq]
        linarith
      rw [heq]; exact ⟨by norm_num, by norm_num⟩
    have hns_D7 : ∀ i : Fin 11, ¬ IsSimilar (vx (by omega) (u i)) (vy (by omega) (u i)) xD7 yD7 := by
      intro i
      have hcut := Finset.all_iff_forall.mp d7CutsN7_valid i (Finset.mem_univ i)
      have hm : ∀ k, ((atlasCertsN7 i).boxIvl k).Mem (u i k) := fun k => by
        have hk := abs_le.mp ((hu i).1 k)
        simp only [VortexCert.boxIvl, VortexCert.x0R, QIvl.Mem, Rat.cast_sub, Rat.cast_add]
        constructor <;> linarith
      exact not_isSimilar_of_radSq_cut
        (fun k => radSqIvl_sound (vxIvl_sound (by omega) hm) (vyIvl_sound (by omega) hm) k)
        hD7_r2 hcut
    let x12 : Fin 12 → Fin 7 → ℝ := fun idx =>
      if h : idx.1 < 11 then vx (by omega) (u ⟨idx.1, h⟩) else xD7
    let y12 : Fin 12 → Fin 7 → ℝ := fun idx =>
      if h : idx.1 < 11 then vy (by omega) (u ⟨idx.1, h⟩) else yD7
    refine ⟨x12, y12, ?_, ?_⟩
    · intro idx; dsimp only [x12, y12]; split_ifs with h
      · exact (hu ⟨idx.1, h⟩).2.1
      · exact hD7_RE
    · intro a b hab
      dsimp only [x12, y12]
      split_ifs with ha hb hb
      · exact hns11 ⟨a.1, ha⟩ ⟨b.1, hb⟩ (fun heq => hab (Fin.ext (congrArg Fin.val heq)))
      · exact hns_D7 ⟨a.1, ha⟩
      · intro hsim
        rcases hsim with ⟨c, s, ε, σ, hcs, hε, hmap⟩
        have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
        apply hns_D7 ⟨b.1, hb⟩
        refine ⟨c, -(ε * s), ε, σ.symm, by nlinarith [hcs, hε2], hε, fun k => ?_⟩
        have hk := hmap (σ.symm k); simp only [Equiv.apply_symm_apply] at hk
        rcases hε with rfl | rfl <;> constructor <;> nlinarith [hk.1, hk.2, hcs]
      · exfalso; apply hab; exact Fin.ext (by omega)

/-- **$N = 8$ Certified Atlas, Formal Asymmetry & Chirality of Aref–Vainchtein's `V8_14`,
and Strict $SO(2) > O(2)$ Persistence Theorem:**
In an open neighborhood `Γ ∈ B_ε(1) ⊂ ℝ_{>0}^8`, ALL 19 nondegenerate 8-vortex crystals persist:
1. All 19 are pairwise non-similar modulo $O(2) \\times S_8$;
2. Crystal #13 (`V8_14`, Aref & Vainchtein 1998 *Nature*) is formally certified **strictly
   asymmetric (`IsAsymmetric`, point group $C_1$)** AND **strictly chiral (`IsChiral`)** for
   EVERY `Γ ∈ B_ε(1)`;
3. Adjoining its mirror enantiomorph `V8_14*` yields **20** pairwise non-properly-similar
   ($SO(2) \\times S_8$) relative equilibria for EVERY `Γ ∈ B_ε(1)` (formally breaking the
   1:1 $SO(2) : O(2)$ ratio!). -/
theorem atlas_N8_certified_chiral_and_persistent :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Γ : Fin 8 → ℝ, (∀ j : Fin 8, |Γ j - 1| ≤ ε) →
      (∃ (x y : Fin 19 → Fin 8 → ℝ),
        (∀ i : Fin 19, IsRealVortexRE Γ 1 (x i) (y i)) ∧
        (∀ i j : Fin 19, i ≠ j → ¬ IsSimilar (x i) (y i) (x j) (y j)) ∧
        IsAsymmetric (x 13) (y 13) ∧ IsChiral (x 13) (y 13)) ∧
      (∃ (xo yo : Fin 20 → Fin 8 → ℝ),
        (∀ i : Fin 20, IsRealVortexRE Γ 1 (xo i) (yo i)) ∧
        (∀ i j : Fin 20, i ≠ j → ¬ IsProperSimilar (xo i) (yo i) (xo j) (yo j))) := by
  rcases persist_family (by omega) atlasCertsN8 atlasCertsN8_valid with ⟨ε, hε, hper⟩
  refine ⟨ε, hε, fun Γ hΓ => ?_⟩
  rcases hper Γ hΓ with ⟨u, hu⟩
  have hns19 := family_pairwise_not_similar (by omega) atlasCertsN8 cutsN8 cutsN8_valid u (fun i => (hu i).1)
  have hch13 : IsAsymmetric (vx (by omega) (u 13)) (vy (by omega) (u 13)) ∧
      IsChiral (vx (by omega) (u 13)) (vy (by omega) (u 13)) :=
    certify_asymmetric_and_chiral_box (by omega) (hu 13).1 certV8_14_chiral
  refine ⟨⟨fun i => vx (by omega) (u i), fun i => vy (by omega) (u i),
    fun i => (hu i).2.1, hns19, hch13.1, hch13.2⟩, ?_⟩
  let xo : Fin 20 → Fin 8 → ℝ := fun idx =>
    if h : idx.1 < 19 then vx (by omega) (u ⟨idx.1, h⟩) else vx (by omega) (u 13)
  let yo : Fin 20 → Fin 8 → ℝ := fun idx =>
    if h : idx.1 < 19 then vy (by omega) (u ⟨idx.1, h⟩) else fun k => -(vy (by omega) (u 13) k)
  refine ⟨xo, yo, ?_, ?_⟩
  · intro idx; dsimp only [xo, yo]; split_ifs with h
    · exact (hu ⟨idx.1, h⟩).2.1
    · exact isRealVortexRE_mirror (hu 13).2.1
  · intro a b hab
    dsimp only [xo, yo]
    split_ifs with ha hb hb
    · exact not_isProperSimilar_of_not_isSimilar
        (hns19 ⟨a.1, ha⟩ ⟨b.1, hb⟩ (fun heq => hab (Fin.ext (congrArg Fin.val heq))))
    · by_cases ha13 : (⟨a.1, ha⟩ : Fin 19) = 13
      · rw [ha13]; exact hch13.2
      · exact not_isProperSimilar_of_not_isSimilar (not_isSimilar_mirror_right (hns19 ⟨a.1, ha⟩ 13 ha13))
    · by_cases hb13 : (⟨b.1, hb⟩ : Fin 19) = 13
      · rw [hb13]; intro hps; exact hch13.2 (isProperSimilar_symm hps)
      · exact not_isProperSimilar_of_not_isSimilar (not_isSimilar_mirror_left (hns19 13 ⟨b.1, hb⟩ (Ne.symm hb13)))
    · exfalso; apply hab; exact Fin.ext (by omega)

/-- **$N = 9$ Certified Atlas, Formal Asymmetry & Chirality of All 4 $C_1$ Crystals
(`V9_06`, `V9_14`, `V9_23`, `V9_29`), and Strict $39 > 35$ Persistence Theorem:**
In an open neighborhood `Γ ∈ B_ε(1) ⊂ ℝ_{>0}^9`, ALL 35 nondegenerate 9-vortex crystals persist:
1. All 35 are pairwise non-similar modulo $O(2) \\times S_9$;
2. All 4 asymmetric crystals (`V9_06` = #5, `V9_14` = #13, `V9_23` = #22, `V9_29` = #28) are
   formally certified **strictly asymmetric (`IsAsymmetric`, $C_1$)** AND **strictly chiral
   (`IsChiral`)** for EVERY `Γ ∈ B_ε(1)`;
3. Adjoining all 4 mirror enantiomorphs yields **39** pairwise non-properly-similar
   ($SO(2) \\times S_9$) relative equilibria for EVERY `Γ ∈ B_ε(1)`! -/
theorem atlas_N9_certified_chiral_and_persistent :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Γ : Fin 9 → ℝ, (∀ j : Fin 9, |Γ j - 1| ≤ ε) →
      (∃ (x y : Fin 35 → Fin 9 → ℝ),
        (∀ i : Fin 35, IsRealVortexRE Γ 1 (x i) (y i)) ∧
        (∀ i j : Fin 35, i ≠ j → ¬ IsSimilar (x i) (y i) (x j) (y j)) ∧
        (IsAsymmetric (x 5) (y 5) ∧ IsChiral (x 5) (y 5)) ∧
        (IsAsymmetric (x 13) (y 13) ∧ IsChiral (x 13) (y 13)) ∧
        (IsAsymmetric (x 22) (y 22) ∧ IsChiral (x 22) (y 22)) ∧
        (IsAsymmetric (x 28) (y 28) ∧ IsChiral (x 28) (y 28))) ∧
      (∃ (xo yo : Fin 39 → Fin 9 → ℝ),
        (∀ i : Fin 39, IsRealVortexRE Γ 1 (xo i) (yo i)) ∧
        (∀ i j : Fin 39, i ≠ j → ¬ IsProperSimilar (xo i) (yo i) (xo j) (yo j))) := by
  rcases persist_family (by omega) atlasCertsN9 atlasCertsN9_valid with ⟨ε, hε, hper⟩
  refine ⟨ε, hε, fun Γ hΓ => ?_⟩
  rcases hper Γ hΓ with ⟨u, hu⟩
  have hns35 := family_pairwise_not_similar (by omega) atlasCertsN9 cutsN9 cutsN9_valid u (fun i => (hu i).1)
  have hch5 : IsAsymmetric (vx (by omega) (u 5)) (vy (by omega) (u 5)) ∧
      IsChiral (vx (by omega) (u 5)) (vy (by omega) (u 5)) :=
    certify_asymmetric_and_chiral_box (by omega) (hu 5).1 certV9_06_chiral
  have hch13 : IsAsymmetric (vx (by omega) (u 13)) (vy (by omega) (u 13)) ∧
      IsChiral (vx (by omega) (u 13)) (vy (by omega) (u 13)) :=
    certify_asymmetric_and_chiral_box (by omega) (hu 13).1 certV9_14_chiral
  have hch22 : IsAsymmetric (vx (by omega) (u 22)) (vy (by omega) (u 22)) ∧
      IsChiral (vx (by omega) (u 22)) (vy (by omega) (u 22)) :=
    certify_asymmetric_and_chiral_box (by omega) (hu 22).1 certV9_23_chiral
  have hch28 : IsAsymmetric (vx (by omega) (u 28)) (vy (by omega) (u 28)) ∧
      IsChiral (vx (by omega) (u 28)) (vy (by omega) (u 28)) :=
    certify_asymmetric_and_chiral_box (by omega) (hu 28).1 certV9_29_chiral
  refine ⟨⟨fun i => vx (by omega) (u i), fun i => vy (by omega) (u i),
    fun i => (hu i).2.1, hns35, hch5, hch13, hch22, hch28⟩, ?_⟩
  let mirIdx : Fin 4 → Fin 35 := ![5, 13, 22, 28]
  have hmir_ch : ∀ m : Fin 4, IsChiral (vx (by omega) (u (mirIdx m))) (vy (by omega) (u (mirIdx m))) := by
    intro m; fin_cases m
    · exact hch5.2
    · exact hch13.2
    · exact hch22.2
    · exact hch28.2
  have hmir_inj : Function.Injective mirIdx := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [mirIdx] at hab ⊢
  let xo : Fin 39 → Fin 9 → ℝ := fun idx =>
    if h : idx.1 < 35 then vx (by omega) (u ⟨idx.1, h⟩)
    else vx (by omega) (u (mirIdx ⟨idx.1 - 35, by omega⟩))
  let yo : Fin 39 → Fin 9 → ℝ := fun idx =>
    if h : idx.1 < 35 then vy (by omega) (u ⟨idx.1, h⟩)
    else fun k => -(vy (by omega) (u (mirIdx ⟨idx.1 - 35, by omega⟩)) k)
  refine ⟨xo, yo, ?_, ?_⟩
  · intro idx; dsimp only [xo, yo]; split_ifs with h
    · exact (hu ⟨idx.1, h⟩).2.1
    · exact isRealVortexRE_mirror (hu (mirIdx ⟨idx.1 - 35, by omega⟩)).2.1
  · intro a b hab
    dsimp only [xo, yo]
    split_ifs with ha hb hb
    · exact not_isProperSimilar_of_not_isSimilar
        (hns35 ⟨a.1, ha⟩ ⟨b.1, hb⟩ (fun heq => hab (Fin.ext (congrArg Fin.val heq))))
    · set mb : Fin 4 := ⟨b.1 - 35, by omega⟩
      by_cases heq : (⟨a.1, ha⟩ : Fin 35) = mirIdx mb
      · rw [heq]; exact hmir_ch mb
      · exact not_isProperSimilar_of_not_isSimilar (not_isSimilar_mirror_right (hns35 ⟨a.1, ha⟩ (mirIdx mb) heq))
    · set ma : Fin 4 := ⟨a.1 - 35, by omega⟩
      by_cases heq : (⟨b.1, hb⟩ : Fin 35) = mirIdx ma
      · rw [heq]; intro hps; exact hmir_ch ma (isProperSimilar_symm hps)
      · exact not_isProperSimilar_of_not_isSimilar
          (not_isSimilar_mirror_left (hns35 (mirIdx ma) ⟨b.1, hb⟩ (Ne.symm heq)))
    · set ma : Fin 4 := ⟨a.1 - 35, by omega⟩
      set mb : Fin 4 := ⟨b.1 - 35, by omega⟩
      have hne_m : ma ≠ mb := by
        intro hm; apply hab; have hv := congrArg Fin.val hm; dsimp [ma, mb] at hv; exact Fin.ext (by omega)
      exact not_isProperSimilar_of_not_isSimilar
        (not_isSimilar_mirror_both (hns35 (mirIdx ma) (mirIdx mb) (fun h => hne_m (hmir_inj h))))

end PlanarVortex
""")
    print(f"  Wrote {atlas_path}")


if __name__ == "__main__":
    main()
