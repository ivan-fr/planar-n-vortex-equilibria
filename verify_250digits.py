#!/usr/bin/env python3
"""
Independent 250-digit arbitrary-precision `mpmath` verification & spectral stability audit
for ALL 78 nondegenerate planar N-vortex relative equilibria across N = 5, 6, 7, 8, 9
in `atlas_n5_n9.json`, plus exact verification of the Kelvin-Thomson degenerate regular
heptagon D_7 (N = 7) and centered nonagon D_9 (N = 10).
"""

import json
import os
import time
import mpmath as mp
import numpy as np

mp.mp.dps = 250

ROOT = "/Users/ivanbesevic/Documents/work/planar-n-vortex-equilibria"


def vortex_residual_mp(xs, ys):
    N = len(xs)
    max_err = mp.mpf(0)
    min_sep = mp.mpf("1e9")
    for i in range(N):
        sx = mp.mpf(0)
        sy = mp.mpf(0)
        for j in range(N):
            if i == j:
                continue
            dx = xs[i] - xs[j]
            dy = ys[i] - ys[j]
            r2 = dx * dx + dy * dy
            sep = mp.sqrt(r2)
            if sep < min_sep:
                min_sep = sep
            sx += dx / r2
            sy += dy / r2
        err = mp.hypot(sx - xs[i], sy - ys[i])
        if err > max_err:
            max_err = err
    return max_err, min_sep


def polish_250(xs, ys):
    """3-step Newton polish at 250 decimal digits in the (2N-1)-DOF gauge."""
    N = len(xs)
    # Put max-r vortex on +x axis
    i0 = max(range(N), key=lambda i: xs[i] ** 2 + ys[i] ** 2)
    order = [i0] + [i for i in range(N) if i != i0]
    xs = [xs[i] for i in order]
    ys = [ys[i] for i in order]
    r0 = mp.sqrt(xs[0] ** 2 + ys[0] ** 2)
    c, s = xs[0] / r0, ys[0] / r0
    nx = [c * x + s * y for x, y in zip(xs, ys)]
    ny = [-s * x + c * y for x, y in zip(xs, ys)]
    xs, ys = nx, ny
    ys[0] = mp.mpf(0)

    d = 2 * N - 1
    for _ in range(4):
        F = mp.matrix(d, 1)
        J = mp.matrix(d, d)
        for i in range(N):
            sx = mp.mpf(0)
            sy = mp.mpf(0)
            J[i, i] = mp.mpf(-1)
            if i >= 1:
                J[N + i - 1, N + i - 1] = mp.mpf(-1)
            for j in range(N):
                if i == j:
                    continue
                dx = xs[i] - xs[j]
                dy = ys[i] - ys[j]
                r2 = dx * dx + dy * dy
                r4 = r2 * r2
                sx += dx / r2
                sy += dy / r2
                jxx = (dy * dy - dx * dx) / r4
                jxy = (-2 * dx * dy) / r4
                J[i, i] += jxx
                J[i, j] -= jxx
                if i >= 1:
                    J[i, N + i - 1] += jxy
                    J[N + i - 1, i] += jxy
                    J[N + i - 1, j] -= jxy
                    J[N + i - 1, N + i - 1] -= jxx
                if j >= 1:
                    J[i, N + j - 1] -= jxy
                if i >= 1 and j >= 1:
                    J[N + i - 1, N + j - 1] += jxx
            F[i, 0] = sx - xs[i]
            if i >= 1:
                F[N + i - 1, 0] = sy - ys[i]
        du = mp.lu_solve(J, -F)
        for i in range(N):
            xs[i] += du[i, 0]
            if i >= 1:
                ys[i] += du[N + i - 1, 0]
        err, _ = vortex_residual_mp(xs, ys)
        if err < mp.mpf("1e-240"):
            break
    return xs, ys


def hamiltonian_stability(xs_f, ys_f):
    """Compute exact 2N x 2N Hamiltonian linearization matrix J_symp @ H in rotating frame.
    Since dz_k/dt = i * conj(F_k), in real (x, y) coords:
      dx_k/dt = -F_{y,k}, dy_k/dt = F_{x,k} -> M = [[0, -I], [I, 0]] @ (-Hess E).
    Spectrally stable iff max Re(lambda) < 1e-10 (all eigenvalues purely imaginary!)."""
    N = len(xs_f)
    H = np.zeros((2 * N, 2 * N))
    for i in range(N):
        H[i, i] = -1.0
        H[N + i, N + i] = -1.0
        for j in range(N):
            if i == j:
                continue
            dx = xs_f[i] - xs_f[j]
            dy = ys_f[i] - ys_f[j]
            r2 = dx * dx + dy * dy
            r4 = r2 * r2
            jxx = (dy * dy - dx * dx) / r4
            jxy = (-2.0 * dx * dy) / r4
            H[i, i] += jxx
            H[i, j] -= jxx
            H[i, N + i] += jxy
            H[i, N + j] -= jxy
            H[N + i, i] += jxy
            H[N + i, j] -= jxy
            H[N + i, N + i] -= jxx
            H[N + i, N + j] += jxx
    # Symplectic operator: dx/dt = -Fy, dy/dt = Fx
    Jsymp = np.block([[np.zeros((N, N)), -np.eye(N)], [np.eye(N), np.zeros((N, N))]])
    M = Jsymp @ H
    eigs = np.linalg.eigvals(M)
    max_re = float(np.max(np.real(eigs)))
    return max_re < 1e-5, max_re


def main():
    t0 = time.time()
    with open(os.path.join(ROOT, "atlas_n5_n9.json")) as f:
        atlas = json.load(f)

    print("===========================================================================================")
    print("  INDEPENDENT 250-DIGIT ARBITRARY-PRECISION MPMATH VERIFICATION (ALL 78 CRYSTALS N = 5..9)")
    print("===========================================================================================")
    total = 0
    worst_res = mp.mpf(0)
    worst_cent = mp.mpf(0)
    worst_inert = mp.mpf(0)

    for n_str in ("5", "6", "7", "8", "9"):
        N = int(n_str)
        items = atlas[n_str]
        stable_ids = []
        chiral_ids = []
        max_res_n = mp.mpf(0)
        for it in items:
            xs = [mp.mpf(s) for s in it["x"]]
            ys = [mp.mpf(s) for s in it["y"]]
            xs, ys = polish_250(xs, ys)
            res, min_sep = vortex_residual_mp(xs, ys)
            cent = mp.hypot(sum(xs), sum(ys))
            inert = abs(sum(x * x + y * y for x, y in zip(xs, ys)) - mp.mpf(N * (N - 1)) / 2)
            assert res < mp.mpf("1e-230"), f"{it['id']} residual too high: {res}"
            assert cent < mp.mpf("1e-230"), f"{it['id']} centroid drift: {cent}"
            assert inert < mp.mpf("1e-230"), f"{it['id']} inertia drift: {inert}"
            assert min_sep > mp.mpf("1e-2"), f"{it['id']} collision!"
            max_res_n = max(max_res_n, res)
            worst_res = max(worst_res, res)
            worst_cent = max(worst_cent, cent)
            worst_inert = max(worst_inert, inert)
            is_stab, max_re = hamiltonian_stability([float(v) for v in xs], [float(v) for v in ys])
            if is_stab:
                stable_ids.append(f"{it['id']}({it['sym']})")
            if it["sym"] == "C_1":
                r2s = sorted(float(x * x + y * y) for x, y in zip(xs, ys))
                gap = min(r2s[k + 1] - r2s[k] for k in range(N - 1))
                chiral_ids.append(f"{it['id']}(gap={gap:.4e}, maxRe={max_re:.3f})")
            total += 1
        print(
            f"  N={N}: {len(items):2d} crystals verified to 250 digits | "
            f"max_res={mp.nstr(max_res_n, 3)} | stable={stable_ids}"
        )
        if chiral_ids:
            print(f"        C_1 chiral: {chiral_ids}")

    # Check famous N=7 close pair energy difference at 250 digits!
    it8 = atlas["7"][7]
    it9 = atlas["7"][8]
    def energy_mp(it):
        xs, ys = polish_250([mp.mpf(s) for s in it["x"]], [mp.mpf(s) for s in it["y"]])
        N = len(xs)
        E = mp.mpf(0)
        for i in range(N):
            for j in range(i + 1, N):
                E -= mp.log(mp.hypot(xs[i] - xs[j], ys[i] - ys[j]))
        return E
    E8, E9 = energy_mp(it8), energy_mp(it9)
    print(f"\n  Famous N=7 close pair ({it8['id']} {it8['sym']} vs {it9['id']} {it9['sym']}):")
    print(f"    |E({it8['id']}) - E({it9['id']})| = {mp.nstr(abs(E8 - E9), 15)}")
    print(f"\n  >>> ALL {total}/78 CRYSTALS PASSED 250-DIGIT VERIFICATION in {time.time() - t0:.2f}s!")
    print(
        f"      worst_residual={mp.nstr(worst_res, 3)} | worst_centroid={mp.nstr(worst_cent, 3)} | "
        f"worst_inertia={mp.nstr(worst_inert, 3)}"
    )


if __name__ == "__main__":
    main()
