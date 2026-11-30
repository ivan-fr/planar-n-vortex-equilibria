import numpy as np
import mpmath as mp
import json, os, time

mp.mp.dps = 120

def polish_newton_f64(z, max_iter=60):
    N = len(z)
    xy = np.concatenate([z.real, z.imag])
    for _ in range(max_iter):
        z = xy[:N] + 1j * xy[N:]
        diff = z[:, None] - z[None, :]
        np.fill_diagonal(diff, 1.0)
        inv_diff = 1.0 / diff
        np.fill_diagonal(inv_diff, 0.0)
        f = inv_diff.sum(axis=1) - np.conj(z)
        res = np.concatenate([f.real, f.imag])
        if np.max(np.abs(res)) < 1e-13:
            break
        inv2 = inv_diff * inv_diff
        A = inv2.copy()
        np.fill_diagonal(A, -inv2.sum(axis=1))
        J = np.zeros((2 * N, 2 * N))
        J[:N, :N] = A.real - np.eye(N)
        J[:N, N:] = -A.imag
        J[N:, :N] = A.imag
        J[N:, N:] = A.real + np.eye(N)
        step, _, _, _ = np.linalg.lstsq(J, -res, rcond=1e-12)
        nrm = np.linalg.norm(step)
        if nrm > 1.0:
            step = step / nrm
        xy = xy + step
    z = xy[:N] + 1j * xy[N:]
    diff = z[:, None] - z[None, :]
    np.fill_diagonal(diff, np.inf)
    f = (1.0 / diff).sum(axis=1) - np.conj(z)
    return z, float(np.max(np.abs(f))), float(np.min(np.abs(diff)))

def canonical_sig_f64(z):
    N = len(z)
    z = z - z.mean()
    r2 = np.sum(np.abs(z)**2)
    z = z * np.sqrt(N * (N - 1) / (2.0 * r2))
    d2 = sorted(abs(z[i] - z[j])**2 for i in range(N) for j in range(i + 1, N))
    r = sorted(np.abs(z)**2)
    return np.array(r + d2)

def check_symmetry(z, tol=1e-8):
    N = len(z)
    z = z - z.mean()
    max_rot = 1
    for k in range(2, N + 1):
        rot = z * np.exp(2j * np.pi / k)
        if np.max(np.min(np.abs(rot[:, None] - z[None, :]), axis=1)) < tol:
            max_rot = k
    idx0 = int(np.argmax(np.abs(z)))
    z0 = z[idx0]
    has_refl = False
    for j in range(N):
        if abs(abs(z[j]) - abs(z0)) < 1e-4:
            phase = z[j] / np.conj(z0)
            phase = phase / abs(phase)
            refl = phase * np.conj(z)
            if np.max(np.min(np.abs(refl[:, None] - z[None, :]), axis=1)) < tol:
                has_refl = True
                break
    if has_refl:
        return f"D_{max_rot}" if max_rot > 1 else "C_s"
    return f"C_{max_rot}"

def linear_stability(z):
    # Planar identical vortex dynamics in co-rotating frame (omega = 1):
    # dz_i/dt = i * (sum_{j!=i} 1/(conj(z_i) - conj(z_j)) - z_i)
    # In real coords (x, y), Hamiltonian H = -(1/2) sum_{i<j} log((x_i-x_j)^2+(y_i-y_j)^2) + (1/2) sum (x_i^2+y_i^2)
    # dx_i/dt = dH/dy_i, dy_i/dt = -dH/dx_i => linearized matrix M = J_symp * Hess(H)!
    # Notice our F_x = sum (x_i-x_j)/r^2 - x_i = -dH/dx_i, F_y = -dH/dy_i!
    # So Hess(H) = -J_F, and M = [[0, I], [-I, 0]] * (-J_F)!
    N = len(z)
    x = z.real; y = z.imag
    JF = np.zeros((2 * N, 2 * N))
    for i in range(N):
        are = 0.0; aim = 0.0
        for j in range(N):
            if i == j: continue
            dx = x[i] - x[j]; dy = y[i] - y[j]
            r2 = dx * dx + dy * dy; r4 = r2 * r2
            ar = (dx * dx - dy * dy) / r4
            ai = (-2 * dx * dy) / r4
            JF[i, j] = ar; JF[i, N + j] = -ai
            JF[N + i, j] = -ai; JF[N + i, N + j] = -ar
            are += ar; aim += ai
        JF[i, i] = -are - 1.0; JF[i, N + i] = aim
        JF[N + i, i] = aim; JF[N + i, N + i] = are - 1.0
    # Hess(H) = -JF (symmetric!)
    Hmat = -JF
    # Morse index (number of negative eigenvalues of Hess(H), excluding 1 zero rotation mode)
    heigs = np.linalg.eigvalsh(Hmat)
    morse_idx = int(np.sum(heigs < -1e-6))
    # Symplectic stability matrix M = J_symp * Hmat
    Jsymp = np.block([[np.zeros((N, N)), np.eye(N)], [-np.eye(N), np.zeros((N, N))]])
    M = Jsymp @ Hmat
    eigs = np.linalg.eigvals(M)
    max_re = float(np.max(np.abs(eigs.real)))
    spectrally_stable = (max_re < 1e-6)
    return morse_idx, spectrally_stable, max_re

def polish_mp_120(z_init, iters=18):
    N = len(z_init)
    # Canonical gauge: sort vortices by |z_i| descending (so vortex 0 is largest radius),
    # rotate so z_0 lies on positive real axis (y_0 = 0, x_0 > 0)!
    # Wait: for centered/symmetric configs with ties, just pick argmax |z| and put it at index 0.
    order = sorted(range(N), key=lambda i: (-abs(z_init[i]), -z_init[i].real, -z_init[i].imag))
    z0 = z_init[order]
    z0 = z0 - z0.mean()
    ang = np.angle(z0[0])
    z0 = z0 * np.exp(-1j * ang)
    x = [mp.mpf(float(z0[i].real)) for i in range(N)]
    y = [mp.mpf(float(z0[i].imag)) for i in range(N)]
    y[0] = mp.mpf(0)

    def eval_FJ(x, y):
        F = [mp.mpf(0)] * (2 * N)
        J = mp.matrix(2 * N, 2 * N)
        for i in range(N):
            sx = mp.mpf(0); sy = mp.mpf(0)
            are = mp.mpf(0); aim = mp.mpf(0)
            for j in range(N):
                if i == j: continue
                dx = x[i] - x[j]; dy = y[i] - y[j]
                r2 = dx * dx + dy * dy; r4 = r2 * r2
                sx += dx / r2; sy += dy / r2
                ar = (dx * dx - dy * dy) / r4
                ai = (-2 * dx * dy) / r4
                J[i, j] = ar; J[i, N + j] = -ai
                J[N + i, j] = -ai; J[N + i, N + j] = -ar
                are += ar; aim += ai
            F[i] = sx - x[i]; F[N + i] = sy - y[i]
            J[i, i] = -are - 1; J[i, N + i] = aim
            J[N + i, i] = aim; J[N + i, N + i] = are - 1
        return F, J

    # Drop variable y[0] (col N) and drop equation F[N] (row N) — wait:
    # By exact rotational identity sum_i (x_i F_{N+i} - y_i F_i) = 0, since y_0 = 0 and x_0 > 0,
    # F[N] = (-1/x_0) * sum_{i>=1} (x_i F_{N+i} - y_i F_i)!!
    # THAT MEANS DROPPING ROW N AND COL N IS AN EXACT (2N-1) x (2N-1) SQUARE SYSTEM WITH EXACT RECONSTRUCTION!!
    keep = [c for c in range(2 * N) if c != N]
    m = 2 * N - 1
    for _ in range(iters):
        F, J = eval_FJ(x, y)
        if max(abs(v) for v in F) < mp.mpf('1e-105'):
            break
        A = mp.matrix(m, m)
        b = mp.matrix(m, 1)
        for r in range(m):
            rr = keep[r]
            b[r, 0] = -F[rr]
            for c in range(m):
                A[r, c] = J[rr, keep[c]]
        try:
            step = mp.lu_solve(A, b)
        except Exception:
            break
        for r in range(m):
            cc = keep[r]
            if cc < N: x[cc] += step[r, 0]
            else: y[cc - N] += step[r, 0]
    F, J = eval_FJ(x, y)
    res = max(abs(v) for v in F)
    Jred = np.array([[float(J[keep[r], keep[c]]) for c in range(m)] for r in range(m)])
    sv_min = float(np.linalg.svd(Jred, compute_uv=False)[-1])
    E = mp.mpf(0)
    d2 = []
    for i in range(N):
        for j in range(i + 1, N):
            val = (x[i] - x[j])**2 + (y[i] - y[j])**2
            d2.append(val)
            E -= mp.log(mp.sqrt(val))
    d2.sort()
    return x, y, float(res), sv_min, E, d2

def build_atlas(N, trials, seed):
    rng = np.random.default_rng(seed)
    cands = []; sigs = []
    for tr in range(trials):
        mode = tr % 5
        if mode == 0:
            a = int(rng.integers(0, N + 1))
            if (N - a) % 2 != 0: a = a - 1 if a > 0 else 1
            b = (N - a) // 2
            u = rng.normal(0, 1.8, b); v = rng.uniform(0.15, 2.5, b)
            z0 = np.concatenate([rng.normal(0, 1.8, a) + 0j, u + 1j * v, u - 1j * v])
        elif mode == 1:
            b = N // 2
            u = rng.normal(0, 1.8, b) + 1j * rng.normal(0, 1.8, b)
            z0 = np.concatenate([u, -u, [0j] if N % 2 == 1 else []])
        elif mode == 2:
            ang = np.linspace(0, 2 * np.pi, N - 1, endpoint=False)
            z0 = np.concatenate([[0j], np.sqrt(N / 2.0) * np.exp(1j * ang)]) + rng.normal(0, 0.7, N) + 1j * rng.normal(0, 0.7, N)
        else:
            z0 = rng.normal(0, 1.8, N) + 1j * rng.normal(0, 1.8, N)
        z, err, msep = polish_newton_f64(z0, max_iter=65)
        if err < 1e-11 and msep > 1e-3:
            sig = canonical_sig_f64(z)
            if not any(np.max(np.abs(sig - s)) < 1e-5 for s in sigs):
                sigs.append(sig); cands.append(z)
    out = []
    for z0 in cands:
        x, y, res, sv_min, E, d2 = polish_mp_120(z0)
        if res < 1e-80 and sv_min > 1e-6:
            if not any(max(abs(float(a - b)) for a, b in zip(d2, o["d2"])) < 1e-10 for o in out):
                zf = np.array([complex(float(x[i]), float(y[i])) for i in range(N)])
                sym = check_symmetry(zf, tol=1e-9)
                morse, stable, max_re = linear_stability(zf)
                r2 = sorted(float(x[i]**2 + y[i]**2) for i in range(N))
                min_r2_gap = min(r2[i+1] - r2[i] for i in range(N - 1))
                out.append({
                    "E": float(E),
                    "sym": sym,
                    "morse_idx": morse,
                    "spectrally_stable": stable,
                    "max_re_eig": max_re,
                    "sv_min_red": sv_min,
                    "min_r2_gap": min_r2_gap,
                    "x": [mp.nstr(v, 50) for v in x],
                    "y": [mp.nstr(v, 50) for v in y],
                    "d2": d2,
                })
    out.sort(key=lambda o: o["E"])
    for idx, o in enumerate(out):
        o["id"] = f"V{N}_{idx+1:02d}"
        del o["d2"]
    stables = [o["id"] + "(" + o["sym"] + ")" for o in out if o["spectrally_stable"]]
    asyms = [(o["id"], o["min_r2_gap"], o["morse_idx"], o["sv_min_red"]) for o in out if o["sym"] == "C_1"]
    print(f"N={N}: {len(out)} nondeg (120-digit) | stable={stables} | C_1 asymmetric={len(asyms)}")
    for a in asyms:
        print(f"   ASYM {a[0]}: min_r2_gap={a[1]:.3e}, morse={a[2]}, sv_min={a[3]:.3e}")
    return out

atlas = {}
for N, tr, sd in [(5, 2000, 1), (6, 4000, 2), (7, 8000, 3), (8, 25000, 4), (9, 40000, 5)]:
    atlas[str(N)] = build_atlas(N, tr, sd)

with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "atlas_n5_n9.json"), "w") as f:
    json.dump(atlas, f, indent=2)
print("Saved atlas_n5_n9.json!")
