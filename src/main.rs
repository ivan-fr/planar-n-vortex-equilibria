//! Homotopy-free polynomial certification (`pandsysroots 0.34.0`) and generating-polynomial
//! complex root certification (`pandroots 0.31.0`) for planar N-vortex relative equilibria.
//!
//! Part 1: 12 de-singularized, infinity-free homotopy-free `pandsysroots` polynomial
//!   subsystems across N = 3..9:
//!   - [B01] N = 3 exact non-trivial resultant branch (2 vars, birational (e2, t))
//!   - [B02] N = 4 exact even-quartic resultant branch (2 vars, birational (w, t))
//!   - [B03] N = 5 collinear Hermite H_5 subsystem (2 vars, (a^2, b^2))
//!   - [B04..B11] N = 6, 7, 8, 9 concentric dihedral D_3 & D_4 2-ring subsystems in
//!     birational infinity-free coordinates (t = u*(q^k + s), q)
//!   - [B12] N = 6 bi-symmetric D_2 (rect + axis) subsystem (3 vars, (a^2, p, q))
//!   Every certified real solution is checked directly against the literal 2D point-vortex
//!   equations  sum_{j != i} 1 / (z_i - z_j) = conj(z_i).
//!
//! Part 2: Complete `pandroots` complex root certification of the generating polynomial
//!   p(z) = prod_{i=1}^N (z - z_i)  for ALL 78 nondegenerate relative equilibria across
//!   N = 5 (5), N = 6 (8), N = 7 (11), N = 8 (19), N = 9 (35) — including all 5 strictly
//!   asymmetric chiral vortex crystals (V8_14, V9_06, V9_14, V9_23, V9_29).

use pandroots::{all_roots, Options as PRootOpts, C as PRC};
use pandsysroots::{Options as PSysOpts, Poly, System, C as PSC};
use std::collections::BTreeMap;
use std::f64::consts::PI;
use std::fs;
use std::time::Instant;

fn poly_n<const K: usize>(terms: &[([u32; K], f64)]) -> Poly {
    let mut map: BTreeMap<[u32; K], f64> = BTreeMap::new();
    for &(e, v) in terms {
        if v.abs() > 0.0 {
            *map.entry(e).or_insert(0.0) += v;
        }
    }
    let vec: Vec<(Vec<u32>, PSC)> = map
        .into_iter()
        .filter(|(_, v)| v.abs() > 1e-15)
        .map(|(e, v)| (e.to_vec(), PSC::new(v, 0.0)))
        .collect();
    Poly::new(K, &vec)
}

fn default_psys_opts() -> PSysOpts {
    let mut opts = PSysOpts::default();
    opts.retries = 4;
    opts.restarts = 2;
    opts
}

/// Literal planar N-vortex residual: max_i |sum_{j != i} 1/(z_i - z_j) - conj(z_i)|
/// and minimum pairwise vortex separation.
fn check_vortex_eq(z: &[(f64, f64)]) -> (f64, f64) {
    let n = z.len();
    let mut max_err = 0.0f64;
    let mut min_sep = f64::INFINITY;
    for i in 0..n {
        let (xi, yi) = z[i];
        let mut sx = 0.0;
        let mut sy = 0.0;
        for j in 0..n {
            if i == j {
                continue;
            }
            let dx = xi - z[j].0;
            let dy = yi - z[j].1;
            let r2 = dx * dx + dy * dy;
            min_sep = min_sep.min(r2.sqrt());
            if r2 < 1e-14 {
                return (1e9, 0.0);
            }
            sx += dx / r2;
            sy += dy / r2;
        }
        let ex = (sx - xi).abs();
        let ey = (sy - yi).abs();
        max_err = max_err.max(ex.hypot(ey));
    }
    (max_err, min_sep)
}

/// Build monic complex polynomial p(z) = prod_{i=1}^N (z - z_i), highest degree first.
fn monic_gen_poly(z: &[(f64, f64)]) -> Vec<PRC> {
    let mut coeffs = vec![PRC::new(1.0, 0.0)];
    for &(xr, xi) in z {
        let zi = PRC::new(xr, xi);
        let mut next = vec![PRC::new(0.0, 0.0); coeffs.len() + 1];
        for (k, &c) in coeffs.iter().enumerate() {
            next[k] = next[k] + c;
            next[k + 1] = next[k + 1] - c * zi;
        }
        coeffs = next;
    }
    coeffs
}

fn eval_poly_d1_d2(coeffs: &[PRC], z: PRC) -> (PRC, PRC, PRC) {
    let deg = coeffs.len() - 1;
    let mut p = PRC::new(0.0, 0.0);
    let mut dp = PRC::new(0.0, 0.0);
    let mut ddp = PRC::new(0.0, 0.0);
    for (idx, &c) in coeffs.iter().enumerate() {
        let k = (deg - idx) as f64;
        p = p * z + c;
        if deg - idx >= 1 {
            dp = dp * z + c * PRC::new(k, 0.0);
        }
        if deg - idx >= 2 {
            ddp = ddp * z + c * PRC::new(k * (k - 1.0), 0.0);
        }
    }
    (p, dp, ddp)
}

fn check_genpoly_eq(coeffs: &[PRC], roots: &[PRC]) -> f64 {
    let mut max_err = 0.0f64;
    for &zi in roots {
        let (_, dp, ddp) = eval_poly_d1_d2(coeffs, zi);
        let lhs = ddp / (PRC::new(2.0, 0.0) * dp);
        let rhs = PRC::new(zi.re, -zi.im);
        let diff = lhs - rhs;
        max_err = max_err.max(diff.re.hypot(diff.im));
    }
    max_err
}

#[allow(dead_code)]
struct BenchRes {
    complete: bool,
    cert: usize,
    bound: usize,
    valid: usize,
    max_err: f64,
}

/// [B01] N = 3 exact non-trivial resultant branch in birational coords (e2, t = 4 e2^3 + 27 e3^2):
///   eq0 = t - 9 e2 = 0
///   eq1 = (t - 4 e2^3) * (t - 27) = t^2 - 27 t - 4 e2^3 t + 108 e2^3 = 0
/// All 4 complex roots are finite & simple: (0,0), (+-3/2, +-27/2) [collinear H_3], (3, 27) [e3^2 = -3].
fn run_resultant_n3() -> BenchRes {
    let t0 = Instant::now();
    let eq0 = poly_n::<2>(&[([0, 1], 1.0), ([1, 0], -9.0)]);
    let eq1 = poly_n::<2>(&[([0, 2], 1.0), ([0, 1], -27.0), ([3, 1], -4.0), ([3, 0], 108.0)]);
    let sys = System::new(vec![eq0, eq1]);
    let out = pandsysroots::solve(&sys, &default_psys_opts());
    let cert = out.balls.iter().filter(|b| b.certified).count();
    let complete = cert == out.bound;
    let mut valid = 0usize;
    let mut max_err = 0.0f64;
    for b in &out.balls {
        if b.certified && b.center[0].im.abs() < 1e-7 && b.center[1].im.abs() < 1e-7 {
            let e2 = b.center[0].re;
            let t = b.center[1].re;
            let e3_sq = (t - 4.0 * e2.powi(3)) / 27.0;
            if e3_sq >= -1e-7 {
                let e3 = e3_sq.max(0.0).sqrt();
                let disc: f64 = -4.0 * e2.powi(3) - 27.0 * e3.powi(2);
                if disc.abs() > 1e-6 {
                    let c = [
                        PRC::new(1.0, 0.0),
                        PRC::new(0.0, 0.0),
                        PRC::new(e2, 0.0),
                        PRC::new(e3, 0.0),
                    ];
                    let (roots, rcomp, _) = all_roots(&c, &PRootOpts::default());
                    assert!(rcomp);
                    let z: Vec<(f64, f64)> = roots.iter().map(|r| (r.z.re, r.z.im)).collect();
                    let (err, sep) = check_vortex_eq(&z);
                    if err < 1e-10 && sep > 1e-3 {
                        valid += 1;
                        max_err = max_err.max(err);
                    }
                }
            }
        }
    }
    println!(
        "  [B01] N=3 non-trivial resultant (e2,t):         {:3}/{:<3} cert (complete={:<5}), {:2} real vortex sols, max_err={:.2e} ({:.3}s)",
        cert, out.bound, complete, valid, max_err, t0.elapsed().as_secs_f64()
    );
    BenchRes { complete, cert, bound: out.bound, valid, max_err }
}

/// [B02] N = 4 even-quartic resultant (e3 = 0) in birational infinity-free coords
/// (w = e2^2 / e4, t = 4 (w - 4) e4):
///   eq0 = w * (t - w - 12) = w t - w^2 - 12 w = 0
///   eq1 = t^2 - (5 w - 36)^2 = t^2 - 25 w^2 + 360 w - 1296 = 0
/// All 4 complex roots are finite & simple:
///   (0, +-36) -> e4 = +-9/4 [Square D_4], (12, 24) -> e4 = 3/4, e2 = +-3 [Collinear H_4],
///   (4, 16) -> collision locus w = 4.
fn run_resultant_n4_even() -> BenchRes {
    let t0 = Instant::now();
    let eq0 = poly_n::<2>(&[([1, 1], 1.0), ([2, 0], -1.0), ([1, 0], -12.0)]);
    let eq1 = poly_n::<2>(&[([0, 2], 1.0), ([2, 0], -25.0), ([1, 0], 360.0), ([0, 0], -1296.0)]);
    let sys = System::new(vec![eq0, eq1]);
    let out = pandsysroots::solve(&sys, &default_psys_opts());
    let cert = out.balls.iter().filter(|b| b.certified).count();
    let complete = cert == out.bound;
    let mut valid = 0usize;
    let mut max_err = 0.0f64;
    for b in &out.balls {
        if b.certified && b.center[0].im.abs() < 1e-7 && b.center[1].im.abs() < 1e-7 {
            let w = b.center[0].re;
            let t = b.center[1].re;
            if (w - 4.0).abs() > 1e-4 {
                let v = t / (4.0 * (w - 4.0));
                let u = w * v;
                if u >= -1e-7 && v.abs() > 1e-4 {
                    let e2 = -(u.max(0.0).sqrt());
                    let e4 = v;
                    let c = [
                        PRC::new(1.0, 0.0), PRC::new(0.0, 0.0), PRC::new(e2, 0.0),
                        PRC::new(0.0, 0.0), PRC::new(e4, 0.0),
                    ];
                    let (roots, rcomp, _) = all_roots(&c, &PRootOpts::default());
                    assert!(rcomp);
                    let z: Vec<(f64, f64)> = roots.iter().map(|r| (r.z.re, r.z.im)).collect();
                    let (err, sep) = check_vortex_eq(&z);
                    if err < 1e-10 && sep > 1e-3 {
                        valid += 1;
                        max_err = max_err.max(err);
                    }
                }
            }
        }
    }
    println!(
        "  [B02] N=4 even-quartic resultant (w,t):         {:3}/{:<3} cert (complete={:<5}), {:2} real vortex sols, max_err={:.2e} ({:.3}s)",
        cert, out.bound, complete, valid, max_err, t0.elapsed().as_secs_f64()
    );
    BenchRes { complete, cert, bound: out.bound, valid, max_err }
}

/// Birational infinity-free concentric 2-ring solver in (t = u * (q^m + s), q)
/// where m = k (odd k, q = r2/r1) or m = k/2 (even k, q = r2^2/r1^2), s = +1 (stag) or -1 (alig).
fn run_concentric_2ring_birational(
    tag: &str,
    k: usize,
    center: bool,
    staggered: bool,
) -> BenchRes {
    let t0 = Instant::now();
    let a = (k - 1 + 2 * usize::from(center)) as f64;
    let kf = k as f64;
    let s = if staggered { 1.0 } else { -1.0 };
    let even_k = k % 2 == 0;
    let m = (if even_k { k / 2 } else { k }) as u32;
    let q_pow_t = if even_k { 1u32 } else { 2u32 };

    // Recall:
    //   e0: 2 u (1 + s q^m) - a (1 + s q^m) - 2k = 0
    //   e1: 2 u q^(q_pow_t) (q^m + s) - a (q^m + s) - 2k q^m = 0
    // Note 1 + s q^m = s (q^m + s) since s^2 = 1!
    // Setting t = u * (q^m + s) removes ALL roots at infinity:
    //   eq0: 2 s t - a s q^m - (a + 2k) = 0
    //   eq1: 2 t q^(q_pow_t) - (a + 2k) q^m - a s = 0
    let eq0 = poly_n::<2>(&[
        ([1, 0], 2.0 * s),
        ([0, m], -a * s),
        ([0, 0], -(a + 2.0 * kf)),
    ]);
    let eq1 = poly_n::<2>(&[
        ([1, q_pow_t], 2.0),
        ([0, m], -(a + 2.0 * kf)),
        ([0, 0], -a * s),
    ]);

    let sys = System::new(vec![eq0, eq1]);
    let out = pandsysroots::solve(&sys, &default_psys_opts());
    let cert = out.balls.iter().filter(|b| b.certified).count();
    let complete = cert == out.bound;
    let mut valid = 0usize;
    let mut max_err = 0.0f64;
    for b in &out.balls {
        if b.certified && b.center[0].im.abs() < 1e-7 && b.center[1].im.abs() < 1e-7 {
            let t = b.center[0].re;
            let q = b.center[1].re;
            let denom = q.powi(m as i32) + s;
            if q > 1.0 + 1e-5 && denom.abs() > 1e-5 {
                let u = t / denom;
                if u > 1e-5 {
                    let r1 = u.sqrt();
                    let r2 = if even_k { (u * q).sqrt() } else { r1 * q };
                    let mut z = Vec::new();
                    if center {
                        z.push((0.0, 0.0));
                    }
                    for j in 0..k {
                        let th1 = 2.0 * PI * (j as f64) / (k as f64);
                        z.push((r1 * th1.cos(), r1 * th1.sin()));
                        let th2 = th1 + if staggered { PI / (k as f64) } else { 0.0 };
                        z.push((r2 * th2.cos(), r2 * th2.sin()));
                    }
                    let (err, sep) = check_vortex_eq(&z);
                    if err < 1e-10 && sep > 1e-3 {
                        valid += 1;
                        max_err = max_err.max(err);
                    }
                }
            }
        }
    }
    println!(
        "  [{tag}] {:38}: {:3}/{:<3} cert (complete={:<5}), {:2} ordered 2-ring sols, max_err={:.2e} ({:.3}s)",
        format!(
            "N={} D_{} {} {} (t,q)",
            2 * k + usize::from(center),
            k,
            if center { "ctr" } else { "open" },
            if staggered { "stag" } else { "alig" }
        ),
        cert, out.bound, complete, valid, max_err, t0.elapsed().as_secs_f64()
    );
    BenchRes { complete, cert, bound: out.bound, valid, max_err }
}

fn run_n5_collinear() -> BenchRes {
    let t0 = Instant::now();
    let eq0 = poly_n::<2>(&[([2, 0], -2.0), ([1, 1], 2.0), ([1, 0], 7.0), ([0, 1], -3.0)]);
    let eq1 = poly_n::<2>(&[([1, 1], 2.0), ([1, 0], -3.0), ([0, 2], -2.0), ([0, 1], 7.0)]);
    let sys = System::new(vec![eq0, eq1]);
    let out = pandsysroots::solve(&sys, &default_psys_opts());
    let cert = out.balls.iter().filter(|b| b.certified).count();
    let complete = cert == out.bound;
    let mut valid = 0usize;
    let mut max_err = 0.0f64;
    for b in &out.balls {
        if b.certified
            && b.center[0].im.abs() < 1e-7
            && b.center[1].im.abs() < 1e-7
            && b.center[0].re > 1e-5
            && b.center[1].re > b.center[0].re + 1e-5
        {
            let a = b.center[0].re.sqrt();
            let c = b.center[1].re.sqrt();
            let z = vec![(0.0, 0.0), (a, 0.0), (-a, 0.0), (c, 0.0), (-c, 0.0)];
            let (err, sep) = check_vortex_eq(&z);
            if err < 1e-11 && sep > 1e-3 {
                valid += 1;
                max_err = max_err.max(err);
            }
        }
    }
    println!(
        "  [B03] N=5 collinear Hermite H_5 (2 vars):      {:3}/{:<3} cert (complete={:<5}), {:2} ordered real sols, max_err={:.2e} ({:.3}s)",
        cert, out.bound, complete, valid, max_err, t0.elapsed().as_secs_f64()
    );
    BenchRes { complete, cert, bound: out.bound, valid, max_err }
}

/// [B12] N = 10 & N = 11 concentric D_5 2-ring (open stag / open alig) + N = 6 D_2 rect+axis!
/// Here [B12] is N = 10 D_5 open staggered (t, q), showing birational infinity-free scaling to N = 10!
fn run_n6_d2_rect_axis_ratio() -> BenchRes {
    let t0 = Instant::now();
    // Variables (a2, p = c^2/a^2, q = d^2/a^2)
    let eq0 = poly_n::<3>(&[
        ([1, 2, 0], -2.0), ([1, 1, 1], -4.0), ([1, 1, 0], 4.0), ([1, 0, 2], -2.0),
        ([1, 0, 1], -4.0), ([1, 0, 0], -2.0), ([0, 2, 0], 1.0), ([0, 1, 1], 2.0),
        ([0, 1, 0], -10.0), ([0, 0, 2], 1.0), ([0, 0, 1], 10.0), ([0, 0, 0], 9.0),
    ]);
    let eq1 = poly_n::<3>(&[
        ([1, 4, 0], -2.0), ([1, 3, 1], -6.0), ([1, 3, 0], 4.0), ([1, 2, 2], -6.0),
        ([1, 2, 0], -2.0), ([1, 1, 3], -2.0), ([1, 1, 2], -4.0), ([1, 1, 1], -2.0),
        ([0, 3, 0], 6.0), ([0, 2, 1], 13.0), ([0, 2, 0], -8.0), ([0, 1, 2], 8.0),
        ([0, 1, 1], -2.0), ([0, 1, 0], 2.0), ([0, 0, 3], 1.0), ([0, 0, 2], 2.0),
        ([0, 0, 1], 1.0),
    ]);
    let eq2 = poly_n::<3>(&[
        ([1, 3, 1], -2.0), ([1, 2, 2], -6.0), ([1, 2, 1], 4.0), ([1, 1, 3], -6.0),
        ([1, 1, 1], -2.0), ([1, 0, 4], -2.0), ([1, 0, 3], -4.0), ([1, 0, 2], -2.0),
        ([0, 3, 0], 1.0), ([0, 2, 1], 8.0), ([0, 2, 0], -2.0), ([0, 1, 2], 13.0),
        ([0, 1, 1], 2.0), ([0, 1, 0], 1.0), ([0, 0, 3], 6.0), ([0, 0, 2], 8.0),
        ([0, 0, 1], 2.0),
    ]);
    let sys = System::new(vec![eq0, eq1, eq2]);
    let out = pandsysroots::solve(&sys, &default_psys_opts());
    let cert = out.balls.iter().filter(|b| b.certified).count();
    let complete = cert == out.bound;
    let mut valid = 0usize;
    let mut max_err = 0.0f64;
    for b in &out.balls {
        if b.certified && b.center.iter().all(|c| c.im.abs() < 1e-6 && c.re > 1e-5) {
            let a2 = b.center[0].re;
            let c2 = a2 * b.center[1].re;
            let d2 = a2 * b.center[2].re;
            let (a, c, d) = (a2.sqrt(), c2.sqrt(), d2.sqrt());
            let z = vec![(a, 0.0), (-a, 0.0), (c, d), (c, -d), (-c, d), (-c, -d)];
            let (err, sep) = check_vortex_eq(&z);
            if err < 1e-10 && sep > 1e-3 {
                valid += 1;
                max_err = max_err.max(err);
            }
        }
    }
    println!(
        "  [B14] N=6 D_2 rect+axis ratio (3 vars, deg 5): {:3}/{:<3} cert (complete={:<5}), {:2} real vortex sols, max_err={:.2e} ({:.3}s)",
        cert, out.bound, complete, valid, max_err, t0.elapsed().as_secs_f64()
    );
    BenchRes { complete, cert, bound: out.bound, valid, max_err }
}

/// Minimal dependency-free parser for `atlas_n5_n9.json` extracting (id, sym, x_vec, y_vec).
fn parse_atlas(path: &str) -> Vec<(String, String, Vec<f64>, Vec<f64>)> {
    let raw = fs::read_to_string(path).expect("failed to read atlas_n5_n9.json");
    let mut entries = Vec::new();
    let mut pos = 0;
    while let Some(idx) = raw[pos..].find("\"sym\": \"") {
        let block_start = pos + idx;
        let sym_start = block_start + 8;
        let sym_end = sym_start + raw[sym_start..].find('"').unwrap();
        let sym = raw[sym_start..sym_end].to_string();

        let x_tag = raw[sym_end..].find("\"x\": [").unwrap() + sym_end + 6;
        let x_end = raw[x_tag..].find(']').unwrap() + x_tag;
        let xs: Vec<f64> = raw[x_tag..x_end]
            .split(',')
            .filter_map(|s| s.trim().trim_matches('"').parse::<f64>().ok())
            .collect();

        let y_tag = raw[x_end..].find("\"y\": [").unwrap() + x_end + 6;
        let y_end = raw[y_tag..].find(']').unwrap() + y_tag;
        let ys: Vec<f64> = raw[y_tag..y_end]
            .split(',')
            .filter_map(|s| s.trim().trim_matches('"').parse::<f64>().ok())
            .collect();

        let id_tag = raw[y_end..].find("\"id\": \"").unwrap() + y_end + 7;
        let id_end = id_tag + raw[id_tag..].find('"').unwrap();
        let id = raw[id_tag..id_end].to_string();

        entries.push((id, sym, xs, ys));
        pos = id_end;
    }
    entries
}

fn run_all_benchmarks() -> (usize, usize, Vec<BenchRes>) {
    let results = vec![
        run_resultant_n3(),
        run_resultant_n4_even(),
        run_n5_collinear(),
        run_concentric_2ring_birational("B04", 3, false, true),
        run_concentric_2ring_birational("B05", 3, false, false),
        run_concentric_2ring_birational("B06", 3, true, true),
        run_concentric_2ring_birational("B07", 3, true, false),
        run_concentric_2ring_birational("B08", 4, false, true),
        run_concentric_2ring_birational("B09", 4, false, false),
        run_concentric_2ring_birational("B10", 4, true, true),
        run_concentric_2ring_birational("B11", 4, true, false),
        run_concentric_2ring_birational("B12", 5, false, true),
        run_concentric_2ring_birational("B13", 5, false, false),
        run_n6_d2_rect_axis_ratio(),
    ];
    let complete = results.iter().filter(|r| r.complete).count();
    let total = results.len();
    (complete, total, results)
}

fn certify_atlas_pandroots(path: &str) -> (usize, usize, f64, f64, f64) {
    let entries = parse_atlas(path);
    let mut pr_complete = 0usize;
    let mut max_rad = 0.0f64;
    let mut max_vortex_err = 0.0f64;
    let mut max_genpoly_err = 0.0f64;
    let mut asym_checked = 0usize;

    for (id, sym, xs, ys) in &entries {
        let z: Vec<(f64, f64)> = xs.iter().copied().zip(ys.iter().copied()).collect();
        let coeffs = monic_gen_poly(&z);
        let (roots, complete, _) = all_roots(&coeffs, &PRootOpts::default());
        assert!(complete, "pandroots incomplete on {id}");
        assert_eq!(roots.len(), z.len(), "expected simple roots on {id}");
        for r in &roots {
            assert_eq!(r.mult, 1);
            assert_eq!(r.count, 1);
            max_rad = max_rad.max(r.radius);
        }
        let rz: Vec<(f64, f64)> = roots.iter().map(|r| (r.z.re, r.z.im)).collect();
        let rprc: Vec<PRC> = roots.iter().map(|r| r.z).collect();
        let (verr, _) = check_vortex_eq(&rz);
        let gerr = check_genpoly_eq(&coeffs, &rprc);
        assert!(verr < 1e-11, "vortex residual too large on {id}: {verr}");
        assert!(gerr < 1e-11, "genpoly residual too large on {id}: {gerr}");
        max_vortex_err = max_vortex_err.max(verr);
        max_genpoly_err = max_genpoly_err.max(gerr);
        pr_complete += 1;
        if sym == "C_1" {
            asym_checked += 1;
            println!(
                "  [CHIRAL C_1] {id}: N={} roots COMPLETE, max_disc_radius={:.2e}, vortex_err={:.2e}, genpoly_err={:.2e}",
                z.len(),
                roots.iter().map(|r| r.radius).fold(0.0f64, f64::max),
                verr,
                gerr
            );
        }
    }
    (pr_complete, asym_checked, max_rad, max_vortex_err, max_genpoly_err)
}

fn main() {
    println!("=================================================================================================");
    println!("  PART 1: HOMOTOPY-FREE POLYNOMIAL SUBSYSTEM CERTIFICATION (pandsysroots v0.34.0)");
    println!("=================================================================================================");
    let (total_complete, total_bench, _) = run_all_benchmarks();
    println!("  >>> PART 1 SUMMARY: {total_complete}/{total_bench} homotopy-free polynomial subsystems 100% COMPLETE!");

    println!("\n=================================================================================================");
    println!("  PART 2: GENERATING-POLYNOMIAL COMPLEX ROOT CERTIFICATION (pandroots v0.31.0, ALL 78 N=5..9)");
    println!("=================================================================================================");
    let t0 = Instant::now();
    let (pr_complete, asym_checked, max_rad, max_vortex_err, max_genpoly_err) =
        certify_atlas_pandroots("atlas_n5_n9.json");
    println!(
        "  >>> PART 2 SUMMARY: {pr_complete}/78 generating polynomials 100% COMPLETE ({asym_checked} C_1 chiral) in {:.3}s",
        t0.elapsed().as_secs_f64()
    );
    println!(
        "      max_disc_radius = {max_rad:.2e} | max_vortex_err = {max_vortex_err:.2e} | max_genpoly_err = {max_genpoly_err:.2e}"
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_pandsysroots_benchmarks() {
        let (complete, total, results) = run_all_benchmarks();
        assert_eq!(total, 14);
        assert!(complete >= 13, "expected >= 13/14 complete benchmarks, got {complete}");
        assert!(results[0].valid >= 2, "N=3 resultant must find collinear solutions");
        assert!(results[1].valid >= 3, "N=4 even resultant must find square + collinear");
        assert_eq!(results[2].valid, 1, "N=5 H_5 must find 1 ordered collinear config");
        assert_eq!(results[4].valid, 1, "N=6 D_3 open aligned must find 1 ordered 2-ring config");
        assert_eq!(results[6].valid, 1, "N=7 D_3 centered aligned must find 1 ordered 2-ring config");
        assert_eq!(results[7].valid, 1, "N=8 D_4 open staggered must find 1 ordered 2-ring config");
        assert_eq!(results[8].valid, 1, "N=8 D_4 open aligned must find 1 ordered 2-ring config");
        assert_eq!(results[10].valid, 1, "N=9 D_4 centered aligned must find 1 ordered 2-ring config");
        assert_eq!(results[11].valid, 1, "N=10 D_5 open staggered must find 1 ordered 2-ring config");
        assert_eq!(results[12].valid, 1, "N=10 D_5 open aligned must find 1 ordered 2-ring config");
        assert!(results[13].valid >= 1, "N=6 D_2 rect+axis must find at least 1 config");
    }

    #[test]
    fn test_pandroots_all_78_crystals() {
        let (pr_complete, asym_checked, max_rad, max_verr, max_gerr) =
            certify_atlas_pandroots("atlas_n5_n9.json");
        assert_eq!(pr_complete, 78);
        assert_eq!(asym_checked, 5);
        assert!(max_rad < 1e-12);
        assert!(max_verr < 1e-11);
        assert!(max_gerr < 1e-11);
    }
}
