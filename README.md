# Machine-Certified Planar $N$-Vortex Relative Equilibria

[![Verification CI](https://github.com/ivan-fr/planar-n-vortex-equilibria/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/planar-n-vortex-equilibria/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24689044.svg)](https://doi.org/10.5281/zenodo.24689044)

End-to-end formally verified study of **planar point-vortex relative equilibria**

$$\sum_{\substack{j = 1 \\ j \neq i}}^{N} \frac{\Gamma_j}{z_i - z_j} = \omega \bar{z}_i \qquad (i = 1, \dots, N),$$

combining **pure Lean 4.36.0 / Mathlib4 formal proofs** (zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide` — strictly `[propext, Classical.choice, Quot.sound]`), **homotopy-free Rust polynomial certification** (`pandsysroots 0.34.0` & `pandroots 0.31.0`), **independent 250-digit `mpmath` verification**, and an **AMS LaTeX preprint**.

Unlike Newtonian $N$-body central configurations (which involve irrational $1/r_{ij}^3$ square roots), the planar point-vortex equations are **purely rational** ($1/r_{ij}^2$ in Cartesian coordinates, or $p''(z_i) = 2\bar{z}_i p'(z_i)$ via the generating polynomial $p(z) = \prod_{i=1}^N (z - z_i)$), making them an ideal target for exact algebraic formalization, homotopy-free BKK/subdivision certification, and pure-integer interval Krawczyk–Banach proofs.

---

## Key Formal Results (Lean 4.36.0 / Mathlib4)

All 23 headline theorems are audited in [lean/PlanarVortex/Audit.lean](lean/PlanarVortex/Audit.lean) and depend exclusively on `[propext, Classical.choice, Quot.sound]`:

| Module | Headline Theorems | Result |
|---|---|---|
| [`VortexModel.lean`](lean/PlanarVortex/VortexModel.lean) | `isRealVortexRE_iff_isComplexVortexRE`, `vortexRE_centroid`, `vortexRE_angular_inertia`, `identicalVortexRE_inertia`, `vortex_rotational_identity`, `reconstruct_2N_from_2N_minus_1`, `identical_complexVortexRE_iff_genPoly`, `asymmetric_and_chiral_of_distinct_radii` | All-$N$ real $\iff$ complex equivalence, center of vorticity $\sum \Gamma_i z_i = 0$, angular impulse $\sum \Gamma_i |z_i|^2 = \frac{1}{2\omega}\sum_{i\neq j}\Gamma_i \Gamma_j$, exact $(2N-1)\to 2N$ Noether gauge reconstruction, generating-polynomial equivalence $p''(z_i)=2\bar{z}_i p'(z_i)$, and distinct-radii criterion for $C_1$ asymmetry & strict chirality. |
| [`ExactFamilies.lean`](lean/PlanarVortex/ExactFamilies.lean) | `regularPolygon_isComplexVortexRE`, `centeredPolygon_isComplexVortexRE`, `unit_root_second_order_sum`, `regularHeptagon_linearly_degenerate`, `centeredNonagon_linearly_degenerate`, `complete_classification_N3` | Exact all-$N$ regular $N$-gon and centered $M$-gon families, universal second-order mode sum $\sum_{j=1}^{N-1} \frac{1-\zeta_N^{pj}}{(1-\zeta_N^j)^2} = \frac{(p-2)(p-N)}{2}$, explicit non-rotational nullmodes for the **Kelvin–Thomson $N=7$ ($D_7$)** and **centered nonagon $N=10$ ($D_9$)** linear degeneracies, and **unconditional all-complex classification for $N=3$** (equilateral $D_3$ or collinear $H_3$). |
| [`PositiveGrowthAllN.lean`](lean/PlanarVortex/PositiveGrowthAllN.lean) | `outer_stagnation_S_gt_one`, `collinear_exact_factorial_all_N` | All-$N$ positive-circulation hyperbolic outer stagnation saddle theorem ($S > 1$) and the full **Moulton–O'Neil–Aref $N!$ theorem**: every ordering chamber contains a unique collinear relative equilibrium for every $N \ge 2$ and every $\Gamma \in \mathbb{R}_{>0}^N$. |
| [`GaugeCert.lean`](lean/PlanarVortex/GaugeCert.lean) & [`BanachEngine.lean`](lean/PlanarVortex/BanachEngine.lean) | `banach_krawczyk_fin`, `certify_vortex_root`, `certify_vortex_persist`, `not_isSimilar_of_radSq_cut`, `certify_asymmetric_and_chiral_box` | Generic all-$N$ pure-integer $(2N-1)$-DOF Krawczyk–Banach certifier (`decide +kernel`) with quarter-contraction headroom ($\le 1/4$), automatically certifying simultaneous open-neighborhood circulation-perturbation persistence $\Gamma \in B_\varepsilon(\mathbf{1}) \subset \mathbb{R}_{>0}^N$. |
| [`AtlasTheorems.lean`](lean/PlanarVortex/AtlasTheorems.lean) + `CertsN5N6`..`CertsN9D` | `atlas_N5_certified_and_persistent`, `atlas_N6_certified_and_persistent`, `atlas_N7_certified_and_persistent`, `atlas_N8_certified_chiral_and_persistent`, `atlas_N9_certified_chiral_and_persistent` | Machine-certified atlas of **all 78 nondegenerate crystals** for $N=5..9$ (+ exact $D_7$ at $N=7$), pairwise $O(2)\times S_N$ separation via squared-radius pigeonhole cuts, **formal $C_1$ asymmetry and strict chirality** of Aref–Vainchtein's `V8_14` and all 4 chiral $N=9$ crystals (`V9_06`, `V9_14`, `V9_23`, `V9_29`), proving **$SO(2) > O(2)$** ($20 > 19$ at $N=8$ and $39 > 35$ at $N=9$) for every $\Gamma \in B_\varepsilon(\mathbf{1})$. |

---

## Certified Atlas Summary ($N = 5, 6, 7, 8, 9$)

| $N$ | Nondeg. (Lean 4) | Total at $\Gamma=\mathbf{1}$ | $C_1$ Chiral (Lean 4) | Oriented $SO(2)$ for $\Gamma \in B_\varepsilon(\mathbf{1})$ | Max Krawczyk Contr. | 250-Digit Max Res. | Spectrally Stable Crystals |
|---:|---:|---:|---:|---:|---:|---:|---|
| 5 | 5 | 5 | 0 | $\ge 5$ | `0.0274` | `2.62e-251` | `V5_01(D_5)`, `V5_02(D_4)` |
| 6 | 8 | 8 | 0 | $\ge 8$ | `0.0129` | `7.00e-251` | `V6_01(D_5)`, `V6_02(D_6)` |
| 7 | 11 | **12** (+ exact $D_7$) | 0 | $\ge 11$ | `0.1593` | `7.20e-251` | `V7_01(D_6)` (+ deg. $D_7$) |
| 8 | 19 | 19 | **1** (`V8_14`) | $\ge \mathbf{20}$ | `0.1151` | `7.10e-251` | `V8_01(D_7)` |
| 9 | 35 | 35 | **4** (`V9_06,14,23,29`) | $\ge \mathbf{39}$ | `0.1011` | `1.05e-250` | `V9_01(D_8)`, `V9_02(C_s)` |

* **Close-pair separation at $N = 7$:** `V7_08` ($C_s$) and `V7_09` ($D_3$) differ in Hamiltonian energy by only $|E(V_{7,08}) - E(V_{7,09})| = 7.2847822155212 \times 10^{-6}$, yet are rigorously separated in Lean 4 by a squared-radius gap of $2.89 \times 10^{-2}$.

---

## Homotopy-Free Polynomial Certification (`pandsysroots 0.34.0` & `pandroots 0.31.0`)

In [`src/main.rs`](src/main.rs), birational infinity-free coordinates $t = u(q^m + s)$ eliminate all collision factors and roots at infinity across concentric dihedral 2-ring subsystems:

* **13/14 `pandsysroots 0.34.0` benchmarks attain 100% certified completeness (`cert == bound`)** in `0.000s–0.002s` each (covering $N=3$ exact resultant, $N=4$ even-quartic resultant, $N=5$ Hermite $H_5$, and concentric $D_3/D_4/D_5$ 2-rings for $N=6..10$, max literal vortex residual `1.29e-14`), plus B14 ($N=6$ $D_2$ rect+axis, 5/30 finite roots certified, residual `2.48e-16`).
* **78/78 `pandroots 0.31.0` generating-polynomial root-disc certifications attain 100% completeness** in `0.001s` total (max disc radius `7.36e-13`, max vortex residual `9.99e-14`, max generating-polynomial residual `2.85e-13`).

---

## Completeness Scope (Scientific Transparency)

* **Unconditionally complete in Lean 4:** $N = 3$ identical vortices (`complete_classification_N3`, all complex solutions) and all-$N$ collinear ordering chambers (`collinear_exact_factorial_all_N`, unique solution per chamber for all $\Gamma \in \mathbb{R}_{>0}^N$).
* **Certified 100% complete in Rust (`pandsysroots 0.34.0`):** 13/14 birational polynomial subsystems (`cert == bound`).
* **Certified lower bounds + persistence in Lean 4 ($N = 5..9$):** The 78 certified crystals (+ exact $D_7$ at $N=7$) match the known numerical counts from published explorations of identical-vortex relative equilibria (Aref–Vainchtein 1998; Aref–Newton–Stremler–Tokieda–Vainchtein 2003; Dirksen 2012), which are themselves numerical lower bounds rather than proven classifications for $N \ge 5$. Our Lean 4 theorems formally certify existence, nondegeneracy, pairwise $O(2)$-distinctness, strict $C_1$ chirality, and simultaneous open-neighborhood persistence; global completeness for $N \ge 5$ remains an open conjecture and is not claimed.

---

## Reproduction

```bash
# 1. Pure Lean 4.36.0 formal build + axiom audit
cd lean
lake exe cache get
lake build
lake env lean PlanarVortex/Audit.lean

# 2. Homotopy-free Rust polynomial certification (pandsysroots 0.34.0 + pandroots 0.31.0)
cargo test --release && cargo run --release

# 3. Independent 250-digit mpmath + Hamiltonian spectral stability audit
python3 verify_250digits.py

# 4. Compile AMS LaTeX preprint
cd paper && tectonic Planar_NVortex_Equilibria.tex
```

## Repository Layout

* `lean/PlanarVortex/` — Lean 4.36.0 / Mathlib4 formalization (`VortexModel`, `BanachEngine`, `ExactFamilies`, `PositiveGrowthAllN`, `GaugeCert`, `CertsN5N6`, `CertsN7`, `CertsN8A`, `CertsN8B`, `CertsN9A`, `CertsN9B`, `CertsN9C`, `CertsN9D`, `AtlasTheorems`, `Audit`).
* `src/main.rs`, `Cargo.toml` — Rust `pandsysroots 0.34.0` & `pandroots 0.31.0` certifier and tests.
* `atlas_n5_n9.json` — High-precision database of all 78 nondegenerate crystals for $N = 5..9$.
* `generate_atlas.py`, `generate_lean_certs.py` — Deterministic atlas and exact rational Krawczyk certificate generators.
* `verify_250digits.py` — Independent 250-digit `mpmath` verifier + Hamiltonian stability audit.
* `paper/Planar_NVortex_Equilibria.tex`, `paper/Planar_NVortex_Equilibria.pdf` — AMS LaTeX preprint.
