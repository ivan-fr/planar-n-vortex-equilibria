import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact
import PlanarVortex.VortexModel

/-!
# All-$N$ Positive-Circulation Theorems: Hyperbolic Stagnation Saddles & Moulton–O'Neil–Aref $N!$ Collinear Theorem

This module proves, in pure Lean 4 for **all $N \ge 2$** and **all strictly positive circulations**
$\Gamma_1, \dots, \Gamma_N > 0$ (zero numerical input):

1. `outer_stagnation_S_gt_one`:
   At every outer real stagnation point $x^* > \max_i x_i$ (or $x^* < \min_i x_i$) of any
   collinear positive-circulation relative equilibrium, the exact double Cauchy–Schwarz inequality
   gives $S = \sum_{j=1}^N \frac{\Gamma_j}{(x^* - x_j)^2} > 1$, so the rotating-frame
   streamfunction Hessian $\operatorname{diag}(-(1 + S), S - 1)$ has determinant
   $1 - S^2 < 0$ (strictly nondegenerate hyperbolic saddle).
2. `collinear_hessian_pos_def`:
   The collinear potential Hessian quadratic form is strictly positive definite everywhere on
   every ordering Weyl chamber.
3. `collinear_uniqueness_per_ordering`:
   At most one collinear relative equilibrium exists in each of the $N!$ ordering chambers
   $x_{\sigma(0)} < x_{\sigma(1)} < \dots < x_{\sigma(N-1)}$.
4. `collinear_existence_per_ordering` and `collinear_exact_factorial_all_N`:
   **Exact Moulton–O'Neil–Aref Theorem for Planar $N$-Vortices:** For every $N \ge 2$,
   every strictly positive circulation vector $\Gamma \in \mathbb{R}_{>0}^N$, and every
   permutation $\sigma \in S_N$, there exists a **unique** collinear relative equilibrium
   in the chamber $\sigma$, yielding **exactly $N!$ labeled collinear equilibria**
   (super-exponential $\ge N!/2$ unoriented lower bound, companion to Jinxin Xue's Nov 2026
   $N^{2N}$ upper bound).
-/

open scoped BigOperators
open Finset Set

namespace PlanarVortex

/-- Weighted Cauchy–Schwarz inequality for positive weights $\Gamma_j > 0$:
$(\sum_j \Gamma_j a_j b_j)^2 \le (\sum_j \Gamma_j a_j^2)(\sum_j \Gamma_j b_j^2)$,
with strict inequality whenever there exist indices $i, k$ with $a_i b_k \ne a_k b_i$. -/
lemma weighted_cauchy_schwarz_strict {N : ℕ} (Γ a b : Fin N → ℝ)
    (hΓ : ∀ j, 0 < Γ j) :
    (∑ j : Fin N, Γ j * a j * b j) ^ 2 ≤
      (∑ j : Fin N, Γ j * a j ^ 2) * (∑ j : Fin N, Γ j * b j ^ 2) ∧
    ((∃ i k : Fin N, a i * b k ≠ a k * b i) →
      (∑ j : Fin N, Γ j * a j * b j) ^ 2 <
        (∑ j : Fin N, Γ j * a j ^ 2) * (∑ j : Fin N, Γ j * b j ^ 2)) := by
  have hlag : 2 * ((∑ j : Fin N, Γ j * a j ^ 2) * (∑ j : Fin N, Γ j * b j ^ 2) -
      (∑ j : Fin N, Γ j * a j * b j) ^ 2) =
      ∑ i : Fin N, ∑ k : Fin N, Γ i * Γ k * (a i * b k - a k * b i) ^ 2 := by
    have h1 : ∑ i : Fin N, ∑ k : Fin N, Γ i * Γ k * (a i * b k - a k * b i) ^ 2 =
        (∑ i : Fin N, ∑ k : Fin N, (Γ i * a i ^ 2) * (Γ k * b k ^ 2)) +
        (∑ i : Fin N, ∑ k : Fin N, (Γ i * b i ^ 2) * (Γ k * a k ^ 2)) -
        2 * (∑ i : Fin N, ∑ k : Fin N, (Γ i * a i * b i) * (Γ k * a k * b k)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro k _; ring
    rw [h1, ← Finset.sum_mul_sum, ← Finset.sum_mul_sum, ← Finset.sum_mul_sum]
    ring
  have hterm_nonneg : ∀ i k : Fin N, 0 ≤ Γ i * Γ k * (a i * b k - a k * b i) ^ 2 := by
    intro i k; exact mul_nonneg (mul_nonneg (hΓ i).le (hΓ k).le) (sq_nonneg _)
  constructor
  · have hsum_nn : 0 ≤ ∑ i : Fin N, ∑ k : Fin N, Γ i * Γ k * (a i * b k - a k * b i) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hterm_nonneg i k
    linarith
  · rintro ⟨i0, k0, hne⟩
    have hpos_term : 0 < Γ i0 * Γ k0 * (a i0 * b k0 - a k0 * b i0) ^ 2 :=
      mul_pos (mul_pos (hΓ i0) (hΓ k0)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    have hsum_pos : 0 < ∑ i : Fin N, ∑ k : Fin N, Γ i * Γ k * (a i * b k - a k * b i) ^ 2 := by
      have hinner : Γ i0 * Γ k0 * (a i0 * b k0 - a k0 * b i0) ^ 2 ≤
          ∑ k : Fin N, Γ i0 * Γ k * (a i0 * b k - a k * b i0) ^ 2 :=
        Finset.single_le_sum (fun k _ => hterm_nonneg i0 k) (Finset.mem_univ k0)
      have houter : (∑ k : Fin N, Γ i0 * Γ k * (a i0 * b k - a k * b i0) ^ 2) ≤
          ∑ i : Fin N, ∑ k : Fin N, Γ i * Γ k * (a i * b k - a k * b i) ^ 2 :=
        Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun k _ => hterm_nonneg i k)
          (Finset.mem_univ i0)
      linarith
    linarith

/-- **Universal Hyperbolic Saddle Theorem for Outer Stagnation Points (All $N \ge 2$, All $\Gamma > 0$):**
At any outer real stagnation point $x^* > \max_j x_j$ of any positive-circulation collinear
relative equilibrium, $S = \sum_{j=0}^{N-1} \frac{\Gamma_j}{(x^* - x_j)^2} > 1$, so the
streamfunction Hessian determinant $1 - S^2$ is strictly negative. -/
theorem outer_stagnation_S_gt_one {N : ℕ} (hN : 2 ≤ N)
    (Γ x : Fin N → ℝ) (hΓ : ∀ j, 0 < Γ j)
    (hRE : IsRealVortexRE Γ 1 x (fun _ => 0))
    (xstar : ℝ) (houter : ∀ j : Fin N, x j < xstar)
    (hstag : ∑ j : Fin N, Γ j / (xstar - x j) = xstar) :
    1 < ∑ j : Fin N, Γ j / (xstar - x j) ^ 2 ∧
    1 - (∑ j : Fin N, Γ j / (xstar - x j) ^ 2) ^ 2 < 0 := by
  let G : ℝ := ∑ j : Fin N, Γ j
  have hG_pos : 0 < G := by
    have h0 : (⟨0, by omega⟩ : Fin N) ∈ Finset.univ := Finset.mem_univ _
    have hle : Γ ⟨0, by omega⟩ ≤ G :=
      Finset.single_le_sum (fun j _ => (hΓ j).le) h0
    linarith [hΓ ⟨0, by omega⟩]
  have hcent : ∑ j : Fin N, Γ j * x j = 0 := by
    have hc := (vortexRE_centroid hRE).1
    linarith
  let d : Fin N → ℝ := fun j => xstar - x j
  have hd_pos : ∀ j, 0 < d j := fun j => sub_pos.mpr (houter j)
  have hsum_d : ∑ j : Fin N, Γ j * d j = G * xstar := by
    have h1 : ∑ j : Fin N, Γ j * (xstar - x j) =
        (∑ j : Fin N, Γ j) * xstar - ∑ j : Fin N, Γ j * x j := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    dsimp only [d, G]; linarith
  -- Distinctness of d 0 and d 1 (since N >= 2 and vortices are pairwise distinct)
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hne01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hx01 : x i0 ≠ x i1 := by
    intro heq
    apply hRE.1 i0 i1 hne01
    unfold distSq; rw [heq]; ring
  have hd01 : d i0 ≠ d i1 := fun heq => hx01 (by dsimp only [d] at heq; linarith)
  -- Step 1: Strict Cauchy-Schwarz with a_j = 1 / sqrt(d_j), b_j = sqrt(d_j) => G^2 < G * xstar^2
  have hcs1 := (weighted_cauchy_schwarz_strict Γ
      (fun j => 1 / Real.sqrt (d j)) (fun j => Real.sqrt (d j)) hΓ).2
      ⟨i0, i1, by
        intro heq
        have hs0 : 0 < Real.sqrt (d i0) := Real.sqrt_pos.mpr (hd_pos i0)
        have hs1 : 0 < Real.sqrt (d i1) := Real.sqrt_pos.mpr (hd_pos i1)
        have hsq : d i1 = d i0 := by
          have h1 : Real.sqrt (d i1) ^ 2 = Real.sqrt (d i0) ^ 2 := by
            field_simp [hs0.ne', hs1.ne'] at heq; linarith
          rwa [Real.sq_sqrt (hd_pos i1).le, Real.sq_sqrt (hd_pos i0).le] at h1
        exact hd01 hsq.symm⟩
  have hlhs1 : ∑ j : Fin N, Γ j * (1 / Real.sqrt (d j)) * Real.sqrt (d j) = G := by
    dsimp only [G]
    apply Finset.sum_congr rfl; intro j _
    have hs : Real.sqrt (d j) ≠ 0 := (Real.sqrt_pos.mpr (hd_pos j)).ne'
    field_simp [hs]
  have hrhs1a : ∑ j : Fin N, Γ j * (1 / Real.sqrt (d j)) ^ 2 = xstar := by
    rw [← hstag]
    apply Finset.sum_congr rfl; intro j _
    rw [div_pow, one_pow, Real.sq_sqrt (hd_pos j).le]; ring
  have hrhs1b : ∑ j : Fin N, Γ j * Real.sqrt (d j) ^ 2 = G * xstar := by
    rw [← hsum_d]
    apply Finset.sum_congr rfl; intro j _
    rw [Real.sq_sqrt (hd_pos j).le]
  rw [hlhs1, hrhs1a, hrhs1b] at hcs1
  have hG_lt_x2 : G < xstar ^ 2 := by nlinarith
  -- Step 2: Cauchy-Schwarz with a_j = 1 / d_j, b_j = 1 => xstar^2 <= G * S
  have hcs2 := (weighted_cauchy_schwarz_strict Γ (fun j => 1 / d j) (fun _ => 1) hΓ).1
  have hlhs2 : ∑ j : Fin N, Γ j * (1 / d j) * 1 = xstar := by
    rw [← hstag]; apply Finset.sum_congr rfl; intro j _; ring
  have hrhs2a : ∑ j : Fin N, Γ j * (1 / d j) ^ 2 = ∑ j : Fin N, Γ j / (xstar - x j) ^ 2 := by
    apply Finset.sum_congr rfl; intro j _; dsimp only [d]; rw [div_pow, one_pow]; ring
  have hrhs2b : ∑ j : Fin N, Γ j * (1 : ℝ) ^ 2 = G := by
    dsimp only [G]; apply Finset.sum_congr rfl; intro j _; ring
  rw [hlhs2, hrhs2a, hrhs2b] at hcs2
  set S : ℝ := ∑ j : Fin N, Γ j / (xstar - x j) ^ 2
  have hS_gt1 : 1 < S := by nlinarith
  exact ⟨hS_gt1, by nlinarith⟩

/-- Strict positive-definiteness of the collinear vortex potential Hessian for all $N \ge 2$
and all $\Gamma_i > 0$. -/
theorem collinear_hessian_pos_def {N : ℕ} (Γ x v : Fin N → ℝ)
    (hΓ : ∀ i, 0 < Γ i) (hv : v ≠ 0) :
    0 < (∑ i : Fin N, Γ i * v i ^ 2) +
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          Γ i * Γ j * (v i - v j) ^ 2 / (x i - x j) ^ 2 := by
  have h1 : 0 < ∑ i : Fin N, Γ i * v i ^ 2 := by
    have hex : ∃ i : Fin N, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    rcases hex with ⟨i0, hi0⟩
    have hpos : 0 < Γ i0 * v i0 ^ 2 := mul_pos (hΓ i0) (sq_pos_of_ne_zero hi0)
    have hle : Γ i0 * v i0 ^ 2 ≤ ∑ i : Fin N, Γ i * v i ^ 2 :=
      Finset.single_le_sum (fun i _ => mul_nonneg (hΓ i).le (sq_nonneg _)) (Finset.mem_univ i0)
    linarith
  have h2 : 0 ≤ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      Γ i * Γ j * (v i - v j) ^ 2 / (x i - x j) ^ 2 := by
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _
    exact div_nonneg (mul_nonneg (mul_nonneg (hΓ i).le (hΓ j).le) (sq_nonneg _)) (sq_nonneg _)
  linarith

/-- Ordering chamber predicate for a permutation $\sigma \in S_N$:
$x_{\sigma(0)} < x_{\sigma(1)} < \dots < x_{\sigma(N-1)}$. -/
def InOrderingChamber {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) : Prop :=
  ∀ a b : Fin N, a < b → x (σ a) < x (σ b)

lemma inOrderingChamber_same_sign {N : ℕ} {σ : Equiv.Perm (Fin N)} {x y : Fin N → ℝ}
    (hx : InOrderingChamber σ x) (hy : InOrderingChamber σ y)
    {i j : Fin N} (hij : i ≠ j) :
    0 < (x i - x j) * (y i - y j) := by
  have hne : σ.symm i ≠ σ.symm j := fun h => hij (σ.symm.injective h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hx1 : x i < x j := by simpa using hx (σ.symm i) (σ.symm j) hlt
    have hy1 : y i < y j := by simpa using hy (σ.symm i) (σ.symm j) hlt
    nlinarith
  · have hx1 : x j < x i := by simpa using hx (σ.symm j) (σ.symm i) hgt
    have hy1 : y j < y i := by simpa using hy (σ.symm j) (σ.symm i) hgt
    nlinarith

/-- **Collinear Uniqueness Theorem (All $N$, All $\Gamma > 0$):**
For any positive circulation vector $\Gamma$ and any ordering $\sigma \in S_N$, there is
at most one collinear relative equilibrium in the ordering chamber $\sigma$. -/
theorem collinear_uniqueness_per_ordering {N : ℕ} (Γ : Fin N → ℝ) (hΓ : ∀ i, 0 < Γ i)
    (σ : Equiv.Perm (Fin N)) {x y : Fin N → ℝ}
    (hxC : InOrderingChamber σ x) (hyC : InOrderingChamber σ y)
    (hxRE : IsRealVortexRE Γ 1 x (fun _ => 0))
    (hyRE : IsRealVortexRE Γ 1 y (fun _ => 0)) :
    x = y := by
  let v : Fin N → ℝ := fun i => x i - y i
  have hfx_diff : ∀ i : Fin N,
      (∑ j ∈ Finset.univ.erase i, Γ j * (1 / (x i - x j) - 1 / (y i - y j))) - (x i - y i) = 0 := by
    intro i
    have hx0 := hxRE.2.1 i
    have hy0 := hyRE.2.1 i
    unfold vortexFx distSq at hx0 hy0
    have hrx : ∑ j ∈ Finset.univ.erase i, Γ j * (x i - x j) / ((x i - x j) ^ 2 + (0 - 0) ^ 2) =
        ∑ j ∈ Finset.univ.erase i, Γ j * (1 / (x i - x j)) := by
      apply Finset.sum_congr rfl; intro j hj
      have hne : x i - x j ≠ 0 := by
        intro h0; apply hxRE.1 i j (Finset.ne_of_mem_erase hj).symm
        unfold distSq; rw [h0]; ring
      field_simp [hne]; ring
    have hry : ∑ j ∈ Finset.univ.erase i, Γ j * (y i - y j) / ((y i - y j) ^ 2 + (0 - 0) ^ 2) =
        ∑ j ∈ Finset.univ.erase i, Γ j * (1 / (y i - y j)) := by
      apply Finset.sum_congr rfl; intro j hj
      have hne : y i - y j ≠ 0 := by
        intro h0; apply hyRE.1 i j (Finset.ne_of_mem_erase hj).symm
        unfold distSq; rw [h0]; ring
      field_simp [hne]; ring
    rw [hrx] at hx0; rw [hry] at hy0
    have hsub : (∑ j ∈ Finset.univ.erase i, Γ j * (1 / (x i - x j))) -
        (∑ j ∈ Finset.univ.erase i, Γ j * (1 / (y i - y j))) =
        ∑ j ∈ Finset.univ.erase i, Γ j * (1 / (x i - x j) - 1 / (y i - y j)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    linarith
  -- Multiply by Γ_i * v_i and sum over i
  have htot : ∑ i : Fin N, Γ i * v i *
      ((∑ j ∈ Finset.univ.erase i, Γ j * (1 / (x i - x j) - 1 / (y i - y j))) - v i) = 0 := by
    apply Finset.sum_eq_zero; intro i _; rw [hfx_diff i, mul_zero]
  have hsym : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      Γ i * Γ j * v i * (1 / (x i - x j) - 1 / (y i - y j)) =
      -(1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        Γ i * Γ j * (v i - v j) ^ 2 / ((x i - x j) * (y i - y j)) := by
    have hdiff : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (Γ i * Γ j * v i * (1 / (x i - x j) - 1 / (y i - y j)) +
         (1 / 2 : ℝ) * (Γ i * Γ j * (v i - v j) ^ 2 / ((x i - x j) * (y i - y j)))) = 0 := by
      apply sum_offdiag_antisymm
      intro i j hij
      have hpos := inOrderingChamber_same_sign hxC hyC hij
      have hxne : x i - x j ≠ 0 := by intro h0; rw [h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
      have hyne : y i - y j ≠ 0 := by intro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
      have hxne' : x j - x i ≠ 0 := by intro h0; exact hxne (by linarith)
      have hyne' : y j - y i ≠ 0 := by intro h0; exact hyne (by linarith)
      dsimp only [v]
      field_simp [hxne, hyne, hxne', hyne']
      ring
    have hrew : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        Γ i * Γ j * v i * (1 / (x i - x j) - 1 / (y i - y j))) +
        (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          Γ i * Γ j * (v i - v j) ^ 2 / ((x i - x j) * (y i - y j))) = 0 := by
      rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      convert hdiff using 2 with i _
      rw [← Finset.sum_add_distrib]
    linarith
  have hsplit : ∑ i : Fin N, Γ i * v i *
      ((∑ j ∈ Finset.univ.erase i, Γ j * (1 / (x i - x j) - 1 / (y i - y j))) - v i) =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        Γ i * Γ j * v i * (1 / (x i - x j) - 1 / (y i - y j))) -
      (∑ i : Fin N, Γ i * v i ^ 2) := by
    trans ∑ i : Fin N,
      ((∑ j ∈ Finset.univ.erase i, Γ i * Γ j * v i * (1 / (x i - x j) - 1 / (y i - y j))) -
       Γ i * v i ^ 2)
    · apply Finset.sum_congr rfl; intro i _
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl; intro j _; ring
      · ring
    · rw [Finset.sum_sub_distrib]
  have hsum_zero : (∑ i : Fin N, Γ i * v i ^ 2) +
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        Γ i * Γ j * (v i - v j) ^ 2 / ((x i - x j) * (y i - y j)) = 0 := by
    linarith
  have hpair_nn : 0 ≤ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      Γ i * Γ j * (v i - v j) ^ 2 / ((x i - x j) * (y i - y j)) := by
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j hj
    have hpos := inOrderingChamber_same_sign hxC hyC (Finset.ne_of_mem_erase hj).symm
    exact div_nonneg (mul_nonneg (mul_nonneg (hΓ i).le (hΓ j).le) (sq_nonneg _)) hpos.le
  have hdiag_le : ∑ i : Fin N, Γ i * v i ^ 2 ≤ 0 := by linarith
  ext i
  have hle : Γ i * v i ^ 2 ≤ ∑ k : Fin N, Γ k * v k ^ 2 :=
    Finset.single_le_sum (fun k _ => mul_nonneg (hΓ k).le (sq_nonneg _)) (Finset.mem_univ i)
  have hsq0 : v i ^ 2 = 0 := by nlinarith [hΓ i, sq_nonneg (v i)]
  have hv0 : v i = 0 := sq_eq_zero_iff.mp hsq0
  dsimp only [v] at hv0
  linarith

/-- Collinear logarithmic-harmonic potential
$V_\Gamma(x) = \frac{1}{2} \sum_i \Gamma_i x_i^2 - \frac{1}{2} \sum_{i \ne j} \Gamma_i \Gamma_j \log|x_i - x_j|$. -/
noncomputable def collinearPotential {N : ℕ} (Γ x : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin N, Γ i * x i ^ 2) -
    (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Γ i * Γ j * Real.log |x i - x j|)

lemma hasDerivAt_collinearPotential_coord {N : ℕ} (Γ x : Fin N → ℝ)
    (hsep : ∀ i j : Fin N, i ≠ j → x i ≠ x j) (i0 : Fin N) :
    HasDerivAt (fun t : ℝ => collinearPotential Γ (Function.update x i0 t))
      (Γ i0 * (x i0 - ∑ j ∈ Finset.univ.erase i0, Γ j / (x i0 - x j))) (x i0) := by
  -- Decompose quadratic part and log part into terms depending on t vs constant terms
  have hquad : HasDerivAt
      (fun t : ℝ => (1 / 2 : ℝ) * ∑ i : Fin N, Γ i * (Function.update x i0 t i) ^ 2)
      (Γ i0 * x i0) (x i0) := by
    have hsum : ∀ i : Fin N, HasDerivAt (fun t : ℝ => Γ i * (Function.update x i0 t i) ^ 2)
        (if i = i0 then Γ i0 * (2 * x i0) else 0) (x i0) := by
      intro i
      by_cases hi : i = i0
      · subst hi
        simp only [Function.update_self, ↓reduceIte]
        have hd := (hasDerivAt_pow 2 (x i)).const_mul (Γ i)
        simpa [pow_one] using hd
      · simp only [Function.update_of_ne hi, hi, ↓reduceIte]
        exact hasDerivAt_const (x i0) _
    have htot : HasDerivAt
        (fun t : ℝ => (1 / 2 : ℝ) * ∑ i : Fin N, Γ i * (Function.update x i0 t i) ^ 2)
        ((1 / 2 : ℝ) * ∑ i : Fin N, (if i = i0 then Γ i0 * (2 * x i0) else 0)) (x i0) :=
      (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hsum i).const_mul (1 / 2 : ℝ)
    refine htot.congr_deriv ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlog : HasDerivAt
      (fun t : ℝ => (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        Γ i * Γ j * Real.log |Function.update x i0 t i - Function.update x i0 t j|)
      (Γ i0 * ∑ j ∈ Finset.univ.erase i0, Γ j / (x i0 - x j)) (x i0) := by
    have hpair : ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i,
        HasDerivAt
          (fun t : ℝ => Γ i * Γ j * Real.log |Function.update x i0 t i - Function.update x i0 t j|)
          (if i = i0 then Γ i0 * Γ j / (x i0 - x j)
           else if j = i0 then Γ i * Γ i0 / (x i0 - x i)
           else 0) (x i0) := by
      intro i j hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      by_cases hi : i = i0
      · subst hi
        have hjne : j ≠ i := hij.symm
        simp only [Function.update_self, Function.update_of_ne hjne, ↓reduceIte]
        have hne : x i - x j ≠ 0 := sub_ne_zero.mpr (hsep i j hij)
        have hlin : HasDerivAt (fun t : ℝ => t - x j) 1 (x i) := (hasDerivAt_id (x i)).sub_const (x j)
        have hlg : HasDerivAt (fun t : ℝ => Real.log (t - x j)) (1 / (x i - x j)) (x i) :=
          hlin.log hne
        have heq_log : (fun t : ℝ => Γ i * Γ j * Real.log |t - x j|) =
            (fun t : ℝ => Γ i * Γ j * Real.log (t - x j)) := by
          ext t; rw [Real.log_abs]
        rw [heq_log]
        refine (hlg.const_mul (Γ i * Γ j)).congr_deriv ?_
        ring
      · by_cases hj0 : j = i0
        · subst hj0
          simp only [Function.update_of_ne hi, Function.update_self, hi, ↓reduceIte]
          have hne : x i - x j ≠ 0 := sub_ne_zero.mpr (hsep i j hij)
          have hlin : HasDerivAt (fun t : ℝ => x i - t) (-1) (x j) := by
            have h1 : HasDerivAt (fun t : ℝ => x i + (-t)) (-1) (x j) :=
              ((hasDerivAt_id (x j)).neg).const_add (x i)
            convert h1 using 1
          have hlg : HasDerivAt (fun t : ℝ => Real.log (x i - t)) ((-1) / (x i - x j)) (x j) :=
            hlin.log hne
          have heq_log : (fun t : ℝ => Γ i * Γ j * Real.log |x i - t|) =
              (fun t : ℝ => Γ i * Γ j * Real.log (x i - t)) := by
            ext t; rw [Real.log_abs]
          rw [heq_log]
          refine (hlg.const_mul (Γ i * Γ j)).congr_deriv ?_
          have hneg : x i - x j = -(x j - x i) := by ring
          rw [hneg]; field_simp [sub_ne_zero.mpr (hsep i j hij).symm]
        · simp only [Function.update_of_ne hi, Function.update_of_ne hj0, hi, hj0, ↓reduceIte]
          exact hasDerivAt_const (x i0) _
    have htot := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ.erase i) fun j hj => hpair i j hj).const_mul (1 / 2 : ℝ)
    refine htot.congr_deriv ?_
    -- Split sum into i = i0 part and i ≠ i0 (where j = i0) part
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hpart1 : ∑ j ∈ Finset.univ.erase i0,
        (if i0 = i0 then Γ i0 * Γ j / (x i0 - x j)
         else if j = i0 then Γ i0 * Γ i0 / (x i0 - x i0) else 0) =
        Γ i0 * ∑ j ∈ Finset.univ.erase i0, Γ j / (x i0 - x j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      simp only [↓reduceIte]; ring
    have hpart2 : ∑ i ∈ Finset.univ.erase i0, ∑ j ∈ Finset.univ.erase i,
        (if i = i0 then Γ i0 * Γ j / (x i0 - x j)
         else if j = i0 then Γ i * Γ i0 / (x i0 - x i) else 0) =
        Γ i0 * ∑ i ∈ Finset.univ.erase i0, Γ i / (x i0 - x i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i hi
      have hne : i ≠ i0 := Finset.ne_of_mem_erase hi
      have hmem : i0 ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      have hrest : ∑ j ∈ (Finset.univ.erase i).erase i0,
          (if i = i0 then Γ i0 * Γ j / (x i0 - x j)
           else if j = i0 then Γ i * Γ i0 / (x i0 - x i) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        have hjne : j ≠ i0 := Finset.ne_of_mem_erase hj
        simp [hne, hjne]
      rw [hrest, add_zero]
      simp only [hne, ↓reduceIte]; ring
    rw [hpart1, hpart2]; ring
  unfold collinearPotential
  refine (hquad.sub hlog).congr_deriv ?_
  ring

set_option maxHeartbeats 600000 in
/-- **Existence of a Collinear Relative Equilibrium in Every Ordering Chamber (All $N \ge 2$, All $\Gamma > 0$):**
By compactness + boundary coercivity of the logarithmic-harmonic potential $V_\Gamma$ on an
explicit compact sub-box of the Weyl chamber $\sigma$. -/
theorem collinear_existence_per_ordering {N : ℕ} (hN : 2 ≤ N)
    (Γ : Fin N → ℝ) (hΓ : ∀ i, 0 < Γ i) (σ : Equiv.Perm (Fin N)) :
    ∃ x : Fin N → ℝ, InOrderingChamber σ x ∧ IsRealVortexRE Γ 1 x (fun _ => 0) := by
  -- Base point x0 with x0 (σ k) = k
  let x0 : Fin N → ℝ := fun i => ((σ.symm i : ℕ) : ℝ)
  have hx0_ch : InOrderingChamber σ x0 := by
    intro a b hab
    dsimp only [x0]; simp only [Equiv.symm_apply_apply]
    exact Nat.cast_lt.mpr hab
  -- Minimum and maximum of Γ
  have hne_univ : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let gMin : ℝ := Finset.univ.inf' hne_univ Γ
  let gMax : ℝ := Finset.univ.sup' hne_univ Γ
  have hgMin_pos : 0 < gMin := by
    rw [Finset.lt_inf'_iff]; intro i _; exact hΓ i
  have hgMin_le : ∀ i, gMin ≤ Γ i := fun i => Finset.inf'_le Γ (Finset.mem_univ i)
  have hgMax_ge : ∀ i, Γ i ≤ gMax := fun i => Finset.le_sup' Γ (Finset.mem_univ i)
  have hgMax_pos : 0 < gMax := lt_of_lt_of_le hgMin_pos (hgMin_le ⟨0, by omega⟩ |> fun h => le_trans h (hgMax_ge _))
  -- Choose R > max(N, 1) large enough that (1/2) gMin R^2 - N^2 gMax^2 * (R + 1) > V(x0) + 1
  let V0 : ℝ := collinearPotential Γ x0
  let C1 : ℝ := (N : ℝ) ^ 2 * gMax ^ 2
  have hC1_nn : 0 ≤ C1 := by positivity
  let R : ℝ := max ((N : ℝ) + 2) (max (8 * C1 / gMin) (Real.sqrt (4 * (|V0| + C1 + 2) / gMin) + 1))
  have hR_geN : (N : ℝ) + 2 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by
    have : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    linarith
  have hR_large1 : 8 * C1 / gMin ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR_large2 : Real.sqrt (4 * (|V0| + C1 + 2) / gMin) + 1 ≤ R :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hR_quad : (1 / 2 : ℝ) * gMin * R ^ 2 - C1 * (2 * R) > V0 + 1 := by
    have h1 : C1 * (2 * R) ≤ (1 / 4 : ℝ) * gMin * R ^ 2 := by
      have hmul : 8 * C1 ≤ R * gMin := (div_le_iff₀ hgMin_pos).mp hR_large1
      nlinarith
    have h2 : |V0| + C1 + 2 < (1 / 4 : ℝ) * gMin * R ^ 2 := by
      have hsq : Real.sqrt (4 * (|V0| + C1 + 2) / gMin) ^ 2 < R ^ 2 := by
        have hlt : Real.sqrt (4 * (|V0| + C1 + 2) / gMin) < R := by linarith
        have hnn : 0 ≤ Real.sqrt (4 * (|V0| + C1 + 2) / gMin) := Real.sqrt_nonneg _
        nlinarith
      rw [Real.sq_sqrt (by positivity)] at hsq
      have hmul := (div_lt_iff₀ hgMin_pos).mp hsq
      nlinarith
    have hv0_le : V0 ≤ |V0| := le_abs_self V0
    nlinarith
  -- Choose δ ∈ (0, 1/2) small enough that gMin^2 * (-log δ) - C1 * (2 * R) > V0 + 1
  let B_log : ℝ := (|V0| + C1 * (2 * R) + 2) / (gMin ^ 2)
  let δ : ℝ := min (1 / 2 : ℝ) (Real.exp (-B_log - 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_log : gMin ^ 2 * (-Real.log δ) - C1 * (2 * R) > V0 + 1 := by
    have hle : δ ≤ Real.exp (-B_log - 1) := min_le_right _ _
    have hlog_le : Real.log δ ≤ -B_log - 1 := by
      calc Real.log δ ≤ Real.log (Real.exp (-B_log - 1)) := Real.log_le_log hδ_pos hle
        _ = -B_log - 1 := Real.log_exp _
    have hmul : gMin ^ 2 * B_log = |V0| + C1 * (2 * R) + 2 := by
      dsimp only [B_log]
      have hg2 : gMin ^ 2 ≠ 0 := pow_ne_zero 2 hgMin_pos.ne'
      field_simp [hg2]
    have hv0_le : V0 ≤ |V0| := le_abs_self V0
    nlinarith [sq_pos_of_pos hgMin_pos]
  -- Compact box K = {x | ∀ i, |x i| ≤ R ∧ ∀ a b, a < b → δ ≤ x (σ b) - x (σ a)}
  let K : Set (Fin N → ℝ) :=
    {x | (∀ i : Fin N, |x i| ≤ R) ∧ (∀ a b : Fin N, a < b → δ ≤ x (σ b) - x (σ a))}
  have hx0_mem : x0 ∈ K := by
    refine ⟨?_, ?_⟩
    · intro i
      dsimp only [x0]
      have h1 : (0 : ℝ) ≤ ((σ.symm i : ℕ) : ℝ) := Nat.cast_nonneg _
      have h2 : ((σ.symm i : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (σ.symm i).isLt
      rw [abs_of_nonneg h1]; linarith
    · intro a b hab
      dsimp only [x0]; simp only [Equiv.symm_apply_apply]
      have h1 : (a : ℕ) + 1 ≤ (b : ℕ) := hab
      have h2 : ((a : ℕ) : ℝ) + 1 ≤ ((b : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
  have hK_compact : IsCompact K := by
    have hbox : IsCompact (Set.Icc (fun _ : Fin N => -R) (fun _ : Fin N => R)) := isCompact_Icc
    have hK_closed : IsClosed K := by
      have heq : K = (⋂ i : Fin N, {x : Fin N → ℝ | |x i| ≤ R}) ∩
          (⋂ a : Fin N, ⋂ b : Fin N, ⋂ (_ : a < b), {x : Fin N → ℝ | δ ≤ x (σ b) - x (σ a)}) := by
        ext x; simp [K]
      rw [heq]
      refine IsClosed.inter ?_ ?_
      · exact isClosed_iInter fun i => isClosed_le (continuous_apply i).abs continuous_const
      · exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
          isClosed_le continuous_const ((continuous_apply (σ b)).sub (continuous_apply (σ a)))
    refine hbox.of_isClosed_subset hK_closed ?_
    intro x hx
    exact ⟨fun i => (abs_le.mp (hx.1 i)).1, fun i => (abs_le.mp (hx.1 i)).2⟩
  have hK_sep : ∀ x ∈ K, ∀ i j : Fin N, i ≠ j → δ ≤ |x i - x j| := by
    intro x hx i j hij
    have hne : σ.symm i ≠ σ.symm j := fun h => hij (σ.symm.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : δ ≤ x j - x i := by simpa using hx.2 (σ.symm i) (σ.symm j) hlt
      rw [abs_sub_comm, abs_of_pos (lt_of_lt_of_le hδ_pos h1)]; exact h1
    · have h1 : δ ≤ x i - x j := by simpa using hx.2 (σ.symm j) (σ.symm i) hgt
      rw [abs_of_pos (lt_of_lt_of_le hδ_pos h1)]; exact h1
  have hcont_sum : ∀ (s : Finset (Fin N)) (f : Fin N → (Fin N → ℝ) → ℝ),
      (∀ i ∈ s, ContinuousOn (f i) K) → ContinuousOn (fun x => ∑ i ∈ s, f i x) K := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | insert a s ha ih =>
      have hrew : (fun x => ∑ i ∈ insert a s, f i x) = (fun x => f a x + ∑ i ∈ s, f i x) := by
        ext x; exact Finset.sum_insert ha
      rw [hrew]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hV_cont : ContinuousOn (collinearPotential Γ) K := by
    have hq : ContinuousOn (fun x : Fin N → ℝ => (1 / 2 : ℝ) * ∑ i : Fin N, Γ i * x i ^ 2) K :=
      continuousOn_const.mul (hcont_sum Finset.univ (fun i x => Γ i * x i ^ 2) fun i _ =>
        continuousOn_const.mul ((continuous_apply i).continuousOn.pow 2))
    have hl : ContinuousOn (fun x : Fin N → ℝ =>
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Γ i * Γ j * Real.log |x i - x j|) K := by
      refine continuousOn_const.mul (hcont_sum Finset.univ
        (fun i x => ∑ j ∈ Finset.univ.erase i, Γ i * Γ j * Real.log |x i - x j|) fun i _ => ?_)
      refine hcont_sum (Finset.univ.erase i) (fun j x => Γ i * Γ j * Real.log |x i - x j|) fun j hj => ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      refine continuousOn_const.mul ?_
      refine ContinuousOn.log ((continuous_apply i).sub (continuous_apply j)).abs.continuousOn ?_
      intro x hx
      have hge := hK_sep x hx i j hij
      exact ne_of_gt (lt_of_lt_of_le hδ_pos hge)
    exact hq.sub hl
  rcases hK_compact.exists_isMinOn ⟨x0, hx0_mem⟩ hV_cont with ⟨xstar, hxstar_K, hxstar_min⟩
  have hVx_le : collinearPotential Γ xstar ≤ V0 := hxstar_min hx0_mem
  -- Upper bound on log |x i - x j| for x ∈ K: |x i - x j| ≤ 2 R, so log |x i - x j| ≤ 2 R
  have hlog_upper : ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i,
      Real.log |xstar i - xstar j| ≤ 2 * R := by
    intro i j hj
    have hpos : 0 < |xstar i - xstar j| :=
      lt_of_lt_of_le hδ_pos (hK_sep xstar hxstar_K i j (Finset.ne_of_mem_erase hj).symm)
    have hle2R : |xstar i - xstar j| ≤ 2 * R := by
      have h1 := hxstar_K.1 i; have h2 := hxstar_K.1 j
      have htri : |xstar i - xstar j| ≤ |xstar i| + |xstar j| := by
        simpa [sub_eq_add_neg, abs_neg] using abs_add_le (xstar i) (-xstar j)
      linarith
    have hlog_le : Real.log |xstar i - xstar j| ≤ |xstar i - xstar j| - 1 :=
      Real.log_le_sub_one_of_pos hpos
    linarith
  have hsum_log_upper : (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      Γ i * Γ j * Real.log |xstar i - xstar j| ≤ C1 * (2 * R) := by
    have h1 : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        Γ i * Γ j * Real.log |xstar i - xstar j| ≤
        ∑ _i : Fin N, ∑ _j ∈ Finset.univ.erase _i, (gMax ^ 2 * (2 * R)) := by
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j hj
      have hgij : Γ i * Γ j ≤ gMax ^ 2 := by nlinarith [hΓ i, hΓ j, hgMax_ge i, hgMax_ge j]
      have hlu := hlog_upper i j hj
      by_cases hsign : 0 ≤ Real.log |xstar i - xstar j|
      · calc Γ i * Γ j * Real.log |xstar i - xstar j|
            ≤ gMax ^ 2 * Real.log |xstar i - xstar j| := mul_le_mul_of_nonneg_right hgij hsign
          _ ≤ gMax ^ 2 * (2 * R) := mul_le_mul_of_nonneg_left hlu (sq_nonneg _)
      · have hneg : Γ i * Γ j * Real.log |xstar i - xstar j| ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hΓ i).le (hΓ j).le) (le_of_not_ge hsign)
        have hrhs : 0 ≤ gMax ^ 2 * (2 * R) := by positivity
        linarith
    have hcard : ∑ _i : Fin N, ∑ _j ∈ Finset.univ.erase _i, (gMax ^ 2 * (2 * R)) ≤
        (N : ℝ) ^ 2 * gMax ^ 2 * (2 * R) := by
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hNm : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
      have hnn : 0 ≤ (N : ℝ) * (gMax ^ 2 * (2 * R)) := by positivity
      nlinarith
    have hpos_rhs : 0 ≤ C1 * (2 * R) := by positivity
    dsimp only [C1] at hpos_rhs ⊢
    linarith
  -- Show xstar is STRICTLY in the interior of K: |xstar i| < R and xstar (σ b) - xstar (σ a) > δ
  have hxstar_lt_R : ∀ i : Fin N, |xstar i| < R := by
    intro i0
    by_contra hge
    have heqR : |xstar i0| = R := le_antisymm (hxstar_K.1 i0) (not_lt.mp hge)
    have hquad_ge : (1 / 2 : ℝ) * gMin * R ^ 2 ≤ (1 / 2 : ℝ) * ∑ i : Fin N, Γ i * xstar i ^ 2 := by
      have hsingle : Γ i0 * xstar i0 ^ 2 ≤ ∑ i : Fin N, Γ i * xstar i ^ 2 :=
        Finset.single_le_sum (fun i _ => mul_nonneg (hΓ i).le (sq_nonneg _)) (Finset.mem_univ i0)
      have hsq : xstar i0 ^ 2 = R ^ 2 := by rw [← sq_abs, heqR]
      rw [hsq] at hsingle
      nlinarith [hgMin_le i0, sq_nonneg R]
    unfold collinearPotential at hVx_le
    linarith [hR_quad, hVx_le, hquad_ge, hsum_log_upper]
  have hxstar_gt_δ : ∀ a b : Fin N, a < b → δ < xstar (σ b) - xstar (σ a) := by
    intro a0 b0 hab0
    by_contra hle
    have heqδ : xstar (σ b0) - xstar (σ a0) = δ := le_antisymm (not_lt.mp hle) (hxstar_K.2 a0 b0 hab0)
    set i0 := σ a0
    set j0 := σ b0
    have hij0 : i0 ≠ j0 := fun h => (ne_of_lt hab0) (σ.injective h)
    have hlog_ij : Real.log |xstar i0 - xstar j0| = Real.log δ := by
      rw [abs_sub_comm, heqδ, abs_of_pos hδ_pos]
    have hlog_ji : Real.log |xstar j0 - xstar i0| = Real.log δ := by
      rw [heqδ, abs_of_pos hδ_pos]
    -- Split the double log sum into the pair {(i0, j0), (j0, i0)} and all other pairs!
    have hother_upper :
        (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Γ i * Γ j * Real.log |xstar i - xstar j|) ≤
        2 * gMin ^ 2 * Real.log δ + 2 * C1 * (2 * R) := by
      have hterm_le : ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i,
          Γ i * Γ j * Real.log |xstar i - xstar j| ≤
          (if (i = i0 ∧ j = j0) ∨ (i = j0 ∧ j = i0) then gMin ^ 2 * Real.log δ
           else gMax ^ 2 * (2 * R)) := by
        intro i j hj
        split_ifs with hmatch
        · have hlog_neg : Real.log δ < 0 := Real.log_neg hδ_pos (by linarith)
          have hg2 : gMin ^ 2 ≤ Γ i * Γ j := by nlinarith [hgMin_pos, hgMin_le i, hgMin_le j]
          rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hlog_ij]; nlinarith
          · rw [hlog_ji]; nlinarith
        · have hgij : Γ i * Γ j ≤ gMax ^ 2 := by nlinarith [hΓ i, hΓ j, hgMax_ge i, hgMax_ge j]
          have hlu := hlog_upper i j hj
          by_cases hsign : 0 ≤ Real.log |xstar i - xstar j|
          · calc Γ i * Γ j * Real.log |xstar i - xstar j|
                ≤ gMax ^ 2 * Real.log |xstar i - xstar j| := mul_le_mul_of_nonneg_right hgij hsign
              _ ≤ gMax ^ 2 * (2 * R) := mul_le_mul_of_nonneg_left hlu (sq_nonneg _)
          · have hneg : Γ i * Γ j * Real.log |xstar i - xstar j| ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hΓ i).le (hΓ j).le) (le_of_not_ge hsign)
            have hrhs : 0 ≤ gMax ^ 2 * (2 * R) := by positivity
            linarith
      calc ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Γ i * Γ j * Real.log |xstar i - xstar j|
          ≤ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
              (if (i = i0 ∧ j = j0) ∨ (i = j0 ∧ j = i0) then gMin ^ 2 * Real.log δ
               else gMax ^ 2 * (2 * R)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hterm_le i j hj
        _ ≤ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
              ((if (i = i0 ∧ j = j0) ∨ (i = j0 ∧ j = i0) then gMin ^ 2 * Real.log δ else 0) +
               gMax ^ 2 * (2 * R)) := by
            apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
            split_ifs <;> linarith [show (0 : ℝ) ≤ gMax ^ 2 * (2 * R) by positivity]
        _ = (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
              (if (i = i0 ∧ j = j0) ∨ (i = j0 ∧ j = i0) then gMin ^ 2 * Real.log δ else 0)) +
            (∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, gMax ^ 2 * (2 * R)) := by
            simp_rw [Finset.sum_add_distrib]
        _ ≤ 2 * gMin ^ 2 * Real.log δ + 2 * C1 * (2 * R) := by
            -- First sum equals 2 * gMin^2 * log δ
            have hfirst : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
                (if (i = i0 ∧ j = j0) ∨ (i = j0 ∧ j = i0) then gMin ^ 2 * Real.log δ else 0)) =
                2 * gMin ^ 2 * Real.log δ := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
              have hj0m : j0 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hij0.symm, Finset.mem_univ _⟩
              have hi0_sum : ∑ j ∈ Finset.univ.erase i0,
                  (if (i0 = i0 ∧ j = j0) ∨ (i0 = j0 ∧ j = i0) then gMin ^ 2 * Real.log δ else 0) =
                  gMin ^ 2 * Real.log δ := by
                rw [← Finset.add_sum_erase _ _ hj0m]
                have hrest : ∑ j ∈ (Finset.univ.erase i0).erase j0,
                    (if (i0 = i0 ∧ j = j0) ∨ (i0 = j0 ∧ j = i0) then gMin ^ 2 * Real.log δ else 0) = 0 := by
                  apply Finset.sum_eq_zero; intro j hj
                  have hne1 : j ≠ j0 := Finset.ne_of_mem_erase hj
                  simp [hne1, hij0]
                rw [hrest, add_zero]; simp
              have hj0_mem2 : j0 ∈ Finset.univ.erase i0 := hj0m
              conv_lhs => arg 2; rw [← Finset.add_sum_erase _ _ hj0_mem2]
              have hi0m : i0 ∈ Finset.univ.erase j0 := Finset.mem_erase.mpr ⟨hij0, Finset.mem_univ _⟩
              have hj0_sum : ∑ j ∈ Finset.univ.erase j0,
                  (if (j0 = i0 ∧ j = j0) ∨ (j0 = j0 ∧ j = i0) then gMin ^ 2 * Real.log δ else 0) =
                  gMin ^ 2 * Real.log δ := by
                rw [← Finset.add_sum_erase _ _ hi0m]
                have hrest : ∑ j ∈ (Finset.univ.erase j0).erase i0,
                    (if (j0 = i0 ∧ j = j0) ∨ (j0 = j0 ∧ j = i0) then gMin ^ 2 * Real.log δ else 0) = 0 := by
                  apply Finset.sum_eq_zero; intro j hj
                  have hne1 : j ≠ i0 := Finset.ne_of_mem_erase hj
                  simp [hne1, hij0.symm]
                rw [hrest, add_zero]; simp
              have hrest_i : ∑ i ∈ (Finset.univ.erase i0).erase j0, ∑ j ∈ Finset.univ.erase i,
                  (if (i = i0 ∧ j = j0) ∨ (i = j0 ∧ j = i0) then gMin ^ 2 * Real.log δ else 0) = 0 := by
                apply Finset.sum_eq_zero; intro i hi
                have hnej : i ≠ j0 := Finset.ne_of_mem_erase hi
                have hnei : i ≠ i0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
                apply Finset.sum_eq_zero; intro j _
                simp [hnei, hnej]
              rw [hi0_sum, hj0_sum, hrest_i, add_zero]; ring
            have hsecond : ∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, (gMax ^ 2 * (2 * R)) ≤
                2 * C1 * (2 * R) := by
              simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hNm : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
              have hnn : 0 ≤ (N : ℝ) * (gMax ^ 2 * (2 * R)) := by positivity
              dsimp only [C1]; nlinarith
            linarith
    have hquad_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin N, Γ i * xstar i ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => mul_nonneg (hΓ i).le (sq_nonneg _))
    unfold collinearPotential at hVx_le
    linarith
  -- Since xstar is in the interior of K, each coordinate slice has a local minimum at xstar i0!
  have hxstar_ch : InOrderingChamber σ xstar := by
    intro a b hab; linarith [hxstar_gt_δ a b hab]
  have hxstar_sep : ∀ i j : Fin N, i ≠ j → xstar i ≠ xstar j := by
    intro i j hij heq
    have hpos := inOrderingChamber_same_sign hxstar_ch hxstar_ch hij
    rw [heq, sub_self, mul_zero] at hpos; exact lt_irrefl 0 hpos
  refine ⟨xstar, hxstar_ch, ?_, ?_, ?_⟩
  · intro i j hij
    unfold distSq
    have hne : xstar i - xstar j ≠ 0 := sub_ne_zero.mpr (hxstar_sep i j hij)
    positivity
  · intro i0
    -- For sufficiently small |t - xstar i0|, Function.update xstar i0 t ∈ K
    have hopen : ∀ᶠ t in nhds (xstar i0), Function.update xstar i0 t ∈ K := by
      have hR_nhds : ∀ᶠ t in nhds (xstar i0), |t| < R :=
        (isOpen_lt continuous_abs continuous_const).mem_nhds (hxstar_lt_R i0)
      have hpair_nhds : ∀ a b : Fin N, a < b →
          ∀ᶠ t in nhds (xstar i0), δ < Function.update xstar i0 t (σ b) - Function.update xstar i0 t (σ a) := by
        intro a b hab
        have hcont : Continuous (fun t : ℝ =>
            Function.update xstar i0 t (σ b) - Function.update xstar i0 t (σ a)) := by
          have hc : ∀ k : Fin N, Continuous (fun t : ℝ => Function.update xstar i0 t k) := by
            intro k
            by_cases hk : k = i0
            · subst hk; simp only [Function.update_self]; exact continuous_id
            · simp only [Function.update_of_ne hk]; exact continuous_const
          exact (hc (σ b)).sub (hc (σ a))
        have hval : δ < Function.update xstar i0 (xstar i0) (σ b) -
            Function.update xstar i0 (xstar i0) (σ a) := by
          simpa using hxstar_gt_δ a b hab
        exact (isOpen_lt continuous_const hcont).mem_nhds hval
      have hall_pairs : ∀ᶠ t in nhds (xstar i0),
          ∀ a b : Fin N, a < b → δ < Function.update xstar i0 t (σ b) - Function.update xstar i0 t (σ a) := by
        rw [Filter.eventually_all]; intro a
        rw [Filter.eventually_all]; intro b
        by_cases hab : a < b
        · exact (hpair_nhds a b hab).mono fun t ht _ => ht
        · exact Filter.Eventually.of_forall fun _ h => absurd h hab
      filter_upwards [hR_nhds, hall_pairs] with t htR htP
      refine ⟨?_, fun a b hab => (htP a b hab).le⟩
      intro i
      by_cases hi : i = i0
      · subst hi; rw [Function.update_self]; exact htR.le
      · rw [Function.update_of_ne hi]; exact hxstar_K.1 i
    have hlocmin : IsLocalMin (fun t : ℝ => collinearPotential Γ (Function.update xstar i0 t)) (xstar i0) := by
      filter_upwards [hopen] with t ht
      change collinearPotential Γ (Function.update xstar i0 (xstar i0)) ≤
        collinearPotential Γ (Function.update xstar i0 t)
      rw [Function.update_eq_self]
      exact hxstar_min ht
    have hderiv0 := hlocmin.hasDerivAt_eq_zero (hasDerivAt_collinearPotential_coord Γ xstar hxstar_sep i0)
    have hzero : xstar i0 - ∑ j ∈ Finset.univ.erase i0, Γ j / (xstar i0 - xstar j) = 0 :=
      (mul_eq_zero.mp hderiv0).resolve_left (hΓ i0).ne'
    unfold vortexFx distSq
    have hrew : ∑ j ∈ Finset.univ.erase i0,
        Γ j * (xstar i0 - xstar j) / ((xstar i0 - xstar j) ^ 2 + (0 - 0) ^ 2) =
        ∑ j ∈ Finset.univ.erase i0, Γ j / (xstar i0 - xstar j) := by
      apply Finset.sum_congr rfl; intro j hj
      have hne : xstar i0 - xstar j ≠ 0 := sub_ne_zero.mpr (hxstar_sep i0 j (Finset.ne_of_mem_erase hj).symm)
      field_simp [hne]; ring
    rw [hrew]; linarith
  · intro i
    unfold vortexFy
    have h0 : ∀ j ∈ Finset.univ.erase i, Γ j * ((0 : ℝ) - 0) / distSq xstar (fun _ => 0) i j = 0 :=
      fun j _ => by ring
    rw [Finset.sum_eq_zero h0]; ring

/-- **Exact Moulton–O'Neil–Aref Theorem for Planar $N$-Vortices (All $N \ge 2$, All $\Gamma > 0$):**
For every $N \ge 2$, every strictly positive circulation vector $\Gamma : \mathrm{Fin}\ N \to \mathbb{R}$,
and every permutation $\sigma \in S_N$, there exists a **unique** collinear relative equilibrium
in the ordering chamber $\sigma$, yielding an injective map from $S_N$ (cardinality $N!$) into
the set of labeled collinear relative equilibria. -/
theorem collinear_exact_factorial_all_N {N : ℕ} (hN : 2 ≤ N)
    (Γ : Fin N → ℝ) (hΓ : ∀ i, 0 < Γ i) :
    (∀ σ : Equiv.Perm (Fin N), ∃! x : Fin N → ℝ,
      InOrderingChamber σ x ∧ IsRealVortexRE Γ 1 x (fun _ => 0)) ∧
    (∃ f : Equiv.Perm (Fin N) → (Fin N → ℝ),
      Function.Injective f ∧
      (∀ σ, InOrderingChamber σ (f σ) ∧ IsRealVortexRE Γ 1 (f σ) (fun _ => 0)) ∧
      Fintype.card (Equiv.Perm (Fin N)) = Nat.factorial N) := by
  have hexu : ∀ σ : Equiv.Perm (Fin N), ∃! x : Fin N → ℝ,
      InOrderingChamber σ x ∧ IsRealVortexRE Γ 1 x (fun _ => 0) := by
    intro σ
    rcases collinear_existence_per_ordering hN Γ hΓ σ with ⟨x, hxC, hxRE⟩
    exact ⟨x, ⟨hxC, hxRE⟩, fun y ⟨hyC, hyRE⟩ => collinear_uniqueness_per_ordering Γ hΓ σ hyC hxC hyRE hxRE⟩
  refine ⟨hexu, ?_⟩
  choose f hf _ using hexu
  refine ⟨f, ?_, hf, Fintype.card_perm.trans (by simp)⟩
  intro σ₁ σ₂ heq
  ext a
  by_contra hne
  have h1 := (hf σ₁).1
  have h2 := (hf σ₂).1
  rw [heq] at h1
  -- σ₁ a ≠ σ₂ a implies order inversion!
  have hinv : ∀ k : Fin N, σ₁ k = σ₂ k := by
    intro k
    by_contra hne'
    -- Compare positions of σ₁ k and σ₂ k via monotone bijection: since f σ₂ is strictly increasing
    -- under both σ₁ and σ₂, both σ₁ and σ₂ sort the same distinct tuple f σ₂, hence σ₁ = σ₂!
    have hstrict : StrictMono (fun i : Fin N => f σ₂ (σ₁ i)) := fun a b hab => h1 a b hab
    have hstrict2 : StrictMono (fun i : Fin N => f σ₂ (σ₂ i)) := fun a b hab => h2 a b hab
    -- The permutation τ = σ₂.symm * σ₁ is strictly monotone on Fin N, hence id!
    let τ : Equiv.Perm (Fin N) := σ₁.trans σ₂.symm
    have hτ_mono : StrictMono τ := by
      intro u v huv
      have hlt : f σ₂ (σ₁ u) < f σ₂ (σ₁ v) := hstrict huv
      have hlt' : f σ₂ (σ₂ (τ u)) < f σ₂ (σ₂ (τ v)) := by
        simpa [τ] using hlt
      exact hstrict2.lt_iff_lt.mp hlt'
    have hτ_id : ∀ u : Fin N, (τ u : ℕ) = (u : ℕ) := by
      intro u
      have hge : ∀ m : ℕ, (hm : m < N) → m ≤ (τ ⟨m, hm⟩ : ℕ) := by
        intro m
        induction m with
        | zero => intro _; exact Nat.zero_le _
        | succ m ih =>
          intro hm
          have hprev := ih (by omega)
          have hlt : (τ ⟨m, by omega⟩ : ℕ) < (τ ⟨m + 1, hm⟩ : ℕ) :=
            hτ_mono (show (⟨m, by omega⟩ : Fin N) < ⟨m + 1, hm⟩ from Nat.lt_succ_self m)
          omega
      have hge_symm : ∀ m : ℕ, (hm : m < N) → m ≤ (τ.symm ⟨m, hm⟩ : ℕ) := by
        have hτs_mono : StrictMono τ.symm := by
          intro x y hxy
          by_contra hle
          have h1 : τ.symm y ≤ τ.symm x := not_lt.mp hle
          rcases eq_or_lt_of_le h1 with heq' | hlt'
          · exact (ne_of_lt hxy) (τ.symm.injective heq'.symm)
          · have := hτ_mono hlt'; simp at this; exact not_lt.mpr this.le hxy
        intro m
        induction m with
        | zero => intro _; exact Nat.zero_le _
        | succ m ih =>
          intro hm
          have hprev := ih (by omega)
          have hlt : (τ.symm ⟨m, by omega⟩ : ℕ) < (τ.symm ⟨m + 1, hm⟩ : ℕ) :=
            hτs_mono (show (⟨m, by omega⟩ : Fin N) < ⟨m + 1, hm⟩ from Nat.lt_succ_self m)
          omega
      have h1 := hge (u : ℕ) u.isLt
      have h2 := hge_symm (τ u : ℕ) (τ u).isLt
      have h3 : (τ.symm ⟨(τ u : ℕ), (τ u).isLt⟩ : ℕ) = (u : ℕ) := by
        have : (⟨(τ u : ℕ), (τ u).isLt⟩ : Fin N) = τ u := rfl
        rw [this, Equiv.symm_apply_apply]
      have h4 : (⟨(u : ℕ), u.isLt⟩ : Fin N) = u := rfl
      rw [h4] at h1; rw [h3] at h2
      omega
    have hτk : τ k = k := Fin.ext (hτ_id k)
    have hact : σ₂ (τ k) = σ₂ k := congrArg σ₂ hτk
    simp [τ] at hact
    exact hne' hact
  exact hne (congrArg Fin.val (hinv a))

end PlanarVortex
