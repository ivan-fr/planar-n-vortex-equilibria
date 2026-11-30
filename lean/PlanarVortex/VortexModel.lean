import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Planar $N$-Vortex Relative Equilibria: Exact All-$N$ Theory

This file formalizes the literal planar point-vortex relative equilibrium equations
without square roots:
- Real Cartesian formulation `IsRealVortexRE` and complex formulation `IsComplexVortexRE`,
  with their exact equivalence `isRealVortexRE_iff_isComplexVortexRE`.
- Universal conservation laws for all $N$ and arbitrary circulations $\Gamma$:
  center of vorticity (`vortexRE_centroid`) and angular impulse / moment of vorticity
  (`vortexRE_angular_inertia`, `identicalVortexRE_inertia`).
- Exact rotational Noether identity (`vortex_rotational_identity`) and
  $(2N - 1) \to 2N$ gauge reconstruction (`reconstruct_2N_from_2N_minus_1`).
- Exact generating polynomial equivalence (`identical_complexVortexRE_iff_genPoly`):
  $p''(z_i) = 2 \bar{z}_i p'(z_i)$ for $p(z) = \prod_{i=1}^N (z - z_i)$.
- Similarity ($O(2) \times S_N$ and $SO(2) \times S_N$), strict asymmetry (`IsAsymmetric`),
  strict chirality (`IsChiral`), and the universal distinct-radii criterion
  (`asymmetric_and_chiral_of_distinct_radii`).
-/

open scoped BigOperators
open Finset

namespace PlanarVortex

/-- Squared Euclidean distance between planar points `(x i, y i)` and `(x j, y j)`. -/
def distSq {N : ℕ} (x y : Fin N → ℝ) (i j : Fin N) : ℝ :=
  (x i - x j) ^ 2 + (y i - y j) ^ 2

/-- Real x-component residual of the planar $N$-vortex relative equilibrium equations. -/
noncomputable def vortexFx {N : ℕ} (Γ : Fin N → ℝ) (ω : ℝ) (x y : Fin N → ℝ) (i : Fin N) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, Γ j * (x i - x j) / distSq x y i j) - ω * x i

/-- Real y-component residual of the planar $N$-vortex relative equilibrium equations. -/
noncomputable def vortexFy {N : ℕ} (Γ : Fin N → ℝ) (ω : ℝ) (x y : Fin N → ℝ) (i : Fin N) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, Γ j * (y i - y j) / distSq x y i j) - ω * y i

/-- Literal real Cartesian planar $N$-vortex relative equilibrium predicate. -/
def IsRealVortexRE {N : ℕ} (Γ : Fin N → ℝ) (ω : ℝ) (x y : Fin N → ℝ) : Prop :=
  (∀ i j : Fin N, i ≠ j → distSq x y i j ≠ 0) ∧
  (∀ i : Fin N, vortexFx Γ ω x y i = 0) ∧
  (∀ i : Fin N, vortexFy Γ ω x y i = 0)

/-- Identical-circulation ($\Gamma_i = 1$, $\omega = 1$) planar $N$-vortex relative equilibrium. -/
def IsIdenticalVortexRE {N : ℕ} (x y : Fin N → ℝ) : Prop :=
  IsRealVortexRE (fun _ => 1) 1 x y

/-- Literal complex planar $N$-vortex relative equilibrium predicate:
$\sum_{j \ne i} \frac{\Gamma_j}{z_i - z_j} = \omega \bar{z}_i$. -/
def IsComplexVortexRE {N : ℕ} (Γ : Fin N → ℝ) (ω : ℝ) (z : Fin N → ℂ) : Prop :=
  (∀ i j : Fin N, i ≠ j → z i ≠ z j) ∧
  (∀ i : Fin N,
    ∑ j ∈ Finset.univ.erase i, (Γ j : ℂ) / (z i - z j) = (ω : ℂ) * starRingEnd ℂ (z i))

lemma distSq_symm {N : ℕ} (x y : Fin N → ℝ) (i j : Fin N) :
    distSq x y i j = distSq x y j i := by
  unfold distSq; ring

lemma distSq_nonneg {N : ℕ} (x y : Fin N → ℝ) (i j : Fin N) :
    0 ≤ distSq x y i j := by
  unfold distSq; positivity

lemma distSq_pos_of_ne {N : ℕ} {x y : Fin N → ℝ} {i j : Fin N}
    (h : distSq x y i j ≠ 0) : 0 < distSq x y i j :=
  lt_of_le_of_ne (distSq_nonneg x y i j) h.symm

lemma complex_div_re_im (g dx dy : ℝ) :
    ((g : ℂ) / (⟨dx, dy⟩ : ℂ)).re = g * dx / (dx ^ 2 + dy ^ 2) ∧
    ((g : ℂ) / (⟨dx, dy⟩ : ℂ)).im = -(g * dy / (dx ^ 2 + dy ^ 2)) := by
  have hns : Complex.normSq (⟨dx, dy⟩ : ℂ) = dx ^ 2 + dy ^ 2 := by
    simp [Complex.normSq_apply, sq]
  constructor
  · simp [Complex.div_re, hns]
  · simp [Complex.div_im, hns]

/-- Exact equivalence between real Cartesian and complex planar $N$-vortex equations. -/
theorem isRealVortexRE_iff_isComplexVortexRE {N : ℕ} (Γ : Fin N → ℝ) (ω : ℝ) (x y : Fin N → ℝ) :
    IsRealVortexRE Γ ω x y ↔ IsComplexVortexRE Γ ω (fun i => (⟨x i, y i⟩ : ℂ)) := by
  constructor
  · rintro ⟨hsep, hfx, hfy⟩
    refine ⟨?_, ?_⟩
    · intro i j hij heq
      have hre : x i = x j := congrArg Complex.re heq
      have him : y i = y j := congrArg Complex.im heq
      apply hsep i j hij
      unfold distSq; rw [hre, him]; ring
    · intro i
      apply Complex.ext
      · rw [Complex.re_sum]
        have hsum : ∑ j ∈ Finset.univ.erase i, ((Γ j : ℂ) / ((⟨x i, y i⟩ : ℂ) - ⟨x j, y j⟩)).re =
            ∑ j ∈ Finset.univ.erase i, Γ j * (x i - x j) / distSq x y i j := by
          apply Finset.sum_congr rfl
          intro j _
          have hsub : (⟨x i, y i⟩ : ℂ) - ⟨x j, y j⟩ = ⟨x i - x j, y i - y j⟩ := by
            apply Complex.ext <;> simp
          rw [hsub]
          exact (complex_div_re_im (Γ j) (x i - x j) (y i - y j)).1
        rw [hsum]
        have hi := hfx i; unfold vortexFx at hi
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
          Complex.conj_im, zero_mul, sub_zero]
        linarith
      · rw [Complex.im_sum]
        have hsum : ∑ j ∈ Finset.univ.erase i, ((Γ j : ℂ) / ((⟨x i, y i⟩ : ℂ) - ⟨x j, y j⟩)).im =
            -(∑ j ∈ Finset.univ.erase i, Γ j * (y i - y j) / distSq x y i j) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro j _
          have hsub : (⟨x i, y i⟩ : ℂ) - ⟨x j, y j⟩ = ⟨x i - x j, y i - y j⟩ := by
            apply Complex.ext <;> simp
          rw [hsub]
          exact (complex_div_re_im (Γ j) (x i - x j) (y i - y j)).2
        rw [hsum]
        have hi := hfy i; unfold vortexFy at hi
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
          Complex.conj_im, zero_mul, add_zero]
        linarith
  · rintro ⟨hsep, hceq⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij h0
      have hx : x i - x j = 0 := by
        have h1 : (x i - x j) ^ 2 ≤ 0 := by unfold distSq at h0; nlinarith [sq_nonneg (y i - y j)]
        nlinarith [sq_nonneg (x i - x j)]
      have hy : y i - y j = 0 := by
        have h1 : (y i - y j) ^ 2 ≤ 0 := by unfold distSq at h0; nlinarith [sq_nonneg (x i - x j)]
        nlinarith [sq_nonneg (y i - y j)]
      apply hsep i j hij
      apply Complex.ext <;> simp <;> linarith
    · intro i
      have hre := congrArg Complex.re (hceq i)
      rw [Complex.re_sum] at hre
      have hsum : ∑ j ∈ Finset.univ.erase i, ((Γ j : ℂ) / ((⟨x i, y i⟩ : ℂ) - ⟨x j, y j⟩)).re =
          ∑ j ∈ Finset.univ.erase i, Γ j * (x i - x j) / distSq x y i j := by
        apply Finset.sum_congr rfl; intro j _
        have hsub : (⟨x i, y i⟩ : ℂ) - ⟨x j, y j⟩ = ⟨x i - x j, y i - y j⟩ := by
          apply Complex.ext <;> simp
        rw [hsub]; exact (complex_div_re_im (Γ j) (x i - x j) (y i - y j)).1
      rw [hsum] at hre
      unfold vortexFx
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
        Complex.conj_im, zero_mul, sub_zero] at hre
      linarith
    · intro i
      have him := congrArg Complex.im (hceq i)
      rw [Complex.im_sum] at him
      have hsum : ∑ j ∈ Finset.univ.erase i, ((Γ j : ℂ) / ((⟨x i, y i⟩ : ℂ) - ⟨x j, y j⟩)).im =
          -(∑ j ∈ Finset.univ.erase i, Γ j * (y i - y j) / distSq x y i j) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro j _
        have hsub : (⟨x i, y i⟩ : ℂ) - ⟨x j, y j⟩ = ⟨x i - x j, y i - y j⟩ := by
          apply Complex.ext <;> simp
        rw [hsub]; exact (complex_div_re_im (Γ j) (x i - x j) (y i - y j)).2
      rw [hsum] at him
      unfold vortexFy
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
        Complex.conj_im, zero_mul, add_zero] at him
      linarith

/-- Antisymmetric double sum over off-diagonal pairs vanishes identically. -/
lemma sum_offdiag_antisymm {N : ℕ} {α : Type*} [AddCommGroup α] [Module ℚ α]
    (f : Fin N → Fin N → α) (hanti : ∀ i j : Fin N, i ≠ j → f i j = -f j i) :
    ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j = 0 := by
  have hS : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j =
      -(∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j) := by
    calc ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j
        = ∑ i : Fin N, ∑ j : Fin N, (if j ≠ i then f i j else 0) := by
          apply Finset.sum_congr rfl; intro i _
          rw [← Finset.sum_filter]
          apply Finset.sum_congr
          · ext j; simp [Finset.mem_erase]
          · intro j _; rfl
      _ = ∑ j : Fin N, ∑ i : Fin N, (if j ≠ i then f i j else 0) := Finset.sum_comm
      _ = ∑ j : Fin N, ∑ i : Fin N, (if i ≠ j then -(f j i) else 0) := by
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro i _
          by_cases h : i = j
          · simp [h]
          · have h1 : j ≠ i := Ne.symm h
            simp [h, h1, hanti i j h]
      _ = -(∑ j : Fin N, ∑ i ∈ Finset.univ.erase j, f j i) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro j _
          rw [← Finset.sum_neg_distrib, ← Finset.sum_filter]
          apply Finset.sum_congr
          · ext i; simp [Finset.mem_erase]
          · intro i _; rfl
  have h2 : (2 : ℚ) • (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hS
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  exact (smul_eq_zero.mp h2).resolve_left h2ne

/-- Universal center-of-vorticity conservation law for all $N$ and arbitrary circulations $\Gamma$. -/
theorem vortexRE_centroid {N : ℕ} {Γ : Fin N → ℝ} {ω : ℝ} {x y : Fin N → ℝ}
    (h : IsRealVortexRE Γ ω x y) :
    ω * (∑ i : Fin N, Γ i * x i) = 0 ∧ ω * (∑ i : Fin N, Γ i * y i) = 0 := by
  rcases h with ⟨_, hfx, hfy⟩
  constructor
  · have hsum : ∑ i : Fin N, Γ i * vortexFx Γ ω x y i = 0 := by
      apply Finset.sum_eq_zero; intro i _; rw [hfx i, mul_zero]
    have hsplit : ∑ i : Fin N, Γ i * vortexFx Γ ω x y i =
        (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Γ i * Γ j * (x i - x j) / distSq x y i j) -
        ω * (∑ i : Fin N, Γ i * x i) := by
      unfold vortexFx
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _; ring
      · apply Finset.sum_congr rfl; intro i _; ring
    have hzero : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        Γ i * Γ j * (x i - x j) / distSq x y i j = 0 := by
      apply sum_offdiag_antisymm
      intro i j _; rw [distSq_symm x y i j]; ring
    linarith
  · have hsum : ∑ i : Fin N, Γ i * vortexFy Γ ω x y i = 0 := by
      apply Finset.sum_eq_zero; intro i _; rw [hfy i, mul_zero]
    have hsplit : ∑ i : Fin N, Γ i * vortexFy Γ ω x y i =
        (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Γ i * Γ j * (y i - y j) / distSq x y i j) -
        ω * (∑ i : Fin N, Γ i * y i) := by
      unfold vortexFy
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _; ring
      · apply Finset.sum_congr rfl; intro i _; ring
    have hzero : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        Γ i * Γ j * (y i - y j) / distSq x y i j = 0 := by
      apply sum_offdiag_antisymm
      intro i j _; rw [distSq_symm x y i j]; ring
    linarith

/-- Universal angular impulse / moment-of-vorticity conservation law for all $N$ and all $\Gamma$. -/
theorem vortexRE_angular_inertia {N : ℕ} {Γ : Fin N → ℝ} {ω : ℝ} {x y : Fin N → ℝ}
    (h : IsRealVortexRE Γ ω x y) :
    ω * (∑ i : Fin N, Γ i * (x i ^ 2 + y i ^ 2)) =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Γ i * Γ j := by
  rcases h with ⟨hsep, hfx, hfy⟩
  have hsum : ∑ i : Fin N, Γ i * (x i * vortexFx Γ ω x y i + y i * vortexFy Γ ω x y i) = 0 := by
    apply Finset.sum_eq_zero; intro i _; rw [hfx i, hfy i]; ring
  have hsplit : ∑ i : Fin N, Γ i * (x i * vortexFx Γ ω x y i + y i * vortexFy Γ ω x y i) =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        Γ i * Γ j * (x i * (x i - x j) + y i * (y i - y j)) / distSq x y i j) -
      ω * (∑ i : Fin N, Γ i * (x i ^ 2 + y i ^ 2)) := by
    have h1 : ∀ i : Fin N,
        Γ i * (x i * vortexFx Γ ω x y i + y i * vortexFy Γ ω x y i) =
        (∑ j ∈ Finset.univ.erase i,
          Γ i * Γ j * (x i * (x i - x j) + y i * (y i - y j)) / distSq x y i j) -
        ω * (Γ i * (x i ^ 2 + y i ^ 2)) := by
      intro i
      unfold vortexFx vortexFy
      have ha : Γ i * (x i * ∑ j ∈ Finset.univ.erase i, Γ j * (x i - x j) / distSq x y i j) =
          ∑ j ∈ Finset.univ.erase i, Γ i * Γ j * (x i * (x i - x j)) / distSq x y i j := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      have hb : Γ i * (y i * ∑ j ∈ Finset.univ.erase i, Γ j * (y i - y j) / distSq x y i j) =
          ∑ j ∈ Finset.univ.erase i, Γ i * Γ j * (y i * (y i - y j)) / distSq x y i j := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      have hc : (∑ j ∈ Finset.univ.erase i, Γ i * Γ j * (x i * (x i - x j)) / distSq x y i j) +
          (∑ j ∈ Finset.univ.erase i, Γ i * Γ j * (y i * (y i - y j)) / distSq x y i j) =
          ∑ j ∈ Finset.univ.erase i,
            Γ i * Γ j * (x i * (x i - x j) + y i * (y i - y j)) / distSq x y i j := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      linarith
    trans ∑ i : Fin N,
        ((∑ j ∈ Finset.univ.erase i,
          Γ i * Γ j * (x i * (x i - x j) + y i * (y i - y j)) / distSq x y i j) -
        ω * (Γ i * (x i ^ 2 + y i ^ 2)))
    · apply Finset.sum_congr rfl; intro i _; exact h1 i
    · rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsym : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      Γ i * Γ j * (x i * (x i - x j) + y i * (y i - y j)) / distSq x y i j =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Γ i * Γ j := by
    have hdiff : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (Γ i * Γ j * (x i * (x i - x j) + y i * (y i - y j)) / distSq x y i j -
         (1 / 2 : ℝ) * (Γ i * Γ j)) = 0 := by
      apply sum_offdiag_antisymm
      intro i j hij
      have hd : distSq x y i j ≠ 0 := hsep i j hij
      have hds := distSq_symm x y i j
      rw [← hds]
      have hnum : (x i * (x i - x j) + y i * (y i - y j)) + (x j * (x j - x i) + y j * (y j - y i)) =
          distSq x y i j := by unfold distSq; ring
      field_simp [hd]
      linear_combination 2 * Γ i * Γ j * hnum
    have hdiff2 : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        Γ i * Γ j * (x i * (x i - x j) + y i * (y i - y j)) / distSq x y i j) -
        (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Γ i * Γ j) = 0 := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      convert hdiff using 2 with i _
      rw [← Finset.sum_sub_distrib]
    linarith
  linarith

/-- Moment of vorticity for $N$ identical vortices ($\Gamma_i = 1, \omega = 1$):
$\sum_{i=1}^N (x_i^2 + y_i^2) = \frac{N(N-1)}{2}$. -/
theorem identicalVortexRE_inertia {N : ℕ} {x y : Fin N → ℝ} (h : IsIdenticalVortexRE x y) :
    ∑ i : Fin N, (x i ^ 2 + y i ^ 2) = ((N : ℝ) * ((N : ℝ) - 1)) / 2 := by
  have hin := vortexRE_angular_inertia h
  simp only [one_mul] at hin
  have hcard : ∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    cases N with
    | zero => simp
    | succ m =>
      simp [Nat.cast_succ]
  rw [hcard] at hin
  linarith

/-- Exact rotational Noether identity (holds identically for all non-colliding configurations):
$\sum_{i=1}^N \Gamma_i (x_i F_{y,i} - y_i F_{x,i}) = 0$. -/
theorem vortex_rotational_identity {N : ℕ} (Γ : Fin N → ℝ) (ω : ℝ) (x y : Fin N → ℝ) :
    ∑ i : Fin N, Γ i * (x i * vortexFy Γ ω x y i - y i * vortexFx Γ ω x y i) = 0 := by
  have hrew : ∀ i : Fin N,
      Γ i * (x i * vortexFy Γ ω x y i - y i * vortexFx Γ ω x y i) =
      ∑ j ∈ Finset.univ.erase i, Γ i * Γ j * (y i * x j - x i * y j) / distSq x y i j := by
    intro i
    unfold vortexFx vortexFy
    have ha : Γ i * (x i * ∑ j ∈ Finset.univ.erase i, Γ j * (y i - y j) / distSq x y i j) =
        ∑ j ∈ Finset.univ.erase i, Γ i * Γ j * (x i * (y i - y j)) / distSq x y i j := by
      rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    have hb : Γ i * (y i * ∑ j ∈ Finset.univ.erase i, Γ j * (x i - x j) / distSq x y i j) =
        ∑ j ∈ Finset.univ.erase i, Γ i * Γ j * (y i * (x i - x j)) / distSq x y i j := by
      rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    have hc : (∑ j ∈ Finset.univ.erase i, Γ i * Γ j * (x i * (y i - y j)) / distSq x y i j) -
        (∑ j ∈ Finset.univ.erase i, Γ i * Γ j * (y i * (x i - x j)) / distSq x y i j) =
        ∑ j ∈ Finset.univ.erase i, Γ i * Γ j * (y i * x j - x i * y j) / distSq x y i j := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
    linarith
  simp_rw [hrew]
  apply sum_offdiag_antisymm
  intro i j _; rw [distSq_symm x y i j]; ring

/-- Exact $(2N - 1) \to 2N$ gauge reconstruction theorem:
fixing rotational gauge $y_0 = 0$ with $x_0 \ne 0$ and $\Gamma_0 \ne 0$, the remaining
equation $F_{y,0} = 0$ follows automatically from the other $2N - 1$ equations. -/
theorem reconstruct_2N_from_2N_minus_1 {N : ℕ} [NeZero N]
    {Γ : Fin N → ℝ} {ω : ℝ} {x y : Fin N → ℝ}
    (hsep : ∀ i j : Fin N, i ≠ j → distSq x y i j ≠ 0)
    (hΓ0 : Γ 0 ≠ 0) (hx0 : x 0 ≠ 0) (hy0 : y 0 = 0)
    (hfx : ∀ i : Fin N, vortexFx Γ ω x y i = 0)
    (hfy : ∀ i : Fin N, i ≠ 0 → vortexFy Γ ω x y i = 0) :
    IsRealVortexRE Γ ω x y := by
  refine ⟨hsep, hfx, ?_⟩
  intro i
  by_cases hi : i = 0
  · subst hi
    have hrot := vortex_rotational_identity Γ ω x y
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun k : Fin N => Γ k * (x k * vortexFy Γ ω x y k - y k * vortexFx Γ ω x y k))
      (Finset.mem_univ (0 : Fin N))
    have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin N),
        Γ k * (x k * vortexFy Γ ω x y k - y k * vortexFx Γ ω x y k) = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      rw [hfx k, hfy k (Finset.ne_of_mem_erase hk)]; ring
    rw [hrest, add_zero, hrot] at hsplit
    rw [hy0, hfx 0] at hsplit
    have hmul : (Γ 0 * x 0) * vortexFy Γ ω x y 0 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hΓ0 hx0)
  · exact hfy i hi

/-- Generating polynomial $p(z) = \prod_{i=1}^N (z - z_i)$ of a planar configuration. -/
noncomputable def genPoly {N : ℕ} (z : Fin N → ℂ) : Polynomial ℂ :=
  ∏ i : Fin N, (Polynomial.X - Polynomial.C (z i))

lemma eval_derivative_genPoly {N : ℕ} (z : Fin N → ℂ) (i : Fin N) :
    (Polynomial.derivative (genPoly z)).eval (z i) =
      ∏ j ∈ Finset.univ.erase i, (z i - z j) := by
  unfold genPoly
  have hprod : ∏ k : Fin N, (Polynomial.X - Polynomial.C (z k)) =
      (Polynomial.X - Polynomial.C (z i)) *
        ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (z j)) :=
    (Finset.mul_prod_erase Finset.univ (fun k => Polynomial.X - Polynomial.C (z k))
      (Finset.mem_univ i)).symm
  rw [hprod, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero,
    Polynomial.eval_prod]
  apply Finset.prod_congr rfl; intro j _
  simp

lemma eval_derivative2_genPoly {N : ℕ} (z : Fin N → ℂ) (i : Fin N) :
    (Polynomial.derivative (Polynomial.derivative (genPoly z))).eval (z i) =
      2 * ∑ j ∈ Finset.univ.erase i,
        ∏ k ∈ (Finset.univ.erase i).erase j, (z i - z k) := by
  unfold genPoly
  let Q : Polynomial ℂ := ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (z j))
  have hprod : ∏ k : Fin N, (Polynomial.X - Polynomial.C (z k)) =
      (Polynomial.X - Polynomial.C (z i)) * Q :=
    (Finset.mul_prod_erase Finset.univ (fun k => Polynomial.X - Polynomial.C (z k))
      (Finset.mem_univ i)).symm
  have hd1 : Polynomial.derivative ((Polynomial.X - Polynomial.C (z i)) * Q) =
      Q + (Polynomial.X - Polynomial.C (z i)) * Polynomial.derivative Q := by
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]
  have hd2 : Polynomial.derivative (Polynomial.derivative ((Polynomial.X - Polynomial.C (z i)) * Q)) =
      Polynomial.derivative Q + Polynomial.derivative Q +
        (Polynomial.X - Polynomial.C (z i)) * Polynomial.derivative (Polynomial.derivative Q) := by
    rw [hd1, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]
    ring
  rw [hprod, hd2, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero,
    ← two_mul]
  congr 1
  dsimp only [Q]
  have hdp_finset : ∀ (s : Finset (Fin N)),
      Polynomial.derivative (∏ j ∈ s, (Polynomial.X - Polynomial.C (z j))) =
        ∑ j ∈ s, ∏ k ∈ s.erase j, (Polynomial.X - Polynomial.C (z k)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Polynomial.derivative_mul, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, ih,
        Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro j hj
      have hne : j ≠ a := fun h => ha (h ▸ hj)
      have hna : a ∉ s.erase j := fun h => ha (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert hna]
  rw [hdp_finset, ← Polynomial.coe_evalRingHom, map_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_prod]
  apply Finset.prod_congr rfl; intro k _
  simp

/-- Exact generating-polynomial theorem for all $N$ identical vortices:
$z$ is a relative equilibrium iff $p''(z_i) = 2 \bar{z}_i p'(z_i)$ for all $i$. -/
theorem identical_complexVortexRE_iff_genPoly {N : ℕ} (z : Fin N → ℂ)
    (hinj : ∀ i j : Fin N, i ≠ j → z i ≠ z j) :
    IsComplexVortexRE (fun _ => 1) 1 z ↔
      ∀ i : Fin N,
        (Polynomial.derivative (Polynomial.derivative (genPoly z))).eval (z i) =
          2 * starRingEnd ℂ (z i) * (Polynomial.derivative (genPoly z)).eval (z i) := by
  have hdp_ne : ∀ i : Fin N, (Polynomial.derivative (genPoly z)).eval (z i) ≠ 0 := by
    intro i; rw [eval_derivative_genPoly]
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (hinj i j (Finset.ne_of_mem_erase hj).symm)
  have hratio : ∀ i : Fin N,
      (Polynomial.derivative (Polynomial.derivative (genPoly z))).eval (z i) =
        2 * (∑ j ∈ Finset.univ.erase i, (1 : ℂ) / (z i - z j)) *
          (Polynomial.derivative (genPoly z)).eval (z i) := by
    intro i
    rw [eval_derivative2_genPoly, eval_derivative_genPoly, mul_assoc, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl; intro j hj
    have hne : z i - z j ≠ 0 := sub_ne_zero.mpr (hinj i j (Finset.ne_of_mem_erase hj).symm)
    have hsplit : ∏ k ∈ Finset.univ.erase i, (z i - z k) =
        (z i - z j) * ∏ k ∈ (Finset.univ.erase i).erase j, (z i - z k) :=
      (Finset.mul_prod_erase (Finset.univ.erase i) (fun k => z i - z k) hj).symm
    rw [hsplit]
    field_simp [hne]
  constructor
  · rintro ⟨_, heq⟩ i
    rw [hratio i]
    have hi := heq i
    simp only [Complex.ofReal_one, one_mul] at hi
    rw [hi]
  · intro hpoly
    refine ⟨hinj, ?_⟩
    intro i
    simp only [Complex.ofReal_one, one_mul]
    have h1 := hpoly i
    rw [hratio i] at h1
    have h2 : (2 * (∑ j ∈ Finset.univ.erase i, (1 : ℂ) / (z i - z j)) - 2 * starRingEnd ℂ (z i)) *
        (Polynomial.derivative (genPoly z)).eval (z i) = 0 := by
      linear_combination h1
    have h3 := (mul_eq_zero.mp h2).resolve_right (hdp_ne i)
    have h4 : (2 : ℂ) * ((∑ j ∈ Finset.univ.erase i, (1 : ℂ) / (z i - z j)) - starRingEnd ℂ (z i)) = 0 := by
      linear_combination h3
    have h5 := (mul_eq_zero.mp h4).resolve_left (by norm_num : (2 : ℂ) ≠ 0)
    exact sub_eq_zero.mp h5

/-- Two planar configurations are properly similar ($SO(2) \times S_N$) if they differ by a
planar rotation and a relabeling permutation. -/
def IsProperSimilar {N : ℕ} (x₁ y₁ x₂ y₂ : Fin N → ℝ) : Prop :=
  ∃ (c s : ℝ) (σ : Equiv.Perm (Fin N)),
    c ^ 2 + s ^ 2 = 1 ∧
    ∀ i : Fin N,
      c * x₁ i - s * y₁ i = x₂ (σ i) ∧
      s * x₁ i + c * y₁ i = y₂ (σ i)

/-- Two planar configurations are similar ($O(2) \times S_N$) if they differ by an orthogonal
transformation (rotation or reflection) and a relabeling permutation. -/
def IsSimilar {N : ℕ} (x₁ y₁ x₂ y₂ : Fin N → ℝ) : Prop :=
  ∃ (c s ε : ℝ) (σ : Equiv.Perm (Fin N)),
    c ^ 2 + s ^ 2 = 1 ∧ (ε = 1 ∨ ε = -1) ∧
    ∀ i : Fin N,
      c * x₁ i - s * (ε * y₁ i) = x₂ (σ i) ∧
      s * x₁ i + c * (ε * y₁ i) = y₂ (σ i)

/-- Strict asymmetry ($|O(2)| = 1$, trivial symmetry group $C_1$):
every orthogonal-and-permutation self-symmetry is the identity. -/
def IsAsymmetric {N : ℕ} (x y : Fin N → ℝ) : Prop :=
  ∀ (c s ε : ℝ) (σ : Equiv.Perm (Fin N)),
    c ^ 2 + s ^ 2 = 1 → (ε = 1 ∨ ε = -1) →
    (∀ i : Fin N, c * x i - s * (ε * y i) = x (σ i) ∧ s * x i + c * (ε * y i) = y (σ i)) →
    c = 1 ∧ s = 0 ∧ ε = 1 ∧ σ = Equiv.refl (Fin N)

/-- Strict planar chirality: `(x, y)` is not properly similar ($SO(2) \times S_N$) to its
mirror reflection `(x, -y)`. -/
def IsChiral {N : ℕ} (x y : Fin N → ℝ) : Prop :=
  ¬ IsProperSimilar x y x (fun i => -y i)

lemma orthogonal_preserves_radSq {c s ε xi yi xo yo : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hε : ε = 1 ∨ ε = -1)
    (hx : c * xi - s * (ε * yi) = xo) (hy : s * xi + c * (ε * yi) = yo) :
    xo ^ 2 + yo ^ 2 = xi ^ 2 + yi ^ 2 := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [← hx, ← hy]
  linear_combination (xi ^ 2 + ε ^ 2 * yi ^ 2) * hcs + yi ^ 2 * hε2

/-- Universal distinct-radii criterion for strict asymmetry ($C_1$) and strict chirality:
if the squared radii $r_i^2 = x_i^2 + y_i^2$ are pairwise distinct and two vortices are
non-collinear with the origin ($x_a y_b - y_a x_b \ne 0$), then the configuration is both
strictly asymmetric (`IsAsymmetric`) and strictly chiral (`IsChiral`). -/
theorem asymmetric_and_chiral_of_distinct_radii {N : ℕ} (x y : Fin N → ℝ)
    (hr : ∀ i j : Fin N, i ≠ j → x i ^ 2 + y i ^ 2 ≠ x j ^ 2 + y j ^ 2)
    (a b : Fin N) (hdet : x a * y b - y a * x b ≠ 0) :
    IsAsymmetric x y ∧ IsChiral x y := by
  constructor
  · intro c s ε σ hcs hε hmap
    have hσ : σ = Equiv.refl (Fin N) := by
      ext i
      by_contra hne
      have hne' : σ i ≠ i := fun h => hne (congrArg Fin.val h)
      have h1 := orthogonal_preserves_radSq hcs hε (hmap i).1 (hmap i).2
      exact hr (σ i) i hne' h1
    subst hσ
    have ha := hmap a
    have hb := hmap b
    simp only [Equiv.refl_apply] at ha hb
    rcases hε with rfl | rfl
    · simp only [one_mul] at ha hb
      have hc : c = 1 := by
        have e1 : (c - 1) * x a - s * y a = 0 := by linarith [ha.1]
        have e3 : (c - 1) * x b - s * y b = 0 := by linarith [hb.1]
        have hz : (c - 1) * (x a * y b - y a * x b) = 0 := by
          linear_combination y b * e1 - y a * e3
        exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hdet)
      have hs : s = 0 := by
        have hsq : s ^ 2 = 0 := by rw [hc] at hcs; linarith
        exact sq_eq_zero_iff.mp hsq
      exact ⟨hc, hs, rfl, rfl⟩
    · exfalso
      have hdet_eq : (c * x a - s * (-1 * y a)) * (s * x b + c * (-1 * y b)) -
          (s * x a + c * (-1 * y a)) * (c * x b - s * (-1 * y b)) =
          -(c ^ 2 + s ^ 2) * (x a * y b - y a * x b) := by ring
      rw [ha.1, ha.2, hb.1, hb.2, hcs] at hdet_eq
      have h2 : 2 * (x a * y b - y a * x b) = 0 := by linarith
      exact hdet ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  · rintro ⟨c, s, σ, hcs, hmap⟩
    have hσ : σ = Equiv.refl (Fin N) := by
      ext i
      by_contra hne
      have hne' : σ i ≠ i := fun h => hne (congrArg Fin.val h)
      have h1 : x (σ i) ^ 2 + (-y (σ i)) ^ 2 = x i ^ 2 + y i ^ 2 :=
        orthogonal_preserves_radSq hcs (Or.inl rfl)
          (by simpa using (hmap i).1) (by simpa using (hmap i).2)
      have h2 : x (σ i) ^ 2 + y (σ i) ^ 2 = x i ^ 2 + y i ^ 2 := by linarith
      exact hr (σ i) i hne' h2
    subst hσ
    have ha := hmap a
    have hb := hmap b
    simp only [Equiv.refl_apply] at ha hb
    have hdet_eq : (c * x a - s * y a) * (s * x b + c * y b) -
        (s * x a + c * y a) * (c * x b - s * y b) =
        (c ^ 2 + s ^ 2) * (x a * y b - y a * x b) := by ring
    rw [ha.1, ha.2, hb.1, hb.2, hcs] at hdet_eq
    have h2 : 2 * (x a * y b - y a * x b) = 0 := by linarith
    exact hdet ((mul_eq_zero.mp h2).resolve_left (by norm_num))

end PlanarVortex
