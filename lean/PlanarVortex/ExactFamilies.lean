import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import PlanarVortex.VortexModel

/-!
# Exact All-$N$ Families, Kelvin–Thomson Degeneracies ($N = 7, 10$), and Complete $N = 3$ Classification

This module establishes in pure Lean 4 (zero numerical input):
1. `regularPolygon_isComplexVortexRE` and `regularPolygon_isRealVortexRE`:
   regular $N$-gon relative equilibria for all $N \ge 2$ at radius $R = \sqrt{(N-1)/2}$.
2. `centeredPolygon_isComplexVortexRE` and `centeredPolygon_isRealVortexRE`:
   centered $M$-gon ($N = M + 1$) relative equilibria for all $M \ge 2$ at radius $R = \sqrt{(M+1)/2}$.
3. `unit_root_second_order_sum`:
   universal exact Fourier-mode sum $\sum_{j=1}^{N-1} \frac{1 - \zeta^{pj}}{(1 - \zeta^j)^2} = \frac{(p-2)(p-N)}{2}$
   for any primitive $N$-th root of unity $\zeta$ and $1 \le p \le N$.
4. `regularHeptagon_linearly_degenerate` ($N = 7$) and `centeredNonagon_linearly_degenerate` ($N = 10$):
   exact non-rotational nonzero kernel vectors of the linearized vortex equilibrium operator,
   formalizing the classical Kelvin–Thomson ($D_7$) and centered-nonagon ($D_9$) degeneracies.
5. `complete_classification_N3`:
   unconditional all-complex classification of $N = 3$ identical planar point vortices:
   every relative equilibrium is either an equilateral triangle ($D_3$) or collinear ($H_3$).
-/

open scoped BigOperators
open Finset

namespace PlanarVortex

/-- Primitive $N$-th root of unity $\zeta_N = \exp(2\pi i / N)$. -/
noncomputable def zetaN (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

lemma zetaN_pow (N : ℕ) (k : ℕ) :
    (zetaN N) ^ k = Complex.exp (2 * Real.pi * (k : ℂ) * Complex.I / (N : ℂ)) := by
  unfold zetaN
  rw [← Complex.exp_nat_mul]
  congr 1; ring

lemma zetaN_pow_N {N : ℕ} (hN : N ≠ 0) : (zetaN N) ^ N = 1 := by
  rw [zetaN_pow]
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have harg : 2 * ↑Real.pi * (N : ℂ) * Complex.I / (N : ℂ) = 2 * ↑Real.pi * Complex.I := by
    field_simp [hNc]
  rw [harg, Complex.exp_two_pi_mul_I]

lemma zetaN_pow_ne_one {N k : ℕ} (hk0 : 0 < k) (hkN : k < N) : (zetaN N) ^ k ≠ 1 := by
  intro heq
  rw [zetaN_pow, Complex.exp_eq_one_iff] at heq
  rcases heq with ⟨n, hn⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_trans hk0 hkN)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have him := congrArg Complex.im hn
  have hrew : (2 * ↑Real.pi * (k : ℂ) * Complex.I / (N : ℂ)).im = 2 * Real.pi * (k : ℝ) / (N : ℝ) := by
    have h1 : 2 * ↑Real.pi * (k : ℂ) * Complex.I / (N : ℂ) =
        ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.mul_I_im, Complex.ofReal_re]
  rw [hrew] at him
  have h2 : ((n : ℂ) * (2 * ↑Real.pi * Complex.I)).im = (n : ℝ) * (2 * Real.pi) := by
    have h1 : (n : ℂ) * (2 * ↑Real.pi * Complex.I) =
        (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.mul_I_im, Complex.ofReal_re]
  rw [h2] at him
  have hk_eq : (k : ℝ) = (n : ℝ) * (N : ℝ) := by
    have hdiv : 2 * Real.pi * (k : ℝ) = (n : ℝ) * (2 * Real.pi) * (N : ℝ) :=
      (div_eq_iff hNpos.ne').mp him
    nlinarith
  have hk_lt : (k : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hkN
  have hk_gt : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hn_gt : (0 : ℝ) < (n : ℝ) := by nlinarith
  have hn_lt : (n : ℝ) < 1 := by nlinarith
  have hn_ge1 : (1 : ℤ) ≤ n := Int.lt_iff_add_one_le.mp (Int.cast_pos.mp hn_gt)
  have hn_ge1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
  linarith

lemma zetaN_pow_inj {N : ℕ} : Function.Injective (fun k : Fin N => (zetaN N) ^ (k : ℕ)) := by
  intro a b hab
  dsimp only at hab
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hpos : 0 < (b : ℕ) - (a : ℕ) := Nat.sub_pos_of_lt hlt
    have hltN : (b : ℕ) - (a : ℕ) < N := lt_of_le_of_lt (Nat.sub_le _ _) b.isLt
    have hne1 := zetaN_pow_ne_one hpos hltN
    have hpow : (zetaN N) ^ (a : ℕ) * (zetaN N) ^ ((b : ℕ) - (a : ℕ)) = (zetaN N) ^ (a : ℕ) * 1 := by
      rw [← pow_add, Nat.add_sub_of_le hlt.le, ← hab, mul_one]
    have hne0 : (zetaN N) ^ (a : ℕ) ≠ 0 := by rw [zetaN_pow]; exact Complex.exp_ne_zero _
    exact hne1 (mul_left_cancel₀ hne0 hpow)
  · have hpos : 0 < (a : ℕ) - (b : ℕ) := Nat.sub_pos_of_lt hgt
    have hltN : (a : ℕ) - (b : ℕ) < N := lt_of_le_of_lt (Nat.sub_le _ _) a.isLt
    have hne1 := zetaN_pow_ne_one hpos hltN
    have hpow : (zetaN N) ^ (b : ℕ) * (zetaN N) ^ ((a : ℕ) - (b : ℕ)) = (zetaN N) ^ (b : ℕ) * 1 := by
      rw [← pow_add, Nat.add_sub_of_le hgt.le, hab, mul_one]
    have hne0 : (zetaN N) ^ (b : ℕ) ≠ 0 := by rw [zetaN_pow]; exact Complex.exp_ne_zero _
    exact hne1 (mul_left_cancel₀ hne0 hpow)

lemma star_zetaN_pow_mul (N k : ℕ) :
    starRingEnd ℂ ((zetaN N) ^ k) * (zetaN N) ^ k = 1 := by
  rw [zetaN_pow]
  have harg : 2 * ↑Real.pi * (k : ℂ) * Complex.I / (N : ℂ) =
      ((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [← Complex.exp_add]
  simp

lemma star_zetaN_pow_eq_inv (N k : ℕ) :
    starRingEnd ℂ ((zetaN N) ^ k) = ((zetaN N) ^ k)⁻¹ := by
  have h1 := star_zetaN_pow_mul N k
  exact eq_inv_of_mul_eq_one_left h1

lemma monic_eq_prod_linear_of_roots {N : ℕ} (P : Polynomial ℂ) (z : Fin N → ℂ)
    (hmonic : P.Monic) (hdeg : P.natDegree = N)
    (hinj : Function.Injective z) (hroot : ∀ i : Fin N, P.eval (z i) = 0) :
    P = genPoly z := by
  have hdvd : ∀ (s : Finset (Fin N)), (∏ i ∈ s, (Polynomial.X - Polynomial.C (z i))) ∣ P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hcop : IsCoprime (Polynomial.X - Polynomial.C (z a))
          (∏ i ∈ s, (Polynomial.X - Polynomial.C (z i))) := by
        apply IsCoprime.prod_right; intro i hi
        have hne : z a ≠ z i := fun h => ha (hinj h ▸ hi)
        refine ⟨Polynomial.C ((z i - z a)⁻¹), Polynomial.C (-(z i - z a)⁻¹), ?_⟩
        have hsub : z i - z a ≠ 0 := sub_ne_zero.mpr hne.symm
        have hlin : Polynomial.C ((z i - z a)⁻¹) * (Polynomial.X - Polynomial.C (z a)) +
            Polynomial.C (-(z i - z a)⁻¹) * (Polynomial.X - Polynomial.C (z i)) =
            Polynomial.C ((z i - z a)⁻¹ * (z i - z a)) := by
          simp only [map_mul, map_sub, map_neg]; ring
        rw [hlin, inv_mul_cancel₀ hsub, map_one]
      have ha_dvd : (Polynomial.X - Polynomial.C (z a)) ∣ P :=
        Polynomial.dvd_iff_isRoot.mpr (hroot a)
      exact hcop.mul_dvd ha_dvd ih
  have hgen_dvd : genPoly z ∣ P := hdvd Finset.univ
  have hgen_monic : (genPoly z).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (z i))
  have hgen_deg : (genPoly z).natDegree = N := by
    unfold genPoly
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (z i))]
    simp [Polynomial.natDegree_X_sub_C]
  rcases hgen_dvd with ⟨Q, hQ⟩
  have hQ_ne : Q ≠ 0 := fun h => by rw [h, mul_zero] at hQ; exact hmonic.ne_zero hQ
  have hQ_deg : Q.natDegree = 0 := by
    have h1 : P.natDegree = (genPoly z).natDegree + Q.natDegree := by
      rw [hQ, Polynomial.natDegree_mul hgen_monic.ne_zero hQ_ne]
    omega
  have hQ_eq : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg
  have hQ_lc : Q.leadingCoeff = 1 := by
    have hlc : P.leadingCoeff = (genPoly z).leadingCoeff * Q.leadingCoeff := by
      rw [hQ, Polynomial.leadingCoeff_mul]
    rw [hmonic.leadingCoeff, hgen_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hQ_one : Q = 1 := by
    rw [hQ_eq, Polynomial.leadingCoeff_C] at hQ_lc
    rw [hQ_eq, hQ_lc, map_one]
  rw [hQ, hQ_one, mul_one]

/-- Regular $N$-gon complex positions at equilibrium radius $R = \sqrt{(N-1)/2}$. -/
noncomputable def regPolyZ (N : ℕ) (k : Fin N) : ℂ :=
  (Real.sqrt (((N : ℝ) - 1) / 2) : ℂ) * (zetaN N) ^ (k : ℕ)

/-- Exact generating polynomial of the regular $N$-gon: $p(z) = z^N - R^N$. -/
lemma genPoly_regPolyZ {N : ℕ} (hN : 2 ≤ N) :
    genPoly (regPolyZ N) =
      Polynomial.X ^ N - Polynomial.C ((Real.sqrt (((N : ℝ) - 1) / 2) : ℂ) ^ N) := by
  let R : ℂ := (Real.sqrt (((N : ℝ) - 1) / 2) : ℂ)
  have hR_pos : 0 < Real.sqrt (((N : ℝ) - 1) / 2) := by
    apply Real.sqrt_pos.mpr
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hR_ne : R ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hinj : Function.Injective (regPolyZ N) := by
    intro a b hab
    exact zetaN_pow_inj (mul_left_cancel₀ hR_ne hab)
  have hP_monic : (Polynomial.X ^ N - Polynomial.C (R ^ N)).Monic :=
    Polynomial.monic_X_pow_sub_C _ (by omega)
  have hP_deg : (Polynomial.X ^ N - Polynomial.C (R ^ N)).natDegree = N :=
    Polynomial.natDegree_X_pow_sub_C (a := R ^ N)
  refine (monic_eq_prod_linear_of_roots _ _ hP_monic hP_deg hinj ?_).symm
  intro i
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    regPolyZ, mul_pow, ← pow_mul]
  rw [mul_comm (i : ℕ) N, pow_mul, zetaN_pow_N (by omega), one_pow, mul_one, sub_self]

/-- Exact all-$N$ theorem: the regular $N$-gon at radius $R = \sqrt{(N-1)/2}$ is a relative
equilibrium of $N$ identical planar point vortices for every $N \ge 2$. -/
theorem regularPolygon_isComplexVortexRE {N : ℕ} (hN : 2 ≤ N) :
    IsComplexVortexRE (fun _ => 1) 1 (regPolyZ N) := by
  let R : ℝ := Real.sqrt (((N : ℝ) - 1) / 2)
  have hR2 : R ^ 2 = ((N : ℝ) - 1) / 2 := Real.sq_sqrt (by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith)
  have hinj : ∀ i j : Fin N, i ≠ j → regPolyZ N i ≠ regPolyZ N j := by
    intro i j hij heq
    exact hij (zetaN_pow_inj (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR_pos.ne') heq))
  rw [identical_complexVortexRE_iff_genPoly (regPolyZ N) hinj]
  intro i
  rw [genPoly_regPolyZ hN]
  have hd1 : Polynomial.derivative (Polynomial.X ^ N - Polynomial.C ((R : ℂ) ^ N)) =
      Polynomial.C (N : ℂ) * Polynomial.X ^ (N - 1) := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
  have hd2 : Polynomial.derivative (Polynomial.derivative (Polynomial.X ^ N - Polynomial.C ((R : ℂ) ^ N))) =
      Polynomial.C (N : ℂ) * (Polynomial.C ((N - 1 : ℕ) : ℂ) * Polynomial.X ^ (N - 2)) := by
    rw [hd1, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow]
    have : N - 1 - 1 = N - 2 := by omega
    rw [this]
  change Polynomial.eval (regPolyZ N i)
      (Polynomial.derivative (Polynomial.derivative (Polynomial.X ^ N - Polynomial.C ((R : ℂ) ^ N)))) =
    2 * starRingEnd ℂ (regPolyZ N i) *
      Polynomial.eval (regPolyZ N i)
        (Polynomial.derivative (Polynomial.X ^ N - Polynomial.C ((R : ℂ) ^ N)))
  rw [hd2, hd1]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hprod_z : starRingEnd ℂ (regPolyZ N i) * regPolyZ N i = (((N : ℂ) - 1) / 2) := by
    unfold regPolyZ
    rw [map_mul, Complex.conj_ofReal]
    calc (R : ℂ) * starRingEnd ℂ ((zetaN N) ^ (i : ℕ)) * ((R : ℂ) * (zetaN N) ^ (i : ℕ))
        = ((R ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ ((zetaN N) ^ (i : ℕ)) * (zetaN N) ^ (i : ℕ)) := by
          push_cast; ring
      _ = (((N : ℝ) - 1) / 2 : ℝ) * 1 := by rw [hR2, star_zetaN_pow_mul]
      _ = ((N : ℂ) - 1) / 2 := by push_cast; ring
  have hpow : (regPolyZ N i) ^ (N - 1) = regPolyZ N i * (regPolyZ N i) ^ (N - 2) := by
    have h1 : N - 1 = (N - 2) + 1 := by omega
    rw [h1, pow_succ]; ring
  have hN1 : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
    have : 1 ≤ N := by omega
    rw [Nat.cast_sub this, Nat.cast_one]
  rw [hpow, hN1]
  calc (N : ℂ) * (((N : ℂ) - 1) * (regPolyZ N i) ^ (N - 2))
      = 2 * (((N : ℂ) - 1) / 2) * ((N : ℂ) * (regPolyZ N i) ^ (N - 2)) := by ring
    _ = 2 * (starRingEnd ℂ (regPolyZ N i) * regPolyZ N i) *
          ((N : ℂ) * (regPolyZ N i) ^ (N - 2)) := by rw [hprod_z]
    _ = 2 * starRingEnd ℂ (regPolyZ N i) * ((N : ℂ) * (regPolyZ N i * (regPolyZ N i) ^ (N - 2))) := by
          ring

/-- Real Cartesian corollary: the regular $N$-gon satisfies `IsIdenticalVortexRE` for all $N \ge 2$. -/
theorem regularPolygon_isRealVortexRE {N : ℕ} (hN : 2 ≤ N) :
    IsIdenticalVortexRE (fun k => (regPolyZ N k).re) (fun k => (regPolyZ N k).im) := by
  unfold IsIdenticalVortexRE
  rw [isRealVortexRE_iff_isComplexVortexRE]
  convert regularPolygon_isComplexVortexRE hN using 1

/-- Centered $M$-gon ($N = M + 1$) complex positions: vortex `0` at origin, vortices `1..M` on
radius $R = \sqrt{(M+1)/2}$. -/
noncomputable def centeredPolyZ (M : ℕ) (k : Fin (M + 1)) : ℂ :=
  if _h : (k : ℕ) = 0 then 0
  else (Real.sqrt (((M : ℝ) + 1) / 2) : ℂ) * (zetaN M) ^ ((k : ℕ) - 1)

lemma genPoly_centeredPolyZ {M : ℕ} (hM : 2 ≤ M) :
    genPoly (centeredPolyZ M) =
      Polynomial.X ^ (M + 1) -
        Polynomial.C ((Real.sqrt (((M : ℝ) + 1) / 2) : ℂ) ^ M) * Polynomial.X := by
  let R : ℂ := (Real.sqrt (((M : ℝ) + 1) / 2) : ℂ)
  have hR_pos : 0 < Real.sqrt (((M : ℝ) + 1) / 2) := by
    apply Real.sqrt_pos.mpr; positivity
  have hR_ne : R ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hinj : Function.Injective (centeredPolyZ M) := by
    intro a b hab
    by_cases ha : (a : ℕ) = 0
    · by_cases hb : (b : ℕ) = 0
      · exact Fin.ext (ha.trans hb.symm)
      · exfalso
        simp only [centeredPolyZ, ha, hb, ↓reduceDIte] at hab
        have hne0 : R * (zetaN M) ^ ((b : ℕ) - 1) ≠ 0 :=
          mul_ne_zero hR_ne (by rw [zetaN_pow]; exact Complex.exp_ne_zero _)
        exact hne0 hab.symm
    · by_cases hb : (b : ℕ) = 0
      · exfalso
        simp only [centeredPolyZ, ha, hb, ↓reduceDIte] at hab
        have hne0 : R * (zetaN M) ^ ((a : ℕ) - 1) ≠ 0 :=
          mul_ne_zero hR_ne (by rw [zetaN_pow]; exact Complex.exp_ne_zero _)
        exact hne0 hab
      · simp only [centeredPolyZ, ha, hb, ↓reduceDIte] at hab
        have hfa : (a : ℕ) - 1 < M := by omega
        have hfb : (b : ℕ) - 1 < M := by omega
        have hfin : (⟨(a : ℕ) - 1, hfa⟩ : Fin M) = ⟨(b : ℕ) - 1, hfb⟩ :=
          zetaN_pow_inj (mul_left_cancel₀ hR_ne hab)
        have hval := congrArg Fin.val hfin
        dsimp at hval
        exact Fin.ext (by omega)
  let P : Polynomial ℂ := Polynomial.X ^ (M + 1) - Polynomial.C (R ^ M) * Polynomial.X
  have hdeg_lt : (Polynomial.C (R ^ M) * Polynomial.X).natDegree <
      (Polynomial.X ^ (M + 1) : Polynomial ℂ).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    calc (Polynomial.C (R ^ M) * Polynomial.X).natDegree
        ≤ (Polynomial.C (R ^ M)).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
      _ = 0 + 1 := by simp
      _ < M + 1 := by omega
  have hdeg_lt' : (Polynomial.C (R ^ M) * Polynomial.X).degree <
      (Polynomial.X ^ (M + 1) : Polynomial ℂ).degree :=
    Polynomial.degree_lt_degree hdeg_lt
  have hP_monic : P.Monic := (Polynomial.monic_X_pow (M + 1)).sub_of_left hdeg_lt'
  have hP_deg : P.natDegree = M + 1 := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg_lt, Polynomial.natDegree_X_pow]
  refine (monic_eq_prod_linear_of_roots P _ hP_monic hP_deg hinj ?_).symm
  intro i
  dsimp only [P]
  by_cases hi : (i : ℕ) = 0
  · simp [centeredPolyZ, hi]
  · simp only [centeredPolyZ, hi, ↓reduceDIte, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hpow : (R * (zetaN M) ^ ((i : ℕ) - 1)) ^ (M + 1) =
        (R * (zetaN M) ^ ((i : ℕ) - 1)) ^ M * (R * (zetaN M) ^ ((i : ℕ) - 1)) := by
      rw [pow_succ]
    rw [hpow, mul_pow, ← pow_mul, mul_comm ((i : ℕ) - 1) M, pow_mul,
      zetaN_pow_N (by omega), one_pow, mul_one, sub_self]

/-- Exact all-$N$ theorem: the centered $M$-gon ($N = M + 1 \ge 3$) is a relative equilibrium
of $M + 1$ identical planar point vortices for every $M \ge 2$. -/
theorem centeredPolygon_isComplexVortexRE {M : ℕ} (hM : 2 ≤ M) :
    IsComplexVortexRE (fun _ => 1) 1 (centeredPolyZ M) := by
  let R : ℝ := Real.sqrt (((M : ℝ) + 1) / 2)
  have hR2 : R ^ 2 = ((M : ℝ) + 1) / 2 := Real.sq_sqrt (by positivity)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hinj : ∀ i j : Fin (M + 1), i ≠ j → centeredPolyZ M i ≠ centeredPolyZ M j := by
    intro i j hij heq
    apply hij
    by_cases hi : (i : ℕ) = 0
    · by_cases hj : (j : ℕ) = 0
      · exact Fin.ext (hi.trans hj.symm)
      · simp only [centeredPolyZ, hi, hj, ↓reduceDIte] at heq
        exact absurd heq.symm (mul_ne_zero hR_ne (by rw [zetaN_pow]; exact Complex.exp_ne_zero _))
    · by_cases hj : (j : ℕ) = 0
      · simp only [centeredPolyZ, hi, hj, ↓reduceDIte] at heq
        exact absurd heq (mul_ne_zero hR_ne (by rw [zetaN_pow]; exact Complex.exp_ne_zero _))
      · simp only [centeredPolyZ, hi, hj, ↓reduceDIte] at heq
        have hfin : (⟨(i : ℕ) - 1, by omega⟩ : Fin M) = ⟨(j : ℕ) - 1, by omega⟩ :=
          zetaN_pow_inj (mul_left_cancel₀ hR_ne heq)
        have hval := congrArg Fin.val hfin; dsimp at hval
        exact Fin.ext (by omega)
  rw [identical_complexVortexRE_iff_genPoly (centeredPolyZ M) hinj]
  intro i
  rw [genPoly_centeredPolyZ hM]
  have hd1 : Polynomial.derivative
      (Polynomial.X ^ (M + 1) - Polynomial.C ((R : ℂ) ^ M) * Polynomial.X) =
      Polynomial.C ((M + 1 : ℕ) : ℂ) * Polynomial.X ^ M - Polynomial.C ((R : ℂ) ^ M) := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_mul,
      Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X, mul_one,
      Nat.add_sub_cancel]
  have hd2 : Polynomial.derivative (Polynomial.derivative
      (Polynomial.X ^ (M + 1) - Polynomial.C ((R : ℂ) ^ M) * Polynomial.X)) =
      Polynomial.C ((M + 1 : ℕ) : ℂ) * (Polynomial.C (M : ℂ) * Polynomial.X ^ (M - 1)) := by
    rw [hd1, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero]
  change Polynomial.eval (centeredPolyZ M i)
      (Polynomial.derivative (Polynomial.derivative
        (Polynomial.X ^ (M + 1) - Polynomial.C ((R : ℂ) ^ M) * Polynomial.X))) =
    2 * starRingEnd ℂ (centeredPolyZ M i) *
      Polynomial.eval (centeredPolyZ M i)
        (Polynomial.derivative
          (Polynomial.X ^ (M + 1) - Polynomial.C ((R : ℂ) ^ M) * Polynomial.X))
  rw [hd2, hd1]
  by_cases hi : (i : ℕ) = 0
  · simp only [centeredPolyZ, hi, ↓reduceDIte, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_zero, mul_zero, zero_mul]
    rw [zero_pow (by omega : M - 1 ≠ 0)]; ring
  · simp only [centeredPolyZ, hi, ↓reduceDIte, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    set z := (R : ℂ) * (zetaN M) ^ ((i : ℕ) - 1)
    have hzM : z ^ M = (R : ℂ) ^ M := by
      dsimp only [z]
      rw [mul_pow, ← pow_mul, mul_comm ((i : ℕ) - 1) M, pow_mul,
        zetaN_pow_N (by omega), one_pow, mul_one]
    have hprod_z : starRingEnd ℂ z * z = (((M : ℂ) + 1) / 2) := by
      dsimp only [z]
      rw [map_mul, Complex.conj_ofReal]
      calc (R : ℂ) * starRingEnd ℂ ((zetaN M) ^ ((i : ℕ) - 1)) * ((R : ℂ) * (zetaN M) ^ ((i : ℕ) - 1))
          = ((R ^ 2 : ℝ) : ℂ) *
              (starRingEnd ℂ ((zetaN M) ^ ((i : ℕ) - 1)) * (zetaN M) ^ ((i : ℕ) - 1)) := by
            push_cast; ring
        _ = (((M : ℝ) + 1) / 2 : ℝ) * 1 := by rw [hR2, star_zetaN_pow_mul]
        _ = ((M : ℂ) + 1) / 2 := by push_cast; ring
    have hz_pow : z ^ M = z * z ^ (M - 1) := by
      have h1 : M = (M - 1) + 1 := by omega
      nth_rw 1 [h1]; rw [pow_succ]; ring
    rw [hzM, Nat.cast_add, Nat.cast_one]
    have hdiff : ((M : ℂ) + 1) * (R : ℂ) ^ M - (R : ℂ) ^ M = (M : ℂ) * z ^ M := by
      rw [hzM]; ring
    rw [hdiff, hz_pow]
    calc ((M : ℂ) + 1) * ((M : ℂ) * z ^ (M - 1))
        = 2 * (((M : ℂ) + 1) / 2) * ((M : ℂ) * z ^ (M - 1)) := by ring
      _ = 2 * (starRingEnd ℂ z * z) * ((M : ℂ) * z ^ (M - 1)) := by rw [hprod_z]
      _ = 2 * starRingEnd ℂ z * ((M : ℂ) * (z * z ^ (M - 1))) := by ring

/-- Real Cartesian corollary: the centered $M$-gon satisfies `IsIdenticalVortexRE` for all $M \ge 2$. -/
theorem centeredPolygon_isRealVortexRE {M : ℕ} (hM : 2 ≤ M) :
    IsIdenticalVortexRE (fun k => (centeredPolyZ M k).re) (fun k => (centeredPolyZ M k).im) := by
  unfold IsIdenticalVortexRE
  rw [isRealVortexRE_iff_isComplexVortexRE]
  convert centeredPolygon_isComplexVortexRE hM using 1

/-! ### Universal Fourier-Mode Identity & Exact Kelvin–Thomson Degeneracies ($N = 7$ and $N = 10$) -/

lemma sum_zetaN_pow_eq_zero {N r : ℕ} (hr0 : 0 < r) (hrN : r < N) :
    ∑ j ∈ Finset.range N, (zetaN N) ^ (r * j) = 0 := by
  have hne : (zetaN N) ^ r ≠ 1 := zetaN_pow_ne_one hr0 hrN
  have h1 : ((zetaN N) ^ r - 1) * (∑ j ∈ Finset.range N, ((zetaN N) ^ r) ^ j) =
      ((zetaN N) ^ r) ^ N - 1 := by
    rw [mul_comm]; exact geom_sum_mul ((zetaN N) ^ r) N
  have hpow : ((zetaN N) ^ r) ^ N = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, zetaN_pow_N (by omega), one_pow]
  rw [hpow, sub_self] at h1
  have hsum := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hne)
  convert hsum using 2 with j _
  rw [← pow_mul]

/-- Universal exact Fourier-mode second-order root-of-unity sum:
$\sum_{j=1}^{N-1} \frac{1 - \zeta^{pj}}{(1 - \zeta^j)^2} = \frac{(p - 2)(p - N)}{2}$
for all $N \ge 2$ and $1 \le p \le N$. -/
theorem unit_root_second_order_sum {N : ℕ} (hN : 2 ≤ N) :
    ∀ p : ℕ, 1 ≤ p → p ≤ N →
      ∑ j ∈ Finset.Ico 1 N, (1 - (zetaN N) ^ (p * j)) / (1 - (zetaN N) ^ j) ^ 2 =
        (((p : ℂ) - 2) * ((p : ℂ) - (N : ℂ))) / 2 := by
  let S : ℕ → ℂ := fun p =>
    ∑ j ∈ Finset.Ico 1 N, (1 - (zetaN N) ^ (p * j)) / (1 - (zetaN N) ^ j) ^ 2
  have hne1 : ∀ j ∈ Finset.Ico 1 N, 1 - (zetaN N) ^ j ≠ 0 := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact sub_ne_zero.mpr (zetaN_pow_ne_one hj.1 hj.2).symm
  -- Base case p = 1: pairing j <-> N - j
  have hS1 : S 1 = ((N : ℂ) - 1) / 2 := by
    have h2 : S 1 + S 1 = (N : ℂ) - 1 := by
      have hsimp : S 1 = ∑ j ∈ Finset.Ico 1 N, (1 : ℂ) / (1 - (zetaN N) ^ j) := by
        dsimp only [S]
        apply Finset.sum_congr rfl; intro j hj
        have hd := hne1 j hj; rw [one_mul]; field_simp [hd]
      have hrev : S 1 = ∑ j ∈ Finset.Ico 1 N, (1 : ℂ) / (1 - (zetaN N) ^ (N - j)) := by
        rw [hsimp]
        refine Finset.sum_bij (fun j _ => N - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
        · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
        · intro b hb; rw [Finset.mem_Ico] at hb
          exact ⟨N - b, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          rw [Finset.mem_Ico] at hj
          rw [Nat.sub_sub_self hj.2.le]
      calc S 1 + S 1
          = (∑ j ∈ Finset.Ico 1 N, (1 : ℂ) / (1 - (zetaN N) ^ j)) +
            (∑ j ∈ Finset.Ico 1 N, (1 : ℂ) / (1 - (zetaN N) ^ (N - j))) := by
              conv_lhs => rw [hsimp]; arg 2; rw [← hsimp, hrev]
        _ = ∑ j ∈ Finset.Ico 1 N,
              ((1 : ℂ) / (1 - (zetaN N) ^ j) + (1 : ℂ) / (1 - (zetaN N) ^ (N - j))) := by
              rw [← Finset.sum_add_distrib]
        _ = ∑ _j ∈ Finset.Ico 1 N, (1 : ℂ) := by
              apply Finset.sum_congr rfl; intro j hj
              have hd1 := hne1 j hj
              have hj' : N - j ∈ Finset.Ico 1 N := by rw [Finset.mem_Ico] at hj ⊢; omega
              have hd2 := hne1 (N - j) hj'
              have hmul : (zetaN N) ^ j * (zetaN N) ^ (N - j) = 1 := by
                rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Ico.mp hj).2.le, zetaN_pow_N (by omega)]
              field_simp [hd1, hd2]
              linear_combination -hmul
        _ = (N : ℂ) - 1 := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
                Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    linear_combination h2 / 2
  -- Base case p = 2: pairing j <-> N - j gives 0
  have hS2 : S 2 = 0 := by
    have h2 : S 2 + S 2 = 0 := by
      have hsimp : S 2 = ∑ j ∈ Finset.Ico 1 N, (1 + (zetaN N) ^ j) / (1 - (zetaN N) ^ j) := by
        dsimp only [S]
        apply Finset.sum_congr rfl; intro j hj
        have hd := hne1 j hj
        have hsq : (zetaN N) ^ (2 * j) = ((zetaN N) ^ j) ^ 2 := by rw [← pow_mul, mul_comm]
        rw [hsq]; field_simp [hd]; ring
      have hrev : S 2 = ∑ j ∈ Finset.Ico 1 N, (1 + (zetaN N) ^ (N - j)) / (1 - (zetaN N) ^ (N - j)) := by
        rw [hsimp]
        refine Finset.sum_bij (fun j _ => N - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
        · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
        · intro b hb; rw [Finset.mem_Ico] at hb
          exact ⟨N - b, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          rw [Finset.mem_Ico] at hj
          rw [Nat.sub_sub_self hj.2.le]
      calc S 2 + S 2
          = (∑ j ∈ Finset.Ico 1 N, (1 + (zetaN N) ^ j) / (1 - (zetaN N) ^ j)) +
            (∑ j ∈ Finset.Ico 1 N, (1 + (zetaN N) ^ (N - j)) / (1 - (zetaN N) ^ (N - j))) := by
              conv_lhs => rw [hsimp]; arg 2; rw [← hsimp, hrev]
        _ = ∑ j ∈ Finset.Ico 1 N,
              ((1 + (zetaN N) ^ j) / (1 - (zetaN N) ^ j) +
               (1 + (zetaN N) ^ (N - j)) / (1 - (zetaN N) ^ (N - j))) := by
              rw [← Finset.sum_add_distrib]
        _ = 0 := by
              apply Finset.sum_eq_zero; intro j hj
              have hd1 := hne1 j hj
              have hj' : N - j ∈ Finset.Ico 1 N := by rw [Finset.mem_Ico] at hj ⊢; omega
              have hd2 := hne1 (N - j) hj'
              have hmul : (zetaN N) ^ j * (zetaN N) ^ (N - j) = 1 := by
                rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Ico.mp hj).2.le, zetaN_pow_N (by omega)]
              field_simp [hd1, hd2]
              linear_combination -2 * hmul
    linear_combination h2 / 2
  -- Second-difference recurrence: S(p+1) - 2 S(p) + S(p-1) = 1 for 2 <= p <= N - 1
  have hrec : ∀ p : ℕ, 2 ≤ p → p < N → S (p + 1) - 2 * S p + S (p - 1) = 1 := by
    intro p hp2 hpN
    have hsub : S (p + 1) - 2 * S p + S (p - 1) =
        ∑ j ∈ Finset.Ico 1 N, -((zetaN N) ^ ((p - 1) * j)) := by
      dsimp only [S]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j hj
      have hd := hne1 j hj
      have h1 : (zetaN N) ^ (p * j) = (zetaN N) ^ ((p - 1) * j) * (zetaN N) ^ j := by
        rw [← pow_add]; congr 1
        have : p = (p - 1) + 1 := by omega
        nth_rw 1 [this]; ring
      have h2 : (zetaN N) ^ ((p + 1) * j) = (zetaN N) ^ ((p - 1) * j) * ((zetaN N) ^ j) ^ 2 := by
        rw [← pow_mul, ← pow_add]; congr 1
        have : p + 1 = (p - 1) + 2 := by omega
        nth_rw 1 [this]; ring
      rw [h1, h2]
      field_simp [hd]; ring
    rw [hsub, Finset.sum_neg_distrib]
    have hfull := sum_zetaN_pow_eq_zero (N := N) (r := p - 1) (by omega) (by omega)
    have hsplit : ∑ j ∈ Finset.range N, (zetaN N) ^ ((p - 1) * j) =
        (zetaN N) ^ ((p - 1) * 0) + ∑ j ∈ Finset.Ico 1 N, (zetaN N) ^ ((p - 1) * j) := by
      have h0 : Finset.range N = insert 0 (Finset.Ico 1 N) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h0, Finset.sum_insert (by simp)]
    rw [hsplit, mul_zero, pow_zero] at hfull
    linear_combination -hfull
  -- Strong induction on p
  intro p hp1 hpN
  change S p = (((p : ℂ) - 2) * ((p : ℂ) - (N : ℂ))) / 2
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    rcases (show p = 1 ∨ p = 2 ∨ 3 ≤ p by omega) with rfl | rfl | hp3
    · rw [hS1]; push_cast; ring
    · rw [hS2]; push_cast; ring
    · have hprev1 := ih (p - 1) (by omega) (by omega) (by omega)
      have hprev2 := ih (p - 2) (by omega) (by omega) (by omega)
      have hstep := hrec (p - 1) (by omega) (by omega)
      have h1 : (p - 1) + 1 = p := by omega
      have h2 : (p - 1) - 1 = p - 2 := by omega
      rw [h1, h2] at hstep
      have hc1 : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hc2 : ((p - 2 : ℕ) : ℂ) = (p : ℂ) - 2 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hc1] at hprev1
      rw [hc2] at hprev2
      linear_combination hstep + 2 * hprev1 - hprev2

/-- Complex linearized planar $N$-vortex equilibrium operator at configuration $z$:
$L_z(\delta z)_i = -\sum_{j \ne i} \frac{\delta z_i - \delta z_j}{(z_i - z_j)^2} - \overline{\delta z_i}$. -/
noncomputable def linearizedVortexOp {N : ℕ} (z δz : Fin N → ℂ) (i : Fin N) : ℂ :=
  -(∑ j ∈ Finset.univ.erase i, (δz i - δz j) / (z i - z j) ^ 2) - starRingEnd ℂ (δz i)

/-- Fourier-mode evaluation of the second-order sum on the $N$-th roots of unity:
$\sum_{j \ne k} \frac{\zeta^{pk} - \zeta^{pj}}{(\zeta^k - \zeta^j)^2} = \frac{(p-2)(p-N)}{2} \zeta^{(p-2)k}$. -/
lemma unit_root_mode_sum {N p : ℕ} (hN : 2 ≤ N) (hp2 : 2 ≤ p) (hpN : p ≤ N) (k : Fin N) :
    ∑ j ∈ Finset.univ.erase k,
      ((zetaN N) ^ (p * (k : ℕ)) - (zetaN N) ^ (p * (j : ℕ))) /
        ((zetaN N) ^ (k : ℕ) - (zetaN N) ^ (j : ℕ)) ^ 2 =
      ((((p : ℂ) - 2) * ((p : ℂ) - (N : ℂ))) / 2) * (zetaN N) ^ ((p - 2) * (k : ℕ)) := by
  have hshift :
      ∑ j ∈ Finset.univ.erase k,
        ((zetaN N) ^ (p * (k : ℕ)) - (zetaN N) ^ (p * (j : ℕ))) /
          ((zetaN N) ^ (k : ℕ) - (zetaN N) ^ (j : ℕ)) ^ 2 =
      (zetaN N) ^ ((p - 2) * (k : ℕ)) *
        ∑ m ∈ Finset.Ico 1 N, (1 - (zetaN N) ^ (p * m)) / (1 - (zetaN N) ^ m) ^ 2 := by
    rw [Finset.mul_sum]
    let shiftIdx : Fin N → ℕ := fun j =>
      if (k : ℕ) ≤ (j : ℕ) then (j : ℕ) - (k : ℕ) else (j : ℕ) + N - (k : ℕ)
    refine Finset.sum_bij (fun j _ => shiftIdx j) ?_ ?_ ?_ ?_
    · intro j hj
      have hne : (j : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj)
      have hj' := j.isLt; have hk' := k.isLt
      rw [Finset.mem_Ico]; dsimp only [shiftIdx]
      split_ifs <;> omega
    · intro a _ b _ hab
      have ha' := a.isLt; have hb' := b.isLt; have hk' := k.isLt
      dsimp only [shiftIdx] at hab
      split_ifs at hab <;> exact Fin.ext (by omega)
    · intro m hm
      rw [Finset.mem_Ico] at hm
      have hk' := k.isLt
      let jval := if (k : ℕ) + m < N then (k : ℕ) + m else (k : ℕ) + m - N
      have hjlt : jval < N := by dsimp only [jval]; split_ifs <;> omega
      refine ⟨⟨jval, hjlt⟩, ?_, ?_⟩
      · rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro heq
        have hv : jval = (k : ℕ) := congrArg Fin.val heq
        dsimp only [jval] at hv
        split_ifs at hv <;> omega
      · dsimp only [shiftIdx, jval]
        split_ifs <;> omega
    · intro j hj
      set m := shiftIdx j
      have hzm : (zetaN N) ^ (k : ℕ) * (zetaN N) ^ m = (zetaN N) ^ (j : ℕ) := by
        rw [← pow_add]
        have hj' := j.isLt; have hk' := k.isLt
        dsimp only [m, shiftIdx]
        split_ifs with hle
        · rw [Nat.add_sub_of_le hle]
        · have hsum : (k : ℕ) + ((j : ℕ) + N - (k : ℕ)) = (j : ℕ) + N := by omega
          rw [hsum, pow_add, zetaN_pow_N (by omega), mul_one]
      have hzpm : (zetaN N) ^ (p * (k : ℕ)) * (zetaN N) ^ (p * m) = (zetaN N) ^ (p * (j : ℕ)) := by
        have h1 : ((zetaN N) ^ (k : ℕ) * (zetaN N) ^ m) ^ p = ((zetaN N) ^ (j : ℕ)) ^ p :=
          congrArg (· ^ p) hzm
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h1
        simpa [mul_comm] using h1
      have hpow_split : (zetaN N) ^ (p * (k : ℕ)) =
          (zetaN N) ^ ((p - 2) * (k : ℕ)) * ((zetaN N) ^ (k : ℕ)) ^ 2 := by
        rw [← pow_mul, ← pow_add]; congr 1
        have : p = (p - 2) + 2 := by omega
        nth_rw 1 [this]; ring
      have hzk_ne : (zetaN N) ^ (k : ℕ) ≠ 0 := by rw [zetaN_pow]; exact Complex.exp_ne_zero _
      have hd_ne : 1 - (zetaN N) ^ m ≠ 0 := by
        intro h0
        have h1 : (zetaN N) ^ m = 1 := (sub_eq_zero.mp h0).symm
        rw [h1, mul_one] at hzm
        exact Finset.ne_of_mem_erase hj (zetaN_pow_inj hzm.symm)
      rw [← hzpm, ← hzm, hpow_split]
      have hd2 : ((zetaN N) ^ (k : ℕ) - (zetaN N) ^ (k : ℕ) * (zetaN N) ^ m) ^ 2 =
          ((zetaN N) ^ (k : ℕ)) ^ 2 * (1 - (zetaN N) ^ m) ^ 2 := by ring
      rw [hd2]
      field_simp [hzk_ne, hd_ne]
  rw [hshift, unit_root_second_order_sum hN p (by omega) hpN]
  ring

/-- **Exact Kelvin–Thomson Linear Degeneracy at $N = 7$ ($D_7$):**
The regular heptagon has an explicit nonzero, non-rotational kernel vector
$\delta z_k = \zeta_7^{4k} + \zeta_7^{5k}$ of the linearized vortex equilibrium operator. -/
theorem regularHeptagon_linearly_degenerate :
    ∃ δz : Fin 7 → ℂ,
      (∃ k : Fin 7, δz k ≠ 0) ∧
      (∀ t : ℝ, δz ≠ fun k => (t : ℂ) * Complex.I * regPolyZ 7 k) ∧
      (∀ k : Fin 7, linearizedVortexOp (regPolyZ 7) δz k = 0) := by
  let δz : Fin 7 → ℂ := fun k => (zetaN 7) ^ (4 * (k : ℕ)) + (zetaN 7) ^ (5 * (k : ℕ))
  refine ⟨δz, ?_, ?_, ?_⟩
  · refine ⟨0, ?_⟩
    simp [δz]
  · intro t ht
    have h0 := congrFun ht 0
    have hre := congrArg Complex.re h0
    simp [δz, regPolyZ] at hre
  · intro k
    unfold linearizedVortexOp
    have hR2 : ((Real.sqrt ((((7 : ℕ) : ℝ) - 1) / 2) : ℂ) ^ 2) = 3 := by
      have h1 : Real.sqrt ((((7 : ℕ) : ℝ) - 1) / 2) ^ 2 = 3 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact_mod_cast h1
    have hsplit :
        ∑ j ∈ Finset.univ.erase k, (δz k - δz j) / (regPolyZ 7 k - regPolyZ 7 j) ^ 2 =
        (1 / 3 : ℂ) *
          ((∑ j ∈ Finset.univ.erase k,
            ((zetaN 7) ^ (4 * (k : ℕ)) - (zetaN 7) ^ (4 * (j : ℕ))) /
              ((zetaN 7) ^ (k : ℕ) - (zetaN 7) ^ (j : ℕ)) ^ 2) +
           (∑ j ∈ Finset.univ.erase k,
            ((zetaN 7) ^ (5 * (k : ℕ)) - (zetaN 7) ^ (5 * (j : ℕ))) /
              ((zetaN 7) ^ (k : ℕ) - (zetaN 7) ^ (j : ℕ)) ^ 2)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      dsimp only [δz, regPolyZ]
      have hfac : ((Real.sqrt ((((7 : ℕ) : ℝ) - 1) / 2) : ℂ) * (zetaN 7) ^ (k : ℕ) -
          (Real.sqrt ((((7 : ℕ) : ℝ) - 1) / 2) : ℂ) * (zetaN 7) ^ (j : ℕ)) ^ 2 =
          3 * ((zetaN 7) ^ (k : ℕ) - (zetaN 7) ^ (j : ℕ)) ^ 2 := by
        rw [← mul_sub, mul_pow, hR2]
      rw [hfac]
      have hne_d : ((zetaN 7) ^ (k : ℕ) - (zetaN 7) ^ (j : ℕ)) ^ 2 ≠ 0 := by
        rename_i hj
        exact pow_ne_zero 2 (sub_ne_zero.mpr (fun heq => Finset.ne_of_mem_erase hj (zetaN_pow_inj heq.symm)))
      field_simp [hne_d]; ring
    rw [hsplit, unit_root_mode_sum (N := 7) (p := 4) (by omega) (by omega) (by omega) k,
      unit_root_mode_sum (N := 7) (p := 5) (by omega) (by omega) (by omega) k]
    have hconj4 : starRingEnd ℂ ((zetaN 7) ^ (4 * (k : ℕ))) = (zetaN 7) ^ (3 * (k : ℕ)) := by
      rw [star_zetaN_pow_eq_inv]
      have hmul : (zetaN 7) ^ (4 * (k : ℕ)) * (zetaN 7) ^ (3 * (k : ℕ)) = 1 := by
        rw [← pow_add, show 4 * (k : ℕ) + 3 * (k : ℕ) = 7 * (k : ℕ) by ring,
          pow_mul, zetaN_pow_N (by omega), one_pow]
      exact (eq_inv_of_mul_eq_one_right hmul).symm
    have hconj5 : starRingEnd ℂ ((zetaN 7) ^ (5 * (k : ℕ))) = (zetaN 7) ^ (2 * (k : ℕ)) := by
      rw [star_zetaN_pow_eq_inv]
      have hmul : (zetaN 7) ^ (5 * (k : ℕ)) * (zetaN 7) ^ (2 * (k : ℕ)) = 1 := by
        rw [← pow_add, show 5 * (k : ℕ) + 2 * (k : ℕ) = 7 * (k : ℕ) by ring,
          pow_mul, zetaN_pow_N (by omega), one_pow]
      exact (eq_inv_of_mul_eq_one_right hmul).symm
    dsimp only [δz]
    rw [map_add, hconj4, hconj5]
    norm_num; ring

/-- **Exact Centered-Nonagon Linear Degeneracy at $N = 10$ ($D_9$):**
The centered nonagon (`centeredPolyZ 9`) has an explicit nonzero, non-rotational kernel vector
$\delta z_0 = 0$, $\delta z_{k+1} = \zeta_9^{5k} + \zeta_9^{6k}$ of the linearized vortex
equilibrium operator. -/
theorem centeredNonagon_linearly_degenerate :
    ∃ δz : Fin 10 → ℂ,
      (∃ k : Fin 10, δz k ≠ 0) ∧
      (∀ t : ℝ, δz ≠ fun k => (t : ℂ) * Complex.I * centeredPolyZ 9 k) ∧
      (∀ k : Fin 10, linearizedVortexOp (centeredPolyZ 9) δz k = 0) := by
  let δz : Fin 10 → ℂ := fun k =>
    if (k : ℕ) = 0 then 0
    else (zetaN 9) ^ (5 * ((k : ℕ) - 1)) + (zetaN 9) ^ (6 * ((k : ℕ) - 1))
  have hR2 : ((Real.sqrt ((((9 : ℕ) : ℝ) + 1) / 2) : ℂ) ^ 2) = 5 := by
    have h1 : Real.sqrt ((((9 : ℕ) : ℝ) + 1) / 2) ^ 2 = 5 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    exact_mod_cast h1
  refine ⟨δz, ?_, ?_, ?_⟩
  · refine ⟨1, ?_⟩
    simp [δz]
  · intro t ht
    have h1 := congrFun ht 1
    have hre := congrArg Complex.re h1
    simp [δz, centeredPolyZ] at hre
  · intro k
    unfold linearizedVortexOp
    by_cases hk0 : (k : ℕ) = 0
    · have hk_eq : k = 0 := Fin.ext hk0
      subst hk_eq
      simp only [δz, Fin.val_zero, ↓reduceIte, map_zero, sub_zero, zero_sub]
      rw [neg_eq_zero]
      have hbij :
          ∑ j ∈ Finset.univ.erase (0 : Fin 10),
            (-(if (j : ℕ) = 0 then (0 : ℂ)
               else (zetaN 9) ^ (5 * ((j : ℕ) - 1)) + (zetaN 9) ^ (6 * ((j : ℕ) - 1)))) /
              (centeredPolyZ 9 0 - centeredPolyZ 9 j) ^ 2 =
          -(1 / 5 : ℂ) *
            ((∑ m ∈ Finset.range 9, (zetaN 9) ^ (3 * m)) +
             (∑ m ∈ Finset.range 9, (zetaN 9) ^ (4 * m))) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_bij (fun j _ => (j : ℕ) - 1) ?_ ?_ ?_ ?_
        · intro j hj
          have hne : (j : ℕ) ≠ 0 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj)
          rw [Finset.mem_range]; omega
        · intro a ha b hb hab
          have hna : (a : ℕ) ≠ 0 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase ha)
          have hnb : (b : ℕ) ≠ 0 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hb)
          exact Fin.ext (by omega)
        · intro m hm
          rw [Finset.mem_range] at hm
          refine ⟨⟨m + 1, by omega⟩, ?_, by simp⟩
          rw [Finset.mem_erase]
          exact ⟨by intro h; have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩
        · intro j hj
          have hne : (j : ℕ) ≠ 0 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj)
          set m := (j : ℕ) - 1
          simp only [hne, ↓reduceIte, centeredPolyZ, Fin.val_zero, ↓reduceDIte, zero_sub, neg_sq,
            mul_pow, hR2]
          have h5 : (zetaN 9) ^ (5 * m) = (zetaN 9) ^ (3 * m) * ((zetaN 9) ^ m) ^ 2 := by
            rw [← pow_mul, ← pow_add]; congr 1; ring
          have h6 : (zetaN 9) ^ (6 * m) = (zetaN 9) ^ (4 * m) * ((zetaN 9) ^ m) ^ 2 := by
            rw [← pow_mul, ← pow_add]; congr 1; ring
          have hne_z : (zetaN 9) ^ m ≠ 0 := by rw [zetaN_pow]; exact Complex.exp_ne_zero _
          have hm_def : (j : ℕ) - 1 = m := rfl
          rw [hm_def, h5, h6]; field_simp [hne_z]
      rw [hbij, sum_zetaN_pow_eq_zero (N := 9) (r := 3) (by omega) (by omega),
        sum_zetaN_pow_eq_zero (N := 9) (r := 4) (by omega) (by omega)]
      ring
    · have h0mem : (0 : Fin 10) ∈ Finset.univ.erase k :=
        Finset.mem_erase.mpr ⟨fun h => hk0 (congrArg Fin.val h.symm), Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ h0mem]
      set k' : Fin 9 := ⟨(k : ℕ) - 1, by omega⟩
      have hcenter : (δz k - δz 0) / (centeredPolyZ 9 k - centeredPolyZ 9 0) ^ 2 =
          (1 / 5 : ℂ) * ((zetaN 9) ^ (3 * (k' : ℕ)) + (zetaN 9) ^ (4 * (k' : ℕ))) := by
        simp only [δz, centeredPolyZ, hk0, Fin.val_zero, ↓reduceIte, ↓reduceDIte, sub_zero,
          mul_pow, hR2]
        have h5 : (zetaN 9) ^ (5 * (k' : ℕ)) = (zetaN 9) ^ (3 * (k' : ℕ)) * ((zetaN 9) ^ (k' : ℕ)) ^ 2 := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
        have h6 : (zetaN 9) ^ (6 * (k' : ℕ)) = (zetaN 9) ^ (4 * (k' : ℕ)) * ((zetaN 9) ^ (k' : ℕ)) ^ 2 := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
        have hne_z : (zetaN 9) ^ (k' : ℕ) ≠ 0 := by rw [zetaN_pow]; exact Complex.exp_ne_zero _
        have hkv : (k' : ℕ) = (k : ℕ) - 1 := rfl
        rw [← hkv, h5, h6]; field_simp [hne_z]
      have hring :
          ∑ j ∈ (Finset.univ.erase k).erase 0, (δz k - δz j) / (centeredPolyZ 9 k - centeredPolyZ 9 j) ^ 2 =
          (1 / 5 : ℂ) *
            ((∑ j ∈ Finset.univ.erase k',
              ((zetaN 9) ^ (5 * (k' : ℕ)) - (zetaN 9) ^ (5 * (j : ℕ))) /
                ((zetaN 9) ^ (k' : ℕ) - (zetaN 9) ^ (j : ℕ)) ^ 2) +
             (∑ j ∈ Finset.univ.erase k',
              ((zetaN 9) ^ (6 * (k' : ℕ)) - (zetaN 9) ^ (6 * (j : ℕ))) /
                ((zetaN 9) ^ (k' : ℕ) - (zetaN 9) ^ (j : ℕ)) ^ 2)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_bij (fun j hj =>
            ⟨(j : ℕ) - 1, by
              have := j.isLt
              have hne0 : (j : ℕ) ≠ 0 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj)
              omega⟩) ?_ ?_ ?_ ?_
        · intro j hj
          have hne0 : (j : ℕ) ≠ 0 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj)
          have hnek : (j : ℕ) ≠ (k : ℕ) :=
            Fin.val_ne_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))
          rw [Finset.mem_erase]
          exact ⟨fun heq => by have := congrArg Fin.val heq; dsimp [k'] at this; omega, Finset.mem_univ _⟩
        · intro a ha b hb hab
          have hna : (a : ℕ) ≠ 0 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase ha)
          have hnb : (b : ℕ) ≠ 0 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hb)
          have hv := congrArg Fin.val hab; dsimp at hv
          exact Fin.ext (by omega)
        · intro m hm
          have hnm : (m : ℕ) ≠ (k' : ℕ) := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hm)
          have hkv : (k' : ℕ) = (k : ℕ) - 1 := rfl
          refine ⟨⟨(m : ℕ) + 1, by omega⟩, ?_, ?_⟩
          · rw [Finset.mem_erase, Finset.mem_erase]
            refine ⟨by intro h; have := congrArg Fin.val h; simp at this,
              by intro h; have hv := congrArg Fin.val h; dsimp at hv; omega,
              Finset.mem_univ _⟩
          · ext; simp
        · intro j hj
          have hne0 : (j : ℕ) ≠ 0 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj)
          simp only [δz, centeredPolyZ, hk0, hne0, ↓reduceIte, ↓reduceDIte]
          have hfac : ((Real.sqrt ((((9 : ℕ) : ℝ) + 1) / 2) : ℂ) * (zetaN 9) ^ ((k : ℕ) - 1) -
              (Real.sqrt ((((9 : ℕ) : ℝ) + 1) / 2) : ℂ) * (zetaN 9) ^ ((j : ℕ) - 1)) ^ 2 =
              5 * ((zetaN 9) ^ ((k : ℕ) - 1) - (zetaN 9) ^ ((j : ℕ) - 1)) ^ 2 := by
            rw [← mul_sub, mul_pow, hR2]
          rw [hfac]; dsimp [k']
          have hne_d : ((zetaN 9) ^ ((k : ℕ) - 1) - (zetaN 9) ^ ((j : ℕ) - 1)) ^ 2 ≠ 0 := by
            have hnek : (j : ℕ) ≠ (k : ℕ) :=
              Fin.val_ne_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))
            apply pow_ne_zero 2; apply sub_ne_zero.mpr
            intro heq
            have hfin : (⟨(k : ℕ) - 1, by omega⟩ : Fin 9) = ⟨(j : ℕ) - 1, by omega⟩ :=
              zetaN_pow_inj heq
            have hv := congrArg Fin.val hfin; dsimp at hv; omega
          field_simp [hne_d]; ring
      rw [hcenter, hring,
        unit_root_mode_sum (N := 9) (p := 5) (by omega) (by omega) (by omega) k',
        unit_root_mode_sum (N := 9) (p := 6) (by omega) (by omega) (by omega) k']
      have hconj5 : starRingEnd ℂ ((zetaN 9) ^ (5 * (k' : ℕ))) = (zetaN 9) ^ (4 * (k' : ℕ)) := by
        rw [star_zetaN_pow_eq_inv]
        have hmul : (zetaN 9) ^ (5 * (k' : ℕ)) * (zetaN 9) ^ (4 * (k' : ℕ)) = 1 := by
          rw [← pow_add, show 5 * (k' : ℕ) + 4 * (k' : ℕ) = 9 * (k' : ℕ) by ring,
            pow_mul, zetaN_pow_N (by omega), one_pow]
        exact (eq_inv_of_mul_eq_one_right hmul).symm
      have hconj6 : starRingEnd ℂ ((zetaN 9) ^ (6 * (k' : ℕ))) = (zetaN 9) ^ (3 * (k' : ℕ)) := by
        rw [star_zetaN_pow_eq_inv]
        have hmul : (zetaN 9) ^ (6 * (k' : ℕ)) * (zetaN 9) ^ (3 * (k' : ℕ)) = 1 := by
          rw [← pow_add, show 6 * (k' : ℕ) + 3 * (k' : ℕ) = 9 * (k' : ℕ) by ring,
            pow_mul, zetaN_pow_N (by omega), one_pow]
        exact (eq_inv_of_mul_eq_one_right hmul).symm
      simp only [δz, hk0, ↓reduceIte, map_add]
      have hkv : (k' : ℕ) = (k : ℕ) - 1 := rfl
      rw [← hkv, hconj5, hconj6]
      norm_num; ring

/-! ### Complete Unconditional All-Complex Classification of $N = 3$ Identical Vortices -/

lemma complex_exists_sq (w : ℂ) : ∃ u : ℂ, u ^ 2 = w := by
  by_cases hw : w = 0
  · exact ⟨0, by simp [hw]⟩
  · refine ⟨Complex.exp (Complex.log w / 2), ?_⟩
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hw]

/-- **Complete Unconditional Classification for $N = 3$ Identical Vortices:**
Every complex solution $z : \mathrm{Fin}\ 3 \to \mathbb{C}$ of the $N = 3$ identical planar
point-vortex relative equilibrium equations is either:
1. An **equilateral triangle ($D_3$)**: all three vertices lie on the unit circle $|z_i|^2 = 1$
   with centroid $z_0 + z_1 + z_2 = 0$ and $z_0 z_1 + z_1 z_2 + z_2 z_0 = 0$; or
2. The **collinear equilibrium ($H_3$)**: one vortex sits at the origin ($z_a = 0$) and the
   other two are diametrically opposite at squared radius $3/2$. -/
theorem complete_classification_N3 (z : Fin 3 → ℂ) (h : IsComplexVortexRE (fun _ => 1) 1 z) :
    ((∀ i : Fin 3, Complex.normSq (z i) = 1) ∧
      z 0 + z 1 + z 2 = 0 ∧
      z 0 * z 1 + z 1 * z 2 + z 2 * z 0 = 0) ∨
    (∃ (a b c : Fin 3), a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      z a = 0 ∧ z b = -z c ∧ Complex.normSq (z b) = 3 / 2) := by
  have hreal : IsIdenticalVortexRE (fun i => (z i).re) (fun i => (z i).im) := by
    unfold IsIdenticalVortexRE
    rw [isRealVortexRE_iff_isComplexVortexRE]
    exact h
  have hcent := vortexRE_centroid hreal
  have hiner := identicalVortexRE_inertia hreal
  have hsum_z : z 0 + z 1 + z 2 = 0 := by
    apply Complex.ext
    · have h1 : (∑ i : Fin 3, (1 : ℝ) * (z i).re) = 0 := by linarith [hcent.1]
      simp [Fin.sum_univ_three] at h1 ⊢; linarith
    · have h1 : (∑ i : Fin 3, (1 : ℝ) * (z i).im) = 0 := by linarith [hcent.2]
      simp [Fin.sum_univ_three] at h1 ⊢; linarith
  have hsum_r2 : Complex.normSq (z 0) + Complex.normSq (z 1) + Complex.normSq (z 2) = 3 := by
    simp only [Fin.sum_univ_three] at hiner
    have hns : ∀ i : Fin 3, Complex.normSq (z i) = (z i).re ^ 2 + (z i).im ^ 2 := by
      intro i; simp [Complex.normSq_apply, sq]
    rw [hns 0, hns 1, hns 2]
    norm_num at hiner; linarith
  have hgen := (identical_complexVortexRE_iff_genPoly z h.1).mp h
  let e2 : ℂ := z 0 * z 1 + z 1 * z 2 + z 2 * z 0
  let e3 : ℂ := -(z 0 * z 1 * z 2)
  have hp_eq : genPoly z = Polynomial.X ^ 3 + Polynomial.C e2 * Polynomial.X + Polynomial.C e3 := by
    unfold genPoly
    rw [Fin.prod_univ_three]
    have hcoeff : (Polynomial.X - Polynomial.C (z 0)) * (Polynomial.X - Polynomial.C (z 1)) *
        (Polynomial.X - Polynomial.C (z 2)) =
        Polynomial.X ^ 3 - Polynomial.C (z 0 + z 1 + z 2) * Polynomial.X ^ 2 +
        Polynomial.C e2 * Polynomial.X + Polynomial.C e3 := by
      dsimp only [e2, e3]; simp only [map_add, map_mul, map_neg]; ring
    rw [hcoeff, hsum_z, map_zero, zero_mul, sub_zero]
  have hkey : ∀ i : Fin 3,
      3 * (z i) ^ 2 * (1 - (Complex.normSq (z i) : ℂ)) = (Complex.normSq (z i) : ℂ) * e2 := by
    intro i
    have hi := hgen i
    rw [hp_eq] at hi
    have hd1 : Polynomial.derivative (Polynomial.X ^ 3 + Polynomial.C e2 * Polynomial.X + Polynomial.C e3) =
        Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C e2 := by
      rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_X_pow,
        Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_X, mul_one, Polynomial.derivative_C, add_zero]
      simp
    have hd2 : Polynomial.derivative (Polynomial.derivative
        (Polynomial.X ^ 3 + Polynomial.C e2 * Polynomial.X + Polynomial.C e3)) =
        Polynomial.C 6 * Polynomial.X := by
      rw [hd1, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add, Polynomial.derivative_X_pow, Polynomial.derivative_C, add_zero]
      have h6 : Polynomial.C (3 : ℂ) * (Polynomial.C (2 : ℂ) * Polynomial.X ^ 1) =
          Polynomial.C (6 : ℂ) * Polynomial.X := by
        rw [pow_one, ← mul_assoc, ← map_mul]; norm_num
      simpa using h6
    rw [hd2, hd1] at hi
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X] at hi
    have hns : (Complex.normSq (z i) : ℂ) = z i * starRingEnd ℂ (z i) :=
      (Complex.mul_conj (z i)).symm
    have hmul : z i * (6 * z i) = z i * (2 * starRingEnd ℂ (z i) * (3 * (z i) ^ 2 + e2)) :=
      congrArg (fun t => z i * t) hi
    have hrew : z i * (2 * starRingEnd ℂ (z i) * (3 * (z i) ^ 2 + e2)) =
        2 * (Complex.normSq (z i) : ℂ) * (3 * (z i) ^ 2 + e2) := by
      rw [hns]; ring
    rw [hrew] at hmul
    linear_combination hmul / 2
  by_cases he2 : e2 = 0
  · left
    refine ⟨?_, hsum_z, he2⟩
    intro i
    have hi := hkey i
    rw [he2, mul_zero] at hi
    have hne : z i ≠ 0 := by
      intro hzi
      fin_cases i
      · change z 0 = 0 at hzi
        have hz12 : z 1 = -z 2 := by linear_combination hsum_z - hzi
        have h12 : z 2 ≠ 0 := fun h0 => h.1 0 2 (by decide) (by rw [hzi, h0])
        have he2_eq : e2 = -(z 2) ^ 2 := by dsimp only [e2]; rw [hzi, hz12]; ring
        rw [he2] at he2_eq
        exact h12 (sq_eq_zero_iff.mp (neg_eq_zero.mp he2_eq.symm))
      · change z 1 = 0 at hzi
        have hz02 : z 0 = -z 2 := by linear_combination hsum_z - hzi
        have h02 : z 2 ≠ 0 := fun h0 => h.1 1 2 (by decide) (by rw [hzi, h0])
        have he2_eq : e2 = -(z 2) ^ 2 := by dsimp only [e2]; rw [hzi, hz02]; ring
        rw [he2] at he2_eq
        exact h02 (sq_eq_zero_iff.mp (neg_eq_zero.mp he2_eq.symm))
      · change z 2 = 0 at hzi
        have hz01 : z 0 = -z 1 := by linear_combination hsum_z - hzi
        have h01 : z 1 ≠ 0 := fun h0 => h.1 2 1 (by decide) (by rw [hzi, h0])
        have he2_eq : e2 = -(z 1) ^ 2 := by dsimp only [e2]; rw [hzi, hz01]; ring
        rw [he2] at he2_eq
        exact h01 (sq_eq_zero_iff.mp (neg_eq_zero.mp he2_eq.symm))
    have hfac : 3 * (z i) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hne)
    have h1 := (mul_eq_zero.mp hi).resolve_left hfac
    have hns_c : (Complex.normSq (z i) : ℂ) = 1 := (sub_eq_zero.mp h1).symm
    exact_mod_cast hns_c
  · right
    have hex0 : ∃ a : Fin 3, z a = 0 := by
      by_contra hall
      push Not at hall
      rcases complex_exists_sq e2 with ⟨u, hu⟩
      have hu_ne : u ≠ 0 := fun h0 => he2 (by rw [← hu, h0]; norm_num)
      let w : Fin 3 → ℂ := fun i => z i / u
      have hw_sum : w 0 + w 1 + w 2 = 0 := by
        dsimp only [w]; rw [← add_div, ← add_div, hsum_z, zero_div]
      have hns_ne1 : ∀ i : Fin 3, Complex.normSq (z i) ≠ 1 := by
        intro i h1
        have hi := hkey i
        rw [h1, Complex.ofReal_one, sub_self, mul_zero, one_mul] at hi
        exact he2 hi.symm
      have hw_sq : ∀ i : Fin 3,
          (w i) ^ 2 = ((Complex.normSq (z i) / (3 * (1 - Complex.normSq (z i))) : ℝ) : ℂ) := by
        intro i
        have hi := hkey i
        have hsub_r : 1 - Complex.normSq (z i) ≠ 0 := sub_ne_zero.mpr (hns_ne1 i).symm
        have hsub_c : (1 : ℂ) - (Complex.normSq (z i) : ℂ) ≠ 0 := by exact_mod_cast hsub_r
        dsimp only [w]
        rw [div_pow, hu]
        push_cast
        field_simp [he2, hsub_c]
        linear_combination hi
      have hw_axis : ∀ i : Fin 3,
          ((w i).im = 0 ∧ Complex.normSq (z i) < 1) ∨
          ((w i).re = 0 ∧ 1 < Complex.normSq (z i)) := by
        intro i
        have hsq := hw_sq i
        have hns_pos : 0 < Complex.normSq (z i) := Complex.normSq_pos.mpr (hall i)
        have him0 : ((w i) ^ 2).im = 0 := by rw [hsq]; exact Complex.ofReal_im _
        have hre_eq : ((w i) ^ 2).re = Complex.normSq (z i) / (3 * (1 - Complex.normSq (z i))) := by
          rw [hsq]; exact Complex.ofReal_re _
        have him2 : 2 * (w i).re * (w i).im = 0 := by
          simp [sq, Complex.mul_im] at him0; linarith
        have hre2 : (w i).re ^ 2 - (w i).im ^ 2 =
            Complex.normSq (z i) / (3 * (1 - Complex.normSq (z i))) := by
          simp [sq, Complex.mul_re] at hre_eq; linarith
        rcases lt_or_gt_of_ne (hns_ne1 i) with hlt | hgt
        · left
          have hpos : 0 < Complex.normSq (z i) / (3 * (1 - Complex.normSq (z i))) :=
            div_pos hns_pos (by linarith)
          have hre_ne : (w i).re ≠ 0 := by intro h0; rw [h0] at hre2; nlinarith [sq_nonneg (w i).im]
          have him_eq : (w i).im = 0 := by
            rcases mul_eq_zero.mp him2 with h2r | him
            · exact absurd ((mul_eq_zero.mp h2r).resolve_left (by norm_num)) hre_ne
            · exact him
          exact ⟨him_eq, hlt⟩
        · right
          have hneg : Complex.normSq (z i) / (3 * (1 - Complex.normSq (z i))) < 0 :=
            div_neg_of_pos_of_neg hns_pos (by linarith)
          have him_ne : (w i).im ≠ 0 := by intro h0; rw [h0] at hre2; nlinarith [sq_nonneg (w i).re]
          have hre_eq0 : (w i).re = 0 := by
            rcases mul_eq_zero.mp him2 with h2r | him
            · exact (mul_eq_zero.mp h2r).resolve_left (by norm_num)
            · exact absurd him him_ne
          exact ⟨hre_eq0, hgt⟩
      have hw_ne : ∀ i : Fin 3, w i ≠ 0 := fun i => div_ne_zero (hall i) hu_ne
      have hre_sum : (w 0).re + (w 1).re + (w 2).re = 0 := by
        have := congrArg Complex.re hw_sum; simp at this; linarith
      have him_sum : (w 0).im + (w 1).im + (w 2).im = 0 := by
        have := congrArg Complex.im hw_sum; simp at this; linarith
      rcases hw_axis 0 with ⟨h0i, h0r⟩ | ⟨h0r, h0i⟩ <;>
      rcases hw_axis 1 with ⟨h1i, h1r⟩ | ⟨h1r, h1i⟩ <;>
      rcases hw_axis 2 with ⟨h2i, h2r⟩ | ⟨h2r, h2i⟩
      · linarith
      · have h2im : (w 2).im = 0 := by linarith
        exact hw_ne 2 (Complex.ext h2r h2im)
      · have h1im : (w 1).im = 0 := by linarith
        exact hw_ne 1 (Complex.ext h1r h1im)
      · have h0re : (w 0).re = 0 := by linarith
        exact hw_ne 0 (Complex.ext h0re h0i)
      · have h0im : (w 0).im = 0 := by linarith
        exact hw_ne 0 (Complex.ext h0r h0im)
      · have h1re : (w 1).re = 0 := by linarith
        exact hw_ne 1 (Complex.ext h1re h1i)
      · have h2re : (w 2).re = 0 := by linarith
        exact hw_ne 2 (Complex.ext h2re h2i)
      · linarith
    rcases hex0 with ⟨a, ha⟩
    fin_cases a
    · change z 0 = 0 at ha
      refine ⟨0, 1, 2, by decide, by decide, by decide, ha, ?_, ?_⟩
      · linear_combination hsum_z - ha
      · have hz12 : z 1 = -z 2 := by linear_combination hsum_z - ha
        have hns0 : Complex.normSq (z 0) = 0 := by rw [ha]; simp
        have hns12 : Complex.normSq (z 1) = Complex.normSq (z 2) := by rw [hz12, Complex.normSq_neg]
        linarith
    · change z 1 = 0 at ha
      refine ⟨1, 0, 2, by decide, by decide, by decide, ha, ?_, ?_⟩
      · linear_combination hsum_z - ha
      · have hz02 : z 0 = -z 2 := by linear_combination hsum_z - ha
        have hns1 : Complex.normSq (z 1) = 0 := by rw [ha]; simp
        have hns02 : Complex.normSq (z 0) = Complex.normSq (z 2) := by rw [hz02, Complex.normSq_neg]
        linarith
    · change z 2 = 0 at ha
      refine ⟨2, 0, 1, by decide, by decide, by decide, ha, ?_, ?_⟩
      · linear_combination hsum_z - ha
      · have hz01 : z 0 = -z 1 := by linear_combination hsum_z - ha
        have hns2 : Complex.normSq (z 2) = 0 := by rw [ha]; simp
        have hns01 : Complex.normSq (z 0) = Complex.normSq (z 1) := by rw [hz01, Complex.normSq_neg]
        linarith

end PlanarVortex
