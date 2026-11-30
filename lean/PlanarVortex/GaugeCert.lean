import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import PlanarVortex.BanachEngine

/-!
# Generic All-$N$ Pure-`Int` $(2N-1)$-DOF Rational Krawczyk Certification Engine (`PlanarVortex`)

Certifies arbitrary planar $N$-vortex relative equilibria ($N \ge 2$, $d = 2N - 1$) directly on the
literal 2D rational equations `IsRealVortexRE` with ZERO square roots, ZERO `rpow`, and ZERO
unverified shortcuts (pure `decide +kernel`, strictly `[propext, Classical.choice, Quot.sound]`):

1. `QIvl`: sound rational interval arithmetic with `QIvl.mem_inv` (exact reciprocal enclosure on
   strictly positive intervals) and pure-`Int` scaled matrix bounds.
2. `vx`, `vy`, `gaugeF`, `gaugeJ`, and `gaugeF_hasDerivAt_seg`: exact $(2N-1)$-DOF rotational
   gauge ($y_0 = 0$, $x_0 \ne 0$) and exact analytical $(2N-1) \times (2N-1)$ Jacobian for any $N \ge 2$
   and any circulation vector $\Gamma : \mathrm{Fin}\ N \to \mathbb{R}$.
3. `VortexCert N` & `certify_vortex_root`: single reusable theorem converting a finite certificate
   (`C.valid = true`, checked purely by `decide +kernel`) into an exact root
   `u ∈ closedBox C.x0 C.δ` satisfying ALL $2N$ literal Cartesian point-vortex equations
   (`IsIdenticalVortexRE`) and strict $(2N-1)$-dimensional Jacobian invertibility.
4. `certify_vortex_persist`: simultaneous **circulation-perturbation persistence theorem** in an
   explicit open ball `∀ j, |Γ j - 1| ≤ ε` around $\Gamma = \mathbf{1}$ inside the EXACT same
   certified box `closedBox C.x0 C.δ`, automatically preserving all non-similarity cuts and all
   asymmetry/chirality proofs for every perturbed circulation vector $\Gamma \in B_\varepsilon(\mathbf{1})$!
5. `not_isSimilar_of_radSq_cut`: exact pigeonhole squared-radius cut theorem proving
   `¬ IsSimilar` modulo all of $O(2) \times S_N$ directly from certified boxes.
6. `certify_asymmetric_and_chiral_box`: proves `IsAsymmetric` ($|O(2)| = 1$, group $C_1$) AND
   `IsChiral` (strict planar chirality under $SO(2) \times S_N$) for EVERY point in `closedBox C.x0 C.δ`
   via our universal `asymmetric_and_chiral_of_distinct_radii` theorem.
-/

open scoped BigOperators
open Set

namespace PlanarVortex

/-! ## Section 1: Fast Kernel `finAll`, Sound Rational Intervals (`QIvl`) & Pure-`Int` Primitives -/

/-- Fast kernel-reducible universal boolean quantifier over `Fin n`. -/
def finAll {n : ℕ} (p : Fin n → Bool) : Bool :=
  (List.finRange n).all p

lemma finAll_eq_true {n : ℕ} {p : Fin n → Bool} (h : finAll p = true) (i : Fin n) :
    p i = true := by
  unfold finAll at h
  exact List.all_eq_true.mp h i (List.mem_finRange i)

structure QIvl where
  lo : ℚ
  hi : ℚ

def QIvl.Mem (x : ℝ) (I : QIvl) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

def QIvl.const (q : ℚ) : QIvl := ⟨q, q⟩
def QIvl.add (a b : QIvl) : QIvl := ⟨a.lo + b.lo, a.hi + b.hi⟩
def QIvl.sub (a b : QIvl) : QIvl := ⟨a.lo - b.hi, a.hi - b.lo⟩
def QIvl.neg (a : QIvl) : QIvl := ⟨-a.hi, -a.lo⟩

def QIvl.mul (a b : QIvl) : QIvl :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4)⟩

def QIvl.scale (c : ℚ) (a : QIvl) : QIvl :=
  if 0 ≤ c then ⟨c * a.lo, c * a.hi⟩ else ⟨c * a.hi, c * a.lo⟩

def QIvl.sq (a : QIvl) : QIvl :=
  let lo' := if 0 ≤ a.lo then a.lo * a.lo else if a.hi ≤ 0 then a.hi * a.hi else 0
  ⟨lo', max (a.lo * a.lo) (a.hi * a.hi)⟩

def QIvl.subIntScaled (a : QIvl) (lo hi : ℤ) (D : ℕ) : Bool :=
  decide ((lo : ℚ) ≤ a.lo * (D : ℚ)) && decide (a.hi * (D : ℚ) ≤ (hi : ℚ))

def QIvl.disjoint (a b : QIvl) : Bool :=
  decide (a.hi < b.lo) || decide (b.hi < a.lo)

def QIvl.sumFin {n : ℕ} (f : Fin n → QIvl) : QIvl :=
  ⟨∑ i : Fin n, (f i).lo, ∑ i : Fin n, (f i).hi⟩

def intScaleLo (a lo hi : ℤ) : ℤ :=
  if 0 ≤ a then a * lo else a * hi

def intScaleHi (a lo hi : ℤ) : ℤ :=
  if 0 ≤ a then a * hi else a * lo

def intAbsMax (lo hi : ℤ) : ℤ :=
  max (-lo) hi

lemma QIvl.mem_const (q : ℚ) : QIvl.Mem (q : ℝ) (QIvl.const q) :=
  ⟨le_rfl, le_rfl⟩

lemma QIvl.Mem.congr {x y : ℝ} {I : QIvl} (hx : I.Mem x) (heq : x = y) : I.Mem y :=
  heq ▸ hx

lemma QIvl.Mem.of_subIntScaled {x : ℝ} {a : QIvl} {lo hi : ℤ} {D : ℕ}
    (hD : 0 < D) (hx : a.Mem x) (hsub : a.subIntScaled lo hi D = true) :
    (lo : ℝ) ≤ x * (D : ℝ) ∧ x * (D : ℝ) ≤ (hi : ℝ) := by
  unfold QIvl.subIntScaled at hsub
  rcases Bool.and_eq_true_iff.mp hsub with ⟨h1, h2⟩
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hlo : (lo : ℝ) ≤ (a.lo : ℝ) * (D : ℝ) := by exact_mod_cast of_decide_eq_true h1
  have hhi : (a.hi : ℝ) * (D : ℝ) ≤ (hi : ℝ) := by exact_mod_cast of_decide_eq_true h2
  exact ⟨le_trans hlo (mul_le_mul_of_nonneg_right hx.1 hDR.le),
         le_trans (mul_le_mul_of_nonneg_right hx.2 hDR.le) hhi⟩

lemma QIvl.ne_of_disjoint {x y : ℝ} {a b : QIvl}
    (hx : a.Mem x) (hy : b.Mem y) (hdisj : a.disjoint b = true) : x ≠ y := by
  unfold QIvl.disjoint at hdisj
  rcases Bool.or_eq_true_iff.mp hdisj with h1 | h2
  · have hlt : (a.hi : ℝ) < (b.lo : ℝ) := by exact_mod_cast of_decide_eq_true h1
    linarith [hx.2, hy.1]
  · have hlt : (b.hi : ℝ) < (a.lo : ℝ) := by exact_mod_cast of_decide_eq_true h2
    linarith [hx.1, hy.2]

lemma QIvl.Mem.mem_add {x y : ℝ} {a b : QIvl} (hx : a.Mem x) (hy : b.Mem y) :
    (a.add b).Mem (x + y) := by
  simp only [QIvl.Mem, QIvl.add, Rat.cast_add]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma QIvl.Mem.mem_sub {x y : ℝ} {a b : QIvl} (hx : a.Mem x) (hy : b.Mem y) :
    (a.sub b).Mem (x - y) := by
  simp only [QIvl.Mem, QIvl.sub, Rat.cast_sub]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma QIvl.Mem.mem_neg {x : ℝ} {a : QIvl} (hx : a.Mem x) :
    a.neg.Mem (-x) := by
  simp only [QIvl.Mem, QIvl.neg, Rat.cast_neg]; constructor <;> linarith [hx.1, hx.2]

lemma QIvl.Mem.mem_scale {x : ℝ} {a : QIvl} (hx : a.Mem x) (c : ℚ) :
    (a.scale c).Mem ((c : ℝ) * x) := by
  unfold QIvl.scale QIvl.Mem
  split_ifs with hc
  · have hcR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    simp only [Rat.cast_mul]; constructor <;> nlinarith [hx.1, hx.2]
  · have hcR : (c : ℝ) ≤ 0 := by
      have : c ≤ 0 := le_of_not_ge hc
      exact_mod_cast this
    simp only [Rat.cast_mul]; constructor <;> nlinarith [hx.1, hx.2]

lemma QIvl.Mem.mem_mul {x y : ℝ} {a b : QIvl} (hx : a.Mem x) (hy : b.Mem y) :
    (a.mul b).Mem (x * y) := by
  unfold QIvl.mul QIvl.Mem
  simp only [Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  have hx1 := hx.1; have hx2 := hx.2; have hy1 := hy.1; have hy2 := hy.2
  constructor
  · by_cases hy0 : 0 ≤ y
    · have hlo : (a.lo : ℝ) * y ≤ x * y := mul_le_mul_of_nonneg_right hx1 hy0
      by_cases ha0 : 0 ≤ (a.lo : ℝ)
      · exact le_trans (min_le_of_left_le (min_le_left _ _))
          (le_trans (mul_le_mul_of_nonneg_left hy1 ha0) hlo)
      · exact le_trans (min_le_of_left_le (min_le_right _ _))
          (le_trans (mul_le_mul_of_nonpos_left hy2 (le_of_not_ge ha0)) hlo)
    · have hlo : (a.hi : ℝ) * y ≤ x * y := mul_le_mul_of_nonpos_right hx2 (le_of_not_ge hy0)
      by_cases ha0 : 0 ≤ (a.hi : ℝ)
      · exact le_trans (min_le_of_right_le (min_le_left _ _))
          (le_trans (mul_le_mul_of_nonneg_left hy1 ha0) hlo)
      · exact le_trans (min_le_of_right_le (min_le_right _ _))
          (le_trans (mul_le_mul_of_nonpos_left hy2 (le_of_not_ge ha0)) hlo)
  · by_cases hy0 : 0 ≤ y
    · have hhi : x * y ≤ (a.hi : ℝ) * y := mul_le_mul_of_nonneg_right hx2 hy0
      by_cases ha0 : 0 ≤ (a.hi : ℝ)
      · exact le_trans (le_trans hhi (mul_le_mul_of_nonneg_left hy2 ha0))
          (le_max_of_le_right (le_max_right _ _))
      · exact le_trans (le_trans hhi (mul_le_mul_of_nonpos_left hy1 (le_of_not_ge ha0)))
          (le_max_of_le_right (le_max_left _ _))
    · have hhi : x * y ≤ (a.lo : ℝ) * y := mul_le_mul_of_nonpos_right hx1 (le_of_not_ge hy0)
      by_cases ha0 : 0 ≤ (a.lo : ℝ)
      · exact le_trans (le_trans hhi (mul_le_mul_of_nonneg_left hy2 ha0))
          (le_max_of_le_left (le_max_right _ _))
      · exact le_trans (le_trans hhi (mul_le_mul_of_nonpos_left hy1 (le_of_not_ge ha0)))
          (le_max_of_le_left (le_max_left _ _))

lemma QIvl.Mem.mem_sq {x : ℝ} {a : QIvl} (hx : a.Mem x) :
    a.sq.Mem (x ^ 2) := by
  unfold QIvl.sq QIvl.Mem
  have hx1 := hx.1; have hx2 := hx.2
  constructor
  · split_ifs with h1 h2
    · have h1R : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast h1
      simp only [Rat.cast_mul]; nlinarith
    · have h2R : (a.hi : ℝ) ≤ 0 := by exact_mod_cast h2
      simp only [Rat.cast_mul]; nlinarith
    · simp only [Rat.cast_zero]; exact sq_nonneg x
  · simp only [Rat.cast_max, Rat.cast_mul]
    by_cases hx0 : 0 ≤ x
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)

lemma QIvl.mem_sumFin {n : ℕ} {fR : Fin n → ℝ} {fI : Fin n → QIvl}
    (hf : ∀ i : Fin n, (fI i).Mem (fR i)) :
    (QIvl.sumFin fI).Mem (∑ i : Fin n, fR i) := by
  unfold QIvl.sumFin QIvl.Mem
  simp only [Rat.cast_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (hf i).1, Finset.sum_le_sum fun i _ => (hf i).2⟩

/-- Exact reciprocal enclosure: if `0 < rI.lo` and `invI.lo * rI.hi ≤ 1 ≤ invI.hi * rI.lo`,
then `1 / r2 ∈ invI` for all `r2 ∈ rI`. Zero square roots! -/
lemma QIvl.mem_inv {r2 : ℝ} {rI invI : QIvl} (hr : rI.Mem r2)
    (hr_pos : 0 < rI.lo) (hlo : invI.lo * rI.hi ≤ 1) (hhi : 1 ≤ invI.hi * rI.lo) :
    invI.Mem (1 / r2) := by
  have hr_loR : (0 : ℝ) < (rI.lo : ℝ) := by exact_mod_cast hr_pos
  have hr2_pos : 0 < r2 := lt_of_lt_of_le hr_loR hr.1
  have hloR : (invI.lo : ℝ) * (rI.hi : ℝ) ≤ 1 := by exact_mod_cast hlo
  have hhiR : 1 ≤ (invI.hi : ℝ) * (rI.lo : ℝ) := by exact_mod_cast hhi
  constructor
  · rw [le_div_iff₀ hr2_pos]
    by_cases h0 : 0 ≤ (invI.lo : ℝ)
    · exact le_trans (mul_le_mul_of_nonneg_left hr.2 h0) hloR
    · have : (invI.lo : ℝ) * r2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h0) hr2_pos.le
      linarith
  · rw [div_le_iff₀ hr2_pos]
    have hinv_hi_pos : 0 < (invI.hi : ℝ) := by nlinarith
    exact le_trans hhiR (mul_le_mul_of_nonneg_left hr.1 hinv_hi_pos.le)

lemma QIvl.ne_zero_of_pos_or_neg {x : ℝ} {I : QIvl} (hx : I.Mem x)
    (h : decide (0 < I.lo) || decide (I.hi < 0) = true) : x ≠ 0 := by
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · have hlo : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast of_decide_eq_true h1
    linarith [hx.1]
  · have hhi : (I.hi : ℝ) < 0 := by exact_mod_cast of_decide_eq_true h2
    linarith [hx.2]

lemma intScale_bounds {x : ℝ} {a lo hi : ℤ} (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) :
    (intScaleLo a lo hi : ℝ) ≤ (a : ℝ) * x ∧ (a : ℝ) * x ≤ (intScaleHi a lo hi : ℝ) := by
  unfold intScaleLo intScaleHi
  split_ifs with ha
  · have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    simp only [Int.cast_mul]; constructor <;> nlinarith
  · have haR : (a : ℝ) ≤ 0 := by
      have : a ≤ 0 := le_of_not_ge ha
      exact_mod_cast this
    simp only [Int.cast_mul]; constructor <;> nlinarith

lemma abs_le_intAbsMax {x : ℝ} {lo hi : ℤ} (hlo : (lo : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ)) :
    |x| ≤ (intAbsMax lo hi : ℝ) := by
  unfold intAbsMax
  simp only [Int.cast_max, Int.cast_neg]
  rw [abs_le]
  exact ⟨by have : -((lo : ℝ)) ≤ max (-(lo : ℝ)) (hi : ℝ) := le_max_left _ _; linarith,
         le_trans hhi (le_max_right _ _)⟩

/-! ## Section 2: Generic $(2N-1)$-DOF Gauge Coordinates, Residual Map & Analytical Jacobian -/

/-- Extract x-coordinates `x : Fin N → ℝ` from a $(2N-1)$-DOF gauge vector `u`. -/
def vx {N : ℕ} (hN : 2 ≤ N) (u : Fin (2 * N - 1) → ℝ) (i : Fin N) : ℝ :=
  u ⟨i.1, by omega⟩

/-- Extract y-coordinates `y : Fin N → ℝ` from a $(2N-1)$-DOF gauge vector `u`, with `y 0 = 0`. -/
def vy {N : ℕ} (hN : 2 ≤ N) (u : Fin (2 * N - 1) → ℝ) (i : Fin N) : ℝ :=
  if i.1 = 0 then 0 else u ⟨N + i.1 - 1, by omega⟩

/-- $(2N-1)$-DOF gauge-fixed planar $N$-vortex residual map (`Fx 0..N-1`, `Fy 1..N-1`). -/
noncomputable def gaugeF {N : ℕ} (hN : 2 ≤ N) (Γ : Fin N → ℝ)
    (u : Fin (2 * N - 1) → ℝ) (r : Fin (2 * N - 1)) : ℝ :=
  if hr : r.1 < N then
    vortexFx Γ 1 (vx hN u) (vy hN u) ⟨r.1, hr⟩
  else
    vortexFy Γ 1 (vx hN u) (vy hN u) ⟨r.1 - N + 1, by omega⟩

/-- Pairwise xx-kernel `(dy^2 - dx^2) / (dx^2 + dy^2)^2 = ∂(dx / r^2) / ∂x_i`. -/
noncomputable def pairJxx {N : ℕ} (x y : Fin N → ℝ) (i j : Fin N) : ℝ :=
  ((y i - y j) ^ 2 - (x i - x j) ^ 2) / (distSq x y i j) ^ 2

/-- Pairwise xy-kernel `(-2 * dx * dy) / (dx^2 + dy^2)^2 = ∂(dx / r^2) / ∂y_i = ∂(dy / r^2) / ∂x_i`. -/
noncomputable def pairJxy {N : ℕ} (x y : Fin N → ℝ) (i j : Fin N) : ℝ :=
  (-2 * (x i - x j) * (y i - y j)) / (distSq x y i j) ^ 2

/-- Exact analytical $(2N-1) \times (2N-1)$ Jacobian of `gaugeF hN Γ`. -/
noncomputable def gaugeJ {N : ℕ} (hN : 2 ≤ N) (Γ : Fin N → ℝ)
    (u : Fin (2 * N - 1) → ℝ) (r k : Fin (2 * N - 1)) : ℝ :=
  let x := vx hN u
  let y := vy hN u
  if hr : r.1 < N then
    let i : Fin N := ⟨r.1, hr⟩
    if hk : k.1 < N then
      let l : Fin N := ⟨k.1, hk⟩
      if l = i then (∑ j ∈ Finset.univ.erase i, Γ j * pairJxx x y i j) - 1
      else -(Γ l * pairJxx x y i l)
    else
      let l : Fin N := ⟨k.1 - N + 1, by omega⟩
      if l = i then ∑ j ∈ Finset.univ.erase i, Γ j * pairJxy x y i j
      else -(Γ l * pairJxy x y i l)
  else
    let i : Fin N := ⟨r.1 - N + 1, by omega⟩
    if hk : k.1 < N then
      let l : Fin N := ⟨k.1, hk⟩
      if l = i then ∑ j ∈ Finset.univ.erase i, Γ j * pairJxy x y i j
      else -(Γ l * pairJxy x y i l)
    else
      let l : Fin N := ⟨k.1 - N + 1, by omega⟩
      if l = i then (∑ j ∈ Finset.univ.erase i, Γ j * (-pairJxx x y i j)) - 1
      else -(Γ l * (-pairJxx x y i l))

lemma hasDerivAt_pair_x {a b da db t : ℝ}
    (hr2 : (a + t * da) ^ 2 + (b + t * db) ^ 2 ≠ 0) :
    HasDerivAt (fun s => (a + s * da) / ((a + s * da) ^ 2 + (b + s * db) ^ 2))
      ((((b + t * db) ^ 2 - (a + t * da) ^ 2) / ((a + t * da) ^ 2 + (b + t * db) ^ 2) ^ 2) * da +
       ((-2 * (a + t * da) * (b + t * db)) / ((a + t * da) ^ 2 + (b + t * db) ^ 2) ^ 2) * db) t := by
  have ha : HasDerivAt (fun s => a + s * da) da t := by
    simpa using ((hasDerivAt_id t).mul_const da).const_add a
  have hb : HasDerivAt (fun s => b + s * db) db t := by
    simpa using ((hasDerivAt_id t).mul_const db).const_add b
  have hden : HasDerivAt (fun s => (a + s * da) ^ 2 + (b + s * db) ^ 2)
      (2 * (a + t * da) * da + 2 * (b + t * db) * db) t := by
    have h1 := ha.pow 2
    have h2 := hb.pow 2
    refine (h1.add h2).congr_deriv ?_; ring
  refine (ha.div hden hr2).congr_deriv ?_
  field_simp [hr2]; ring

lemma hasDerivAt_pair_y {a b da db t : ℝ}
    (hr2 : (a + t * da) ^ 2 + (b + t * db) ^ 2 ≠ 0) :
    HasDerivAt (fun s => (b + s * db) / ((a + s * da) ^ 2 + (b + s * db) ^ 2))
      (((-2 * (a + t * da) * (b + t * db)) / ((a + t * da) ^ 2 + (b + t * db) ^ 2) ^ 2) * da +
       (((a + t * da) ^ 2 - (b + t * db) ^ 2) / ((a + t * da) ^ 2 + (b + t * db) ^ 2) ^ 2) * db) t := by
  have ha : HasDerivAt (fun s => a + s * da) da t := by
    simpa using ((hasDerivAt_id t).mul_const da).const_add a
  have hb : HasDerivAt (fun s => b + s * db) db t := by
    simpa using ((hasDerivAt_id t).mul_const db).const_add b
  have hden : HasDerivAt (fun s => (a + s * da) ^ 2 + (b + s * db) ^ 2)
      (2 * (a + t * da) * da + 2 * (b + t * db) * db) t := by
    have h1 := ha.pow 2
    have h2 := hb.pow 2
    refine (h1.add h2).congr_deriv ?_; ring
  refine (hb.div hden hr2).congr_deriv ?_
  field_simp [hr2]; ring

/-- Splitting a sum over `Fin (2*N - 1)` into the x-block (`0..N-1`) and y-block (`N..2N-2`). -/
lemma sum_gauge_split {N : ℕ} (hN : 2 ≤ N) (f : Fin (2 * N - 1) → ℝ) :
    ∑ k : Fin (2 * N - 1), f k =
      (∑ l : Fin N, f ⟨l.1, by omega⟩) +
      (∑ l ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), f ⟨N + l.1 - 1, by omega⟩) := by
  have hpart : (Finset.univ : Finset (Fin (2 * N - 1))) =
      Finset.filter (fun k : Fin (2 * N - 1) => k.1 < N) Finset.univ ∪
      Finset.filter (fun k : Fin (2 * N - 1) => ¬ k.1 < N) Finset.univ := by
    ext k; simp; omega
  have hdisj : Disjoint
      (Finset.filter (fun k : Fin (2 * N - 1) => k.1 < N) Finset.univ)
      (Finset.filter (fun k : Fin (2 * N - 1) => ¬ k.1 < N) Finset.univ) := by
    rw [Finset.disjoint_filter]; intro k _ h1 h2; exact h2 h1
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_univ _
    · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
    · intro l _
      refine ⟨⟨l.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩, Fin.ext rfl⟩
    · intro k _; rfl
  · refine Finset.sum_bij
      (fun k hk => ⟨k.1 - N + 1, by have := (Finset.mem_filter.mp hk).2; have := k.2; omega⟩)
      ?_ ?_ ?_ ?_
    · intro k hk
      have hge := (Finset.mem_filter.mp hk).2
      rw [Finset.mem_erase]
      exact ⟨by intro h; have := congrArg Fin.val h; simp at this, Finset.mem_univ _⟩
    · intro a ha b hb hab
      have hga := (Finset.mem_filter.mp ha).2; have hgb := (Finset.mem_filter.mp hb).2
      have hv := congrArg Fin.val hab; dsimp at hv
      exact Fin.ext (by omega)
    · intro l hl
      have hne0 : l.1 ≠ 0 := by
        intro h0; exact (Finset.ne_of_mem_erase hl) (Fin.ext h0)
      have hl' := l.2
      refine ⟨⟨N + l.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      exact Fin.ext (by dsimp; omega)
    · intro k hk
      have hge := (Finset.mem_filter.mp hk).2
      have hk' := k.2
      have hfin : (⟨N + (k.1 - N + 1) - 1, by omega⟩ : Fin (2 * N - 1)) = k := Fin.ext (by dsimp; omega)
      exact congrArg f hfin.symm

set_option maxHeartbeats 600000 in
/-- Exact directional derivative of `gaugeF hN Γ` along any collision-free segment in `ℝ^(2N-1)`. -/
theorem gaugeF_hasDerivAt_seg {N : ℕ} (hN : 2 ≤ N) (Γ : Fin N → ℝ)
    (u v : Fin (2 * N - 1) → ℝ) (t : ℝ)
    (hsep : ∀ i j : Fin N, i ≠ j →
      distSq (vx hN (fun l => u l + t * (v l - u l)))
             (vy hN (fun l => u l + t * (v l - u l))) i j ≠ 0)
    (r : Fin (2 * N - 1)) :
    HasDerivAt (fun s => gaugeF hN Γ (fun l => u l + s * (v l - u l)) r)
      (∑ k : Fin (2 * N - 1), gaugeJ hN Γ (fun l => u l + t * (v l - u l)) r k * (v k - u k)) t := by
  let w : ℝ → Fin (2 * N - 1) → ℝ := fun s l => u l + s * (v l - u l)
  let dx_seg : Fin N → ℝ := fun i => vx hN v i - vx hN u i
  let dy_seg : Fin N → ℝ := fun i => vy hN v i - vy hN u i
  have hvx_lin : ∀ s (i : Fin N), vx hN (w s) i = vx hN u i + s * dx_seg i := fun s i => by
    simp [vx, w, dx_seg]
  have hvy_lin : ∀ s (i : Fin N), vy hN (w s) i = vy hN u i + s * dy_seg i := fun s i => by
    unfold vy; split_ifs with h0
    · simp [dy_seg, vy, h0]
    · simp [w, dy_seg, vy, h0]
  have hdy0 : dy_seg ⟨0, by omega⟩ = 0 := by simp [dy_seg, vy]
  have hdvx : ∀ l : Fin N, v ⟨l.1, by omega⟩ - u ⟨l.1, by omega⟩ = dx_seg l := fun _ => rfl
  have hdvy : ∀ l : Fin N, l.1 ≠ 0 →
      v ⟨N + l.1 - 1, by omega⟩ - u ⟨N + l.1 - 1, by omega⟩ = dy_seg l := fun l hl => by
    simp [dy_seg, vy, hl]
  unfold gaugeF
  split_ifs with hr
  · set i : Fin N := ⟨r.1, hr⟩
    have hterm : ∀ j ∈ Finset.univ.erase i,
        HasDerivAt
          (fun s => Γ j * (vx hN (w s) i - vx hN (w s) j) / distSq (vx hN (w s)) (vy hN (w s)) i j)
          (Γ j * (pairJxx (vx hN (w t)) (vy hN (w t)) i j * (dx_seg i - dx_seg j) +
                  pairJxy (vx hN (w t)) (vy hN (w t)) i j * (dy_seg i - dy_seg j))) t := by
      intro j hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hne := hsep i j hij
      have hrew : (fun s => Γ j * (vx hN (w s) i - vx hN (w s) j) / distSq (vx hN (w s)) (vy hN (w s)) i j) =
          (fun s => Γ j * (((vx hN u i - vx hN u j) + s * (dx_seg i - dx_seg j)) /
            (((vx hN u i - vx hN u j) + s * (dx_seg i - dx_seg j)) ^ 2 +
             ((vy hN u i - vy hN u j) + s * (dy_seg i - dy_seg j)) ^ 2))) := by
        ext s; unfold distSq; rw [hvx_lin s i, hvx_lin s j, hvy_lin s i, hvy_lin s j]; ring
      rw [hrew]
      have hne' : ((vx hN u i - vx hN u j) + t * (dx_seg i - dx_seg j)) ^ 2 +
          ((vy hN u i - vy hN u j) + t * (dy_seg i - dy_seg j)) ^ 2 ≠ 0 := by
        unfold distSq at hne; rw [hvx_lin t i, hvx_lin t j, hvy_lin t i, hvy_lin t j] at hne
        convert hne using 1; ring
      have hd := (hasDerivAt_pair_x hne').const_mul (Γ j)
      refine hd.congr_deriv ?_
      unfold pairJxx pairJxy distSq
      rw [hvx_lin t i, hvx_lin t j, hvy_lin t i, hvy_lin t j]
      have ha : vx hN u i + t * dx_seg i - (vx hN u j + t * dx_seg j) =
          vx hN u i - vx hN u j + t * (dx_seg i - dx_seg j) := by ring
      have hb : vy hN u i + t * dy_seg i - (vy hN u j + t * dy_seg j) =
          vy hN u i - vy hN u j + t * (dy_seg i - dy_seg j) := by ring
      rw [ha, hb]
    have hsum := HasDerivAt.fun_sum (u := Finset.univ.erase i) hterm
    have hlin : HasDerivAt (fun s => (1 : ℝ) * vx hN (w s) i) (dx_seg i) t := by
      have hrew : (fun s => (1 : ℝ) * vx hN (w s) i) = (fun s => vx hN u i + s * dx_seg i) := by
        ext s; rw [one_mul, hvx_lin]
      rw [hrew]; simpa using ((hasDerivAt_id t).mul_const (dx_seg i)).const_add (vx hN u i)
    refine (hsum.sub hlin).congr_deriv ?_
    rw [sum_gauge_split hN]
    have hx_block : ∑ l : Fin N, gaugeJ hN Γ (w t) r ⟨l.1, by omega⟩ * (v ⟨l.1, by omega⟩ - u ⟨l.1, by omega⟩) =
        ((∑ j ∈ Finset.univ.erase i, Γ j * pairJxx (vx hN (w t)) (vy hN (w t)) i j) - 1) * dx_seg i -
        ∑ j ∈ Finset.univ.erase i, Γ j * pairJxx (vx hN (w t)) (vy hN (w t)) i j * dx_seg j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag : gaugeJ hN Γ (w t) r ⟨i.1, by omega⟩ * (v ⟨i.1, by omega⟩ - u ⟨i.1, by omega⟩) =
          ((∑ j ∈ Finset.univ.erase i, Γ j * pairJxx (vx hN (w t)) (vy hN (w t)) i j) - 1) * dx_seg i := by
        rw [hdvx i]; unfold gaugeJ; simp only [hr, i.2, ↓reduceDIte]
        have hi_eq : (⟨i.1, i.2⟩ : Fin N) = i := rfl
        have hr_eq : (⟨r.1, hr⟩ : Fin N) = i := rfl
        simp only [hi_eq, hr_eq, ↓reduceIte]
      have hoff : ∑ l ∈ Finset.univ.erase i,
          gaugeJ hN Γ (w t) r ⟨l.1, by omega⟩ * (v ⟨l.1, by omega⟩ - u ⟨l.1, by omega⟩) =
          -(∑ j ∈ Finset.univ.erase i, Γ j * pairJxx (vx hN (w t)) (vy hN (w t)) i j * dx_seg j) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro l hl
        have hne : l ≠ i := Finset.ne_of_mem_erase hl
        rw [hdvx l]; unfold gaugeJ; simp only [hr, l.2, ↓reduceDIte]
        have hl_eq : (⟨l.1, l.2⟩ : Fin N) = l := rfl
        have hne' : l ≠ ⟨r.1, hr⟩ := hne
        simp only [hl_eq, hne', ↓reduceIte]; ring
      rw [hdiag, hoff]; ring
    have hy_block : ∑ l ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
        gaugeJ hN Γ (w t) r ⟨N + l.1 - 1, by omega⟩ *
          (v ⟨N + l.1 - 1, by omega⟩ - u ⟨N + l.1 - 1, by omega⟩) =
        (∑ j ∈ Finset.univ.erase i, Γ j * pairJxy (vx hN (w t)) (vy hN (w t)) i j) * dy_seg i -
        ∑ j ∈ Finset.univ.erase i, Γ j * pairJxy (vx hN (w t)) (vy hN (w t)) i j * dy_seg j := by
      have hterm_eq : ∀ l ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
          gaugeJ hN Γ (w t) r ⟨N + l.1 - 1, by omega⟩ *
            (v ⟨N + l.1 - 1, by omega⟩ - u ⟨N + l.1 - 1, by omega⟩) =
          (if l = i then ∑ j ∈ Finset.univ.erase i, Γ j * pairJxy (vx hN (w t)) (vy hN (w t)) i j
           else -(Γ l * pairJxy (vx hN (w t)) (vy hN (w t)) i l)) * dy_seg l := by
        intro l hl
        have hl0 : l.1 ≠ 0 := fun h0 => (Finset.ne_of_mem_erase hl) (Fin.ext h0)
        have hge : ¬ (N + l.1 - 1 < N) := by omega
        have hl_eq : (⟨N + l.1 - 1 - N + 1, by omega⟩ : Fin N) = l := Fin.ext (by dsimp; omega)
        rw [hdvy l hl0]; unfold gaugeJ; simp only [hr, hge, ↓reduceDIte]
        change (if (⟨N + l.1 - 1 - N + 1, by omega⟩ : Fin N) = i then _ else _) * dy_seg l = _
        rw [hl_eq]
      rw [Finset.sum_congr rfl hterm_eq]
      have hadd0 : (if (⟨0, by omega⟩ : Fin N) = i then
          ∑ j ∈ Finset.univ.erase i, Γ j * pairJxy (vx hN (w t)) (vy hN (w t)) i j
          else -(Γ ⟨0, by omega⟩ * pairJxy (vx hN (w t)) (vy hN (w t)) i ⟨0, by omega⟩)) *
          dy_seg ⟨0, by omega⟩ = 0 := by rw [hdy0, mul_zero]
      have hfull : ∑ l : Fin N,
          (if l = i then ∑ j ∈ Finset.univ.erase i, Γ j * pairJxy (vx hN (w t)) (vy hN (w t)) i j
           else -(Γ l * pairJxy (vx hN (w t)) (vy hN (w t)) i l)) * dy_seg l =
          ∑ l ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
          (if l = i then ∑ j ∈ Finset.univ.erase i, Γ j * pairJxy (vx hN (w t)) (vy hN (w t)) i j
           else -(Γ l * pairJxy (vx hN (w t)) (vy hN (w t)) i l)) * dy_seg l := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N)), hadd0, zero_add]
      rw [← hfull, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have hoff : ∑ l ∈ Finset.univ.erase i,
          (if l = i then ∑ j ∈ Finset.univ.erase i, Γ j * pairJxy (vx hN (w t)) (vy hN (w t)) i j
           else -(Γ l * pairJxy (vx hN (w t)) (vy hN (w t)) i l)) * dy_seg l =
          -(∑ j ∈ Finset.univ.erase i, Γ j * pairJxy (vx hN (w t)) (vy hN (w t)) i j * dy_seg j) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro l hl
        simp only [Finset.ne_of_mem_erase hl, ↓reduceIte]; ring
      rw [hoff]; ring
    rw [hx_block, hy_block]
    have hdist : ∑ j ∈ Finset.univ.erase i,
        Γ j * (pairJxx (vx hN (w t)) (vy hN (w t)) i j * (dx_seg i - dx_seg j) +
               pairJxy (vx hN (w t)) (vy hN (w t)) i j * (dy_seg i - dy_seg j)) =
        (∑ j ∈ Finset.univ.erase i, Γ j * pairJxx (vx hN (w t)) (vy hN (w t)) i j) * dx_seg i -
        (∑ j ∈ Finset.univ.erase i, Γ j * pairJxx (vx hN (w t)) (vy hN (w t)) i j * dx_seg j) +
        (∑ j ∈ Finset.univ.erase i, Γ j * pairJxy (vx hN (w t)) (vy hN (w t)) i j) * dy_seg i -
        (∑ j ∈ Finset.univ.erase i, Γ j * pairJxy (vx hN (w t)) (vy hN (w t)) i j * dy_seg j) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    linarith
  · set i : Fin N := ⟨r.1 - N + 1, by omega⟩
    have hterm : ∀ j ∈ Finset.univ.erase i,
        HasDerivAt
          (fun s => Γ j * (vy hN (w s) i - vy hN (w s) j) / distSq (vx hN (w s)) (vy hN (w s)) i j)
          (Γ j * (pairJxy (vx hN (w t)) (vy hN (w t)) i j * (dx_seg i - dx_seg j) +
                  (-pairJxx (vx hN (w t)) (vy hN (w t)) i j) * (dy_seg i - dy_seg j))) t := by
      intro j hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hne := hsep i j hij
      have hrew : (fun s => Γ j * (vy hN (w s) i - vy hN (w s) j) / distSq (vx hN (w s)) (vy hN (w s)) i j) =
          (fun s => Γ j * (((vy hN u i - vy hN u j) + s * (dy_seg i - dy_seg j)) /
            (((vx hN u i - vx hN u j) + s * (dx_seg i - dx_seg j)) ^ 2 +
             ((vy hN u i - vy hN u j) + s * (dy_seg i - dy_seg j)) ^ 2))) := by
        ext s; unfold distSq; rw [hvx_lin s i, hvx_lin s j, hvy_lin s i, hvy_lin s j]; ring
      rw [hrew]
      have hne' : ((vx hN u i - vx hN u j) + t * (dx_seg i - dx_seg j)) ^ 2 +
          ((vy hN u i - vy hN u j) + t * (dy_seg i - dy_seg j)) ^ 2 ≠ 0 := by
        unfold distSq at hne; rw [hvx_lin t i, hvx_lin t j, hvy_lin t i, hvy_lin t j] at hne
        convert hne using 1; ring
      have hd := (hasDerivAt_pair_y hne').const_mul (Γ j)
      refine hd.congr_deriv ?_
      unfold pairJxx pairJxy distSq
      rw [hvx_lin t i, hvx_lin t j, hvy_lin t i, hvy_lin t j]
      have ha : vx hN u i + t * dx_seg i - (vx hN u j + t * dx_seg j) =
          vx hN u i - vx hN u j + t * (dx_seg i - dx_seg j) := by ring
      have hb : vy hN u i + t * dy_seg i - (vy hN u j + t * dy_seg j) =
          vy hN u i - vy hN u j + t * (dy_seg i - dy_seg j) := by ring
      rw [ha, hb]; ring
    have hsum := HasDerivAt.fun_sum (u := Finset.univ.erase i) hterm
    have hlin : HasDerivAt (fun s => (1 : ℝ) * vy hN (w s) i) (dy_seg i) t := by
      have hrew : (fun s => (1 : ℝ) * vy hN (w s) i) = (fun s => vy hN u i + s * dy_seg i) := by
        ext s; rw [one_mul, hvy_lin]
      rw [hrew]; simpa using ((hasDerivAt_id t).mul_const (dy_seg i)).const_add (vy hN u i)
    refine (hsum.sub hlin).congr_deriv ?_
    rw [sum_gauge_split hN]
    have hx_block : ∑ l : Fin N, gaugeJ hN Γ (w t) r ⟨l.1, by omega⟩ * (v ⟨l.1, by omega⟩ - u ⟨l.1, by omega⟩) =
        (∑ j ∈ Finset.univ.erase i, Γ j * pairJxy (vx hN (w t)) (vy hN (w t)) i j) * dx_seg i -
        ∑ j ∈ Finset.univ.erase i, Γ j * pairJxy (vx hN (w t)) (vy hN (w t)) i j * dx_seg j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag : gaugeJ hN Γ (w t) r ⟨i.1, by omega⟩ * (v ⟨i.1, by omega⟩ - u ⟨i.1, by omega⟩) =
          (∑ j ∈ Finset.univ.erase i, Γ j * pairJxy (vx hN (w t)) (vy hN (w t)) i j) * dx_seg i := by
        rw [hdvx i]; unfold gaugeJ; simp only [hr, i.2, ↓reduceDIte]
        have hi_eq : (⟨i.1, i.2⟩ : Fin N) = i := rfl
        have hr_eq : (⟨r.1 - N + 1, by omega⟩ : Fin N) = i := rfl
        simp only [hi_eq, hr_eq, ↓reduceIte]
      have hoff : ∑ l ∈ Finset.univ.erase i,
          gaugeJ hN Γ (w t) r ⟨l.1, by omega⟩ * (v ⟨l.1, by omega⟩ - u ⟨l.1, by omega⟩) =
          -(∑ j ∈ Finset.univ.erase i, Γ j * pairJxy (vx hN (w t)) (vy hN (w t)) i j * dx_seg j) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro l hl
        have hne : l ≠ i := Finset.ne_of_mem_erase hl
        rw [hdvx l]; unfold gaugeJ; simp only [hr, l.2, ↓reduceDIte]
        have hl_eq : (⟨l.1, l.2⟩ : Fin N) = l := rfl
        have hne' : l ≠ ⟨r.1 - N + 1, by omega⟩ := hne
        simp only [hl_eq, hne', ↓reduceIte]; ring
      rw [hdiag, hoff]; ring
    have hy_block : ∑ l ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
        gaugeJ hN Γ (w t) r ⟨N + l.1 - 1, by omega⟩ *
          (v ⟨N + l.1 - 1, by omega⟩ - u ⟨N + l.1 - 1, by omega⟩) =
        ((∑ j ∈ Finset.univ.erase i, Γ j * (-pairJxx (vx hN (w t)) (vy hN (w t)) i j)) - 1) * dy_seg i -
        ∑ j ∈ Finset.univ.erase i, Γ j * (-pairJxx (vx hN (w t)) (vy hN (w t)) i j) * dy_seg j := by
      have hterm_eq : ∀ l ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
          gaugeJ hN Γ (w t) r ⟨N + l.1 - 1, by omega⟩ *
            (v ⟨N + l.1 - 1, by omega⟩ - u ⟨N + l.1 - 1, by omega⟩) =
          (if l = i then (∑ j ∈ Finset.univ.erase i, Γ j * (-pairJxx (vx hN (w t)) (vy hN (w t)) i j)) - 1
           else -(Γ l * (-pairJxx (vx hN (w t)) (vy hN (w t)) i l))) * dy_seg l := by
        intro l hl
        have hl0 : l.1 ≠ 0 := fun h0 => (Finset.ne_of_mem_erase hl) (Fin.ext h0)
        have hge : ¬ (N + l.1 - 1 < N) := by omega
        have hl_eq : (⟨N + l.1 - 1 - N + 1, by omega⟩ : Fin N) = l := Fin.ext (by dsimp; omega)
        rw [hdvy l hl0]; unfold gaugeJ; simp only [hr, hge, ↓reduceDIte]
        change (if (⟨N + l.1 - 1 - N + 1, by omega⟩ : Fin N) = i then _ else _) * dy_seg l = _
        rw [hl_eq]
      rw [Finset.sum_congr rfl hterm_eq]
      have hadd0 : (if (⟨0, by omega⟩ : Fin N) = i then
          (∑ j ∈ Finset.univ.erase i, Γ j * (-pairJxx (vx hN (w t)) (vy hN (w t)) i j)) - 1
          else -(Γ ⟨0, by omega⟩ * (-pairJxx (vx hN (w t)) (vy hN (w t)) i ⟨0, by omega⟩))) *
          dy_seg ⟨0, by omega⟩ = 0 := by rw [hdy0, mul_zero]
      have hfull : ∑ l : Fin N,
          (if l = i then (∑ j ∈ Finset.univ.erase i, Γ j * (-pairJxx (vx hN (w t)) (vy hN (w t)) i j)) - 1
           else -(Γ l * (-pairJxx (vx hN (w t)) (vy hN (w t)) i l))) * dy_seg l =
          ∑ l ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
          (if l = i then (∑ j ∈ Finset.univ.erase i, Γ j * (-pairJxx (vx hN (w t)) (vy hN (w t)) i j)) - 1
           else -(Γ l * (-pairJxx (vx hN (w t)) (vy hN (w t)) i l))) * dy_seg l := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N)), hadd0, zero_add]
      rw [← hfull, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have hoff : ∑ l ∈ Finset.univ.erase i,
          (if l = i then (∑ j ∈ Finset.univ.erase i, Γ j * (-pairJxx (vx hN (w t)) (vy hN (w t)) i j)) - 1
           else -(Γ l * (-pairJxx (vx hN (w t)) (vy hN (w t)) i l))) * dy_seg l =
          -(∑ j ∈ Finset.univ.erase i, Γ j * (-pairJxx (vx hN (w t)) (vy hN (w t)) i j) * dy_seg j) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro l hl
        simp only [Finset.ne_of_mem_erase hl, ↓reduceIte]; ring
      rw [hoff]; ring
    rw [hx_block, hy_block]
    have hdist : ∑ j ∈ Finset.univ.erase i,
        Γ j * (pairJxy (vx hN (w t)) (vy hN (w t)) i j * (dx_seg i - dx_seg j) +
               (-pairJxx (vx hN (w t)) (vy hN (w t)) i j) * (dy_seg i - dy_seg j)) =
        (∑ j ∈ Finset.univ.erase i, Γ j * pairJxy (vx hN (w t)) (vy hN (w t)) i j) * dx_seg i -
        (∑ j ∈ Finset.univ.erase i, Γ j * pairJxy (vx hN (w t)) (vy hN (w t)) i j * dx_seg j) +
        (∑ j ∈ Finset.univ.erase i, Γ j * (-pairJxx (vx hN (w t)) (vy hN (w t)) i j)) * dy_seg i -
        (∑ j ∈ Finset.univ.erase i, Γ j * (-pairJxx (vx hN (w t)) (vy hN (w t)) i j) * dy_seg j) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    linarith

/-! ## Section 3: Interval Evaluators, `VortexCert N`, Exact Certification & Perturbation Persistence -/

def vxIvl {N : ℕ} (hN : 2 ≤ N) (uI : Fin (2 * N - 1) → QIvl) (i : Fin N) : QIvl :=
  uI ⟨i.1, by omega⟩

def vyIvl {N : ℕ} (hN : 2 ≤ N) (uI : Fin (2 * N - 1) → QIvl) (i : Fin N) : QIvl :=
  if i.1 = 0 then QIvl.const 0 else uI ⟨N + i.1 - 1, by omega⟩

lemma vxIvl_sound {N : ℕ} (hN : 2 ≤ N) {u : Fin (2 * N - 1) → ℝ} {uI : Fin (2 * N - 1) → QIvl}
    (hu : ∀ k, (uI k).Mem (u k)) (i : Fin N) :
    (vxIvl hN uI i).Mem (vx hN u i) :=
  hu ⟨i.1, by omega⟩

lemma vyIvl_sound {N : ℕ} (hN : 2 ≤ N) {u : Fin (2 * N - 1) → ℝ} {uI : Fin (2 * N - 1) → QIvl}
    (hu : ∀ k, (uI k).Mem (u k)) (i : Fin N) :
    (vyIvl hN uI i).Mem (vy hN u i) := by
  unfold vyIvl vy
  split_ifs
  · simpa using QIvl.mem_const 0
  · exact hu ⟨N + i.1 - 1, by omega⟩

def distSqIvl {N : ℕ} (xI yI : Fin N → QIvl) (i j : Fin N) : QIvl :=
  ((xI i).sub (xI j)).sq.add ((yI i).sub (yI j)).sq

lemma distSqIvl_sound {N : ℕ} {x y : Fin N → ℝ} {xI yI : Fin N → QIvl}
    (hx : ∀ i, (xI i).Mem (x i)) (hy : ∀ i, (yI i).Mem (y i)) (i j : Fin N) :
    (distSqIvl xI yI i j).Mem (distSq x y i j) :=
  (((hx i).mem_sub (hx j)).mem_sq).mem_add (((hy i).mem_sub (hy j)).mem_sq)

def radSqIvl {N : ℕ} (xI yI : Fin N → QIvl) (i : Fin N) : QIvl :=
  (xI i).sq.add (yI i).sq

lemma radSqIvl_sound {N : ℕ} {x y : Fin N → ℝ} {xI yI : Fin N → QIvl}
    (hx : ∀ i, (xI i).Mem (x i)) (hy : ∀ i, (yI i).Mem (y i)) (i : Fin N) :
    (radSqIvl xI yI i).Mem (x i ^ 2 + y i ^ 2) :=
  ((hx i).mem_sq).mem_add ((hy i).mem_sq)

def vortexFxIvl {N : ℕ} (xI _yI : Fin N → QIvl) (invI : Fin N → Fin N → QIvl) (i : Fin N) : QIvl :=
  (QIvl.sumFin fun j : Fin N =>
    if j = i then QIvl.const 0 else ((xI i).sub (xI j)).mul (invI i j)).sub (xI i)

def vortexFyIvl {N : ℕ} (_xI yI : Fin N → QIvl) (invI : Fin N → Fin N → QIvl) (i : Fin N) : QIvl :=
  (QIvl.sumFin fun j : Fin N =>
    if j = i then QIvl.const 0 else ((yI i).sub (yI j)).mul (invI i j)).sub (yI i)

lemma vortexFxIvl_sound {N : ℕ} {x y : Fin N → ℝ} {xI yI : Fin N → QIvl}
    {invI : Fin N → Fin N → QIvl}
    (hx : ∀ i, (xI i).Mem (x i))
    (hinv : ∀ i j : Fin N, i ≠ j → (invI i j).Mem (1 / distSq x y i j)) (i : Fin N) :
    (vortexFxIvl xI yI invI i).Mem (vortexFx (fun _ => 1) 1 x y i) := by
  unfold vortexFxIvl vortexFx
  have hsum_eq : ∑ j ∈ Finset.univ.erase i, (1 : ℝ) * (x i - x j) / distSq x y i j =
      ∑ j : Fin N, if j = i then (0 : ℝ) else (x i - x j) * (1 / distSq x y i j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    apply Finset.sum_congr rfl; intro j hj
    simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]; ring
  have h1 : (QIvl.sumFin fun j : Fin N =>
      if j = i then QIvl.const 0 else ((xI i).sub (xI j)).mul (invI i j)).Mem
      (∑ j : Fin N, if j = i then (0 : ℝ) else (x i - x j) * (1 / distSq x y i j)) := by
    refine QIvl.mem_sumFin fun j => ?_
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte]; simpa using QIvl.mem_const 0
    · simp only [hji, ↓reduceIte]
      exact ((hx i).mem_sub (hx j)).mem_mul (hinv i j (Ne.symm hji))
  refine (h1.mem_sub (hx i)).congr ?_
  rw [hsum_eq, one_mul]

lemma vortexFyIvl_sound {N : ℕ} {x y : Fin N → ℝ} {xI yI : Fin N → QIvl}
    {invI : Fin N → Fin N → QIvl}
    (hy : ∀ i, (yI i).Mem (y i))
    (hinv : ∀ i j : Fin N, i ≠ j → (invI i j).Mem (1 / distSq x y i j)) (i : Fin N) :
    (vortexFyIvl xI yI invI i).Mem (vortexFy (fun _ => 1) 1 x y i) := by
  unfold vortexFyIvl vortexFy
  have hsum_eq : ∑ j ∈ Finset.univ.erase i, (1 : ℝ) * (y i - y j) / distSq x y i j =
      ∑ j : Fin N, if j = i then (0 : ℝ) else (y i - y j) * (1 / distSq x y i j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    apply Finset.sum_congr rfl; intro j hj
    simp only [Finset.ne_of_mem_erase hj, ↓reduceIte]; ring
  have h1 : (QIvl.sumFin fun j : Fin N =>
      if j = i then QIvl.const 0 else ((yI i).sub (yI j)).mul (invI i j)).Mem
      (∑ j : Fin N, if j = i then (0 : ℝ) else (y i - y j) * (1 / distSq x y i j)) := by
    refine QIvl.mem_sumFin fun j => ?_
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte]; simpa using QIvl.mem_const 0
    · simp only [hji, ↓reduceIte]
      exact ((hy i).mem_sub (hy j)).mem_mul (hinv i j (Ne.symm hji))
  refine (h1.mem_sub (hy i)).congr ?_
  rw [hsum_eq, one_mul]

def pairJxxIvl {N : ℕ} (xI yI : Fin N → QIvl) (invI : Fin N → Fin N → QIvl) (i j : Fin N) : QIvl :=
  (((yI i).sub (yI j)).sq.sub ((xI i).sub (xI j)).sq).mul (invI i j).sq

def pairJxyIvl {N : ℕ} (xI yI : Fin N → QIvl) (invI : Fin N → Fin N → QIvl) (i j : Fin N) : QIvl :=
  ((((xI i).sub (xI j)).mul ((yI i).sub (yI j))).scale (-2)).mul (invI i j).sq

lemma pairJxxIvl_sound {N : ℕ} {x y : Fin N → ℝ} {xI yI : Fin N → QIvl}
    {invI : Fin N → Fin N → QIvl}
    (hx : ∀ i, (xI i).Mem (x i)) (hy : ∀ i, (yI i).Mem (y i))
    (hinv : ∀ i j : Fin N, i ≠ j → (invI i j).Mem (1 / distSq x y i j))
    {i j : Fin N} (hij : i ≠ j) :
    (pairJxxIvl xI yI invI i j).Mem (pairJxx x y i j) := by
  unfold pairJxxIvl pairJxx
  have h1 := (((hy i).mem_sub (hy j)).mem_sq).mem_sub (((hx i).mem_sub (hx j)).mem_sq)
  have h2 := (hinv i j hij).mem_sq
  refine (h1.mem_mul h2).congr ?_
  rw [div_pow, one_pow]; ring

lemma pairJxyIvl_sound {N : ℕ} {x y : Fin N → ℝ} {xI yI : Fin N → QIvl}
    {invI : Fin N → Fin N → QIvl}
    (hx : ∀ i, (xI i).Mem (x i)) (hy : ∀ i, (yI i).Mem (y i))
    (hinv : ∀ i j : Fin N, i ≠ j → (invI i j).Mem (1 / distSq x y i j))
    {i j : Fin N} (hij : i ≠ j) :
    (pairJxyIvl xI yI invI i j).Mem (pairJxy x y i j) := by
  unfold pairJxyIvl pairJxy
  have h1 := (((hx i).mem_sub (hx j)).mem_mul ((hy i).mem_sub (hy j))).mem_scale (-2)
  have h2 := (hinv i j hij).mem_sq
  refine (h1.mem_mul h2).congr ?_
  rw [div_pow, one_pow]; push_cast; ring

def gaugeFIvl {N : ℕ} (hN : 2 ≤ N) (xI yI : Fin N → QIvl) (invI : Fin N → Fin N → QIvl)
    (r : Fin (2 * N - 1)) : QIvl :=
  if hr : r.1 < N then
    vortexFxIvl xI yI invI ⟨r.1, hr⟩
  else
    vortexFyIvl xI yI invI ⟨r.1 - N + 1, by omega⟩

def gaugeJIvl {N : ℕ} (hN : 2 ≤ N) (xI yI : Fin N → QIvl) (invI : Fin N → Fin N → QIvl)
    (r k : Fin (2 * N - 1)) : QIvl :=
  if hr : r.1 < N then
    let i : Fin N := ⟨r.1, hr⟩
    if hk : k.1 < N then
      let l : Fin N := ⟨k.1, hk⟩
      if l = i then
        (QIvl.sumFin fun j : Fin N =>
          if j = i then QIvl.const 0 else pairJxxIvl xI yI invI i j).sub (QIvl.const 1)
      else (pairJxxIvl xI yI invI i l).neg
    else
      let l : Fin N := ⟨k.1 - N + 1, by omega⟩
      if l = i then
        QIvl.sumFin fun j : Fin N =>
          if j = i then QIvl.const 0 else pairJxyIvl xI yI invI i j
      else (pairJxyIvl xI yI invI i l).neg
  else
    let i : Fin N := ⟨r.1 - N + 1, by omega⟩
    if hk : k.1 < N then
      let l : Fin N := ⟨k.1, hk⟩
      if l = i then
        QIvl.sumFin fun j : Fin N =>
          if j = i then QIvl.const 0 else pairJxyIvl xI yI invI i j
      else (pairJxyIvl xI yI invI i l).neg
    else
      let l : Fin N := ⟨k.1 - N + 1, by omega⟩
      if l = i then
        (QIvl.sumFin fun j : Fin N =>
          if j = i then QIvl.const 0 else (pairJxxIvl xI yI invI i j).neg).sub (QIvl.const 1)
      else pairJxxIvl xI yI invI i l

lemma gaugeJIvl_sound {N : ℕ} (hN : 2 ≤ N) {u : Fin (2 * N - 1) → ℝ}
    {xI yI : Fin N → QIvl} {invI : Fin N → Fin N → QIvl}
    (hx : ∀ i, (xI i).Mem (vx hN u i)) (hy : ∀ i, (yI i).Mem (vy hN u i))
    (hinv : ∀ i j : Fin N, i ≠ j → (invI i j).Mem (1 / distSq (vx hN u) (vy hN u) i j))
    (r k : Fin (2 * N - 1)) :
    (gaugeJIvl hN xI yI invI r k).Mem (gaugeJ hN (fun _ => 1) u r k) := by
  have hsum_er : ∀ (i : Fin N) (g : Fin N → ℝ) (gI : Fin N → QIvl),
      (∀ j, j ≠ i → (gI j).Mem (g j)) →
      (QIvl.sumFin fun j : Fin N => if j = i then QIvl.const 0 else gI j).Mem
        (∑ j ∈ Finset.univ.erase i, (1 : ℝ) * g j) := by
    intro i g gI hg
    have h1 : (QIvl.sumFin fun j : Fin N => if j = i then QIvl.const 0 else gI j).Mem
        (∑ j : Fin N, if j = i then (0 : ℝ) else g j) := by
      refine QIvl.mem_sumFin fun j => ?_
      by_cases hji : j = i
      · simp only [hji, ↓reduceIte]; simpa using QIvl.mem_const 0
      · simp only [hji, ↓reduceIte]; exact hg j hji
    refine h1.congr ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    apply Finset.sum_congr rfl; intro j hj
    simp only [Finset.ne_of_mem_erase hj, ↓reduceIte, one_mul]
  unfold gaugeJIvl gaugeJ
  by_cases hr : r.1 < N
  · simp only [hr, ↓reduceDIte]
    by_cases hk : k.1 < N
    · simp only [hk, ↓reduceDIte]
      by_cases hli : (⟨k.1, hk⟩ : Fin N) = ⟨r.1, hr⟩
      · simp only [hli, ↓reduceIte]
        exact ((hsum_er _ _ _ fun j hji => pairJxxIvl_sound hx hy hinv hji.symm).mem_sub
          (QIvl.mem_const 1)).congr (by simp)
      · simp only [hli, ↓reduceIte]
        exact (pairJxxIvl_sound hx hy hinv (Ne.symm hli)).mem_neg.congr (by ring)
    · simp only [hk, ↓reduceDIte]
      by_cases hli : (⟨k.1 - N + 1, by omega⟩ : Fin N) = ⟨r.1, hr⟩
      · simp only [hli, ↓reduceIte]
        exact hsum_er _ _ _ fun j hji => pairJxyIvl_sound hx hy hinv hji.symm
      · simp only [hli, ↓reduceIte]
        exact (pairJxyIvl_sound hx hy hinv (Ne.symm hli)).mem_neg.congr (by ring)
  · simp only [hr, ↓reduceDIte]
    by_cases hk : k.1 < N
    · simp only [hk, ↓reduceDIte]
      by_cases hli : (⟨k.1, hk⟩ : Fin N) = ⟨r.1 - N + 1, by omega⟩
      · simp only [hli, ↓reduceIte]
        exact hsum_er _ _ _ fun j hji => pairJxyIvl_sound hx hy hinv hji.symm
      · simp only [hli, ↓reduceIte]
        exact (pairJxyIvl_sound hx hy hinv (Ne.symm hli)).mem_neg.congr (by ring)
    · simp only [hk, ↓reduceDIte]
      by_cases hli : (⟨k.1 - N + 1, by omega⟩ : Fin N) = ⟨r.1 - N + 1, by omega⟩
      · simp only [hli, ↓reduceIte]
        exact ((hsum_er _ _ _ fun j hji => (pairJxxIvl_sound hx hy hinv hji.symm).mem_neg).mem_sub
          (QIvl.mem_const 1)).congr (by simp)
      · simp only [hli, ↓reduceIte]
        exact (pairJxxIvl_sound hx hy hinv (Ne.symm hli)).congr (by ring)

/-- Complete pure-`Int` $(2N-1)$-DOF Krawczyk certificate for a planar $N$-vortex crystal.
Checks contraction `≤ 1/4` and center step `≤ δ/4` so that BOTH exact identical-vortex
certification (`Γ = 1`) AND open-neighborhood circulation-perturbation persistence
(`∀ j, |Γ j - 1| ≤ ε`) follow from the SAME certificate! -/
structure VortexCert (N : ℕ) where
  x0 : Fin (2 * N - 1) → ℚ
  δ : ℚ
  DA : ℕ
  DB : ℕ
  DF : ℕ
  DJ : ℕ
  A_num : Fin (2 * N - 1) → Fin (2 * N - 1) → ℤ
  B0_num : Fin (2 * N - 1) → Fin (2 * N - 1) → ℤ
  F0_lo : Fin (2 * N - 1) → ℤ
  F0_hi : Fin (2 * N - 1) → ℤ
  J_lo : Fin (2 * N - 1) → Fin (2 * N - 1) → ℤ
  J_hi : Fin (2 * N - 1) → Fin (2 * N - 1) → ℤ
  invC : Fin N → Fin N → QIvl
  invB : Fin N → Fin N → QIvl

def VortexCert.x0R {N : ℕ} (C : VortexCert N) : Fin (2 * N - 1) → ℝ :=
  fun k => (C.x0 k : ℝ)

def VortexCert.boxIvl {N : ℕ} (C : VortexCert N) : Fin (2 * N - 1) → QIvl :=
  fun k => ⟨C.x0 k - C.δ, C.x0 k + C.δ⟩

def VortexCert.ptIvl {N : ℕ} (C : VortexCert N) : Fin (2 * N - 1) → QIvl :=
  fun k => QIvl.const (C.x0 k)

def VortexCert.radSqBox {N : ℕ} (hN : 2 ≤ N) (C : VortexCert N) : Fin N → QIvl :=
  radSqIvl (vxIvl hN C.boxIvl) (vyIvl hN C.boxIvl)

lemma mem_boxIvl_of_closedBox {N : ℕ} {C : VortexCert N} {u : Fin (2 * N - 1) → ℝ}
    (hu : u ∈ closedBox C.x0R (C.δ : ℝ)) (k : Fin (2 * N - 1)) :
    (C.boxIvl k).Mem (u k) := by
  have hk := abs_le.mp (hu k)
  unfold VortexCert.x0R at hk
  simp only [VortexCert.boxIvl, QIvl.Mem, Rat.cast_sub, Rat.cast_add]
  constructor <;> linarith

/-- Purely decidable Boolean validator (checked purely by `decide +kernel`).
Uses quarter-contraction (`≤ 1/4`) and quarter-step (`≤ δ/4`) for simultaneous perturbation
persistence! -/
def VortexCert.valid {N : ℕ} (hN : 2 ≤ N) (C : VortexCert N) : Bool :=
  let d := 2 * N - 1
  let hpos : Bool :=
    decide ((0 : ℚ) < C.δ) &&
    decide (0 < C.DA) && decide (0 < C.DB) && decide (0 < C.DF) && decide (0 < C.DJ) &&
    (decide ((0 : ℚ) < (C.boxIvl ⟨0, by omega⟩).lo) || decide ((C.boxIvl ⟨0, by omega⟩).hi < 0))
  let xC := vxIvl hN C.ptIvl
  let yC := vyIvl hN C.ptIvl
  let xB := vxIvl hN C.boxIvl
  let yB := vyIvl hN C.boxIvl
  let hinvC : Bool :=
    finAll fun i : Fin N =>
      finAll fun j : Fin N =>
        if i = j then true
        else
          let rI := distSqIvl xC yC i j
          let wI := C.invC i j
          decide ((0 : ℚ) < rI.lo) &&
          decide (wI.lo * rI.hi ≤ 1) && decide (1 ≤ wI.hi * rI.lo)
  let hinvB : Bool :=
    finAll fun i : Fin N =>
      finAll fun j : Fin N =>
        if i = j then true
        else
          let rI := distSqIvl xB yB i j
          let wI := C.invB i j
          decide ((0 : ℚ) < rI.lo) &&
          decide (wI.lo * rI.hi ≤ 1) && decide (1 ≤ wI.hi * rI.lo)
  let hF0 : Bool :=
    finAll fun r : Fin d =>
      (gaugeFIvl hN xC yC C.invC r).subIntScaled (C.F0_lo r) (C.F0_hi r) C.DF
  let hJ : Bool :=
    finAll fun r : Fin d =>
      finAll fun k : Fin d =>
        (gaugeJIvl hN xB yB C.invB r k).subIntScaled (C.J_lo r k) (C.J_hi r k) C.DJ
  let hstep : Bool :=
    finAll fun i : Fin d =>
      let lo : ℤ := ∑ k : Fin d, intScaleLo (C.A_num i k) (C.F0_lo k) (C.F0_hi k)
      let hi : ℤ := ∑ k : Fin d, intScaleHi (C.A_num i k) (C.F0_lo k) (C.F0_hi k)
      decide (((intAbsMax lo hi : ℤ) : ℚ) * 4 ≤ C.δ * ((C.DA : ℚ) * (C.DF : ℚ)))
  let hcontr : Bool :=
    let scaleAJ : ℤ := (C.DA : ℤ) * (C.DJ : ℤ)
    finAll fun i : Fin d =>
      let rowSum : ℤ := ∑ j : Fin d,
        let pLo : ℤ := ∑ k : Fin d, intScaleLo (C.A_num i k) (C.J_lo k j) (C.J_hi k j)
        let pHi : ℤ := ∑ k : Fin d, intScaleHi (C.A_num i k) (C.J_lo k j) (C.J_hi k j)
        let idv : ℤ := if i = j then scaleAJ else 0
        intAbsMax (idv - pHi) (idv - pLo)
      decide (rowSum * 4 ≤ scaleAJ)
  let hinvA : Bool :=
    let scaleBA : ℤ := (C.DB : ℤ) * (C.DA : ℤ)
    finAll fun i : Fin d =>
      let rowSum : ℤ := ∑ j : Fin d,
        let prod : ℤ := ∑ k : Fin d, C.B0_num i k * C.A_num k j
        let idv : ℤ := if i = j then scaleBA else 0
        intAbsMax (idv - prod) (idv - prod)
      decide (rowSum * 2 ≤ scaleBA)
  hpos && hinvC && hinvB && hF0 && hJ && hstep && hcontr && hinvA

/-- Core sound extraction from `C.valid hN = true` (reused for BOTH `Γ = 1` AND perturbed `Γ`). -/
lemma vortexCert_extract {N : ℕ} (hN : 2 ≤ N) (C : VortexCert N) (hvalid : C.valid hN = true) :
    (0 < (C.δ : ℝ)) ∧
    (0 < (C.DA : ℝ)) ∧ (0 < (C.DB : ℝ)) ∧ (0 < (C.DF : ℝ)) ∧ (0 < (C.DJ : ℝ)) ∧
    (∀ u ∈ closedBox C.x0R (C.δ : ℝ), vx hN u ⟨0, by omega⟩ ≠ 0) ∧
    (∀ u ∈ closedBox C.x0R (C.δ : ℝ), ∀ i j : Fin N, i ≠ j →
      distSq (vx hN u) (vy hN u) i j ≠ 0 ∧
      (C.invB i j).Mem (1 / distSq (vx hN u) (vy hN u) i j)) ∧
    (∀ i : Fin (2 * N - 1),
      |∑ k : Fin (2 * N - 1), ((C.A_num i k : ℝ) / (C.DA : ℝ)) *
        gaugeF hN (fun _ => 1) C.x0R k| ≤ (C.δ : ℝ) / 4) ∧
    (∀ u ∈ closedBox C.x0R (C.δ : ℝ), ∀ i : Fin (2 * N - 1),
      ∑ j : Fin (2 * N - 1),
        |(if i = j then (1 : ℝ) else 0) -
          ∑ k : Fin (2 * N - 1), ((C.A_num i k : ℝ) / (C.DA : ℝ)) *
            gaugeJ hN (fun _ => 1) u k j| ≤ 1 / 4) ∧
    (∀ i : Fin (2 * N - 1),
      ∑ j : Fin (2 * N - 1),
        |(if i = j then (1 : ℝ) else 0) -
          ∑ k : Fin (2 * N - 1), ((C.B0_num i k : ℝ) / (C.DB : ℝ)) *
            ((C.A_num k j : ℝ) / (C.DA : ℝ))| ≤ 1 / 2) := by
  unfold VortexCert.valid at hvalid
  simp only [Bool.and_eq_true] at hvalid
  rcases hvalid with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hδ_b, hDA_b⟩, hDB_b⟩, hDF_b⟩, hDJ_b⟩, hx0_b⟩,
    hinvC_b⟩, hinvB_b⟩, hF0_b⟩, hJ_b⟩, hstep_b⟩, hcontr_b⟩, hinvA_b⟩
  have hδQ : (0 : ℚ) < C.δ := of_decide_eq_true hδ_b
  have hδR : (0 : ℝ) < (C.δ : ℝ) := by exact_mod_cast hδQ
  have hDA : 0 < C.DA := of_decide_eq_true hDA_b
  have hDB : 0 < C.DB := of_decide_eq_true hDB_b
  have hDF : 0 < C.DF := of_decide_eq_true hDF_b
  have hDJ : 0 < C.DJ := of_decide_eq_true hDJ_b
  have hDAR : (0 : ℝ) < (C.DA : ℝ) := by exact_mod_cast hDA
  have hDBR : (0 : ℝ) < (C.DB : ℝ) := by exact_mod_cast hDB
  have hDFR : (0 : ℝ) < (C.DF : ℝ) := by exact_mod_cast hDF
  have hDJR : (0 : ℝ) < (C.DJ : ℝ) := by exact_mod_cast hDJ
  have hu_box : ∀ u ∈ closedBox C.x0R (C.δ : ℝ), ∀ k : Fin (2 * N - 1),
      (C.boxIvl k).Mem (u k) := fun u hu k => mem_boxIvl_of_closedBox hu k
  have hx0_pt : ∀ k : Fin (2 * N - 1), (C.ptIvl k).Mem (C.x0R k) := fun k =>
    QIvl.mem_const (C.x0 k)
  have hx0_ne : ∀ u ∈ closedBox C.x0R (C.δ : ℝ), vx hN u ⟨0, by omega⟩ ≠ 0 := by
    intro u hu
    exact QIvl.ne_zero_of_pos_or_neg (hu_box u hu ⟨0, by omega⟩) hx0_b
  have hsep_box : ∀ u ∈ closedBox C.x0R (C.δ : ℝ), ∀ i j : Fin N, i ≠ j →
      distSq (vx hN u) (vy hN u) i j ≠ 0 ∧
      (C.invB i j).Mem (1 / distSq (vx hN u) (vy hN u) i j) := by
    intro u hu i j hij
    have h2 := finAll_eq_true (finAll_eq_true hinvB_b i) j
    simp only [hij, ↓reduceIte, Bool.and_eq_true] at h2
    rcases h2 with ⟨⟨hrlo_b, hlo_b⟩, hhi_b⟩
    have hrlo : (0 : ℚ) < (distSqIvl (vxIvl hN C.boxIvl) (vyIvl hN C.boxIvl) i j).lo :=
      of_decide_eq_true hrlo_b
    have hmem_r : (distSqIvl (vxIvl hN C.boxIvl) (vyIvl hN C.boxIvl) i j).Mem
        (distSq (vx hN u) (vy hN u) i j) :=
      distSqIvl_sound (vxIvl_sound hN (hu_box u hu)) (vyIvl_sound hN (hu_box u hu)) i j
    have hrloR : (0 : ℝ) < ((distSqIvl (vxIvl hN C.boxIvl) (vyIvl hN C.boxIvl) i j).lo : ℝ) := by
      exact_mod_cast hrlo
    have hpos : 0 < distSq (vx hN u) (vy hN u) i j := lt_of_lt_of_le hrloR hmem_r.1
    exact ⟨hpos.ne', QIvl.mem_inv hmem_r hrlo (of_decide_eq_true hlo_b) (of_decide_eq_true hhi_b)⟩
  have hinvC_mem : ∀ i j : Fin N, i ≠ j →
      (C.invC i j).Mem (1 / distSq (vx hN C.x0R) (vy hN C.x0R) i j) := by
    intro i j hij
    have h2 := finAll_eq_true (finAll_eq_true hinvC_b i) j
    simp only [hij, ↓reduceIte, Bool.and_eq_true] at h2
    rcases h2 with ⟨⟨hrlo_b, hlo_b⟩, hhi_b⟩
    have hmem_r := distSqIvl_sound (vxIvl_sound hN hx0_pt) (vyIvl_sound hN hx0_pt) i j
    exact QIvl.mem_inv hmem_r (of_decide_eq_true hrlo_b) (of_decide_eq_true hlo_b) (of_decide_eq_true hhi_b)
  have hF0_mem : ∀ r : Fin (2 * N - 1),
      (C.F0_lo r : ℝ) ≤ gaugeF hN (fun _ => 1) C.x0R r * (C.DF : ℝ) ∧
      gaugeF hN (fun _ => 1) C.x0R r * (C.DF : ℝ) ≤ (C.F0_hi r : ℝ) := by
    intro r
    have hsub := finAll_eq_true hF0_b r
    have hmem : (gaugeFIvl hN (vxIvl hN C.ptIvl) (vyIvl hN C.ptIvl) C.invC r).Mem
        (gaugeF hN (fun _ => 1) C.x0R r) := by
      unfold gaugeFIvl gaugeF
      split_ifs
      · exact vortexFxIvl_sound (vxIvl_sound hN hx0_pt) hinvC_mem _
      · exact vortexFyIvl_sound (vyIvl_sound hN hx0_pt) hinvC_mem _
    exact hmem.of_subIntScaled hDF hsub
  have hJ_mem : ∀ u ∈ closedBox C.x0R (C.δ : ℝ), ∀ r k : Fin (2 * N - 1),
      (C.J_lo r k : ℝ) ≤ gaugeJ hN (fun _ => 1) u r k * (C.DJ : ℝ) ∧
      gaugeJ hN (fun _ => 1) u r k * (C.DJ : ℝ) ≤ (C.J_hi r k : ℝ) := by
    intro u hu r k
    have hsub := finAll_eq_true (finAll_eq_true hJ_b r) k
    have hmem := gaugeJIvl_sound hN (vxIvl_sound hN (hu_box u hu)) (vyIvl_sound hN (hu_box u hu))
      (fun i j hij => (hsep_box u hu i j hij).2) r k
    exact hmem.of_subIntScaled hDJ hsub
  have hstep : ∀ i : Fin (2 * N - 1),
      |∑ k : Fin (2 * N - 1), ((C.A_num i k : ℝ) / (C.DA : ℝ)) *
        gaugeF hN (fun _ => 1) C.x0R k| ≤ (C.δ : ℝ) / 4 := by
    intro i
    have hiQ : ((intAbsMax
        (∑ k : Fin (2 * N - 1), intScaleLo (C.A_num i k) (C.F0_lo k) (C.F0_hi k))
        (∑ k : Fin (2 * N - 1), intScaleHi (C.A_num i k) (C.F0_lo k) (C.F0_hi k)) : ℤ) : ℚ) * 4 ≤
        C.δ * ((C.DA : ℚ) * (C.DF : ℚ)) :=
      of_decide_eq_true (finAll_eq_true hstep_b i)
    have hiR : ((intAbsMax
        (∑ k : Fin (2 * N - 1), intScaleLo (C.A_num i k) (C.F0_lo k) (C.F0_hi k))
        (∑ k : Fin (2 * N - 1), intScaleHi (C.A_num i k) (C.F0_lo k) (C.F0_hi k)) : ℤ) : ℝ) * 4 ≤
        (C.δ : ℝ) * ((C.DA : ℝ) * (C.DF : ℝ)) := by exact_mod_cast hiQ
    have hS_lo : ((∑ k : Fin (2 * N - 1), intScaleLo (C.A_num i k) (C.F0_lo k) (C.F0_hi k) : ℤ) : ℝ) ≤
        ∑ k : Fin (2 * N - 1), (C.A_num i k : ℝ) * (gaugeF hN (fun _ => 1) C.x0R k * (C.DF : ℝ)) := by
      push_cast; exact Finset.sum_le_sum fun k _ => (intScale_bounds (hF0_mem k).1 (hF0_mem k).2).1
    have hS_hi : ∑ k : Fin (2 * N - 1), (C.A_num i k : ℝ) * (gaugeF hN (fun _ => 1) C.x0R k * (C.DF : ℝ)) ≤
        ((∑ k : Fin (2 * N - 1), intScaleHi (C.A_num i k) (C.F0_lo k) (C.F0_hi k) : ℤ) : ℝ) := by
      push_cast; exact Finset.sum_le_sum fun k _ => (intScale_bounds (hF0_mem k).1 (hF0_mem k).2).2
    have habs := abs_le_intAbsMax hS_lo hS_hi
    have hrew : ∑ k : Fin (2 * N - 1), ((C.A_num i k : ℝ) / (C.DA : ℝ)) * gaugeF hN (fun _ => 1) C.x0R k =
        (∑ k : Fin (2 * N - 1), (C.A_num i k : ℝ) * (gaugeF hN (fun _ => 1) C.x0R k * (C.DF : ℝ))) /
          ((C.DA : ℝ) * (C.DF : ℝ)) := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro k _
      field_simp [hDAR.ne', hDFR.ne']
    rw [hrew, abs_div, abs_of_pos (mul_pos hDAR hDFR), div_le_iff₀ (mul_pos hDAR hDFR)]
    linarith
  have hcontr : ∀ u ∈ closedBox C.x0R (C.δ : ℝ), ∀ i : Fin (2 * N - 1),
      ∑ j : Fin (2 * N - 1),
        |(if i = j then (1 : ℝ) else 0) -
          ∑ k : Fin (2 * N - 1), ((C.A_num i k : ℝ) / (C.DA : ℝ)) *
            gaugeJ hN (fun _ => 1) u k j| ≤ 1 / 4 := by
    intro u hu i
    let scaleAJ : ℤ := (C.DA : ℤ) * (C.DJ : ℤ)
    have hscR : (scaleAJ : ℝ) = (C.DA : ℝ) * (C.DJ : ℝ) := by simp [scaleAJ]
    have hsc_pos : (0 : ℝ) < (scaleAJ : ℝ) := by rw [hscR]; exact mul_pos hDAR hDJR
    have hrowZ : (∑ j : Fin (2 * N - 1),
        intAbsMax ((if i = j then scaleAJ else 0) -
          ∑ k : Fin (2 * N - 1), intScaleHi (C.A_num i k) (C.J_lo k j) (C.J_hi k j))
          ((if i = j then scaleAJ else 0) -
          ∑ k : Fin (2 * N - 1), intScaleLo (C.A_num i k) (C.J_lo k j) (C.J_hi k j))) * 4 ≤ scaleAJ :=
      of_decide_eq_true (finAll_eq_true hcontr_b i)
    have hrowR : (∑ j : Fin (2 * N - 1),
        (intAbsMax ((if i = j then scaleAJ else 0) -
          ∑ k : Fin (2 * N - 1), intScaleHi (C.A_num i k) (C.J_lo k j) (C.J_hi k j))
          ((if i = j then scaleAJ else 0) -
          ∑ k : Fin (2 * N - 1), intScaleLo (C.A_num i k) (C.J_lo k j) (C.J_hi k j)) : ℝ)) * 4 ≤
        (scaleAJ : ℝ) := by exact_mod_cast hrowZ
    have hterm : ∀ j : Fin (2 * N - 1),
        |(if i = j then (1 : ℝ) else 0) -
          ∑ k : Fin (2 * N - 1), ((C.A_num i k : ℝ) / (C.DA : ℝ)) * gaugeJ hN (fun _ => 1) u k j| ≤
        (intAbsMax ((if i = j then scaleAJ else 0) -
          ∑ k : Fin (2 * N - 1), intScaleHi (C.A_num i k) (C.J_lo k j) (C.J_hi k j))
          ((if i = j then scaleAJ else 0) -
          ∑ k : Fin (2 * N - 1), intScaleLo (C.A_num i k) (C.J_lo k j) (C.J_hi k j)) : ℝ) /
          (scaleAJ : ℝ) := by
      intro j
      have hpLo : ((∑ k : Fin (2 * N - 1), intScaleLo (C.A_num i k) (C.J_lo k j) (C.J_hi k j) : ℤ) : ℝ) ≤
          ∑ k : Fin (2 * N - 1), (C.A_num i k : ℝ) * (gaugeJ hN (fun _ => 1) u k j * (C.DJ : ℝ)) := by
        push_cast; exact Finset.sum_le_sum fun k _ => (intScale_bounds (hJ_mem u hu k j).1 (hJ_mem u hu k j).2).1
      have hpHi : ∑ k : Fin (2 * N - 1), (C.A_num i k : ℝ) * (gaugeJ hN (fun _ => 1) u k j * (C.DJ : ℝ)) ≤
          ((∑ k : Fin (2 * N - 1), intScaleHi (C.A_num i k) (C.J_lo k j) (C.J_hi k j) : ℤ) : ℝ) := by
        push_cast; exact Finset.sum_le_sum fun k _ => (intScale_bounds (hJ_mem u hu k j).1 (hJ_mem u hu k j).2).2
      have hidv : (((if i = j then scaleAJ else 0 : ℤ) : ℝ)) =
          (if i = j then (1 : ℝ) else 0) * (scaleAJ : ℝ) := by split_ifs <;> simp
      have hlo' : (((if i = j then scaleAJ else 0) -
            ∑ k : Fin (2 * N - 1), intScaleHi (C.A_num i k) (C.J_lo k j) (C.J_hi k j) : ℤ) : ℝ) ≤
          (if i = j then (1 : ℝ) else 0) * (scaleAJ : ℝ) -
            ∑ k : Fin (2 * N - 1), (C.A_num i k : ℝ) * (gaugeJ hN (fun _ => 1) u k j * (C.DJ : ℝ)) := by
        rw [Int.cast_sub, hidv]; linarith
      have hhi' : (if i = j then (1 : ℝ) else 0) * (scaleAJ : ℝ) -
            ∑ k : Fin (2 * N - 1), (C.A_num i k : ℝ) * (gaugeJ hN (fun _ => 1) u k j * (C.DJ : ℝ)) ≤
          (((if i = j then scaleAJ else 0) -
            ∑ k : Fin (2 * N - 1), intScaleLo (C.A_num i k) (C.J_lo k j) (C.J_hi k j) : ℤ) : ℝ) := by
        rw [Int.cast_sub, hidv]; linarith
      have habs := abs_le_intAbsMax hlo' hhi'
      have hrew : (if i = j then (1 : ℝ) else 0) -
            ∑ k : Fin (2 * N - 1), ((C.A_num i k : ℝ) / (C.DA : ℝ)) * gaugeJ hN (fun _ => 1) u k j =
          ((if i = j then (1 : ℝ) else 0) * (scaleAJ : ℝ) -
            ∑ k : Fin (2 * N - 1), (C.A_num i k : ℝ) * (gaugeJ hN (fun _ => 1) u k j * (C.DJ : ℝ))) /
            (scaleAJ : ℝ) := by
        rw [sub_div, mul_div_cancel_right₀ _ hsc_pos.ne', Finset.sum_div]
        congr 1; apply Finset.sum_congr rfl; intro k _
        rw [hscR]; field_simp [hDAR.ne', hDJR.ne']
      rw [hrew, abs_div, abs_of_pos hsc_pos]
      exact div_le_div_of_nonneg_right habs hsc_pos.le
    calc ∑ j : Fin (2 * N - 1),
          |(if i = j then (1 : ℝ) else 0) -
            ∑ k : Fin (2 * N - 1), ((C.A_num i k : ℝ) / (C.DA : ℝ)) * gaugeJ hN (fun _ => 1) u k j|
        ≤ ∑ j : Fin (2 * N - 1),
          (intAbsMax ((if i = j then scaleAJ else 0) -
            ∑ k : Fin (2 * N - 1), intScaleHi (C.A_num i k) (C.J_lo k j) (C.J_hi k j))
            ((if i = j then scaleAJ else 0) -
            ∑ k : Fin (2 * N - 1), intScaleLo (C.A_num i k) (C.J_lo k j) (C.J_hi k j)) : ℝ) /
            (scaleAJ : ℝ) := Finset.sum_le_sum fun j _ => hterm j
      _ = (∑ j : Fin (2 * N - 1),
          (intAbsMax ((if i = j then scaleAJ else 0) -
            ∑ k : Fin (2 * N - 1), intScaleHi (C.A_num i k) (C.J_lo k j) (C.J_hi k j))
            ((if i = j then scaleAJ else 0) -
            ∑ k : Fin (2 * N - 1), intScaleLo (C.A_num i k) (C.J_lo k j) (C.J_hi k j)) : ℝ)) /
            (scaleAJ : ℝ) := (Finset.sum_div _ _ _).symm
      _ ≤ 1 / 4 := by rw [div_le_iff₀ hsc_pos]; linarith
  have hinvA : ∀ i : Fin (2 * N - 1),
      ∑ j : Fin (2 * N - 1),
        |(if i = j then (1 : ℝ) else 0) -
          ∑ k : Fin (2 * N - 1), ((C.B0_num i k : ℝ) / (C.DB : ℝ)) *
            ((C.A_num k j : ℝ) / (C.DA : ℝ))| ≤ 1 / 2 := by
    intro i
    let scaleBA : ℤ := (C.DB : ℤ) * (C.DA : ℤ)
    have hscR : (scaleBA : ℝ) = (C.DB : ℝ) * (C.DA : ℝ) := by simp [scaleBA]
    have hsc_pos : (0 : ℝ) < (scaleBA : ℝ) := by rw [hscR]; exact mul_pos hDBR hDAR
    have hrowZ : (∑ j : Fin (2 * N - 1),
        intAbsMax ((if i = j then scaleBA else 0) - ∑ k : Fin (2 * N - 1), C.B0_num i k * C.A_num k j)
          ((if i = j then scaleBA else 0) - ∑ k : Fin (2 * N - 1), C.B0_num i k * C.A_num k j)) * 2 ≤
        scaleBA :=
      of_decide_eq_true (finAll_eq_true hinvA_b i)
    have hrowR : (∑ j : Fin (2 * N - 1),
        (intAbsMax ((if i = j then scaleBA else 0) - ∑ k : Fin (2 * N - 1), C.B0_num i k * C.A_num k j)
          ((if i = j then scaleBA else 0) - ∑ k : Fin (2 * N - 1), C.B0_num i k * C.A_num k j) : ℝ)) * 2 ≤
        (scaleBA : ℝ) := by exact_mod_cast hrowZ
    have hterm : ∀ j : Fin (2 * N - 1),
        |(if i = j then (1 : ℝ) else 0) -
          ∑ k : Fin (2 * N - 1), ((C.B0_num i k : ℝ) / (C.DB : ℝ)) * ((C.A_num k j : ℝ) / (C.DA : ℝ))| ≤
        (intAbsMax ((if i = j then scaleBA else 0) - ∑ k : Fin (2 * N - 1), C.B0_num i k * C.A_num k j)
          ((if i = j then scaleBA else 0) - ∑ k : Fin (2 * N - 1), C.B0_num i k * C.A_num k j) : ℝ) /
          (scaleBA : ℝ) := by
      intro j
      have hidv : (((if i = j then scaleBA else 0 : ℤ) : ℝ)) =
          (if i = j then (1 : ℝ) else 0) * (scaleBA : ℝ) := by split_ifs <;> simp
      have heq : (((if i = j then scaleBA else 0) -
            ∑ k : Fin (2 * N - 1), C.B0_num i k * C.A_num k j : ℤ) : ℝ) =
          (if i = j then (1 : ℝ) else 0) * (scaleBA : ℝ) -
            ∑ k : Fin (2 * N - 1), (C.B0_num i k : ℝ) * (C.A_num k j : ℝ) := by
        rw [Int.cast_sub, hidv]; simp
      have habs := abs_le_intAbsMax heq.le heq.ge
      have hrew : (if i = j then (1 : ℝ) else 0) -
            ∑ k : Fin (2 * N - 1), ((C.B0_num i k : ℝ) / (C.DB : ℝ)) * ((C.A_num k j : ℝ) / (C.DA : ℝ)) =
          ((if i = j then (1 : ℝ) else 0) * (scaleBA : ℝ) -
            ∑ k : Fin (2 * N - 1), (C.B0_num i k : ℝ) * (C.A_num k j : ℝ)) / (scaleBA : ℝ) := by
        rw [sub_div, mul_div_cancel_right₀ _ hsc_pos.ne', Finset.sum_div]
        congr 1; apply Finset.sum_congr rfl; intro k _
        rw [hscR]; field_simp [hDBR.ne', hDAR.ne']
      rw [hrew, abs_div, abs_of_pos hsc_pos]
      exact div_le_div_of_nonneg_right habs hsc_pos.le
    calc ∑ j : Fin (2 * N - 1),
          |(if i = j then (1 : ℝ) else 0) -
            ∑ k : Fin (2 * N - 1), ((C.B0_num i k : ℝ) / (C.DB : ℝ)) * ((C.A_num k j : ℝ) / (C.DA : ℝ))|
        ≤ (∑ j : Fin (2 * N - 1),
          (intAbsMax ((if i = j then scaleBA else 0) - ∑ k : Fin (2 * N - 1), C.B0_num i k * C.A_num k j)
            ((if i = j then scaleBA else 0) - ∑ k : Fin (2 * N - 1), C.B0_num i k * C.A_num k j) : ℝ)) /
          (scaleBA : ℝ) := by rw [Finset.sum_div]; exact Finset.sum_le_sum fun j _ => hterm j
      _ ≤ 1 / 2 := by rw [div_le_iff₀ hsc_pos]; linarith
  exact ⟨hδR, hDAR, hDBR, hDFR, hDJR, hx0_ne, hsep_box, hstep, hcontr, hinvA⟩

/-- **Exact Identical-Vortex Certification Theorem (All $N \ge 2$):**
If `C.valid hN = true` (checked purely by `decide +kernel`), then there exists an exact
nondegenerate relative equilibrium `u ∈ closedBox C.x0R C.δ` satisfying ALL $2N$ literal
Cartesian equations (`IsIdenticalVortexRE`) with invertible $(2N-1) \times (2N-1)$ Jacobian. -/
theorem certify_vortex_root {N : ℕ} [NeZero N] (hN : 2 ≤ N) (C : VortexCert N)
    (hvalid : C.valid hN = true) :
    ∃ u ∈ closedBox C.x0R (C.δ : ℝ),
      IsIdenticalVortexRE (vx hN u) (vy hN u) ∧
      (∀ v : Fin (2 * N - 1) → ℝ,
        (∀ r : Fin (2 * N - 1), ∑ k : Fin (2 * N - 1), gaugeJ hN (fun _ => 1) u r k * v k = 0) →
        v = 0) := by
  rcases vortexCert_extract hN C hvalid with
    ⟨hδR, _, _, _, _, hx0_ne, hsep_box, hstep, hcontr, hinvA⟩
  let A : Fin (2 * N - 1) → Fin (2 * N - 1) → ℝ := fun i k => (C.A_num i k : ℝ) / (C.DA : ℝ)
  let B0 : Fin (2 * N - 1) → Fin (2 * N - 1) → ℝ := fun i k => (C.B0_num i k : ℝ) / (C.DB : ℝ)
  have hderiv : ∀ x ∈ closedBox C.x0R (C.δ : ℝ), ∀ y ∈ closedBox C.x0R (C.δ : ℝ),
      ∀ r : Fin (2 * N - 1), ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s => gaugeF hN (fun _ => 1) (fun l => x l + s * (y l - x l)) r)
          (∑ k : Fin (2 * N - 1), gaugeJ hN (fun _ => 1) (fun l => x l + t * (y l - x l)) r k * (y k - x k)) t := by
    intro x hx y hy r t ht
    have hpt := closedBox_convex_seg hx hy ht.1 ht.2
    exact gaugeF_hasDerivAt_seg hN (fun _ => 1) x y t (fun i j hij => (hsep_box _ hpt i j hij).1) r
  rcases banach_krawczyk_fin (gaugeF hN (fun _ => 1)) (gaugeJ hN (fun _ => 1))
      C.x0R (C.δ : ℝ) hδR A B0 hderiv
      (fun i => le_trans (hstep i) (by linarith))
      (fun x hx i => le_trans (hcontr x hx i) (by norm_num))
      hinvA with ⟨ustar, hustar_box, hFzero, hJinj⟩
  refine ⟨ustar, hustar_box, ?_, hJinj⟩
  have hfx : ∀ i : Fin N, vortexFx (fun _ => 1) 1 (vx hN ustar) (vy hN ustar) i = 0 := by
    intro i
    have h1 := congrFun hFzero ⟨i.1, by omega⟩
    unfold gaugeF at h1; simpa [i.2] using h1
  have hfy : ∀ i : Fin N, i ≠ 0 → vortexFy (fun _ => 1) 1 (vx hN ustar) (vy hN ustar) i = 0 := by
    intro i hi
    have hi0 : i.1 ≠ 0 := fun h0 => hi (Fin.ext h0)
    have h1 := congrFun hFzero ⟨N + i.1 - 1, by omega⟩
    unfold gaugeF at h1
    have hge : ¬ (N + i.1 - 1 < N) := by omega
    simp only [hge, ↓reduceDIte] at h1
    have hieq : (⟨N + i.1 - 1 - N + 1, by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
    simpa [hieq] using h1
  have hy0 : vy hN ustar 0 = 0 := by simp [vy]
  exact reconstruct_2N_from_2N_minus_1
    (fun i j hij => (hsep_box ustar hustar_box i j hij).1)
    (by norm_num) (hx0_ne ustar hustar_box) hy0 hfx hfy

set_option maxHeartbeats 600000 in
/-- **Simultaneous Circulation-Perturbation Persistence Theorem (All $N \ge 2$):**
For EVERY certified crystal `C` (`C.valid hN = true`), there exists `ε > 0` such that for
EVERY circulation vector `Γ : Fin N → ℝ` with `∀ j, |Γ j - 1| ≤ ε`, there exists a
strictly nondegenerate relative equilibrium `u(Γ) ∈ closedBox C.x0R C.δ` satisfying ALL $2N$
literal perturbed point-vortex equations `IsRealVortexRE Γ 1 (vx u) (vy u)` inside the EXACT
SAME box `closedBox C.x0R C.δ`! -/
theorem certify_vortex_persist {N : ℕ} [NeZero N] (hN : 2 ≤ N) (C : VortexCert N)
    (hvalid : C.valid hN = true) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Γ : Fin N → ℝ, (∀ j : Fin N, |Γ j - 1| ≤ ε) →
      ∃ u ∈ closedBox C.x0R (C.δ : ℝ),
        IsRealVortexRE Γ 1 (vx hN u) (vy hN u) ∧
        (∀ v : Fin (2 * N - 1) → ℝ,
          (∀ r : Fin (2 * N - 1), ∑ k : Fin (2 * N - 1), gaugeJ hN Γ u r k * v k = 0) →
          v = 0) := by
  rcases vortexCert_extract hN C hvalid with
    ⟨hδR, _, _, _, _, hx0_ne, hsep_box, hstep, hcontr, hinvA⟩
  let d := 2 * N - 1
  let A : Fin d → Fin d → ℝ := fun i k => (C.A_num i k : ℝ) / (C.DA : ℝ)
  let B0 : Fin d → Fin d → ℝ := fun i k => (C.B0_num i k : ℝ) / (C.DB : ℝ)
  let M_A : ℝ := 1 + ∑ i : Fin d, ∑ k : Fin d, |A i k|
  have hMA_pos : 0 < M_A := by
    have : 0 ≤ ∑ i : Fin d, ∑ k : Fin d, |A i k| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hMA_ge : ∀ i k : Fin d, |A i k| ≤ M_A := by
    intro i k
    have h1 : |A i k| ≤ ∑ l : Fin d, |A i l| :=
      Finset.single_le_sum (f := fun l : Fin d => |A i l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    have h2 : ∑ l : Fin d, |A i l| ≤ ∑ r : Fin d, ∑ l : Fin d, |A r l| :=
      Finset.single_le_sum (f := fun r : Fin d => ∑ l : Fin d, |A r l|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  let M_coord : ℝ := 1 + ∑ k : Fin d, (|C.x0R k| + (C.δ : ℝ))
  have hMc_pos : 0 < M_coord := by
    have : 0 ≤ ∑ k : Fin d, (|C.x0R k| + (C.δ : ℝ)) :=
      Finset.sum_nonneg fun k _ => by linarith [abs_nonneg (C.x0R k)]
    linarith
  have hbox_le : ∀ u ∈ closedBox C.x0R (C.δ : ℝ), ∀ i : Fin N,
      |vx hN u i| ≤ M_coord ∧ |vy hN u i| ≤ M_coord := by
    intro u hu i
    have hle : ∀ k : Fin d, |u k| ≤ M_coord := by
      intro k
      have hk := hu k
      have htri : |u k| ≤ |u k - C.x0R k| + |C.x0R k| := by
        simpa [sub_add_cancel] using abs_add_le (u k - C.x0R k) (C.x0R k)
      have h1 : |C.x0R k| + (C.δ : ℝ) ≤ ∑ l : Fin d, (|C.x0R l| + (C.δ : ℝ)) :=
        Finset.single_le_sum (f := fun l : Fin d => |C.x0R l| + (C.δ : ℝ))
          (fun l _ => by linarith [abs_nonneg (C.x0R l)]) (Finset.mem_univ k)
      linarith
    constructor
    · exact hle ⟨i.1, by omega⟩
    · unfold vy; split_ifs
      · simp [hMc_pos.le]
      · exact hle ⟨N + i.1 - 1, by omega⟩
  let M_inv : ℝ := 1 + ∑ i : Fin N, ∑ j : Fin N, (|((C.invB i j).lo : ℝ)| + |((C.invB i j).hi : ℝ)|)
  have hMinv_pos : 0 < M_inv := by
    have : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (|((C.invB i j).lo : ℝ)| + |((C.invB i j).hi : ℝ)|) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    linarith
  have hinv_le : ∀ u ∈ closedBox C.x0R (C.δ : ℝ), ∀ i j : Fin N, i ≠ j →
      0 < 1 / distSq (vx hN u) (vy hN u) i j ∧ 1 / distSq (vx hN u) (vy hN u) i j ≤ M_inv := by
    intro u hu i j hij
    have hm := (hsep_box u hu i j hij).2
    have hpos : 0 < 1 / distSq (vx hN u) (vy hN u) i j :=
      div_pos one_pos (distSq_pos_of_ne (hsep_box u hu i j hij).1)
    have h1 : ((C.invB i j).hi : ℝ) ≤ |((C.invB i j).lo : ℝ)| + |((C.invB i j).hi : ℝ)| := by
      linarith [abs_nonneg ((C.invB i j).lo : ℝ), le_abs_self ((C.invB i j).hi : ℝ)]
    have h2 : |((C.invB i j).lo : ℝ)| + |((C.invB i j).hi : ℝ)| ≤
        ∑ b : Fin N, (|((C.invB i b).lo : ℝ)| + |((C.invB i b).hi : ℝ)|) :=
      Finset.single_le_sum (f := fun b : Fin N => |((C.invB i b).lo : ℝ)| + |((C.invB i b).hi : ℝ)|)
        (fun _ _ => by positivity) (Finset.mem_univ j)
    have h3 : (∑ b : Fin N, (|((C.invB i b).lo : ℝ)| + |((C.invB i b).hi : ℝ)|)) ≤
        ∑ a : Fin N, ∑ b : Fin N, (|((C.invB a b).lo : ℝ)| + |((C.invB a b).hi : ℝ)|) :=
      Finset.single_le_sum (f := fun a : Fin N => ∑ b : Fin N, (|((C.invB a b).lo : ℝ)| + |((C.invB a b).hi : ℝ)|))
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i)
    exact ⟨hpos, by dsimp only [M_inv]; linarith [hm.2]⟩
  let M_F : ℝ := (N : ℝ) * (2 * M_coord) * M_inv
  let M_J : ℝ := (N : ℝ) * (8 * M_coord ^ 2 * M_inv ^ 2)
  have hMF_pos : 0 < M_F := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    positivity
  have hMJ_pos : 0 < M_J := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    positivity
  let dR : ℝ := (d : ℝ)
  have hdR_pos : 0 < dR := by
    dsimp only [dR]; exact Nat.cast_pos.mpr (by dsimp [d]; omega)
  let ε : ℝ := min (1 / 2) (min ((C.δ : ℝ) / (4 * dR * M_A * M_F)) (1 / (4 * dR ^ 2 * M_A * M_J)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨ε, hε_pos, ?_⟩
  intro Γ hΓ
  have hΓ0 : Γ 0 ≠ 0 := by
    have h1 := (abs_le.mp (hΓ 0)).1
    have h2 : ε ≤ 1 / 2 := min_le_left _ _
    linarith
  have hF_diff : ∀ r : Fin d,
      |gaugeF hN Γ C.x0R r - gaugeF hN (fun _ => 1) C.x0R r| ≤ ε * M_F := by
    intro r
    have hx0_mem : C.x0R ∈ closedBox C.x0R (C.δ : ℝ) := fun k => by simp [hδR.le]
    unfold gaugeF
    split_ifs with hr
    · set i : Fin N := ⟨r.1, hr⟩
      unfold vortexFx
      have hsub : ((∑ j ∈ Finset.univ.erase i, Γ j * (vx hN C.x0R i - vx hN C.x0R j) /
            distSq (vx hN C.x0R) (vy hN C.x0R) i j) - 1 * vx hN C.x0R i) -
          ((∑ j ∈ Finset.univ.erase i, (1 : ℝ) * (vx hN C.x0R i - vx hN C.x0R j) /
            distSq (vx hN C.x0R) (vy hN C.x0R) i j) - 1 * vx hN C.x0R i) =
          ∑ j ∈ Finset.univ.erase i, (Γ j - 1) * ((vx hN C.x0R i - vx hN C.x0R j) *
            (1 / distSq (vx hN C.x0R) (vy hN C.x0R) i j)) := by
        rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hsub]
      calc |∑ j ∈ Finset.univ.erase i, (Γ j - 1) * ((vx hN C.x0R i - vx hN C.x0R j) *
              (1 / distSq (vx hN C.x0R) (vy hN C.x0R) i j))|
          ≤ ∑ j ∈ Finset.univ.erase i, |(Γ j - 1) * ((vx hN C.x0R i - vx hN C.x0R j) *
              (1 / distSq (vx hN C.x0R) (vy hN C.x0R) i j))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.univ.erase i, (ε * ((2 * M_coord) * M_inv)) := by
            apply Finset.sum_le_sum; intro j hj
            rw [abs_mul, abs_mul]
            have h1 := hΓ j
            have h2 : |vx hN C.x0R i - vx hN C.x0R j| ≤ 2 * M_coord := by
              have htri : |vx hN C.x0R i - vx hN C.x0R j| ≤ |vx hN C.x0R i| + |vx hN C.x0R j| := by
                simpa [sub_eq_add_neg, abs_neg] using abs_add_le (vx hN C.x0R i) (-vx hN C.x0R j)
              linarith [(hbox_le C.x0R hx0_mem i).1, (hbox_le C.x0R hx0_mem j).1]
            have h3 := hinv_le C.x0R hx0_mem i j (Finset.ne_of_mem_erase hj).symm
            rw [abs_of_pos h3.1]
            exact mul_le_mul h1 (mul_le_mul h2 h3.2 h3.1.le (by positivity))
              (mul_nonneg (abs_nonneg _) h3.1.le) hε_pos.le
        _ ≤ ε * M_F := by
            simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hNm : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
            have hnn : 0 ≤ ε * ((2 * M_coord) * M_inv) := by positivity
            dsimp only [M_F]; nlinarith
    · set i : Fin N := ⟨r.1 - N + 1, by omega⟩
      unfold vortexFy
      have hsub : ((∑ j ∈ Finset.univ.erase i, Γ j * (vy hN C.x0R i - vy hN C.x0R j) /
            distSq (vx hN C.x0R) (vy hN C.x0R) i j) - 1 * vy hN C.x0R i) -
          ((∑ j ∈ Finset.univ.erase i, (1 : ℝ) * (vy hN C.x0R i - vy hN C.x0R j) /
            distSq (vx hN C.x0R) (vy hN C.x0R) i j) - 1 * vy hN C.x0R i) =
          ∑ j ∈ Finset.univ.erase i, (Γ j - 1) * ((vy hN C.x0R i - vy hN C.x0R j) *
            (1 / distSq (vx hN C.x0R) (vy hN C.x0R) i j)) := by
        rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hsub]
      calc |∑ j ∈ Finset.univ.erase i, (Γ j - 1) * ((vy hN C.x0R i - vy hN C.x0R j) *
              (1 / distSq (vx hN C.x0R) (vy hN C.x0R) i j))|
          ≤ ∑ j ∈ Finset.univ.erase i, |(Γ j - 1) * ((vy hN C.x0R i - vy hN C.x0R j) *
              (1 / distSq (vx hN C.x0R) (vy hN C.x0R) i j))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.univ.erase i, (ε * ((2 * M_coord) * M_inv)) := by
            apply Finset.sum_le_sum; intro j hj
            rw [abs_mul, abs_mul]
            have h1 := hΓ j
            have h2 : |vy hN C.x0R i - vy hN C.x0R j| ≤ 2 * M_coord := by
              have htri : |vy hN C.x0R i - vy hN C.x0R j| ≤ |vy hN C.x0R i| + |vy hN C.x0R j| := by
                simpa [sub_eq_add_neg, abs_neg] using abs_add_le (vy hN C.x0R i) (-vy hN C.x0R j)
              linarith [(hbox_le C.x0R hx0_mem i).2, (hbox_le C.x0R hx0_mem j).2]
            have h3 := hinv_le C.x0R hx0_mem i j (Finset.ne_of_mem_erase hj).symm
            rw [abs_of_pos h3.1]
            exact mul_le_mul h1 (mul_le_mul h2 h3.2 h3.1.le (by positivity))
              (mul_nonneg (abs_nonneg _) h3.1.le) hε_pos.le
        _ ≤ ε * M_F := by
            simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hNm : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
            have hnn : 0 ≤ ε * ((2 * M_coord) * M_inv) := by positivity
            dsimp only [M_F]; nlinarith
  have hpair_bd : ∀ u ∈ closedBox C.x0R (C.δ : ℝ), ∀ i j : Fin N, i ≠ j →
      |pairJxx (vx hN u) (vy hN u) i j| ≤ 8 * M_coord ^ 2 * M_inv ^ 2 ∧
      |pairJxy (vx hN u) (vy hN u) i j| ≤ 8 * M_coord ^ 2 * M_inv ^ 2 := by
    intro u hu i j hij
    have hdx : |vx hN u i - vx hN u j| ≤ 2 * M_coord := by
      have htri : |vx hN u i - vx hN u j| ≤ |vx hN u i| + |vx hN u j| := by
        simpa [sub_eq_add_neg, abs_neg] using abs_add_le (vx hN u i) (-vx hN u j)
      linarith [(hbox_le u hu i).1, (hbox_le u hu j).1]
    have hdy : |vy hN u i - vy hN u j| ≤ 2 * M_coord := by
      have htri : |vy hN u i - vy hN u j| ≤ |vy hN u i| + |vy hN u j| := by
        simpa [sub_eq_add_neg, abs_neg] using abs_add_le (vy hN u i) (-vy hN u j)
      linarith [(hbox_le u hu i).2, (hbox_le u hu j).2]
    have hinv := hinv_le u hu i j hij
    have hinv2 : (1 / distSq (vx hN u) (vy hN u) i j) ^ 2 ≤ M_inv ^ 2 := by
      nlinarith [hinv.1, hinv.2]
    have hdx2 : (vx hN u i - vx hN u j) ^ 2 ≤ 4 * M_coord ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (vx hN u i - vx hN u j)]
    have hdy2 : (vy hN u i - vy hN u j) ^ 2 ≤ 4 * M_coord ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (vy hN u i - vy hN u j)]
    constructor
    · unfold pairJxx
      have hrew : ((vy hN u i - vy hN u j) ^ 2 - (vx hN u i - vx hN u j) ^ 2) /
            (distSq (vx hN u) (vy hN u) i j) ^ 2 =
          ((vy hN u i - vy hN u j) ^ 2 - (vx hN u i - vx hN u j) ^ 2) *
            (1 / distSq (vx hN u) (vy hN u) i j) ^ 2 := by rw [div_pow, one_pow]; ring
      rw [hrew, abs_mul, abs_of_nonneg (sq_nonneg (1 / distSq (vx hN u) (vy hN u) i j))]
      have hnum : |(vy hN u i - vy hN u j) ^ 2 - (vx hN u i - vx hN u j) ^ 2| ≤ 8 * M_coord ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (vx hN u i - vx hN u j), sq_nonneg (vy hN u i - vy hN u j)]
      exact mul_le_mul hnum hinv2 (sq_nonneg _) (by positivity)
    · unfold pairJxy
      have hrew : (-2 * (vx hN u i - vx hN u j) * (vy hN u i - vy hN u j)) /
            (distSq (vx hN u) (vy hN u) i j) ^ 2 =
          (-2 * (vx hN u i - vx hN u j) * (vy hN u i - vy hN u j)) *
            (1 / distSq (vx hN u) (vy hN u) i j) ^ 2 := by rw [div_pow, one_pow]; ring
      rw [hrew, abs_mul, abs_of_nonneg (sq_nonneg (1 / distSq (vx hN u) (vy hN u) i j))]
      have hnum : |-2 * (vx hN u i - vx hN u j) * (vy hN u i - vy hN u j)| ≤ 8 * M_coord ^ 2 := by
        rw [abs_mul, abs_mul]; norm_num
        nlinarith [abs_nonneg (vx hN u i - vx hN u j), abs_nonneg (vy hN u i - vy hN u j)]
      exact mul_le_mul hnum hinv2 (sq_nonneg _) (by positivity)
  have hJ_diff : ∀ u ∈ closedBox C.x0R (C.δ : ℝ), ∀ r k : Fin d,
      |gaugeJ hN Γ u r k - gaugeJ hN (fun _ => 1) u r k| ≤ ε * M_J := by
    intro u hu r k
    have hdiag_bd : ∀ (i : Fin N) (f : Fin N → ℝ),
        (∀ j, j ≠ i → |f j| ≤ 8 * M_coord ^ 2 * M_inv ^ 2) →
        |(∑ j ∈ Finset.univ.erase i, Γ j * f j) - (∑ j ∈ Finset.univ.erase i, (1 : ℝ) * f j)| ≤ ε * M_J := by
      intro i f hf
      rw [← Finset.sum_sub_distrib]
      calc |∑ j ∈ Finset.univ.erase i, (Γ j * f j - 1 * f j)|
          ≤ ∑ j ∈ Finset.univ.erase i, |Γ j * f j - 1 * f j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.univ.erase i, (ε * (8 * M_coord ^ 2 * M_inv ^ 2)) := by
            apply Finset.sum_le_sum; intro j hj
            have hrew : Γ j * f j - 1 * f j = (Γ j - 1) * f j := by ring
            rw [hrew, abs_mul]
            exact mul_le_mul (hΓ j) (hf j (Finset.ne_of_mem_erase hj)) (abs_nonneg _) hε_pos.le
        _ ≤ ε * M_J := by
            simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hNm : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
            have hnn : 0 ≤ ε * (8 * M_coord ^ 2 * M_inv ^ 2) := by positivity
            dsimp only [M_J]; nlinarith
    have hoff_bd : ∀ (l : Fin N) (val : ℝ), |val| ≤ 8 * M_coord ^ 2 * M_inv ^ 2 →
        |-(Γ l * val) - -(1 * val)| ≤ ε * M_J := by
      intro l val hval
      have hrew : -(Γ l * val) - -(1 * val) = -(Γ l - 1) * val := by ring
      rw [hrew, abs_mul, abs_neg]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      have hprod := mul_le_mul (hΓ l) hval (abs_nonneg _) hε_pos.le
      have hpos_b : 0 ≤ ε * (8 * M_coord ^ 2 * M_inv ^ 2) := by positivity
      dsimp only [M_J]
      calc |Γ l - 1| * |val| ≤ ε * (8 * M_coord ^ 2 * M_inv ^ 2) := hprod
        _ = 1 * (ε * (8 * M_coord ^ 2 * M_inv ^ 2)) := by ring
        _ ≤ (N : ℝ) * (ε * (8 * M_coord ^ 2 * M_inv ^ 2)) := mul_le_mul_of_nonneg_right hN1 hpos_b
        _ = ε * ((N : ℝ) * (8 * M_coord ^ 2 * M_inv ^ 2)) := by ring
    unfold gaugeJ
    by_cases hr : r.1 < N
    · simp only [hr, ↓reduceDIte]
      by_cases hk : k.1 < N
      · simp only [hk, ↓reduceDIte]
        by_cases hli : (⟨k.1, hk⟩ : Fin N) = ⟨r.1, hr⟩
        · simp only [hli, ↓reduceIte, sub_sub_sub_cancel_right]
          exact hdiag_bd _ _ fun j hji => (hpair_bd u hu _ j hji.symm).1
        · simp only [hli, ↓reduceIte]
          exact hoff_bd _ _ (hpair_bd u hu _ _ (Ne.symm hli)).1
      · simp only [hk, ↓reduceDIte]
        by_cases hli : (⟨k.1 - N + 1, by omega⟩ : Fin N) = ⟨r.1, hr⟩
        · simp only [hli, ↓reduceIte]
          exact hdiag_bd _ _ fun j hji => (hpair_bd u hu _ j hji.symm).2
        · simp only [hli, ↓reduceIte]
          exact hoff_bd _ _ (hpair_bd u hu _ _ (Ne.symm hli)).2
    · simp only [hr, ↓reduceDIte]
      by_cases hk : k.1 < N
      · simp only [hk, ↓reduceDIte]
        by_cases hli : (⟨k.1, hk⟩ : Fin N) = ⟨r.1 - N + 1, by omega⟩
        · simp only [hli, ↓reduceIte]
          exact hdiag_bd _ _ fun j hji => (hpair_bd u hu _ j hji.symm).2
        · simp only [hli, ↓reduceIte]
          exact hoff_bd _ _ (hpair_bd u hu _ _ (Ne.symm hli)).2
      · simp only [hk, ↓reduceDIte]
        by_cases hli : (⟨k.1 - N + 1, by omega⟩ : Fin N) = ⟨r.1 - N + 1, by omega⟩
        · simp only [hli, ↓reduceIte, sub_sub_sub_cancel_right]
          exact hdiag_bd _ _ fun j hji => by rw [abs_neg]; exact (hpair_bd u hu _ j hji.symm).1
        · simp only [hli, ↓reduceIte]
          exact hoff_bd _ _ (by rw [abs_neg]; exact (hpair_bd u hu _ _ (Ne.symm hli)).1)
  have hcenterΓ : ∀ i : Fin d, |∑ k : Fin d, A i k * gaugeF hN Γ C.x0R k| ≤ (C.δ : ℝ) / 2 := by
    intro i
    have hsplit : ∑ k : Fin d, A i k * gaugeF hN Γ C.x0R k =
        (∑ k : Fin d, A i k * gaugeF hN (fun _ => 1) C.x0R k) +
        (∑ k : Fin d, A i k * (gaugeF hN Γ C.x0R k - gaugeF hN (fun _ => 1) C.x0R k)) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro k _; ring
    rw [hsplit]
    have hdiff_le : |∑ k : Fin d, A i k * (gaugeF hN Γ C.x0R k - gaugeF hN (fun _ => 1) C.x0R k)| ≤
        (C.δ : ℝ) / 4 := by
      calc |∑ k : Fin d, A i k * (gaugeF hN Γ C.x0R k - gaugeF hN (fun _ => 1) C.x0R k)|
          ≤ ∑ k : Fin d, |A i k * (gaugeF hN Γ C.x0R k - gaugeF hN (fun _ => 1) C.x0R k)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin d, (M_A * (ε * M_F)) := by
            apply Finset.sum_le_sum; intro k _
            rw [abs_mul]
            exact mul_le_mul (hMA_ge i k) (hF_diff k) (abs_nonneg _) hMA_pos.le
        _ = dR * (M_A * (ε * M_F)) := by simp [dR]
        _ ≤ (C.δ : ℝ) / 4 := by
            have hε1 : ε ≤ (C.δ : ℝ) / (4 * dR * M_A * M_F) :=
              le_trans (min_le_right _ _) (min_le_left _ _)
            have hden : 0 < 4 * dR * M_A * M_F := by positivity
            have hmul := (le_div_iff₀ hden).mp hε1
            linarith
    exact le_trans (abs_add_le _ _) (by linarith [hstep i])
  have hcontrΓ : ∀ u ∈ closedBox C.x0R (C.δ : ℝ), ∀ i : Fin d,
      ∑ j : Fin d, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * gaugeJ hN Γ u k j| ≤ 1 / 2 := by
    intro u hu i
    have hterm : ∀ j : Fin d,
        |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * gaugeJ hN Γ u k j| ≤
        |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * gaugeJ hN (fun _ => 1) u k j| +
        dR * (M_A * (ε * M_J)) := by
      intro j
      have hsplit : (if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * gaugeJ hN Γ u k j =
          ((if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * gaugeJ hN (fun _ => 1) u k j) +
          (-(∑ k : Fin d, A i k * (gaugeJ hN Γ u k j - gaugeJ hN (fun _ => 1) u k j))) := by
        have hsum_sub : ∑ k : Fin d, A i k * (gaugeJ hN Γ u k j - gaugeJ hN (fun _ => 1) u k j) =
            (∑ k : Fin d, A i k * gaugeJ hN Γ u k j) -
            (∑ k : Fin d, A i k * gaugeJ hN (fun _ => 1) u k j) := by
          rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro k _; ring
        linarith
      rw [hsplit]
      have htail : |-(∑ k : Fin d, A i k * (gaugeJ hN Γ u k j - gaugeJ hN (fun _ => 1) u k j))| ≤
          dR * (M_A * (ε * M_J)) := by
        rw [abs_neg]
        calc |∑ k : Fin d, A i k * (gaugeJ hN Γ u k j - gaugeJ hN (fun _ => 1) u k j)|
            ≤ ∑ k : Fin d, |A i k * (gaugeJ hN Γ u k j - gaugeJ hN (fun _ => 1) u k j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : Fin d, (M_A * (ε * M_J)) := by
              apply Finset.sum_le_sum; intro k _
              rw [abs_mul]
              exact mul_le_mul (hMA_ge i k) (hJ_diff u hu k j) (abs_nonneg _) hMA_pos.le
          _ = dR * (M_A * (ε * M_J)) := by simp [dR]
      exact le_trans (abs_add_le _ _) (by linarith)
    calc ∑ j : Fin d, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin d, A i k * gaugeJ hN Γ u k j|
        ≤ ∑ j : Fin d, (|(if i = j then (1 : ℝ) else 0) -
              ∑ k : Fin d, A i k * gaugeJ hN (fun _ => 1) u k j| + dR * (M_A * (ε * M_J))) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = (∑ j : Fin d, |(if i = j then (1 : ℝ) else 0) -
              ∑ k : Fin d, A i k * gaugeJ hN (fun _ => 1) u k j|) +
          dR * (dR * (M_A * (ε * M_J))) := by
          rw [Finset.sum_add_distrib]; simp [dR]
      _ ≤ 1 / 4 + 1 / 4 := by
          have hε2 : ε ≤ 1 / (4 * dR ^ 2 * M_A * M_J) :=
            le_trans (min_le_right _ _) (min_le_right _ _)
          have hden : 0 < 4 * dR ^ 2 * M_A * M_J := by positivity
          have hmul := (le_div_iff₀ hden).mp hε2
          have htail : dR * (dR * (M_A * (ε * M_J))) ≤ 1 / 4 := by nlinarith
          linarith [hcontr u hu i]
      _ = 1 / 2 := by norm_num
  have hderivΓ : ∀ x ∈ closedBox C.x0R (C.δ : ℝ), ∀ y ∈ closedBox C.x0R (C.δ : ℝ),
      ∀ r : Fin d, ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s => gaugeF hN Γ (fun l => x l + s * (y l - x l)) r)
          (∑ k : Fin d, gaugeJ hN Γ (fun l => x l + t * (y l - x l)) r k * (y k - x k)) t := by
    intro x hx y hy r t ht
    have hpt := closedBox_convex_seg hx hy ht.1 ht.2
    exact gaugeF_hasDerivAt_seg hN Γ x y t (fun i j hij => (hsep_box _ hpt i j hij).1) r
  rcases banach_krawczyk_fin (gaugeF hN Γ) (gaugeJ hN Γ) C.x0R (C.δ : ℝ) hδR A B0
      hderivΓ hcenterΓ hcontrΓ hinvA with ⟨ustar, hustar_box, hFzero, hJinj⟩
  refine ⟨ustar, hustar_box, ?_, hJinj⟩
  have hfx : ∀ i : Fin N, vortexFx Γ 1 (vx hN ustar) (vy hN ustar) i = 0 := by
    intro i
    have h1 := congrFun hFzero ⟨i.1, by omega⟩
    unfold gaugeF at h1; simpa [i.2] using h1
  have hfy : ∀ i : Fin N, i ≠ 0 → vortexFy Γ 1 (vx hN ustar) (vy hN ustar) i = 0 := by
    intro i hi
    have hi0 : i.1 ≠ 0 := fun h0 => hi (Fin.ext h0)
    have h1 := congrFun hFzero ⟨N + i.1 - 1, by omega⟩
    unfold gaugeF at h1
    have hge : ¬ (N + i.1 - 1 < N) := by omega
    simp only [hge, ↓reduceDIte] at h1
    have hieq : (⟨N + i.1 - 1 - N + 1, by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
    simpa [hieq] using h1
  have hy0 : vy hN ustar 0 = 0 := by simp [vy]
  exact reconstruct_2N_from_2N_minus_1
    (fun i j hij => (hsep_box ustar hustar_box i j hij).1)
    hΓ0 (hx0_ne ustar hustar_box) hy0 hfx hfy

/-! ## Section 4: Pairwise Non-Similarity (`¬ IsSimilar`) & Strict Asymmetry / Chirality Certificates -/

/-- Decidable pigeonhole squared-radius cut check separating two certified boxes modulo $O(2) \times S_N$. -/
def radSqCutValid {N : ℕ} (rI₁ rI₂ : Fin N → QIvl) (t : ℚ) : Bool :=
  let c1_lt := (Finset.univ.filter fun i : Fin N => (rI₁ i).hi < t).card
  let c2_gt := (Finset.univ.filter fun j : Fin N => t < (rI₂ j).lo).card
  let c2_lt := (Finset.univ.filter fun j : Fin N => (rI₂ j).hi < t).card
  let c1_gt := (Finset.univ.filter fun i : Fin N => t < (rI₁ i).lo).card
  decide (N < c1_lt + c2_gt) || decide (N < c2_lt + c1_gt)

/-- **Universal Pigeonhole Non-Similarity Theorem:**
If `radSqCutValid rI₁ rI₂ t = true` for squared-radius enclosures of `(x₁, y₁)` and `(x₂, y₂)`,
then `¬ IsSimilar x₁ y₁ x₂ y₂` modulo ALL of $O(2) \times S_N$. -/
theorem not_isSimilar_of_radSq_cut {N : ℕ} {x₁ y₁ x₂ y₂ : Fin N → ℝ}
    {rI₁ rI₂ : Fin N → QIvl} {t : ℚ}
    (hr₁ : ∀ i : Fin N, (rI₁ i).Mem (x₁ i ^ 2 + y₁ i ^ 2))
    (hr₂ : ∀ j : Fin N, (rI₂ j).Mem (x₂ j ^ 2 + y₂ j ^ 2))
    (hcut : radSqCutValid rI₁ rI₂ t = true) :
    ¬ IsSimilar x₁ y₁ x₂ y₂ := by
  rintro ⟨c, s, ε, σ, hcs, hε, hmap⟩
  have hpres : ∀ i : Fin N, x₂ (σ i) ^ 2 + y₂ (σ i) ^ 2 = x₁ i ^ 2 + y₁ i ^ 2 := fun i =>
    orthogonal_preserves_radSq hcs hε (hmap i).1 (hmap i).2
  unfold radSqCutValid at hcut
  rcases Bool.or_eq_true_iff.mp hcut with h1 | h2
  · let S1 := Finset.univ.filter fun i : Fin N => (rI₁ i).hi < t
    let S2 := Finset.univ.filter fun j : Fin N => t < (rI₂ j).lo
    have hcard : N < S1.card + S2.card := of_decide_eq_true h1
    have hdisj : Disjoint (S1.image σ) S2 := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rcases Finset.mem_image.mp hj1 with ⟨i, hiS1, rfl⟩
      have hhi : ((rI₁ i).hi : ℝ) < (t : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hiS1).2
      have hlo : (t : ℝ) < ((rI₂ (σ i)).lo : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hj2).2
      linarith [(hr₁ i).2, (hr₂ (σ i)).1, hpres i]
    have hle : (S1.image σ ∪ S2).card ≤ N := by
      calc (S1.image σ ∪ S2).card ≤ (Finset.univ : Finset (Fin N)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = N := Fintype.card_fin N
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective S1 σ.injective] at hle
    omega
  · let S2 := Finset.univ.filter fun j : Fin N => (rI₂ j).hi < t
    let S1 := Finset.univ.filter fun i : Fin N => t < (rI₁ i).lo
    have hcard : N < S2.card + S1.card := of_decide_eq_true h2
    have hdisj : Disjoint (S1.image σ) S2 := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rcases Finset.mem_image.mp hj1 with ⟨i, hiS1, rfl⟩
      have hlo : (t : ℝ) < ((rI₁ i).lo : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hiS1).2
      have hhi : ((rI₂ (σ i)).hi : ℝ) < (t : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hj2).2
      linarith [(hr₁ i).1, (hr₂ (σ i)).2, hpres i]
    have hle : (S1.image σ ∪ S2).card ≤ N := by
      calc (S1.image σ ∪ S2).card ≤ (Finset.univ : Finset (Fin N)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = N := Fintype.card_fin N
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective S1 σ.injective] at hle
    omega

/-- Box-level non-similarity wrapper for two `VortexCert N` certificates. -/
theorem not_isSimilar_of_certs {N : ℕ} (hN : 2 ≤ N)
    {C₁ C₂ : VortexCert N} {u₁ u₂ : Fin (2 * N - 1) → ℝ} {t : ℚ}
    (hu₁ : u₁ ∈ closedBox C₁.x0R (C₁.δ : ℝ))
    (hu₂ : u₂ ∈ closedBox C₂.x0R (C₂.δ : ℝ))
    (hcut : radSqCutValid (C₁.radSqBox hN) (C₂.radSqBox hN) t = true) :
    ¬ IsSimilar (vx hN u₁) (vy hN u₁) (vx hN u₂) (vy hN u₂) :=
  not_isSimilar_of_radSq_cut
    (fun i => radSqIvl_sound (vxIvl_sound hN (mem_boxIvl_of_closedBox hu₁))
      (vyIvl_sound hN (mem_boxIvl_of_closedBox hu₁)) i)
    (fun j => radSqIvl_sound (vxIvl_sound hN (mem_boxIvl_of_closedBox hu₂))
      (vyIvl_sound hN (mem_boxIvl_of_closedBox hu₂)) j) hcut

/-- Decidable check for strict asymmetry ($C_1$) & strict chirality of an entire certified box. -/
def VortexCert.chiralCheck {N : ℕ} (hN : 2 ≤ N) (C : VortexCert N) (a b : Fin N) : Bool :=
  let rI := C.radSqBox hN
  let xI := vxIvl hN C.boxIvl
  let yI := vyIvl hN C.boxIvl
  let hdisj := finAll fun i : Fin N =>
    finAll fun j : Fin N =>
      if i = j then true else (rI i).disjoint (rI j)
  let detI := ((xI a).mul (yI b)).sub ((yI a).mul (xI b))
  let hdet := decide ((0 : ℚ) < detI.lo) || decide (detI.hi < 0)
  hdisj && hdet

/-- **Universal Box Asymmetry & Chirality Certification Theorem:**
If `C.chiralCheck hN a b = true` (checked purely by `decide +kernel`), then EVERY point `u`
in `closedBox C.x0R C.δ` (both the identical-vortex equilibrium AND all circulation-perturbed
continuations!) is strictly asymmetric (`IsAsymmetric`, point group $C_1$) AND strictly chiral
(`IsChiral`, non-superimposable on its mirror image under $SO(2) \times S_N$). -/
theorem certify_asymmetric_and_chiral_box {N : ℕ} (hN : 2 ≤ N)
    {C : VortexCert N} {a b : Fin N} {u : Fin (2 * N - 1) → ℝ}
    (hu : u ∈ closedBox C.x0R (C.δ : ℝ))
    (hchk : C.chiralCheck hN a b = true) :
    IsAsymmetric (vx hN u) (vy hN u) ∧ IsChiral (vx hN u) (vy hN u) := by
  unfold VortexCert.chiralCheck at hchk
  rcases Bool.and_eq_true_iff.mp hchk with ⟨hdisj_b, hdet_b⟩
  have hm := mem_boxIvl_of_closedBox hu
  have hx := vxIvl_sound hN hm
  have hy := vyIvl_sound hN hm
  have hr : ∀ i j : Fin N, i ≠ j →
      vx hN u i ^ 2 + vy hN u i ^ 2 ≠ vx hN u j ^ 2 + vy hN u j ^ 2 := by
    intro i j hij
    have h2 := finAll_eq_true (finAll_eq_true hdisj_b i) j
    simp only [hij, ↓reduceIte] at h2
    exact QIvl.ne_of_disjoint (radSqIvl_sound hx hy i) (radSqIvl_sound hx hy j) h2
  have hdet : vx hN u a * vy hN u b - vy hN u a * vx hN u b ≠ 0 := by
    have hmem := ((hx a).mem_mul (hy b)).mem_sub ((hy a).mem_mul (hx b))
    exact QIvl.ne_zero_of_pos_or_neg hmem hdet_b
  exact asymmetric_and_chiral_of_distinct_radii (vx hN u) (vy hN u) hr a b hdet

end PlanarVortex
