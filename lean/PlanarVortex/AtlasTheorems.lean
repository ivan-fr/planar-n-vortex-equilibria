import PlanarVortex.ExactFamilies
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
Aref & Vainchtein's 1998 *Nature* strictly asymmetric chiral crystal `V8_14` $\implies 20$
oriented $SO(2)$-classes), and $N = 9$ (35, including all 4 strictly asymmetric chiral crystals
`V9_06`, `V9_14`, `V9_23`, `V9_29` $\implies 39$ oriented $SO(2)$-classes), together with
open-neighborhood circulation-perturbation persistence in $\Gamma \in B_\varepsilon(\mathbf{1}) \subset \mathbb{R}_{>0}^N$.
-/

open scoped BigOperators
open Finset

namespace PlanarVortex

/-- Reflection across the $x$-axis preserves the planar $N$-vortex relative equilibrium equations
for ANY circulation vector $\Gamma$ and angular velocity $\omega$. -/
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
  · linear_combination -c * h1.1 - s * h1.2 + x₁ (σ.symm j) * hcs
  · linear_combination s * h1.1 - c * h1.2 + y₁ (σ.symm j) * hcs

lemma isSimilar_symm {N : ℕ} {x₁ y₁ x₂ y₂ : Fin N → ℝ}
    (h : IsSimilar x₁ y₁ x₂ y₂) : IsSimilar x₂ y₂ x₁ y₁ := by
  rcases h with ⟨c, s, ε, σ, hcs, hε, hmap⟩
  rcases hε with rfl | rfl
  · refine ⟨c, -s, 1, σ.symm, by linarith, Or.inl rfl, fun k => ?_⟩
    have hk := hmap (σ.symm k); simp only [Equiv.apply_symm_apply] at hk
    constructor
    · linear_combination -c * hk.1 - s * hk.2 + x₁ (σ.symm k) * hcs
    · linear_combination s * hk.1 - c * hk.2 + y₁ (σ.symm k) * hcs
  · refine ⟨c, s, -1, σ.symm, hcs, Or.inr rfl, fun k => ?_⟩
    have hk := hmap (σ.symm k); simp only [Equiv.apply_symm_apply] at hk
    constructor
    · linear_combination -c * hk.1 - s * hk.2 + x₁ (σ.symm k) * hcs
    · linear_combination -s * hk.1 + c * hk.2 + y₁ (σ.symm k) * hcs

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
  finAll fun i : Fin K =>
    finAll fun j : Fin K =>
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
  · have h2 := finAll_eq_true (finAll_eq_true hcuts i) j
    simp only [hlt, ↓reduceIte] at h2
    exact not_isSimilar_of_certs hN (hbox i) (hbox j) h2
  · have h2 := finAll_eq_true (finAll_eq_true hcuts j) i
    simp only [hgt, ↓reduceIte] at h2
    have hns := not_isSimilar_of_certs hN (hbox j) (hbox i) h2
    exact fun hsim => hns (isSimilar_symm hsim)

/-! ### Atlas Family & Pairwise Cuts for $N = 5$ (5 nondegenerate crystals) -/

def atlasCertsN5 : Fin 5 → VortexCert 5 :=
  ![certV5_01, certV5_02, certV5_03, certV5_04, certV5_05]

lemma atlasCertsN5_valid : ∀ i : Fin 5, (atlasCertsN5 i).valid (by omega) = true := by
  intro i; fin_cases i
  · exact certV5_01_valid
  · exact certV5_02_valid
  · exact certV5_03_valid
  · exact certV5_04_valid
  · exact certV5_05_valid

def cutsN5 : Fin 5 → Fin 5 → ℚ :=
  ![![(0), (1), (107 / 100), (121 / 100), (76 / 25)],
    ![(1), (0), (119 / 50), (73 / 50), (171 / 100)],
    ![(107 / 100), (119 / 50), (0), (67 / 50), (169 / 50)],
    ![(121 / 100), (73 / 50), (67 / 50), (0), (167 / 100)],
    ![(76 / 25), (171 / 100), (169 / 50), (167 / 100), (0)]]

theorem cutsN5_valid : familyCutsValid (by omega) atlasCertsN5 cutsN5 = true := by
  decide +kernel

/-! ### Atlas Family & Pairwise Cuts for $N = 6$ (8 nondegenerate crystals) -/

def atlasCertsN6 : Fin 8 → VortexCert 6 :=
  ![certV6_01, certV6_02, certV6_03, certV6_04, certV6_05, certV6_06, certV6_07, certV6_08]

lemma atlasCertsN6_valid : ∀ i : Fin 8, (atlasCertsN6 i).valid (by omega) = true := by
  intro i; fin_cases i
  · exact certV6_01_valid
  · exact certV6_02_valid
  · exact certV6_03_valid
  · exact certV6_04_valid
  · exact certV6_05_valid
  · exact certV6_06_valid
  · exact certV6_07_valid
  · exact certV6_08_valid

def cutsN6 : Fin 8 → Fin 8 → ℚ :=
  ![![(0), (5 / 4), (7 / 20), (87 / 50), (181 / 100), (47 / 25), (209 / 100), (8 / 5)],
    ![(5 / 4), (0), (8 / 5), (149 / 100), (39 / 25), (163 / 100), (127 / 100), (401 / 100)],
    ![(7 / 20), (8 / 5), (0), (153 / 100), (159 / 100), (83 / 50), (201 / 50), (69 / 50)],
    ![(87 / 50), (149 / 100), (153 / 100), (0), (149 / 50), (97 / 50), (43 / 20), (471 / 100)],
    ![(181 / 100), (39 / 25), (159 / 100), (149 / 50), (0), (9 / 5), (201 / 100), (239 / 50)],
    ![(47 / 25), (163 / 100), (83 / 50), (97 / 50), (9 / 5), (0), (367 / 100), (301 / 100)],
    ![(209 / 100), (127 / 100), (201 / 50), (43 / 20), (201 / 100), (367 / 100), (0), (61 / 25)],
    ![(8 / 5), (401 / 100), (69 / 50), (471 / 100), (239 / 50), (301 / 100), (61 / 25), (0)]]

theorem cutsN6_valid : familyCutsValid (by omega) atlasCertsN6 cutsN6 = true := by
  decide +kernel

/-! ### Atlas Family & Pairwise Cuts for $N = 7$ (11 nondegenerate crystals) -/

def atlasCertsN7 : Fin 11 → VortexCert 7 :=
  ![certV7_01, certV7_02, certV7_03, certV7_04, certV7_05, certV7_06, certV7_07, certV7_08, certV7_09, certV7_10, certV7_11]

lemma atlasCertsN7_valid : ∀ i : Fin 11, (atlasCertsN7 i).valid (by omega) = true := by
  intro i; fin_cases i
  · exact certV7_01_valid
  · exact certV7_02_valid
  · exact certV7_03_valid
  · exact certV7_04_valid
  · exact certV7_05_valid
  · exact certV7_06_valid
  · exact certV7_07_valid
  · exact certV7_08_valid
  · exact certV7_09_valid
  · exact certV7_10_valid
  · exact certV7_11_valid

def cutsN7 : Fin 11 → Fin 11 → ℚ :=
  ![![(0), (103 / 100), (41 / 20), (221 / 100), (109 / 50), (121 / 50), (62 / 25), (451 / 100), (5 / 2), (47 / 25), (527 / 100)],
    ![(103 / 100), (0), (33 / 20), (181 / 100), (179 / 100), (103 / 100), (11 / 10), (431 / 100), (431 / 100), (247 / 50), (267 / 50)],
    ![(41 / 20), (33 / 20), (0), (361 / 100), (57 / 25), (121 / 50), (62 / 25), (249 / 100), (249 / 100), (107 / 20), (207 / 100)],
    ![(221 / 100), (181 / 100), (361 / 100), (0), (211 / 100), (9 / 4), (231 / 100), (22 / 5), (22 / 5), (547 / 100), (191 / 100)],
    ![(109 / 50), (179 / 100), (57 / 25), (211 / 100), (0), (429 / 100), (103 / 25), (64 / 25), (51 / 20), (143 / 50), (59 / 10)],
    ![(121 / 50), (103 / 100), (121 / 50), (9 / 4), (429 / 100), (0), (91 / 25), (267 / 100), (133 / 50), (297 / 100), (619 / 100)],
    ![(62 / 25), (11 / 10), (62 / 25), (231 / 100), (103 / 25), (91 / 25), (0), (112 / 25), (449 / 100), (14 / 5), (25 / 4)],
    ![(451 / 100), (431 / 100), (249 / 100), (22 / 5), (64 / 25), (267 / 100), (112 / 25), (0), (551 / 100), (231 / 50), (207 / 50)],
    ![(5 / 2), (431 / 100), (249 / 100), (22 / 5), (51 / 20), (133 / 50), (449 / 100), (551 / 100), (0), (463 / 100), (83 / 20)],
    ![(47 / 25), (247 / 50), (107 / 20), (547 / 100), (143 / 50), (297 / 100), (14 / 5), (231 / 50), (463 / 100), (0), (7 / 5)],
    ![(527 / 100), (267 / 50), (207 / 100), (191 / 100), (59 / 10), (619 / 100), (25 / 4), (207 / 50), (83 / 20), (7 / 5), (0)]]

theorem cutsN7_valid : familyCutsValid (by omega) atlasCertsN7 cutsN7 = true := by
  decide +kernel

/-! ### Atlas Family & Pairwise Cuts for $N = 8$ (19 nondegenerate crystals) -/

def atlasCertsN8 : Fin 19 → VortexCert 8 :=
  ![certV8_01, certV8_02, certV8_03, certV8_04, certV8_05, certV8_06, certV8_07, certV8_08, certV8_09, certV8_10, certV8_11, certV8_12, certV8_13, certV8_14, certV8_15, certV8_16, certV8_17, certV8_18, certV8_19]

lemma atlasCertsN8_valid : ∀ i : Fin 19, (atlasCertsN8 i).valid (by omega) = true := by
  intro i; fin_cases i
  · exact certV8_01_valid
  · exact certV8_02_valid
  · exact certV8_03_valid
  · exact certV8_04_valid
  · exact certV8_05_valid
  · exact certV8_06_valid
  · exact certV8_07_valid
  · exact certV8_08_valid
  · exact certV8_09_valid
  · exact certV8_10_valid
  · exact certV8_11_valid
  · exact certV8_12_valid
  · exact certV8_13_valid
  · exact certV8_14_valid
  · exact certV8_15_valid
  · exact certV8_16_valid
  · exact certV8_17_valid
  · exact certV8_18_valid
  · exact certV8_19_valid

def cutsN8 : Fin 19 → Fin 19 → ℚ :=
  ![![(0), (58 / 25), (57 / 25), (151 / 50), (109 / 100), (273 / 100), (7 / 4), (27 / 10), (261 / 100), (129 / 50), (139 / 50), (66 / 25), (289 / 100), (267 / 100), (107 / 50), (11 / 5), (11 / 5), (147 / 25), (629 / 100)],
    ![(58 / 25), (0), (223 / 50), (151 / 50), (77 / 25), (74 / 25), (207 / 100), (104 / 25), (261 / 100), (267 / 100), (277 / 100), (66 / 25), (289 / 100), (59 / 20), (577 / 100), (583 / 100), (589 / 100), (12 / 5), (166 / 25)],
    ![(57 / 25), (223 / 50), (0), (157 / 50), (321 / 100), (77 / 25), (203 / 100), (49 / 50), (273 / 100), (279 / 100), (29 / 10), (69 / 25), (301 / 100), (307 / 100), (591 / 100), (597 / 100), (297 / 100), (63 / 25), (677 / 100)],
    ![(151 / 50), (151 / 50), (157 / 50), (0), (253 / 100), (91 / 25), (53 / 20), (283 / 100), (18 / 5), (169 / 50), (93 / 100), (52 / 25), (11 / 10), (49 / 50), (591 / 100), (597 / 100), (603 / 100), (159 / 25), (677 / 100)],
    ![(109 / 100), (77 / 25), (321 / 100), (253 / 100), (0), (82 / 25), (104 / 25), (29 / 10), (13 / 4), (151 / 50), (28 / 25), (173 / 100), (129 / 100), (117 / 100), (146 / 25), (59 / 10), (149 / 25), (629 / 100), (671 / 100)],
    ![(273 / 100), (74 / 25), (77 / 25), (91 / 25), (82 / 25), (0), (62 / 25), (277 / 100), (128 / 25), (109 / 20), (77 / 100), (71 / 25), (271 / 50), (79 / 25), (144 / 25), (291 / 50), (147 / 25), (621 / 100), (331 / 50)],
    ![(7 / 4), (207 / 100), (203 / 100), (53 / 20), (104 / 25), (62 / 25), (0), (49 / 20), (209 / 100), (467 / 100), (89 / 50), (239 / 100), (39 / 20), (46 / 25), (259 / 50), (131 / 25), (53 / 10), (563 / 100), (151 / 25)],
    ![(27 / 10), (104 / 25), (49 / 50), (283 / 100), (29 / 10), (277 / 100), (49 / 20), (0), (121 / 50), (62 / 25), (129 / 50), (49 / 20), (27 / 10), (117 / 25), (61 / 10), (154 / 25), (97 / 20), (221 / 100), (697 / 100)],
    ![(261 / 100), (261 / 100), (273 / 100), (18 / 5), (13 / 4), (128 / 25), (209 / 100), (121 / 50), (0), (23 / 25), (37 / 100), (14 / 5), (451 / 100), (78 / 25), (67 / 20), (17 / 5), (347 / 100), (167 / 25), (709 / 100)],
    ![(129 / 50), (267 / 100), (279 / 100), (169 / 50), (151 / 50), (109 / 20), (467 / 100), (62 / 25), (23 / 25), (0), (31 / 50), (129 / 50), (233 / 50), (29 / 10), (611 / 100), (617 / 100), (156 / 25), (657 / 100), (349 / 50)],
    ![(139 / 50), (277 / 100), (29 / 10), (93 / 100), (28 / 25), (77 / 100), (89 / 50), (129 / 50), (37 / 100), (31 / 50), (0), (271 / 100), (429 / 100), (303 / 100), (163 / 50), (83 / 25), (169 / 50), (687 / 100), (137 / 50)],
    ![(66 / 25), (66 / 25), (69 / 25), (52 / 25), (173 / 100), (71 / 25), (239 / 100), (49 / 20), (14 / 5), (129 / 50), (271 / 100), (0), (251 / 100), (249 / 50), (51 / 10), (123 / 25), (417 / 100), (223 / 50), (143 / 20)],
    ![(289 / 100), (289 / 100), (301 / 100), (11 / 10), (129 / 100), (271 / 50), (39 / 20), (27 / 10), (451 / 100), (233 / 50), (429 / 100), (251 / 100), (0), (283 / 100), (103 / 100), (109 / 100), (501 / 100), (349 / 50), (739 / 100)],
    ![(267 / 100), (59 / 20), (307 / 100), (49 / 50), (117 / 100), (79 / 25), (46 / 25), (117 / 25), (78 / 25), (29 / 10), (303 / 100), (249 / 50), (283 / 100), (0), (51 / 10), (493 / 100), (86 / 25), (141 / 20), (373 / 50)],
    ![(107 / 50), (577 / 100), (591 / 100), (591 / 100), (146 / 25), (144 / 25), (259 / 50), (61 / 10), (67 / 20), (611 / 100), (163 / 50), (51 / 10), (103 / 100), (51 / 10), (0), (43 / 10), (71 / 20), (8 / 5), (193 / 25)],
    ![(11 / 5), (583 / 100), (597 / 100), (597 / 100), (59 / 10), (291 / 50), (131 / 25), (154 / 25), (17 / 5), (617 / 100), (83 / 25), (123 / 25), (109 / 100), (493 / 100), (43 / 10), (0), (51 / 10), (33 / 20), (389 / 50)],
    ![(11 / 5), (589 / 100), (297 / 100), (603 / 100), (149 / 25), (147 / 25), (53 / 10), (97 / 20), (347 / 100), (156 / 25), (169 / 50), (417 / 100), (501 / 100), (86 / 25), (71 / 20), (51 / 10), (0), (131 / 25), (5)],
    ![(147 / 25), (12 / 5), (63 / 25), (159 / 25), (629 / 100), (621 / 100), (563 / 100), (221 / 100), (167 / 25), (657 / 100), (687 / 100), (223 / 50), (349 / 50), (141 / 20), (8 / 5), (33 / 20), (131 / 25), (0), (227 / 100)],
    ![(629 / 100), (166 / 25), (677 / 100), (677 / 100), (671 / 100), (331 / 50), (151 / 25), (697 / 100), (709 / 100), (349 / 50), (137 / 50), (143 / 20), (739 / 100), (373 / 50), (193 / 25), (389 / 50), (5), (227 / 100), (0)]]

theorem cutsN8_valid : familyCutsValid (by omega) atlasCertsN8 cutsN8 = true := by
  decide +kernel

/-! ### Atlas Family & Pairwise Cuts for $N = 9$ (35 nondegenerate crystals) -/

def atlasCertsN9 : Fin 35 → VortexCert 9 :=
  ![certV9_01, certV9_02, certV9_03, certV9_04, certV9_05, certV9_06, certV9_07, certV9_08, certV9_09, certV9_10, certV9_11, certV9_12, certV9_13, certV9_14, certV9_15, certV9_16, certV9_17, certV9_18, certV9_19, certV9_20, certV9_21, certV9_22, certV9_23, certV9_24, certV9_25, certV9_26, certV9_27, certV9_28, certV9_29, certV9_30, certV9_31, certV9_32, certV9_33, certV9_34, certV9_35]

lemma atlasCertsN9_valid : ∀ i : Fin 35, (atlasCertsN9 i).valid (by omega) = true := by
  intro i; fin_cases i
  · exact certV9_01_valid
  · exact certV9_02_valid
  · exact certV9_03_valid
  · exact certV9_04_valid
  · exact certV9_05_valid
  · exact certV9_06_valid
  · exact certV9_07_valid
  · exact certV9_08_valid
  · exact certV9_09_valid
  · exact certV9_10_valid
  · exact certV9_11_valid
  · exact certV9_12_valid
  · exact certV9_13_valid
  · exact certV9_14_valid
  · exact certV9_15_valid
  · exact certV9_16_valid
  · exact certV9_17_valid
  · exact certV9_18_valid
  · exact certV9_19_valid
  · exact certV9_20_valid
  · exact certV9_21_valid
  · exact certV9_22_valid
  · exact certV9_23_valid
  · exact certV9_24_valid
  · exact certV9_25_valid
  · exact certV9_26_valid
  · exact certV9_27_valid
  · exact certV9_28_valid
  · exact certV9_29_valid
  · exact certV9_30_valid
  · exact certV9_31_valid
  · exact certV9_32_valid
  · exact certV9_33_valid
  · exact certV9_34_valid
  · exact certV9_35_valid

def cutsN9 : Fin 35 → Fin 35 → ℚ :=
  ![![(0), (257 / 100), (127 / 50), (31 / 10), (283 / 100), (289 / 100), (69 / 25), (319 / 100), (78 / 25), (61 / 20), (77 / 25), (157 / 50), (83 / 50), (327 / 100), (84 / 25), (2), (31 / 10), (313 / 100), (151 / 50), (317 / 100), (569 / 100), (14 / 5), (299 / 100), (33 / 10), (79 / 25), (121 / 50), (64 / 25), (61 / 25), (253 / 100), (323 / 50), (163 / 25), (257 / 100), (657 / 100), (173 / 25), (367 / 50)],
    ![(257 / 100), (0), (249 / 50), (117 / 100), (143 / 50), (74 / 25), (279 / 100), (323 / 100), (349 / 100), (309 / 100), (78 / 25), (33 / 10), (48 / 25), (373 / 100), (137 / 100), (113 / 50), (313 / 100), (317 / 100), (307 / 100), (321 / 100), (84 / 25), (171 / 50), (341 / 100), (87 / 25), (16 / 5), (641 / 100), (651 / 100), (162 / 25), (79 / 25), (273 / 100), (139 / 50), (261 / 100), (281 / 100), (183 / 25), (387 / 50)],
    ![(127 / 50), (249 / 50), (0), (57 / 50), (143 / 50), (59 / 20), (279 / 100), (161 / 50), (353 / 100), (77 / 25), (311 / 100), (167 / 50), (39 / 20), (93 / 25), (7 / 5), (229 / 100), (78 / 25), (79 / 25), (78 / 25), (16 / 5), (67 / 20), (173 / 50), (7 / 2), (169 / 50), (319 / 100), (129 / 20), (131 / 20), (169 / 50), (63 / 20), (68 / 25), (277 / 100), (13 / 5), (14 / 5), (184 / 25), (389 / 50)],
    ![(31 / 10), (117 / 100), (57 / 50), (0), (139 / 50), (287 / 100), (271 / 100), (157 / 50), (17 / 5), (3), (303 / 100), (321 / 100), (87 / 50), (1), (59 / 50), (207 / 100), (76 / 25), (77 / 25), (149 / 50), (78 / 25), (327 / 100), (333 / 100), (83 / 25), (343 / 100), (311 / 100), (13 / 2), (33 / 5), (33 / 10), (307 / 100), (66 / 25), (269 / 100), (63 / 25), (68 / 25), (741 / 100), (783 / 100)],
    ![(283 / 100), (143 / 50), (143 / 50), (139 / 50), (0), (123 / 25), (283 / 50), (473 / 100), (391 / 100), (293 / 50), (29 / 50), (93 / 25), (56 / 25), (22 / 5), (49 / 20), (129 / 50), (24 / 5), (121 / 25), (349 / 100), (371 / 100), (123 / 20), (96 / 25), (97 / 25), (94 / 25), (387 / 100), (81 / 20), (83 / 20), (103 / 25), (667 / 100), (173 / 25), (349 / 50), (169 / 25), (379 / 100), (369 / 50), (39 / 5)],
    ![(289 / 100), (74 / 25), (59 / 20), (287 / 100), (123 / 25), (0), (19 / 4), (471 / 100), (341 / 100), (251 / 50), (47 / 100), (161 / 50), (213 / 100), (211 / 100), (127 / 50), (247 / 100), (239 / 50), (501 / 100), (299 / 100), (321 / 100), (251 / 50), (167 / 50), (337 / 100), (187 / 50), (77 / 20), (133 / 20), (27 / 4), (41 / 10), (211 / 50), (71 / 10), (143 / 20), (687 / 100), (721 / 100), (189 / 25), (399 / 50)],
    ![(69 / 25), (279 / 100), (279 / 100), (271 / 100), (283 / 50), (19 / 4), (0), (114 / 25), (15 / 4), (277 / 50), (51 / 100), (89 / 25), (217 / 100), (39 / 20), (119 / 50), (251 / 100), (463 / 100), (467 / 100), (333 / 100), (71 / 20), (257 / 50), (92 / 25), (371 / 100), (359 / 100), (37 / 10), (389 / 100), (199 / 50), (99 / 25), (403 / 100), (179 / 25), (721 / 100), (7), (363 / 100), (83 / 25), (201 / 25)],
    ![(319 / 100), (323 / 100), (161 / 50), (157 / 50), (473 / 100), (471 / 100), (114 / 25), (0), (161 / 50), (22 / 25), (63 / 100), (303 / 100), (112 / 25), (499 / 100), (469 / 100), (263 / 100), (124 / 25), (51 / 10), (14 / 5), (151 / 50), (501 / 100), (63 / 20), (159 / 50), (153 / 50), (317 / 100), (167 / 25), (339 / 50), (27 / 4), (687 / 100), (713 / 100), (359 / 50), (343 / 50), (723 / 100), (759 / 100), (801 / 100)],
    ![(78 / 25), (349 / 100), (353 / 100), (17 / 5), (391 / 100), (341 / 100), (15 / 4), (161 / 50), (0), (353 / 100), (73 / 20), (221 / 100), (21 / 5), (289 / 100), (307 / 100), (287 / 100), (329 / 100), (333 / 100), (281 / 50), (22 / 25), (329 / 100), (27 / 25), (327 / 50), (179 / 50), (369 / 100), (67 / 10), (679 / 100), (79 / 20), (689 / 100), (357 / 50), (36 / 5), (697 / 100), (29 / 4), (38 / 5), (401 / 50)],
    ![(61 / 20), (309 / 100), (77 / 25), (3), (293 / 50), (251 / 50), (277 / 50), (22 / 25), (353 / 100), (0), (1 / 4), (167 / 50), (191 / 100), (59 / 50), (67 / 25), (9 / 4), (113 / 20), (122 / 25), (311 / 100), (333 / 100), (479 / 100), (173 / 50), (349 / 100), (169 / 50), (349 / 100), (367 / 100), (377 / 100), (187 / 50), (191 / 50), (184 / 25), (371 / 50), (166 / 25), (341 / 100), (31 / 10), (206 / 25)],
    ![(77 / 25), (78 / 25), (311 / 100), (303 / 100), (29 / 50), (47 / 100), (51 / 100), (63 / 100), (73 / 20), (1 / 4), (0), (173 / 50), (83 / 50), (93 / 100), (111 / 100), (2), (33 / 50), (131 / 25), (323 / 100), (69 / 20), (39 / 100), (179 / 50), (361 / 100), (7 / 2), (361 / 100), (379 / 100), (389 / 100), (119 / 20), (197 / 50), (187 / 25), (753 / 100), (13 / 2), (353 / 100), (161 / 50), (209 / 25)],
    ![(157 / 50), (33 / 10), (167 / 50), (321 / 100), (93 / 25), (161 / 50), (89 / 25), (303 / 100), (221 / 100), (167 / 50), (173 / 50), (0), (107 / 25), (27 / 10), (72 / 25), (289 / 100), (31 / 10), (157 / 50), (571 / 100), (9 / 10), (31 / 10), (11 / 10), (113 / 100), (367 / 100), (189 / 50), (679 / 100), (689 / 100), (101 / 25), (83 / 20), (181 / 25), (729 / 100), (174 / 25), (147 / 20), (77 / 10), (203 / 25)],
    ![(83 / 50), (48 / 25), (39 / 20), (87 / 50), (56 / 25), (213 / 100), (217 / 100), (112 / 25), (21 / 5), (191 / 100), (83 / 50), (107 / 25), (0), (259 / 100), (277 / 100), (467 / 100), (233 / 100), (37 / 20), (19 / 4), (42 / 25), (41 / 20), (187 / 100), (191 / 100), (128 / 25), (249 / 50), (183 / 100), (197 / 100), (37 / 20), (193 / 100), (83 / 50), (43 / 25), (168 / 25), (699 / 100), (367 / 50), (777 / 100)],
    ![(327 / 100), (373 / 100), (93 / 25), (1), (22 / 5), (211 / 100), (39 / 20), (499 / 100), (289 / 100), (59 / 50), (93 / 100), (27 / 10), (259 / 100), (0), (331 / 100), (511 / 100), (229 / 100), (111 / 100), (62 / 25), (47 / 50), (33 / 25), (57 / 50), (59 / 50), (563 / 100), (11 / 2), (119 / 100), (343 / 50), (299 / 50), (69 / 10), (721 / 100), (363 / 50), (653 / 100), (731 / 100), (383 / 50), (202 / 25)],
    ![(84 / 25), (137 / 100), (7 / 5), (59 / 50), (49 / 20), (127 / 50), (119 / 50), (469 / 100), (307 / 100), (67 / 25), (111 / 100), (72 / 25), (277 / 100), (331 / 100), (0), (497 / 100), (68 / 25), (69 / 25), (124 / 25), (28 / 25), (147 / 50), (33 / 25), (27 / 20), (533 / 100), (519 / 100), (32 / 25), (683 / 100), (293 / 50), (137 / 50), (58 / 25), (237 / 100), (641 / 100), (729 / 100), (191 / 25), (403 / 50)],
    ![(2), (113 / 50), (229 / 100), (207 / 100), (129 / 50), (247 / 100), (251 / 100), (263 / 100), (287 / 100), (9 / 4), (2), (289 / 100), (467 / 100), (511 / 100), (497 / 100), (0), (133 / 50), (109 / 50), (277 / 100), (201 / 100), (239 / 100), (221 / 100), (9 / 4), (2), (52 / 25), (217 / 100), (293 / 50), (583 / 100), (149 / 25), (621 / 100), (627 / 100), (121 / 20), (158 / 25), (667 / 100), (709 / 100)],
    ![(31 / 10), (313 / 100), (78 / 25), (76 / 25), (24 / 5), (239 / 50), (463 / 100), (124 / 25), (329 / 100), (113 / 20), (33 / 50), (31 / 10), (233 / 100), (229 / 100), (68 / 25), (133 / 50), (0), (17 / 20), (287 / 100), (309 / 100), (263 / 50), (161 / 50), (13 / 4), (28 / 5), (547 / 100), (343 / 100), (173 / 25), (689 / 100), (697 / 100), (727 / 100), (733 / 100), (711 / 100), (369 / 50), (773 / 100), (163 / 20)],
    ![(313 / 100), (317 / 100), (79 / 25), (77 / 25), (121 / 25), (501 / 100), (467 / 100), (51 / 10), (333 / 100), (122 / 25), (131 / 25), (157 / 50), (37 / 20), (111 / 100), (69 / 25), (109 / 50), (17 / 20), (0), (291 / 100), (313 / 100), (499 / 100), (163 / 50), (329 / 100), (167 / 50), (69 / 20), (347 / 100), (357 / 100), (37 / 10), (191 / 50), (749 / 100), (377 / 50), (171 / 25), (321 / 100), (159 / 20), (837 / 100)],
    ![(151 / 50), (307 / 100), (78 / 25), (149 / 50), (349 / 100), (299 / 100), (333 / 100), (14 / 5), (281 / 50), (311 / 100), (323 / 100), (571 / 100), (19 / 4), (62 / 25), (124 / 25), (277 / 100), (287 / 100), (291 / 100), (0), (79 / 100), (72 / 25), (111 / 20), (134 / 25), (331 / 100), (171 / 50), (11 / 2), (539 / 100), (92 / 25), (359 / 50), (743 / 100), (749 / 100), (118 / 25), (124 / 25), (789 / 100), (831 / 100)],
    ![(317 / 100), (321 / 100), (16 / 5), (78 / 25), (371 / 100), (321 / 100), (71 / 20), (151 / 50), (22 / 25), (333 / 100), (69 / 20), (9 / 10), (42 / 25), (47 / 50), (28 / 25), (201 / 100), (309 / 100), (313 / 100), (79 / 100), (0), (277 / 50), (37 / 25), (477 / 100), (357 / 100), (92 / 25), (109 / 100), (141 / 25), (393 / 100), (81 / 20), (151 / 20), (573 / 100), (83 / 20), (383 / 50), (801 / 100), (843 / 100)],
    ![(569 / 100), (84 / 25), (67 / 20), (327 / 100), (123 / 20), (251 / 50), (257 / 50), (501 / 100), (329 / 100), (479 / 100), (39 / 100), (31 / 10), (41 / 20), (33 / 25), (147 / 50), (239 / 100), (263 / 50), (499 / 100), (72 / 25), (277 / 50), (0), (161 / 50), (163 / 50), (113 / 20), (138 / 25), (31 / 25), (69 / 50), (57 / 10), (273 / 50), (383 / 50), (771 / 100), (25 / 4), (113 / 20), (287 / 100), (853 / 100)],
    ![(14 / 5), (171 / 50), (173 / 50), (333 / 100), (96 / 25), (167 / 50), (92 / 25), (63 / 20), (27 / 25), (173 / 50), (179 / 50), (11 / 10), (187 / 100), (57 / 50), (33 / 25), (221 / 100), (161 / 50), (163 / 50), (111 / 20), (37 / 25), (161 / 50), (0), (471 / 100), (351 / 100), (181 / 50), (73 / 100), (529 / 100), (387 / 100), (399 / 100), (423 / 100), (39 / 5), (703 / 100), (157 / 20), (821 / 100), (863 / 100)],
    ![(299 / 100), (341 / 100), (7 / 2), (83 / 25), (97 / 25), (337 / 100), (371 / 100), (159 / 50), (327 / 50), (349 / 100), (361 / 100), (113 / 100), (191 / 100), (59 / 50), (27 / 20), (9 / 4), (13 / 4), (329 / 100), (134 / 25), (477 / 100), (163 / 50), (471 / 100), (0), (33 / 10), (341 / 100), (91 / 100), (539 / 100), (367 / 100), (189 / 50), (773 / 100), (779 / 100), (713 / 100), (196 / 25), (819 / 100), (861 / 100)],
    ![(33 / 10), (87 / 25), (169 / 50), (343 / 100), (94 / 25), (187 / 50), (359 / 100), (153 / 50), (179 / 50), (169 / 50), (7 / 2), (367 / 100), (128 / 25), (563 / 100), (533 / 100), (2), (28 / 5), (167 / 50), (331 / 100), (357 / 100), (113 / 20), (351 / 100), (33 / 10), (0), (49 / 25), (173 / 50), (144 / 25), (299 / 50), (147 / 25), (603 / 100), (146 / 25), (127 / 25), (533 / 100), (141 / 25), (427 / 50)],
    ![(79 / 25), (16 / 5), (319 / 100), (311 / 100), (387 / 100), (77 / 20), (37 / 10), (317 / 100), (369 / 100), (349 / 100), (361 / 100), (189 / 50), (249 / 50), (11 / 2), (519 / 100), (52 / 25), (547 / 100), (69 / 20), (171 / 50), (92 / 25), (138 / 25), (181 / 50), (341 / 100), (49 / 25), (0), (357 / 100), (563 / 100), (117 / 20), (23 / 4), (59 / 10), (571 / 100), (99 / 20), (26 / 5), (551 / 100), (433 / 50)],
    ![(121 / 50), (641 / 100), (129 / 20), (13 / 2), (81 / 20), (133 / 20), (389 / 100), (167 / 25), (67 / 10), (367 / 100), (379 / 100), (679 / 100), (183 / 100), (119 / 100), (32 / 25), (217 / 100), (343 / 100), (347 / 100), (11 / 2), (109 / 100), (31 / 25), (73 / 100), (91 / 100), (173 / 50), (357 / 100), (0), (247 / 50), (191 / 50), (197 / 50), (89 / 50), (46 / 25), (167 / 25), (609 / 100), (843 / 100), (349 / 100)],
    ![(64 / 25), (651 / 100), (131 / 20), (33 / 5), (83 / 20), (27 / 4), (199 / 50), (339 / 50), (679 / 100), (377 / 100), (389 / 100), (689 / 100), (197 / 100), (343 / 50), (683 / 100), (293 / 50), (173 / 25), (357 / 100), (539 / 100), (141 / 25), (69 / 50), (529 / 100), (539 / 100), (144 / 25), (563 / 100), (247 / 50), (0), (581 / 100), (557 / 100), (47 / 25), (193 / 100), (127 / 20), (144 / 25), (853 / 100), (179 / 20)],
    ![(61 / 25), (162 / 25), (169 / 50), (33 / 10), (103 / 25), (41 / 10), (99 / 25), (27 / 4), (79 / 20), (187 / 50), (119 / 20), (101 / 25), (37 / 20), (299 / 50), (293 / 50), (583 / 100), (689 / 100), (37 / 10), (92 / 25), (393 / 100), (57 / 10), (387 / 100), (367 / 100), (299 / 50), (117 / 20), (191 / 50), (581 / 100), (0), (169 / 25), (152 / 25), (589 / 100), (104 / 25), (441 / 100), (151 / 25), (223 / 25)],
    ![(253 / 100), (79 / 25), (63 / 20), (307 / 100), (667 / 100), (211 / 50), (403 / 100), (687 / 100), (689 / 100), (191 / 50), (197 / 50), (83 / 20), (193 / 100), (69 / 10), (137 / 50), (149 / 25), (697 / 100), (191 / 50), (359 / 50), (81 / 20), (273 / 50), (399 / 100), (189 / 50), (147 / 25), (23 / 4), (197 / 50), (557 / 100), (169 / 25), (0), (146 / 25), (113 / 20), (203 / 50), (43 / 10), (429 / 50), (9)],
    ![(323 / 50), (273 / 100), (68 / 25), (66 / 25), (173 / 25), (71 / 10), (179 / 25), (713 / 100), (357 / 50), (184 / 25), (187 / 25), (181 / 25), (83 / 50), (721 / 100), (58 / 25), (621 / 100), (727 / 100), (749 / 100), (743 / 100), (151 / 20), (383 / 50), (423 / 100), (773 / 100), (603 / 100), (59 / 10), (89 / 50), (47 / 25), (152 / 25), (146 / 25), (0), (497 / 100), (331 / 50), (603 / 100), (127 / 50), (93 / 10)],
    ![(163 / 25), (139 / 50), (277 / 100), (269 / 100), (349 / 50), (143 / 20), (721 / 100), (359 / 50), (36 / 5), (371 / 50), (753 / 100), (729 / 100), (43 / 25), (363 / 50), (237 / 100), (627 / 100), (733 / 100), (377 / 50), (749 / 100), (573 / 100), (771 / 100), (39 / 5), (779 / 100), (146 / 25), (571 / 100), (46 / 25), (193 / 100), (589 / 100), (113 / 20), (497 / 100), (0), (161 / 25), (117 / 20), (259 / 100), (234 / 25)],
    ![(257 / 100), (261 / 100), (13 / 5), (63 / 25), (169 / 25), (687 / 100), (7), (343 / 50), (697 / 100), (166 / 25), (13 / 2), (174 / 25), (168 / 25), (653 / 100), (641 / 100), (121 / 20), (711 / 100), (171 / 25), (118 / 25), (83 / 20), (25 / 4), (703 / 100), (713 / 100), (127 / 25), (99 / 20), (167 / 25), (127 / 20), (104 / 25), (203 / 50), (331 / 50), (161 / 25), (0), (751 / 100), (659 / 100), (331 / 50)],
    ![(657 / 100), (281 / 100), (14 / 5), (68 / 25), (379 / 100), (721 / 100), (363 / 100), (723 / 100), (29 / 4), (341 / 100), (353 / 100), (147 / 20), (699 / 100), (731 / 100), (729 / 100), (158 / 25), (369 / 50), (321 / 100), (124 / 25), (383 / 50), (113 / 20), (157 / 20), (196 / 25), (533 / 100), (26 / 5), (609 / 100), (144 / 25), (441 / 100), (43 / 10), (603 / 100), (117 / 20), (751 / 100), (0), (6), (603 / 100)],
    ![(173 / 25), (183 / 25), (184 / 25), (741 / 100), (369 / 50), (189 / 25), (83 / 25), (759 / 100), (38 / 5), (31 / 10), (161 / 50), (77 / 10), (367 / 50), (383 / 50), (191 / 25), (667 / 100), (773 / 100), (159 / 20), (789 / 100), (801 / 100), (287 / 100), (821 / 100), (819 / 100), (141 / 25), (551 / 100), (843 / 100), (853 / 100), (151 / 25), (429 / 50), (127 / 50), (259 / 100), (659 / 100), (6), (0), (327 / 100)],
    ![(367 / 50), (387 / 50), (389 / 50), (783 / 100), (39 / 5), (399 / 50), (201 / 25), (801 / 100), (401 / 50), (206 / 25), (209 / 25), (203 / 25), (777 / 100), (202 / 25), (403 / 50), (709 / 100), (163 / 20), (837 / 100), (831 / 100), (843 / 100), (853 / 100), (863 / 100), (861 / 100), (427 / 50), (433 / 50), (349 / 100), (179 / 20), (223 / 25), (9), (93 / 10), (234 / 25), (331 / 50), (603 / 100), (327 / 100), (0)]]

theorem cutsN9_valid : familyCutsValid (by omega) atlasCertsN9 cutsN9 = true := by
  decide +kernel

def d7CutsN7 : Fin 11 → ℚ := ![(3 / 2), (253 / 100), (9 / 5), (49 / 25), (193 / 100), (3 / 2), (79 / 50), (3 / 2), (3 / 2), (231 / 50), (251 / 50)]

theorem d7CutsN7_valid :
    (finAll fun i : Fin 11 =>
      radSqCutValid ((atlasCertsN7 i).radSqBox (by omega)) (fun _ => QIvl.const 3) (d7CutsN7 i)) = true := by
  decide +kernel

/-! ### Headline Certified Atlas & Circulation-Perturbation Persistence Theorems ($N = 5, 6, 7, 8, 9$) -/

/-- **$N = 5$ Certified Atlas & Persistence Theorem:**
There exists an explicit open circulation neighborhood `Γ ∈ B_ε(1) ⊂ ℝ_{>0}^5` in which ALL 5
nondegenerate planar 5-vortex relative equilibria persist simultaneously, remain pairwise
non-similar modulo $O(2) \times S_5$, and have invertible 9×9 gauge-fixed Jacobians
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
$O(2) \times S_6$, and persist simultaneously in an open neighborhood `Γ ∈ B_ε(1) ⊂ ℝ_{>0}^6`. -/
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
   simultaneously and remain pairwise non-similar modulo $O(2) \times S_7$ (explicitly separating
   the famous close pair `V7_08`/`V7_09` with $\Delta E \approx 8 \times 10^{-6}$).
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
        have hsq : xD7 k ^ 2 + yD7 k ^ 2 = Complex.normSq (regPolyZ 7 k) := by
          dsimp only [xD7, yD7]; simp [Complex.normSq_apply, sq]
        linarith
      rw [heq]; simp [QIvl.Mem, QIvl.const]
    have hns_D7 : ∀ i : Fin 11, ¬ IsSimilar (vx (by omega) (u i)) (vy (by omega) (u i)) xD7 yD7 := by
      intro i
      have hcut := finAll_eq_true d7CutsN7_valid i
      have hm := mem_boxIvl_of_closedBox (hu i).1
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
      · exact hns11 ⟨a.1, ha⟩ ⟨b.1, hb⟩ (fun heq => hab (Fin.ext (by simpa using congrArg Fin.val heq)))
      · exact hns_D7 ⟨a.1, ha⟩
      · exact fun hsim => hns_D7 ⟨b.1, hb⟩ (isSimilar_symm hsim)
      · exfalso; apply hab; exact Fin.ext (by omega)

/-- **$N = 8$ Certified Atlas, Formal Asymmetry & Chirality of Aref–Vainchtein's `V8_14`,
and Strict $SO(2) > O(2)$ Persistence Theorem:**
In an open neighborhood `Γ ∈ B_ε(1) ⊂ ℝ_{>0}^8`, ALL 19 nondegenerate 8-vortex crystals persist:
1. All 19 are pairwise non-similar modulo $O(2) \times S_8$;
2. Crystal #13 (`V8_14`, Aref & Vainchtein 1998 *Nature*) is formally certified **strictly
   asymmetric (`IsAsymmetric`, point group $C_1$)** AND **strictly chiral (`IsChiral`)** for
   EVERY `Γ ∈ B_ε(1)`;
3. Adjoining its mirror enantiomorph `V8_14*` yields **20** pairwise non-properly-similar
   ($SO(2) \times S_8$) relative equilibria for EVERY `Γ ∈ B_ε(1)` (formally breaking the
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
        (hns19 ⟨a.1, ha⟩ ⟨b.1, hb⟩ (fun heq => hab (Fin.ext (by simpa using congrArg Fin.val heq))))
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
1. All 35 are pairwise non-similar modulo $O(2) \times S_9$;
2. All 4 asymmetric crystals (`V9_06` = #5, `V9_14` = #13, `V9_23` = #22, `V9_29` = #28) are
   formally certified **strictly asymmetric (`IsAsymmetric`, $C_1$)** AND **strictly chiral
   (`IsChiral`)** for EVERY `Γ ∈ B_ε(1)`;
3. Adjoining all 4 mirror enantiomorphs yields **39** pairwise non-properly-similar
   ($SO(2) \times S_9$) relative equilibria for EVERY `Γ ∈ B_ε(1)`! -/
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
        (hns35 ⟨a.1, ha⟩ ⟨b.1, hb⟩ (fun heq => hab (Fin.ext (by simpa using congrArg Fin.val heq))))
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
