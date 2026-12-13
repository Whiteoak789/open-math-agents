import OMAReductions.R_erdos_132_R2_H1_R1_H2_R1

/-!
# Positive-Definite Simplex Gram Lower Bound (`2 ≤ |dists A|`) and 2-Distance vs. `≥ 3`-Distance Split for `erdos-132.R2.H1.R1.H2.R1.H2`

Unconditionally proves that no four distinct points in `ℝ²` can be pairwise equidistant:
taking `v_i = p_i - p_0` (`i = 1, 2, 3`), any nontrivial linear dependence
`c₁ • v₁ + c₂ • v₂ + c₃ • v₃ = 0` satisfies the positive-definite Gram identity
`0 = ‖c₁ v₁ + c₂ v₂ + c₃ v₃‖² = (d² / 2) * ((c₁ + c₂ + c₃)² + c₁² + c₂² + c₃²) > 0`.

Consequently every configuration `A ⊂ ℝ²` with `5 ≤ A.card` realizes at least two distinct
positive distances (`2 ≤ (A.offDiag.image (fun p => dist p.1 p.2)).card`). This splits
`erdos-132.R2.H1.R1.H2.R1.H2` cleanly into:
- `H1`: 2-distance sets in `ℝ²` (`(A.offDiag.image ...).card = 2`, `5 ≤ A.card`);
- `H2`: sets with at least 3 distinct distances (`3 ≤ (A.offDiag.image ...).card`, forcing
  `6 ≤ A.card` from `3 ≤ A.card / 2`).
-/

namespace OMA.R_erdos_132_R2_H1_R1_H2_R1_H2_R1

open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)

private lemma dist_sq_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

private lemma linear_dep_three_in_r2 (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    ∃ c₁ c₂ c₃ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) ∧
      c₁ * a₁ + c₂ * a₂ + c₃ * a₃ = 0 ∧
      c₁ * b₁ + c₂ * b₂ + c₃ * b₃ = 0 := by
  let c₁ := a₂ * b₃ - b₂ * a₃
  let c₂ := a₃ * b₁ - b₃ * a₁
  let c₃ := a₁ * b₂ - b₁ * a₂
  by_cases hnz : c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0
  · exact ⟨c₁, c₂, c₃, hnz, by dsimp [c₁, c₂, c₃]; ring, by dsimp [c₁, c₂, c₃]; ring⟩
  · push Not at hnz
    obtain ⟨_, _, hc3⟩ := hnz
    by_cases ha1 : a₁ ≠ 0
    · exact ⟨-a₂, a₁, 0, Or.inr (Or.inl ha1), by ring, by dsimp [c₃] at hc3; linarith⟩
    · by_cases hb1 : b₁ ≠ 0
      · exact ⟨-b₂, b₁, 0, Or.inr (Or.inl hb1), by dsimp [c₃] at hc3; linarith, by ring⟩
      · push Not at ha1 hb1
        exact ⟨1, 0, 0, Or.inl one_ne_zero, by simp [ha1], by simp [hb1]⟩

private lemma no_four_equidistant_r2 {p₀ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hd : 0 < d)
    (h01 : dist p₁ p₀ = d) (h02 : dist p₂ p₀ = d) (h03 : dist p₃ p₀ = d)
    (h12 : dist p₁ p₂ = d) (h13 : dist p₁ p₃ = d) (h23 : dist p₂ p₃ = d) : False := by
  set a₁ := p₁ 0 - p₀ 0
  set b₁ := p₁ 1 - p₀ 1
  set a₂ := p₂ 0 - p₀ 0
  set b₂ := p₂ 1 - p₀ 1
  set a₃ := p₃ 0 - p₀ 0
  set b₃ := p₃ 1 - p₀ 1
  have e01 : a₁ ^ 2 + b₁ ^ 2 = d ^ 2 := by rw [← dist_sq_fin2 p₁ p₀, h01]
  have e02 : a₂ ^ 2 + b₂ ^ 2 = d ^ 2 := by rw [← dist_sq_fin2 p₂ p₀, h02]
  have e03 : a₃ ^ 2 + b₃ ^ 2 = d ^ 2 := by rw [← dist_sq_fin2 p₃ p₀, h03]
  have e12 : (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 = d ^ 2 := by
    have h := dist_sq_fin2 p₁ p₂
    rw [h12] at h
    have h1 : p₁ 0 - p₂ 0 = a₁ - a₂ := by dsimp [a₁, a₂]; ring
    have h2 : p₁ 1 - p₂ 1 = b₁ - b₂ := by dsimp [b₁, b₂]; ring
    linarith [h, show (p₁ 0 - p₂ 0) ^ 2 = (a₁ - a₂) ^ 2 by rw [h1],
      show (p₁ 1 - p₂ 1) ^ 2 = (b₁ - b₂) ^ 2 by rw [h2]]
  have e13 : (a₁ - a₃) ^ 2 + (b₁ - b₃) ^ 2 = d ^ 2 := by
    have h := dist_sq_fin2 p₁ p₃
    rw [h13] at h
    have h1 : p₁ 0 - p₃ 0 = a₁ - a₃ := by dsimp [a₁, a₃]; ring
    have h2 : p₁ 1 - p₃ 1 = b₁ - b₃ := by dsimp [b₁, b₃]; ring
    linarith [h, show (p₁ 0 - p₃ 0) ^ 2 = (a₁ - a₃) ^ 2 by rw [h1],
      show (p₁ 1 - p₃ 1) ^ 2 = (b₁ - b₃) ^ 2 by rw [h2]]
  have e23 : (a₂ - a₃) ^ 2 + (b₂ - b₃) ^ 2 = d ^ 2 := by
    have h := dist_sq_fin2 p₂ p₃
    rw [h23] at h
    have h1 : p₂ 0 - p₃ 0 = a₂ - a₃ := by dsimp [a₂, a₃]; ring
    have h2 : p₂ 1 - p₃ 1 = b₂ - b₃ := by dsimp [b₂, b₃]; ring
    linarith [h, show (p₂ 0 - p₃ 0) ^ 2 = (a₂ - a₃) ^ 2 by rw [h1],
      show (p₂ 1 - p₃ 1) ^ 2 = (b₂ - b₃) ^ 2 by rw [h2]]
  have h12_dot : 2 * (a₁ * a₂ + b₁ * b₂) = d ^ 2 := by linear_combination e01 + e02 - e12
  have h13_dot : 2 * (a₁ * a₃ + b₁ * b₃) = d ^ 2 := by linear_combination e01 + e03 - e13
  have h23_dot : 2 * (a₂ * a₃ + b₂ * b₃) = d ^ 2 := by linear_combination e02 + e03 - e23
  obtain ⟨c₁, c₂, c₃, hnz, hxa, hxb⟩ := linear_dep_three_in_r2 a₁ b₁ a₂ b₂ a₃ b₃
  have hgram : d ^ 2 * ((c₁ + c₂ + c₃) ^ 2 + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2) = 0 := by
    linear_combination
      2 * (c₁ * a₁ + c₂ * a₂ + c₃ * a₃) * hxa +
      2 * (c₁ * b₁ + c₂ * b₂ + c₃ * b₃) * hxb -
      2 * c₁ ^ 2 * e01 - 2 * c₂ ^ 2 * e02 - 2 * c₃ ^ 2 * e03 -
      2 * c₁ * c₂ * h12_dot - 2 * c₁ * c₃ * h13_dot - 2 * c₂ * c₃ * h23_dot
  have hpos_d : 0 < d ^ 2 := sq_pos_of_pos hd
  have hpos_c : 0 < (c₁ + c₂ + c₃) ^ 2 + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 := by
    have hs0 : 0 ≤ (c₁ + c₂ + c₃) ^ 2 := sq_nonneg _
    have hs1 : 0 ≤ c₁ ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ c₂ ^ 2 := sq_nonneg _
    have hs3 : 0 ≤ c₃ ^ 2 := sq_nonneg _
    rcases hnz with h1 | h2 | h3
    · have : 0 < c₁ ^ 2 := sq_pos_of_ne_zero h1; linarith
    · have : 0 < c₂ ^ 2 := sq_pos_of_ne_zero h2; linarith
    · have : 0 < c₃ ^ 2 := sq_pos_of_ne_zero h3; linarith
  exact ne_of_gt (mul_pos hpos_d hpos_c) hgram

private lemma two_le_card_dists_of_four_le (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (h4 : 4 ≤ A.card) :
    2 ≤ (A.offDiag.image (fun p => dist p.1 p.2)).card := by
  have hpick : ∃ p₀ ∈ A, ∃ p₁ ∈ A, ∃ p₂ ∈ A, ∃ p₃ ∈ A,
      p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₀ ≠ p₃ ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hA1 : 3 ≤ (A.erase p₀).card := by rw [Finset.card_erase_of_mem hp₀]; omega
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp (by omega : 0 < (A.erase p₀).card)
    have hA2 : 2 ≤ ((A.erase p₀).erase p₁).card := by rw [Finset.card_erase_of_mem hp₁]; omega
    obtain ⟨p₂, hp₂⟩ := Finset.card_pos.mp (by omega : 0 < ((A.erase p₀).erase p₁).card)
    have hA3 : 1 ≤ (((A.erase p₀).erase p₁).erase p₂).card := by
      rw [Finset.card_erase_of_mem hp₂]; omega
    obtain ⟨p₃, hp₃⟩ := Finset.card_pos.mp (by omega : 0 < (((A.erase p₀).erase p₁).erase p₂).card)
    simp only [Finset.mem_erase] at hp₁ hp₂ hp₃
    exact ⟨p₀, hp₀, p₁, hp₁.2, p₂, hp₂.2.2, p₃, hp₃.2.2.2,
      hp₁.1.symm, hp₂.2.1.symm, hp₃.2.2.1.symm, hp₂.1.symm, hp₃.2.1.symm, hp₃.1.symm⟩
  obtain ⟨p₀, hp₀, p₁, hp₁, p₂, hp₂, p₃, hp₃, h01, h02, h03, h12, h13, h23⟩ := hpick
  by_contra hlt
  have hle1 : (A.offDiag.image (fun p => dist p.1 p.2)).card ≤ 1 := by omega
  have hmem : ∀ {x y : EuclideanSpace ℝ (Fin 2)}, x ∈ A → y ∈ A → x ≠ y →
      dist x y ∈ A.offDiag.image (fun p => dist p.1 p.2) := fun {x y} hx hy hne =>
    Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩, rfl⟩
  have heq : ∀ {a b : ℝ},
      a ∈ A.offDiag.image (fun p => dist p.1 p.2) →
      b ∈ A.offDiag.image (fun p => dist p.1 p.2) → a = b :=
    fun ha hb => Finset.card_le_one.mp hle1 _ ha _ hb
  let d := dist p₁ p₀
  have hd : 0 < d := dist_pos.mpr h01.symm
  exact no_four_equidistant_r2 hd rfl
    (heq (hmem hp₂ hp₀ h02.symm) (hmem hp₁ hp₀ h01.symm))
    (heq (hmem hp₃ hp₀ h03.symm) (hmem hp₁ hp₀ h01.symm))
    (heq (hmem hp₁ hp₂ h12) (hmem hp₁ hp₀ h01.symm))
    (heq (hmem hp₁ hp₃ h13) (hmem hp₁ hp₀ h01.symm))
    (heq (hmem hp₂ hp₃ h23) (hmem hp₁ hp₀ h01.symm))

/-- 2-distance residual configurations (`(dists A).card = 2`, `5 ≤ A.card`). -/
def H1 : Prop :=
  ∀ (A : Finset (EuclideanSpace ℝ (Fin 2))), 5 ≤ A.card →
    ((A.offDiag.image (fun p => dist p.1 p.2))).card = 2 →
    2 * A.card < 3 * (A \ (fun S : Finset (EuclideanSpace ℝ (Fin 2)) =>
      S.filter (fun x => x ∈ convexHull ℝ ((S.erase x : Finset _) : Set _)))^[2] A).card →
    (∀ d ∈ (A.offDiag.image (fun p => dist p.1 p.2)), ∀ e ∈ (A.offDiag.image (fun p => dist p.1 p.2)), d < e → ∀ u ∈ A, ∀ v ∈ A,
      u ≠ v → dist u v ≠ d → d ∈ ((A \ {u, v}).offDiag.image (fun p => dist p.1 p.2))) →
    ∃ d ∈ (A.offDiag.image (fun p => dist p.1 p.2)), (∃ e ∈ (A.offDiag.image (fun p => dist p.1 p.2)), d < e) ∧ pairMultiplicity A d ≤ A.card

/-- Residual configurations with at least 3 distinct distances (`3 ≤ (dists A).card`, `6 ≤ A.card`). -/
def H2 : Prop :=
  ∀ (A : Finset (EuclideanSpace ℝ (Fin 2))), 6 ≤ A.card →
    3 ≤ ((A.offDiag.image (fun p => dist p.1 p.2))).card →
    ((A.offDiag.image (fun p => dist p.1 p.2))).card ≤ A.card / 2 →
    2 * A.card < 3 * (A \ (fun S : Finset (EuclideanSpace ℝ (Fin 2)) =>
      S.filter (fun x => x ∈ convexHull ℝ ((S.erase x : Finset _) : Set _)))^[2] A).card →
    (∀ d ∈ (A.offDiag.image (fun p => dist p.1 p.2)), ∀ e ∈ (A.offDiag.image (fun p => dist p.1 p.2)), d < e → ∀ u ∈ A, ∀ v ∈ A,
      u ≠ v → dist u v ≠ d → d ∈ ((A \ {u, v}).offDiag.image (fun p => dist p.1 p.2))) →
    ∃ d ∈ (A.offDiag.image (fun p => dist p.1 p.2)), (∃ e ∈ (A.offDiag.image (fun p => dist p.1 p.2)), d < e) ∧ pairMultiplicity A d ≤ A.card

theorem main : H1 → H2 → OMA.R_erdos_132_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 A hn hnum hlayers hsurv
  have h2dist : 2 ≤ (A.offDiag.image (fun p => dist p.1 p.2)).card :=
    two_le_card_dists_of_four_le A (by omega)
  by_cases hEq2 : (A.offDiag.image (fun p => dist p.1 p.2)).card = 2
  · exact h1 A hn hEq2 hlayers hsurv
  · have h3dist : 3 ≤ (A.offDiag.image (fun p => dist p.1 p.2)).card := by omega
    have h6 : 6 ≤ A.card := by omega
    exact h2 A h6 h3dist hnum hlayers hsurv

end OMA.R_erdos_132_R2_H1_R1_H2_R1_H2_R1
