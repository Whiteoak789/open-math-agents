import OMAStatements.S_arxiv_2405_12836_c2
import Mathlib

namespace Aircraft
open OMA.S_arxiv_2405_12836_c2

lemma nsq (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp

lemma pair (x1 x2 w1 w2 D L : ℝ) (hD : 0 < D) (hL : 0 ≤ L) (h : D ^ 2 + L ^ 2 = x1 ^ 2 + x2 ^ 2) :
    (∀ t : ℝ, 0 ≤ t → D ^ 2 ≤ (x1 + t * w1) ^ 2 + (x2 + t * w2) ^ 2) ↔
      (0 ≤ D * (x1 * w1 + x2 * w2) + L * (x1 * w2 - x2 * w1) ∨ 0 ≤ D * (x1 * w1 + x2 * w2) - L * (x1 * w2 - x2 * w1)) := by
  set d := x1 * w1 + x2 * w2 with hd
  set c := x1 * w2 - x2 * w1 with hc
  have hid : (D ^ 2 + L ^ 2) * (w1 ^ 2 + w2 ^ 2) = c ^ 2 + d ^ 2 := by rw [h, hd, hc]; ring
  have hlag : ∀ t : ℝ, (w1 ^ 2 + w2 ^ 2) * ((x1 + t * w1) ^ 2 + (x2 + t * w2) ^ 2) =
      c ^ 2 + (d + t * (w1 ^ 2 + w2 ^ 2)) ^ 2 := by intro t; rw [hd, hc]; ring
  have hexp : ∀ t : ℝ, (x1 + t * w1) ^ 2 + (x2 + t * w2) ^ 2 = D ^ 2 + L ^ 2 + 2 * (t * d) + t ^ 2 * (w1 ^ 2 + w2 ^ 2) := by
    intro t; rw [h, hd]; ring
  have hW : 0 ≤ w1 ^ 2 + w2 ^ 2 := by positivity
  have hWpos : d < 0 → 0 < w1 ^ 2 + w2 ^ 2 := by
    intro hdn
    rcases hW.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at hid
      nlinarith [sq_nonneg c, mul_pos_of_neg_of_neg hdn hdn]
  set W := w1 ^ 2 + w2 ^ 2
  constructor
  · intro H
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hdn : d < 0 := by
      by_contra hge
      have := mul_nonneg hD.le (not_lt.1 hge)
      linarith
    have hWp := hWpos hdn
    have hH := H (-d / W) (div_nonneg (by linarith) hWp.le)
    have hl := hlag (-d / W)
    have h0 : d + -d / W * W = 0 := by field_simp; ring
    rw [h0] at hl
    have h3 : D ^ 2 * W ≤ c ^ 2 := by nlinarith
    have h4 : (L * c) ^ 2 < (D * d) ^ 2 := by nlinarith [mul_pos_of_neg_of_neg h1 h2]
    have h5 : (D ^ 2 + L ^ 2) * (D ^ 2 * W) ≤ (D ^ 2 + L ^ 2) * c ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
    have h6 : (D ^ 2 + L ^ 2) * (D ^ 2 * W) = D ^ 2 * (c ^ 2 + d ^ 2) := by rw [← hid]; ring
    nlinarith
  · intro H t ht
    by_cases hdn : d < 0
    · have hWp := hWpos hdn
      have h4 : (D * d) ^ 2 ≤ (L * c) ^ 2 := by
        have hDd : D * d < 0 := mul_neg_of_pos_of_neg hD hdn
        rcases H with H | H
        · nlinarith
        · nlinarith
      have h6 : (D ^ 2 + L ^ 2) * (D ^ 2 * W) = D ^ 2 * (c ^ 2 + d ^ 2) := by rw [← hid]; ring
      have h3 : D ^ 2 * W ≤ c ^ 2 := by
        have hp : 0 < D ^ 2 + L ^ 2 := by positivity
        refine le_of_mul_le_mul_left ?_ hp
        nlinarith
      have hl := hlag t
      refine le_of_mul_le_mul_left ?_ hWp
      nlinarith [sq_nonneg (d + t * W)]
    · rw [hexp]
      have := mul_nonneg ht (not_lt.1 hdn)
      have := mul_nonneg (sq_nonneg t) hW
      nlinarith [sq_nonneg L]

lemma bound (x w : Plane) (D L V : ℝ) (h : D ^ 2 + L ^ 2 = ‖x‖ ^ 2) (hw : ‖w‖ ≤ 2 * V) (s : ℝ) (hs : s ^ 2 = 1) :
    -(2 * V * ‖x‖ ^ 2) ≤ D * dot x w + s * (L * cross x w) := by
  have h1 : (D * dot x w + s * (L * cross x w)) ^ 2 ≤ (‖x‖ ^ 2 * ‖w‖) ^ 2 := by
    have : (‖x‖ ^ 2 * ‖w‖) ^ 2 = (D ^ 2 + L ^ 2) * (dot x w ^ 2 + cross x w ^ 2) := by
      rw [h, mul_pow, nsq w]
      have : dot x w ^ 2 + cross x w ^ 2 = ‖x‖ ^ 2 * (w 0 ^ 2 + w 1 ^ 2) := by rw [nsq x]; unfold dot cross; ring
      rw [this]; ring
    rw [this]
    have e : (D * dot x w + s * (L * cross x w)) ^ 2 + (s * (D * cross x w) - L * dot x w) ^ 2 =
        D ^ 2 * dot x w ^ 2 + L ^ 2 * dot x w ^ 2 + s ^ 2 * (L ^ 2 * cross x w ^ 2 + D ^ 2 * cross x w ^ 2) := by ring
    rw [hs] at e
    nlinarith [sq_nonneg (s * (D * cross x w) - L * dot x w)]
  have h2 := abs_le_of_sq_le_sq h1 (by positivity)
  have h3 : ‖x‖ ^ 2 * ‖w‖ ≤ ‖x‖ ^ 2 * (2 * V) := mul_le_mul_of_nonneg_left hw (by positivity)
  have := (abs_le.1 h2).1
  linarith

lemma sep_iff (x w : Plane) (D : ℝ) (hD : 0 < D) (h : D ≤ ‖x‖) :
    (∀ t : ℝ, 0 ≤ t → D ≤ ‖x + t • w‖) ↔
      (0 ≤ D * dot x w + √(‖x‖ ^ 2 - D ^ 2) * cross x w ∨ 0 ≤ D * dot x w - √(‖x‖ ^ 2 - D ^ 2) * cross x w) := by
  have hL : D ^ 2 + √(‖x‖ ^ 2 - D ^ 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [Real.sq_sqrt (by nlinarith), ← nsq]; ring
  unfold dot cross
  rw [← pair (x 0) (x 1) (w 0) (w 1) D _ hD (Real.sqrt_nonneg _) hL]
  refine forall₂_congr fun t _ => ?_
  rw [← pow_le_pow_iff_left₀ hD.le (norm_nonneg _) two_ne_zero, nsq]
  simp

end Aircraft

open OMA.S_arxiv_2405_12836_c2 Aircraft in
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_12836_c2.main := by
  intro n p D V hD hsep
  have hsep' : ∀ i j, i < j → D ≤ ‖p i - p j‖ := fun i j h => by rw [← dist_eq_norm]; exact hsep i j h
  refine ⟨fun v hv => ?_, fun z => ?_⟩
  · have key : ∀ i j, i < j → ((∀ t : ℝ, 0 ≤ t → D ≤ dist (p i + t • v i) (p j + t • v j)) ↔ _) := fun i j hij => by
      refine Iff.trans ?_ (sep_iff (p i - p j) (v i - v j) D hD (hsep' i j hij))
      refine forall₂_congr fun t _ => ?_
      rw [dist_eq_norm, show p i + t • v i - (p j + t • v j) = p i - p j + t • (v i - v j) by rw [smul_sub]; abel]
    have hb : ∀ i j, i < j → ∀ s : ℝ, s ^ 2 = 1 → -(2 * V * ‖p i - p j‖ ^ 2) ≤ D * dot (p i - p j) (v i - v j) +
        s * (√(‖p i - p j‖ ^ 2 - D ^ 2) * cross (p i - p j) (v i - v j)) := by
      intro i j hij s hs
      have := hsep' i j hij
      refine bound _ _ D _ V ?_ ?_ s hs
      · rw [Real.sq_sqrt (by nlinarith)]; ring
      · have := norm_sub_le (v i) (v j)
        linarith [hv i, hv j]
    constructor
    · intro H
      classical
      refine ⟨fun i j => if 0 ≤ D * dot (p i - p j) (v i - v j) + √(‖p i - p j‖ ^ 2 - D ^ 2) * cross (p i - p j) (v i - v j)
        then 0 else 1, fun i j => by dsimp only; split_ifs <;> simp, fun i j hij => ?_⟩
      have h1 := (key i j hij).1 (H i j hij)
      have h2 := hb i j hij 1 (by norm_num)
      have h3 := hb i j hij (-1) (by norm_num)
      dsimp only
      split_ifs with h
      · constructor <;> linarith
      · have := h1.resolve_left h
        constructor <;> linarith
    · rintro ⟨z, hz, H⟩ i j hij
      rw [key i j hij]
      have := H i j hij
      rcases hz i j with h | h <;> rw [h] at this
      · left; linarith [this.1]
      · right; linarith [this.2]
  · rintro v ⟨hv, hvM⟩ w ⟨hw, hwM⟩ a b ha hb hab
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have h1 : ‖(a • v + b • w) i‖ ≤ a * ‖v i‖ + b * ‖w i‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        simp [norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
      have h2 := mul_le_mul_of_nonneg_left (hv i) ha
      have h3 := mul_le_mul_of_nonneg_left (hw i) hb
      have h4 : a * V + b * V = V := by rw [← add_mul, hab, one_mul]
      linarith
    · obtain ⟨h1, h2⟩ := hvM i j hij
      obtain ⟨h3, h4⟩ := hwM i j hij
      have hd : dot (p i - p j) ((a • v + b • w) i - (a • v + b • w) j) =
          a * dot (p i - p j) (v i - v j) + b * dot (p i - p j) (w i - w j) := by
        simp [dot]; ring
      have hc : cross (p i - p j) ((a • v + b • w) i - (a • v + b • w) j) =
          a * cross (p i - p j) (v i - v j) + b * cross (p i - p j) (w i - w j) := by
        simp [cross]; ring
      rw [hd, hc]
      have e : b = 1 - a := by linarith
      have g1 := mul_le_mul_of_nonneg_left h1 ha
      have g2 := mul_le_mul_of_nonneg_left h2 ha
      have g3 := mul_le_mul_of_nonneg_left h3 hb
      have g4 := mul_le_mul_of_nonneg_left h4 hb
      subst e
      constructor
      · linarith
      · linarith
