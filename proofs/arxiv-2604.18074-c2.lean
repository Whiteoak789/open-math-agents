import OMAStatements.S_arxiv_2604_18074_c2
import Mathlib

namespace L18074

open OMA.S_arxiv_2604_18074_c2

variable {K : Type} [Field K]

lemma legendre_c4 (l : K) : (legendre l).c₄ = 16 * (l ^ 2 - l + 1) := by
  simp [legendre, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring

lemma legendre_Δ (l : K) : (legendre l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  simp [legendre, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring

lemma cubic_c4 (a b c : K) :
    (cubic a b c).c₄ = 16 * (a ^ 2 + b ^ 2 + c ^ 2 - a * b - a * c - b * c) := by
  simp [cubic, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring

lemma cubic_Δ (a b c : K) :
    (cubic a b c).Δ = 16 * (a - b) ^ 2 * (a - c) ^ 2 * (b - c) ^ 2 := by
  simp [cubic, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring

lemma sq_ne (s t : K) (h : s ^ 2 ≠ t ^ 2) : t - s ≠ 0 ∧ t + s ≠ 0 := by
  constructor
  · intro h'; apply h; have : t = s := by linear_combination h'
    rw [this]
  · intro h'; apply h; have : t = -s := by linear_combination h'
    rw [this]; ring

end L18074

open OMA.S_arxiv_2604_18074_c2 L18074 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_18074_c2.main := by
  intro K _ h2 h3
  have h16 : (16 : K) ≠ 0 := by
    have : (16 : K) = 2 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro s t ⟨hs0, hs1, hsm, ht0, ht1, htm, hst⟩
    obtain ⟨hd, hp⟩ := sq_ne s t hst
    have a1 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    have a2 : 1 + s ≠ 0 := by intro h; apply hsm; linear_combination h
    have a3 : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
    have a4 : 1 + t ≠ 0 := by intro h; apply htm; linear_combination h
    have a5 : 1 - s ^ 2 ≠ 0 := by
      have : 1 - s ^ 2 = (1 - s) * (1 + s) := by ring
      rw [this]; exact mul_ne_zero a1 a2
    have eD : lam1 s t ^ 2 - 2 * lam1 s t + lam3 s t =
        -(2 * (1 - t) * (t - s)) / ((1 - s) ^ 2 * (1 + s)) := by
      unfold lam1 lam3; field_simp; ring
    have hD : lam1 s t ^ 2 - 2 * lam1 s t + lam3 s t ≠ 0 := by
      rw [eD]; exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h2 a3) hd))
        (mul_ne_zero (pow_ne_zero 2 a1) a2)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hD, ?_⟩, ?_, ?_⟩
    · unfold lam1; exact div_ne_zero hd a1
    · unfold lam1; intro h; rw [div_eq_one_iff_eq a1] at h; apply ht1; linear_combination h
    · unfold lam3
      exact div_ne_zero (by have := hd; have := hp; intro h; apply hst; linear_combination -h) a5
    · unfold lam3; intro h; rw [div_eq_one_iff_eq a5] at h
      apply a3
      have : (1 - t) * (1 + t) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp this with h' | h'
      · exact h'
      · exact absurd h' a4
    · have : lam1 s t - lam3 s t = (1 - t) * (t - s) / ((1 - s) * (1 + s)) := by
        unfold lam1 lam3; field_simp; ring
      rw [this]; exact div_ne_zero (mul_ne_zero a3 hd) (mul_ne_zero a1 a2)
    · have : lam1 s t ^ 2 - lam3 s t = -(2 * s * (1 - t) * (t - s)) / ((1 - s) ^ 2 * (1 + s)) := by
        unfold lam1 lam3; field_simp; ring
      rw [this]; exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hs0)
        a3) hd)) (mul_ne_zero (pow_ne_zero 2 a1) a2)
    · have : 2 * lam1 s t * lam3 s t - lam1 s t ^ 2 - lam3 s t =
          -(2 * t * (1 - t) * (t - s)) / ((1 - s) ^ 2 * (1 + s)) := by
        unfold lam1 lam3; field_simp; ring
      rw [this]; exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 ht0)
        a3) hd)) (mul_ne_zero (pow_ne_zero 2 a1) a2)
    · unfold sOf; rw [div_eq_iff hD]; unfold lam1 lam3; field_simp; ring
    · unfold tOf; rw [div_eq_iff hD]; unfold lam1 lam3; field_simp; ring
  · rintro l₁ l₃ ⟨h10, h11, h30, h31, hA, hB, hD, hC⟩
    have b1 : l₁ - 1 ≠ 0 := sub_ne_zero.mpr h11
    have b3 : l₃ - 1 ≠ 0 := sub_ne_zero.mpr h31
    have es1 : sOf l₁ l₃ - 1 = 2 * (l₁ - l₃) / (l₁ ^ 2 - 2 * l₁ + l₃) := by
      unfold sOf; rw [div_sub_one hD]; congr 1; ring
    have es2 : sOf l₁ l₃ + 1 = 2 * l₁ * (l₁ - 1) / (l₁ ^ 2 - 2 * l₁ + l₃) := by
      unfold sOf; rw [div_add_one hD]; congr 1; ring
    have et1 : tOf l₁ l₃ - 1 = -(2 * (l₁ - 1) * (l₁ - l₃)) / (l₁ ^ 2 - 2 * l₁ + l₃) := by
      unfold tOf; rw [div_sub_one hD]; congr 1; ring
    have et2 : tOf l₁ l₃ + 1 = 2 * l₁ * (l₃ - 1) / (l₁ ^ 2 - 2 * l₁ + l₃) := by
      unfold tOf; rw [div_add_one hD]; congr 1; ring
    have est1 : sOf l₁ l₃ - tOf l₁ l₃ = 2 * l₁ * (l₁ - l₃) / (l₁ ^ 2 - 2 * l₁ + l₃) := by
      unfold sOf tOf; rw [div_sub_div_same]; congr 1; ring
    have est2 : sOf l₁ l₃ + tOf l₁ l₃ = 2 * l₃ * (l₁ - 1) / (l₁ ^ 2 - 2 * l₁ + l₃) := by
      unfold sOf tOf; rw [← add_div]; congr 1; ring
    have n1 : sOf l₁ l₃ - 1 ≠ 0 := by rw [es1]; exact div_ne_zero (mul_ne_zero h2 hA) hD
    have n2 : sOf l₁ l₃ + 1 ≠ 0 := by
      rw [es2]; exact div_ne_zero (mul_ne_zero (mul_ne_zero h2 h10) b1) hD
    have n3 : tOf l₁ l₃ - 1 ≠ 0 := by
      rw [et1]; exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h2 b1) hA)) hD
    have n4 : tOf l₁ l₃ + 1 ≠ 0 := by
      rw [et2]; exact div_ne_zero (mul_ne_zero (mul_ne_zero h2 h10) b3) hD
    have n5 : sOf l₁ l₃ - tOf l₁ l₃ ≠ 0 := by
      rw [est1]; exact div_ne_zero (mul_ne_zero (mul_ne_zero h2 h10) hA) hD
    have n6 : sOf l₁ l₃ + tOf l₁ l₃ ≠ 0 := by
      rw [est2]; exact div_ne_zero (mul_ne_zero (mul_ne_zero h2 h30) b1) hD
    have m1 : 1 - sOf l₁ l₃ ≠ 0 := by intro h; apply n1; linear_combination -h
    have m2 : 1 - sOf l₁ l₃ ^ 2 ≠ 0 := by
      have : 1 - sOf l₁ l₃ ^ 2 = -((sOf l₁ l₃ - 1) * (sOf l₁ l₃ + 1)) := by ring
      rw [this]; exact neg_ne_zero.mpr (mul_ne_zero n1 n2)
    refine ⟨⟨div_ne_zero hB hD, fun h => n1 (by rw [h]; ring), fun h => n2 (by rw [h]; ring),
      div_ne_zero hC hD, fun h => n3 (by rw [h]; ring), fun h => n4 (by rw [h]; ring), ?_⟩, ?_, ?_⟩
    · intro h; apply mul_ne_zero n5 n6
      linear_combination h
    · unfold lam1
      rw [div_eq_iff m1, show tOf l₁ l₃ - sOf l₁ l₃ = -(sOf l₁ l₃ - tOf l₁ l₃) by ring,
        show 1 - sOf l₁ l₃ = -(sOf l₁ l₃ - 1) by ring, est1, es1]
      field_simp
    · unfold lam3
      rw [div_eq_iff m2,
        show tOf l₁ l₃ ^ 2 - sOf l₁ l₃ ^ 2 = -(sOf l₁ l₃ - tOf l₁ l₃) * (sOf l₁ l₃ + tOf l₁ l₃) by ring,
        show 1 - sOf l₁ l₃ ^ 2 = -(sOf l₁ l₃ - 1) * (sOf l₁ l₃ + 1) by ring, est1, est2, es1, es2]
      field_simp
  · rintro s t ⟨hs0, hs1, hsm, ht0, ht1, htm, hst⟩
    obtain ⟨hd, hp⟩ := sq_ne s t hst
    have a1 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    have a3 : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
    have l0 : lam1 s t ≠ 0 := by unfold lam1; exact div_ne_zero hd a1
    have l1 : lam1 s t - 1 ≠ 0 := by
      unfold lam1; rw [div_sub_one a1]; exact div_ne_zero (by intro h; apply a3; linear_combination -h) a1
    refine ⟨?_, ?_, ?_⟩
    · rw [cubic_Δ]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 2 a1)) (pow_ne_zero 2 a3))
        (pow_ne_zero 2 (by intro h; apply hd; linear_combination -h))
    · rw [legendre_Δ]; exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 2 l0)) (pow_ne_zero 2 l1)
    · rw [cubic_c4, cubic_Δ, legendre_c4, legendre_Δ]; unfold lam1; field_simp; ring
  · intro ω hω
    have w3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
    have w0 : ω ≠ 0 := by intro h; rw [h] at hω; norm_num at hω
    have w1 : ω - 1 ≠ 0 := by
      intro h; have : ω = 1 := by linear_combination h
      rw [this] at hω; apply h3; linear_combination hω
    have w2 : ω + 1 ≠ 0 := by
      intro h; have : ω = -1 := by linear_combination h
      rw [this] at hω; norm_num at hω
    have w4 : 1 - ω ≠ 0 := by intro h; apply w1; linear_combination -h
    have g : GoodST ω (ω ^ 2) := by
      refine ⟨w0, fun h => w1 (by rw [h]; ring), fun h => w2 (by rw [h]; ring), pow_ne_zero 2 w0,
        ?_, ?_, ?_⟩
      · intro h; apply h3
        have e : ω = -2 := by linear_combination hω - h
        rw [e] at h; linear_combination h
      · intro h; apply w0; linear_combination hω - h
      · intro h; apply mul_ne_zero w0 w1
        linear_combination h + ω * w3
    have e3 : lam3 ω (ω ^ 2) = -(ω ^ 2) := by
      have : 1 - ω ^ 2 ≠ 0 := by
        have : 1 - ω ^ 2 = -((ω - 1) * (ω + 1)) := by ring
        rw [this]; exact neg_ne_zero.mpr (mul_ne_zero w1 w2)
      unfold lam3; rw [div_eq_iff this]; ring
    have e4 : lam4 ω (ω ^ 2) = -ω := by
      have : (ω ^ 2) ^ 2 * (1 - ω ^ 2) ≠ 0 := by
        have : 1 - ω ^ 2 = -((ω - 1) * (ω + 1)) := by ring
        rw [this]
        exact mul_ne_zero (pow_ne_zero 2 (pow_ne_zero 2 w0)) (neg_ne_zero.mpr (mul_ne_zero w1 w2))
      unfold lam4; rw [div_eq_iff this]; linear_combination (ω ^ 2 - ω ^ 4) * w3
    have q1 : 1 - ω ^ 2 ≠ 0 := by
      have : 1 - ω ^ 2 = (1 - ω) * (1 + ω) := by ring
      rw [this]; exact mul_ne_zero w4 (by rw [add_comm]; exact w2)
    have q2 : ω - ω ^ 2 ≠ 0 := by
      have : ω - ω ^ 2 = ω * (1 - ω) := by ring
      rw [this]; exact mul_ne_zero w0 w4
    have q3 : -(ω ^ 2) - 1 ≠ 0 := by
      have : -(ω ^ 2) - 1 = ω := by linear_combination -hω
      rw [this]; exact w0
    have q4 : -ω - 1 ≠ 0 := by
      have : -ω - 1 = ω ^ 2 := by linear_combination -hω
      rw [this]; exact pow_ne_zero 2 w0
    refine ⟨g, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [cubic_c4]; linear_combination (16 * ω - 16) * w3
    · rw [cubic_Δ]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 2 w4)) (pow_ne_zero 2 q1))
        (pow_ne_zero 2 q2)
    · rw [e3, legendre_c4]; linear_combination (16 * ω ^ 2 - 16 * ω + 16) * hω
    · rw [e3, legendre_Δ]
      exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 2 (neg_ne_zero.mpr (pow_ne_zero 2 w0))))
        (pow_ne_zero 2 q3)
    · rw [e4, legendre_c4]; linear_combination 16 * hω
    · rw [e4, legendre_Δ]
      exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 2 (neg_ne_zero.mpr w0))) (pow_ne_zero 2 q4)
