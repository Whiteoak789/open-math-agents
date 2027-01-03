import OMAStatements.S_mo_383032_c2
import Mathlib

/-!
Proof (following Cameron-Lyons' comment): with `p = a+b, q = c+d, x = a-b, y = c-d`, the shoelace
formulas give `144 I = p q s B`, `B = 3(p²+q²) + x² + y² - 4xyz`. After symmetries, `0 ≤ y ≤ x`;
the two sides from `(a,0)` give `(p+x)² + q² + 3y² - 4(p+x)yz ≤ 4`, and with `t = x/p` a case
split at `t = 1/2` gives `B ≤ 10 - 2√3`.
-/

namespace W8MO383032

open OMA.S_mo_383032_c2

noncomputable def B0 (a b c d z : ℝ) : ℝ :=
  3 * ((a + b) ^ 2 + (c + d) ^ 2) + (a - b) ^ 2 + (c - d) ^ 2 - 4 * (a - b) * (c - d) * z

lemma sqrt3_lt : √3 < 7 / 4 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

lemma core2 (p q y z t : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hy : 0 ≤ y) (hyx : y ≤ t * p) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (K : (p + t * p) ^ 2 + q ^ 2 + 3 * y ^ 2 - 4 * (p + t * p) * y * z ≤ 4) :
    3 * (p ^ 2 + q ^ 2) + (t * p) ^ 2 + y ^ 2 - 4 * (t * p) * y * z ≤ 10 - 2 * √3 := by
  set B := 3 * (p ^ 2 + q ^ 2) + (t * p) ^ 2 + y ^ 2 - 4 * (t * p) * y * z
  have e : (1 + t) * B = t * ((p + t * p) ^ 2 + q ^ 2 + 3 * y ^ 2 - 4 * (p + t * p) * y * z)
      + ((3 + 2 * t - t ^ 2) * p ^ 2 + (3 + 2 * t) * q ^ 2 + (1 - 2 * t) * y ^ 2) := by
    simp only [B]; ring
  have hK := mul_le_mul_of_nonneg_left K ht0
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have hq2 : q ^ 2 ≤ 1 := by nlinarith
  have h1 : (3 + 2 * t - t ^ 2) * p ^ 2 ≤ 3 + 2 * t - t ^ 2 :=
    mul_le_of_le_one_right (by nlinarith) hp2
  have h2 : (3 + 2 * t) * q ^ 2 ≤ 3 + 2 * t := mul_le_of_le_one_right (by linarith) hq2
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs := sqrt3_lt
  have key : (1 + t) * B ≤ (1 + t) * (10 - 2 * √3) := by
    rcases le_total t (1 / 2) with ht | ht
    · have hyt : y ≤ t := le_trans hyx (by nlinarith)
      have hy2 : y ^ 2 ≤ t ^ 2 := by nlinarith
      have h4 : (1 - 2 * t) * y ^ 2 ≤ (1 - 2 * t) * t ^ 2 :=
        mul_le_mul_of_nonneg_left hy2 (by linarith)
      nlinarith [sq_nonneg (t - 1 / 2)]
    · nlinarith [sq_nonneg (t + 1 - √3), mul_nonneg (show 0 ≤ 2 * t - 1 by linarith) (sq_nonneg y)]
  exact le_of_mul_le_mul_left key (by linarith)

lemma core (a b c d z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hp : a + b ≤ 1) (hq : c + d ≤ 1) (hdc : d ≤ c) (hxy : c - d ≤ a - b)
    (h1 : a ^ 2 + c ^ 2 - 2 * a * c * z ≤ 1) (h2 : a ^ 2 + d ^ 2 + 2 * a * d * z ≤ 1) :
    B0 a b c d z ≤ 10 - 2 * √3 := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs := sqrt3_lt
  have K : ((a + b) + (a - b)) ^ 2 + (c + d) ^ 2 + 3 * (c - d) ^ 2
      - 4 * ((a + b) + (a - b)) * (c - d) * z ≤ 4 := by
    have hsum : c * (a ^ 2 + c ^ 2 - 2 * a * c * z) + d * (a ^ 2 + d ^ 2 + 2 * a * d * z) ≤ c + d := by
      nlinarith [mul_le_mul_of_nonneg_left h1 hc, mul_le_mul_of_nonneg_left h2 hd]
    have e : c * (a ^ 2 + c ^ 2 - 2 * a * c * z) + d * (a ^ 2 + d ^ 2 + 2 * a * d * z) =
        (c + d) * (((a + b) + (a - b)) ^ 2 + (c + d) ^ 2 + 3 * (c - d) ^ 2
          - 4 * ((a + b) + (a - b)) * (c - d) * z) / 4 := by ring
    rcases (show 0 ≤ c + d by linarith).eq_or_lt with hq0 | hq0
    · have : c = 0 := by linarith
      have : d = 0 := by linarith
      subst c d
      nlinarith
    · rw [e] at hsum
      by_contra hcon
      push Not at hcon
      nlinarith
  rcases (show 0 ≤ a + b by linarith).eq_or_lt with hp0 | hp0
  · have : a = 0 := by linarith
    have : b = 0 := by linarith
    subst a b
    have : c = d := by linarith
    subst this
    unfold B0
    nlinarith
  · have hxp : a - b = ((a - b) / (a + b)) * (a + b) := by field_simp
    have ht0 : 0 ≤ (a - b) / (a + b) := div_nonneg (by linarith) hp0.le
    have ht1 : (a - b) / (a + b) ≤ 1 := by rw [div_le_one hp0]; linarith
    have := core2 (a + b) (c + d) (c - d) z ((a - b) / (a + b)) hp0 hp (by linarith) hq
      (by linarith) (by rw [← hxp]; exact hxy) ht0 ht1 (by rw [← hxp]; exact K)
    rw [← hxp] at this
    unfold B0
    linarith

lemma mid (a b c d z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hp : a + b ≤ 1) (hq : c + d ≤ 1) (hba : b ≤ a) (hdc : d ≤ c)
    (hAB : a ^ 2 + c ^ 2 - 2 * a * c * z ≤ 1) (hAD : a ^ 2 + d ^ 2 + 2 * a * d * z ≤ 1)
    (hCB : b ^ 2 + c ^ 2 + 2 * b * c * z ≤ 1) (hCD : b ^ 2 + d ^ 2 - 2 * b * d * z ≤ 1) :
    B0 a b c d z ≤ 10 - 2 * √3 := by
  rcases le_total (c - d) (a - b) with h | h
  · exact core a b c d z ha hb hc hd hp hq hdc h hAB hAD
  · have := core c d a b z hc hd ha hb hq hp hba h (le_trans (le_of_eq (by ring)) hAB)
      (le_trans (le_of_eq (by ring)) hCB)
    have e : B0 c d a b z = B0 a b c d z := by unfold B0; ring
    linarith

lemma full (a b c d z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hp : a + b ≤ 1) (hq : c + d ≤ 1)
    (hAB : a ^ 2 + c ^ 2 - 2 * a * c * z ≤ 1) (hAD : a ^ 2 + d ^ 2 + 2 * a * d * z ≤ 1)
    (hCB : b ^ 2 + c ^ 2 + 2 * b * c * z ≤ 1) (hCD : b ^ 2 + d ^ 2 - 2 * b * d * z ≤ 1) :
    B0 a b c d z ≤ 10 - 2 * √3 := by
  have r : ∀ {u v : ℝ}, u = v → v ≤ 1 → u ≤ 1 := fun h h' => h ▸ h'
  rcases le_total b a with h1 | h1 <;> rcases le_total d c with h2 | h2
  · exact mid a b c d z ha hb hc hd hp hq h1 h2 hAB hAD hCB hCD
  · have := mid a b d c (-z) ha hb hd hc hp (by linarith) h1 h2 (r (by ring) hAD) (r (by ring) hAB)
      (r (by ring) hCD) (r (by ring) hCB)
    have e : B0 a b d c (-z) = B0 a b c d z := by unfold B0; ring
    linarith
  · have := mid b a c d (-z) hb ha hc hd (by linarith) hq h1 h2 (r (by ring) hCB) (r (by ring) hCD)
      (r (by ring) hAB) (r (by ring) hAD)
    have e : B0 b a c d (-z) = B0 a b c d z := by unfold B0; ring
    linarith
  · have := mid b a d c z hb ha hd hc (by linarith) (by linarith) h1 h2 (r (by ring) hCD)
      (r (by ring) hCB) (r (by ring) hAD) (r (by ring) hAB)
    have e : B0 b a d c z = B0 a b c d z := by unfold B0; ring
    linarith

lemma frac (u K : ℝ) : u ^ 2 * K / (u / 2) = 2 * u * K := by
  rcases eq_or_ne u 0 with h | h
  · simp [h]
  · rw [div_eq_iff (div_ne_zero h two_ne_zero)]; ring

lemma formula (a b c d z s : ℝ) :
    inertia (quad a b c d z s) 4 = (a + b) * (c + d) * s *
      (3 * ((a + b) ^ 2 + (c + d) ^ 2 * (z ^ 2 + s ^ 2)) + (a - b) ^ 2 +
        (c - d) ^ 2 * (z ^ 2 + s ^ 2) - 4 * (a - b) * (c - d) * z) / 144 := by
  set u := (a + b) * (c + d) * s
  have hA : area (quad a b c d z s) 4 = u / 2 := by
    simp [area, Finset.sum_range_succ, cross, quad, u]; ring
  have hX : momentX (quad a b c d z s) 4 = u * ((a - b) + z * (c - d)) / 6 := by
    simp [momentX, Finset.sum_range_succ, cross, quad, u]; ring
  have hY : momentY (quad a b c d z s) 4 = u * (s * (c - d)) / 6 := by
    simp [momentY, Finset.sum_range_succ, cross, quad, u]; ring
  have hS : secondMoment (quad a b c d z s) 4 = u *
      (3 * ((a + b) ^ 2 + (c + d) ^ 2 * (z ^ 2 + s ^ 2)) + (a - b) ^ 2 +
        (c - d) ^ 2 * (z ^ 2 + s ^ 2) - 4 * (a - b) * (c - d) * z) / 144 +
      u * (((a - b) + z * (c - d)) ^ 2 + (s * (c - d)) ^ 2) / 18 := by
    simp [secondMoment, Finset.sum_range_succ, cross, quad, u]; ring
  unfold inertia
  rw [hA, hX, hY, hS]
  have := frac u ((((a - b) + z * (c - d)) ^ 2 + (s * (c - d)) ^ 2) / 36)
  have e : (u * ((a - b) + z * (c - d)) / 6) ^ 2 + (u * (s * (c - d)) / 6) ^ 2 =
      u ^ 2 * ((((a - b) + z * (c - d)) ^ 2 + (s * (c - d)) ^ 2) / 36) := by ring
  rw [e, this]
  ring


lemma le_one_of_sq (u : ℝ) (hu : 0 ≤ u) (h : u ^ 2 ≤ 1) : u ≤ 1 := by nlinarith

lemma B0_nonneg (a b c d z : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hz2 : z ^ 2 ≤ 1) :
    0 ≤ B0 a b c d z := by
  have e : B0 a b c d z = 3 * (a + b) ^ 2 + 3 * ((c + d) ^ 2 - (c - d) ^ 2) +
      (a - b - 2 * (c - d) * z) ^ 2 + 4 * ((c - d) ^ 2 - (c - d) ^ 2 * z ^ 2) := by
    unfold B0; ring
  have h1 : (c - d) ^ 2 * z ^ 2 ≤ (c - d) ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hz2
  have h2 : (c + d) ^ 2 - (c - d) ^ 2 = 4 * (c * d) := by ring
  rw [e, h2]
  have := mul_nonneg hc hd
  have := sq_nonneg (a + b)
  have := sq_nonneg (a - b - 2 * (c - d) * z)
  linarith

lemma part1 (a b c d z s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hs0' : 0 ≤ s)
    (hzs : z ^ 2 + s ^ 2 = 1) (hdiam : diamLe (quad a b c d z s) 4) :
    inertia (quad a b c d z s) 4 ≤ (5 - √3) / 72 := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs := sqrt3_lt
  have dAB := hdiam 0 1 (by norm_num) (by norm_num)
  have dAC := hdiam 0 2 (by norm_num) (by norm_num)
  have dAD := hdiam 0 3 (by norm_num) (by norm_num)
  have dBC := hdiam 1 2 (by norm_num) (by norm_num)
  have dBD := hdiam 1 3 (by norm_num) (by norm_num)
  have dCD := hdiam 2 3 (by norm_num) (by norm_num)
  simp only [quad] at dAB dAC dAD dBC dBD dCD
  have hAB : a ^ 2 + c ^ 2 - 2 * a * c * z ≤ 1 := by
    have e : (a - c * z) ^ 2 + (0 - c * s) ^ 2 = a ^ 2 + c ^ 2 - 2 * a * c * z := by
      linear_combination c ^ 2 * hzs
    linarith
  have hAD : a ^ 2 + d ^ 2 + 2 * a * d * z ≤ 1 := by
    have e : (a - -(d * z)) ^ 2 + (0 - -(d * s)) ^ 2 = a ^ 2 + d ^ 2 + 2 * a * d * z := by
      linear_combination d ^ 2 * hzs
    linarith
  have hCB : b ^ 2 + c ^ 2 + 2 * b * c * z ≤ 1 := by
    have e : (c * z - -b) ^ 2 + (c * s - 0) ^ 2 = b ^ 2 + c ^ 2 + 2 * b * c * z := by
      linear_combination c ^ 2 * hzs
    linarith
  have hCD : b ^ 2 + d ^ 2 - 2 * b * d * z ≤ 1 := by
    have e : (-b - -(d * z)) ^ 2 + (0 - -(d * s)) ^ 2 = b ^ 2 + d ^ 2 - 2 * b * d * z := by
      linear_combination d ^ 2 * hzs
    linarith
  have hp : a + b ≤ 1 := by
    have e : (a - -b) ^ 2 + ((0 : ℝ) - 0) ^ 2 = (a + b) ^ 2 := by ring
    exact le_one_of_sq _ (by linarith) (by rw [← e]; exact dAC)
  have hq : c + d ≤ 1 := by
    have e : (c * z - -(d * z)) ^ 2 + (c * s - -(d * s)) ^ 2 = (c + d) ^ 2 := by
      linear_combination (c + d) ^ 2 * hzs
    exact le_one_of_sq _ (by linarith) (by rw [← e]; exact dBD)
  have hB := full a b c d z ha hb hc hd hp hq hAB hAD hCB hCD
  clear dAB dAC dAD dBC dBD dCD hdiam
  have hz2 : z ^ 2 ≤ 1 := by linarith [sq_nonneg s]
  have hs1 : s ≤ 1 := le_one_of_sq s hs0' (by linarith [sq_nonneg z])
  have hBn : 0 ≤ B0 a b c d z := B0_nonneg a b c d z hc hd hz2
  have hu0 : 0 ≤ (a + b) * (c + d) * s := by positivity
  have hu1 : (a + b) * (c + d) * s ≤ 1 :=
    mul_le_one₀ (mul_le_one₀ hp (by linarith) hq) hs0' hs1
  have hm : (a + b) * (c + d) * s * B0 a b c d z ≤ 1 * (10 - 2 * √3) :=
    mul_le_mul hu1 hB hBn (by norm_num)
  have e : 3 * ((a + b) ^ 2 + (c + d) ^ 2 * (z ^ 2 + s ^ 2)) + (a - b) ^ 2 +
      (c - d) ^ 2 * (z ^ 2 + s ^ 2) - 4 * (a - b) * (c - d) * z = B0 a b c d z := by
    rw [hzs]; unfold B0; ring
  rw [formula, e]
  linarith

lemma diam1 : diamLe (quad (√3 / 2) (1 - √3 / 2) (1 / 2) (1 / 2) 0 1) 4 := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs0 := Real.sqrt_nonneg 3
  have hs := sqrt3_lt
  intro i j hi hj
  interval_cases i <;> interval_cases j <;> simp [quad] <;> nlinarith

lemma diam2 : diamLe (quad (1 / 2) (1 / 2) (1 / 2) (1 / 2) 0 1) 4 := by
  intro i j hi hj
  interval_cases i <;> interval_cases j <;> simp [quad] <;> norm_num

end W8MO383032

open OMA.S_mo_383032_c2 W8MO383032 in
theorem OMA.solution : type_of% @OMA.S_mo_383032_c2.main := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs := sqrt3_lt
  refine ⟨part1, ⟨diam1, ?_⟩, ⟨diam2, ?_, ?_⟩⟩
  · rw [formula]; linear_combination h3 / 144
  · rw [formula]; norm_num
  · nlinarith
