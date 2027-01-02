import OMAStatements.S_mo_83054_c2

open OMA.S_mo_83054_c2
open Finset

namespace OMA.P_mo_83054_c2

lemma fac (m : ℕ) : (m.factorial : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)

noncomputable def coeff (a b s : ℕ) : ℝ :=
  (s.factorial : ℝ) * ((a - s).factorial : ℝ) * ((b - s).factorial : ℝ)

noncomputable def term (a b : ℕ) (t : ℝ) (m : ℕ) : ℝ :=
  (m.choose a : ℝ) * (m.choose b : ℝ) * t ^ m / (m.factorial : ℝ)

noncomputable def shifted (d : ℕ) (t : ℝ) (c : ℝ) (m : ℕ) : ℝ :=
  if d ≤ m then t ^ m / (c * ((m - d).factorial : ℝ)) else 0

lemma shifted_sum (d : ℕ) (t c : ℝ) :
    HasSum (shifted d t c) (t ^ d / c * Real.exp t) := by
  have hp : ∑ m ∈ range d, shifted d t c m = 0 := by
    apply sum_eq_zero
    intro m hm
    exact if_neg (by have := mem_range.mp hm; omega)
  rw [← hasSum_nat_add_iff' d, hp, sub_zero]
  have he : HasSum (fun k : ℕ => t ^ k / (k.factorial : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  apply (he.mul_left (t ^ d / c)).congr_fun
  intro k
  rw [shifted, if_pos (by omega), Nat.add_sub_cancel, pow_add]
  ring

lemma term_expand (a b m : ℕ) (t : ℝ) :
    term a b t m = ∑ s ∈ range (min a b + 1), shifted (a + b - s) t (coeff a b s) m := by
  by_cases ha : a ≤ m
  · have hv : m.choose b = ∑ s ∈ range (min a b + 1), a.choose s * (m - a).choose (b - s) := by
      have h := Nat.add_choose_eq a (m - a) b
      rw [Nat.add_sub_of_le ha, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
      rw [h]
      symm
      apply sum_subset
      · intro s hs
        simp only [mem_range] at *
        omega
      · intro s hs hn
        simp only [mem_range] at *
        rw [Nat.choose_eq_zero_of_lt (by omega : a < s), zero_mul]
    unfold term
    conv_lhs => rw [hv]
    simp only [Nat.cast_sum, Nat.cast_mul, mul_sum, sum_mul, sum_div]
    apply sum_congr rfl
    intro s hs
    have hs' := mem_range.mp hs
    by_cases hd : a + b - s ≤ m
    · have hsm : s ≤ a := by omega
      have hbm : b - s ≤ m - a := by omega
      rw [shifted, if_pos hd, coeff, Nat.cast_choose ℝ ha, Nat.cast_choose ℝ hsm,
        Nat.cast_choose ℝ hbm, show m - a - (b - s) = m - (a + b - s) by omega]
      field_simp [fac] <;> ring
    · rw [shifted, if_neg hd, Nat.choose_eq_zero_of_lt (by omega : m - a < b - s)]
      simp
  · rw [term, Nat.choose_eq_zero_of_lt (by omega : m < a)]
    simp only [Nat.cast_zero, zero_mul, zero_div]
    symm
    apply sum_eq_zero
    intro s hs
    have hs' := mem_range.mp hs
    exact if_neg (by omega)

lemma term_sum (a b : ℕ) (t : ℝ) :
    HasSum (term a b t)
      ((∑ s ∈ range (min a b + 1), t ^ (a + b - s) / coeff a b s) * Real.exp t) := by
  rw [sum_mul]
  exact (hasSum_sum fun s _ => shifted_sum (a + b - s) t (coeff a b s)).congr_fun
    (fun m => term_expand a b m t)

lemma term_tail (n a b : ℕ) (t : ℝ) :
    HasSum (fun k : ℕ => term a b t (n + k))
      ((∑ s ∈ range (min a b + 1), t ^ (a + b - s) / coeff a b s) * Real.exp t -
        ∑ m ∈ range n, term a b t m) := by
  simpa only [Nat.add_comm n] using (hasSum_nat_add_iff' n).mpr (term_sum a b t)

noncomputable def weight (j l : ℕ) (x y : ℝ) : ℝ :=
  (-1 : ℝ) ^ (j + l) * x ^ j * y ^ l / ((j.factorial : ℝ) * (l.factorial : ℝ))

lemma pair_sum (n j l : ℕ) (x y t : ℝ) (hj : j ≤ n) (hl : l ≤ n) :
    HasSum (fun k : ℕ => weight j l x y * term (n - j) (n - l) t (n + k))
      (weight j l x y *
        ((∑ s ∈ range (min (n - j) (n - l) + 1),
            t ^ (2 * n - j - l - s) /
              ((s.factorial : ℝ) * ((n - j - s).factorial : ℝ) * ((n - l - s).factorial : ℝ))) *
          Real.exp t -
         ∑ m ∈ range n, term (n - j) (n - l) t m)) := by
  rw [show 2 * n - j - l = (n - j) + (n - l) by omega]
  exact (term_tail n (n - j) (n - l) t).mul_left _

end OMA.P_mo_83054_c2

open OMA.P_mo_83054_c2

theorem OMA.solution : type_of% @OMA.S_mo_83054_c2.main := by
  intro n x y t
  unfold lagGenClosed
  have hs := (hasSum_sum (s := range (n + 1)) fun j hj =>
    hasSum_sum (s := range (n + 1)) fun l hl =>
      pair_sum n j l x y t (by simpa using hj) (by simpa using hl)).mul_left
        (n.factorial : ℝ)
  apply hs.congr_fun
  intro k
  unfold lag
  rw [mul_assoc ((n.factorial : ℝ) / ((n + k).factorial : ℝ)), sum_mul_sum]
  simp only [mul_sum, sum_mul]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  unfold weight term
  rw [pow_add]
  ring
