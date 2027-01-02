import OMAStatements.S_arxiv_2009_04977_c2
import Mathlib

namespace HitRunW01

open OMA.S_arxiv_2009_04977_c2

lemma iter_formula (j k p : ℕ) (hj : 1 ≤ j) :
    (move j)^[k] p = if p < j then (p + (j - 1) * k) % j else p := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, mul_zero, add_zero]
    split_ifs with h
    · exact (Nat.mod_eq_of_lt h).symm
    · rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    split_ifs with h
    · have hr : (p + (j - 1) * k) % j < j := Nat.mod_lt _ (by omega)
      have key : (p + (j - 1) * (k + 1)) % j = ((p + (j - 1) * k) % j + (j - 1)) % j := by
        rw [Nat.mod_add_mod]; congr 1; ring
      rw [key]
      set r := (p + (j - 1) * k) % j
      unfold move
      by_cases h0 : r = 0
      · rw [if_pos h0, h0, zero_add, Nat.mod_eq_of_lt (by omega)]
      · rw [if_neg h0, if_pos hr]
        have : r + (j - 1) = (r - 1) + j := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · unfold move
      rw [if_neg (by omega), if_neg h]

lemma top_pos (j k : ℕ) (hj : 1 ≤ j) (hk : k < j) :
    (move j)^[k] 0 = if k = 0 then 0 else j - k := by
  rw [iter_formula j k 0 hj, if_pos (by omega), zero_add]
  split_ifs with h0
  · subst h0; simp
  · have : (j - 1) * k = (j - k) + j * (k - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [show i + 1 - (m + 1) = i - m by omega]
      have : m ≤ i := by omega
      obtain ⟨t, rfl⟩ : ∃ t, i = m + t := ⟨i - m, by omega⟩
      rw [show m + t - m = t by omega]; ring
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma inner_sum (n j q : ℕ) (hj : 1 ≤ j) :
    ∑ k ∈ Finset.range j, (if (move j)^[k] 0 = q then 1 / ((n : ℝ) * j) else 0) =
      if q < j then 1 / ((n : ℝ) * j) else 0 := by
  have hc : ∀ k ∈ Finset.range j,
      (if (move j)^[k] 0 = q then 1 / ((n : ℝ) * j) else 0) =
        if k = (if q = 0 then 0 else if q < j then j - q else j) then 1 / ((n : ℝ) * j) else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [top_pos j k hj hk]
    refine if_congr ?_ rfl rfl
    split_ifs <;> omega
  rw [Finset.sum_congr rfl hc, Finset.sum_ite_eq']
  refine if_congr ?_ rfl rfl
  rw [Finset.mem_range]
  split_ifs <;> omega

end HitRunW01

open OMA.S_arxiv_2009_04977_c2 HitRunW01 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04977_c2.main := by
  refine ⟨fun j k p hj => iter_formula j k p hj, fun j hj => ?_, fun n q hq => ?_⟩
  · funext p
    rw [iter_formula j j p hj]
    split_ifs with h
    · rw [show p + (j - 1) * j = p + j * (j - 1) by ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h]; rfl
    · rfl
  · have h1 : ∀ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.range j,
        (if (move j)^[k] 0 = q then 1 / ((n : ℝ) * j) else 0) =
          if q < j then 1 / ((n : ℝ) * j) else 0 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact inner_sum n j q hj.1
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.mul_sum]
    have hf : (Finset.Icc 1 n).filter (fun j => q < j) = Finset.Icc (q + 1) n := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hf]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_div_mul_one_div]
