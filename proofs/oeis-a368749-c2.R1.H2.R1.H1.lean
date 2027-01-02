import OMAReductions.R_oeis_a368749_c2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a368749_c2_R1_H2_R1.H1 := by
  intro n hodd hlt
  interval_cases n
  · exact absurd hodd (by norm_num)
  · refine ⟨5, 7, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro r hr1 hr2
      interval_cases r <;> norm_num
    · have not_pp : ∀ {n p q : ℕ}, p.Prime → q.Prime → p ≠ q → p ∣ n → q ∣ n → ¬ IsPrimePow n := by
        intro n p q hp hq hpq hpn hqn h
        exact hpq ((isPrimePow_iff_unique_prime_dvd.mp h).unique ⟨hp, hpn⟩ ⟨hq, hqn⟩)
      have hmem : ∀ m ∈ Finset.Ioo 5 7, ¬ IsPrimePow m := by
        intro m hm
        rcases Finset.mem_Ioo.mp hm with ⟨hlo, hhi⟩
        interval_cases m
        · exact not_pp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [Finset.filter_true_of_mem hmem]
      decide
  · exact absurd hodd (by norm_num)
  · refine ⟨19, 23, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro r hr1 hr2
      interval_cases r <;> norm_num
    · have not_pp : ∀ {n p q : ℕ}, p.Prime → q.Prime → p ≠ q → p ∣ n → q ∣ n → ¬ IsPrimePow n := by
        intro n p q hp hq hpq hpn hqn h
        exact hpq ((isPrimePow_iff_unique_prime_dvd.mp h).unique ⟨hp, hpn⟩ ⟨hq, hqn⟩)
      have hmem : ∀ m ∈ Finset.Ioo 19 23, ¬ IsPrimePow m := by
        intro m hm
        rcases Finset.mem_Ioo.mp hm with ⟨hlo, hhi⟩
        interval_cases m
        · exact not_pp (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 3) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [Finset.filter_true_of_mem hmem]
      decide
  · exact absurd hodd (by norm_num)
  · refine ⟨53, 59, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro r hr1 hr2
      interval_cases r <;> norm_num
    · have not_pp : ∀ {n p q : ℕ}, p.Prime → q.Prime → p ≠ q → p ∣ n → q ∣ n → ¬ IsPrimePow n := by
        intro n p q hp hq hpq hpn hqn h
        exact hpq ((isPrimePow_iff_unique_prime_dvd.mp h).unique ⟨hp, hpn⟩ ⟨hq, hqn⟩)
      have hmem : ∀ m ∈ Finset.Ioo 53 59, ¬ IsPrimePow m := by
        intro m hm
        rcases Finset.mem_Ioo.mp hm with ⟨hlo, hhi⟩
        interval_cases m
        · exact not_pp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 5) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 3) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [Finset.filter_true_of_mem hmem]
      decide
  · exact absurd hodd (by norm_num)
  · refine ⟨89, 97, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro r hr1 hr2
      interval_cases r <;> norm_num
    · have not_pp : ∀ {n p q : ℕ}, p.Prime → q.Prime → p ≠ q → p ∣ n → q ∣ n → ¬ IsPrimePow n := by
        intro n p q hp hq hpq hpn hqn h
        exact hpq ((isPrimePow_iff_unique_prime_dvd.mp h).unique ⟨hp, hpn⟩ ⟨hq, hqn⟩)
      have hmem : ∀ m ∈ Finset.Ioo 89 97, ¬ IsPrimePow m := by
        intro m hm
        rcases Finset.mem_Ioo.mp hm with ⟨hlo, hhi⟩
        interval_cases m
        · exact not_pp (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 7) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 3) (q := 31) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 47) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 5) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [Finset.filter_true_of_mem hmem]
      decide
  · exact absurd hodd (by norm_num)
  · refine ⟨181, 191, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro r hr1 hr2
      interval_cases r <;> norm_num
    · have not_pp : ∀ {n p q : ℕ}, p.Prime → q.Prime → p ≠ q → p ∣ n → q ∣ n → ¬ IsPrimePow n := by
        intro n p q hp hq hpq hpn hqn h
        exact hpq ((isPrimePow_iff_unique_prime_dvd.mp h).unique ⟨hp, hpn⟩ ⟨hq, hqn⟩)
      have hmem : ∀ m ∈ Finset.Ioo 181 191, ¬ IsPrimePow m := by
        intro m hm
        rcases Finset.mem_Ioo.mp hm with ⟨hlo, hhi⟩
        interval_cases m
        · exact not_pp (p := 2) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 3) (q := 61) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 5) (q := 37) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 11) (q := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 47) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 3) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [Finset.filter_true_of_mem hmem]
      decide
  · exact absurd hodd (by norm_num)
  · refine ⟨113, 127, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro r hr1 hr2
      interval_cases r <;> norm_num
    · let A := Finset.Ioo 113 121 ∪ Finset.Ioo 121 125 ∪ Finset.Ioo 125 127
      let B : Finset ℕ := {121, 125}
      have hS : Finset.Ioo 113 127 = A ∪ B := by decide
      have not_pp : ∀ {n p q : ℕ}, p.Prime → q.Prime → p ≠ q → p ∣ n → q ∣ n → ¬ IsPrimePow n := by
        intro n p q hp hq hpq hpn hqn h
        exact hpq ((isPrimePow_iff_unique_prime_dvd.mp h).unique ⟨hp, hpn⟩ ⟨hq, hqn⟩)
      have h1 : ∀ m ∈ Finset.Ioo 113 121, ¬ IsPrimePow m := by
        intro m hm
        rcases Finset.mem_Ioo.mp hm with ⟨lo, hi⟩
        interval_cases m
        · exact not_pp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 5) (q := 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 3) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 59) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 7) (q := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h2 : ∀ m ∈ Finset.Ioo 121 125, ¬ IsPrimePow m := by
        intro m hm
        rcases Finset.mem_Ioo.mp hm with ⟨lo, hi⟩
        interval_cases m
        · exact not_pp (p := 2) (q := 61) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 3) (q := 41) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 31) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h3 : ∀ m ∈ Finset.Ioo 125 127, ¬ IsPrimePow m := by
        intro m hm
        rcases Finset.mem_Ioo.mp hm with ⟨lo, hi⟩
        interval_cases m
        · exact not_pp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hA : ∀ m ∈ A, ¬ IsPrimePow m := by
        intro m hm
        have hm' : m ∈ Finset.Ioo 113 121 ∪ Finset.Ioo 121 125 ∪ Finset.Ioo 125 127 := by
          simpa [A] using hm
        rcases Finset.mem_union.mp hm' with hm | hm
        · rcases Finset.mem_union.mp hm with hm | hm
          · exact h1 m hm
          · exact h2 m hm
        · exact h3 m hm
      have hB : ∀ m ∈ B, IsPrimePow m := by
        intro m hm
        have hm' : m = 121 ∨ m = 125 := by
          simpa [B, Finset.mem_insert, Finset.mem_singleton] using hm
        rcases hm' with rfl | rfl
        · exact ⟨11, 2, (by norm_num : Nat.Prime 11).prime, by norm_num, by norm_num⟩
        · exact ⟨5, 3, (by norm_num : Nat.Prime 5).prime, by norm_num, by norm_num⟩
      have hBneg : ∀ m ∈ B, ¬ ¬ IsPrimePow m := fun m hm h => h (hB m hm)
      rw [hS, Finset.filter_union, Finset.filter_true_of_mem hA,
        Finset.filter_false_of_mem hBneg, Finset.union_empty]
      decide
  · exact absurd hodd (by norm_num)
  · refine ⟨293, 307, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro r hr1 hr2
      interval_cases r <;> norm_num
    · have not_pp : ∀ {n p q : ℕ}, p.Prime → q.Prime → p ≠ q → p ∣ n → q ∣ n → ¬ IsPrimePow n := by
        intro n p q hp hq hpq hpn hqn h
        exact hpq ((isPrimePow_iff_unique_prime_dvd.mp h).unique ⟨hp, hpn⟩ ⟨hq, hqn⟩)
      have hmem : ∀ m ∈ Finset.Ioo 293 307, ¬ IsPrimePow m := by
        intro m hm
        rcases Finset.mem_Ioo.mp hm with ⟨hlo, hhi⟩
        interval_cases m
        · exact not_pp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 5) (q := 59) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 37) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 3) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 149) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 13) (q := 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 7) (q := 43) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 151) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 3) (q := 101) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 5) (q := 61) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [Finset.filter_true_of_mem hmem]
      decide
  · exact absurd hodd (by norm_num)
  · refine ⟨1831, 1847, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro r hr1 hr2
      interval_cases r <;> norm_num
    · have not_pp : ∀ {n p q : ℕ}, p.Prime → q.Prime → p ≠ q → p ∣ n → q ∣ n → ¬ IsPrimePow n := by
        intro n p q hp hq hpq hpn hqn h
        exact hpq ((isPrimePow_iff_unique_prime_dvd.mp h).unique ⟨hp, hpn⟩ ⟨hq, hqn⟩)
      have hmem : ∀ m ∈ Finset.Ioo 1831 1847, ¬ IsPrimePow m := by
        intro m hm
        rcases Finset.mem_Ioo.mp hm with ⟨hlo, hhi⟩
        interval_cases m
        · exact not_pp (p := 2) (q := 229) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 3) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 5) (q := 367) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 11) (q := 167) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 919) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 3) (q := 613) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 7) (q := 263) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 19) (q := 97) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 461) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [Finset.filter_true_of_mem hmem]
      decide
  · exact absurd hodd (by norm_num)
