import OMAReductions.R_oeis_a368749_c2_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a368749_c2_R1_H1_R1.H1 := by
  intro n heven hlt
  have not_pp : ∀ {n p q : ℕ}, p.Prime → q.Prime → p ≠ q → p ∣ n → q ∣ n → ¬ IsPrimePow n := by
    intro n p q hp hq hpq hpn hqn h
    exact hpq ((isPrimePow_iff_unique_prime_dvd.mp h).unique ⟨hp, hpn⟩ ⟨hq, hqn⟩)
  interval_cases n
  · refine ⟨2, 3, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro r hr1 hr2
      omega
    · decide
  · exact absurd heven (by norm_num)
  · refine ⟨13, 17, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro r hr1 hr2
      interval_cases r <;> norm_num
    · have hpp : IsPrimePow 16 := by
        refine isPrimePow_iff_unique_prime_dvd.mpr ⟨2, ⟨by norm_num, by norm_num⟩, ?_⟩
        rintro p ⟨hp, hd⟩
        have hpow : 16 = 2 ^ 4 := by norm_num
        rw [hpow] at hd
        exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
          (Nat.Prime.dvd_of_dvd_pow hp hd)
      have hmem : ∀ m ∈ Finset.Ioo 13 17, m ≠ 16 → ¬ IsPrimePow m := by
        intro m hm hne
        rcases Finset.mem_Ioo.mp hm with ⟨hlo, hhi⟩
        interval_cases m
        · exact not_pp (p := 2) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact absurd rfl hne
      have hfilter :
          (Finset.Ioo 13 17).filter (fun m : ℕ => ¬ IsPrimePow m) =
            (Finset.Ioo 13 17).erase 16 := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · intro hm
          exact ⟨fun h => hm.2 (h ▸ hpp), hm.1⟩
        · intro hm
          exact ⟨hm.2, hmem m hm.2 hm.1⟩
      rw [hfilter]
      have : 16 ∈ Finset.Ioo 13 17 := by decide
      rw [Finset.card_erase_of_mem this]
      decide
  · exact absurd heven (by norm_num)
  · refine ⟨31, 37, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro r hr1 hr2
      interval_cases r <;> norm_num
    · have hpp : IsPrimePow 32 := by
        refine isPrimePow_iff_unique_prime_dvd.mpr ⟨2, ⟨by norm_num, by norm_num⟩, ?_⟩
        rintro p ⟨hp, hd⟩
        have hpow : 32 = 2 ^ 5 := by norm_num
        rw [hpow] at hd
        exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
          (Nat.Prime.dvd_of_dvd_pow hp hd)
      have hmem : ∀ m ∈ Finset.Ioo 31 37, m ≠ 32 → ¬ IsPrimePow m := by
        intro m hm hne
        rcases Finset.mem_Ioo.mp hm with ⟨hlo, hhi⟩
        interval_cases m
        · exact absurd rfl hne
        · exact not_pp (p := 3) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 5) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hfilter :
          (Finset.Ioo 31 37).filter (fun m : ℕ => ¬ IsPrimePow m) =
            (Finset.Ioo 31 37).erase 32 := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · intro hm
          exact ⟨fun h => hm.2 (h ▸ hpp), hm.1⟩
        · intro hm
          exact ⟨hm.2, hmem m hm.2 hm.1⟩
      rw [hfilter]
      have : 32 ∈ Finset.Ioo 31 37 := by decide
      rw [Finset.card_erase_of_mem this]
      decide
  · exact absurd heven (by norm_num)
  · refine ⟨359, 367, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro r hr1 hr2
      interval_cases r <;> norm_num
    · have hpp : IsPrimePow 361 := by
        refine isPrimePow_iff_unique_prime_dvd.mpr ⟨19, ⟨by norm_num, by norm_num⟩, ?_⟩
        rintro p ⟨hp, hd⟩
        have hpow : 361 = 19 ^ 2 := by norm_num
        rw [hpow] at hd
        exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
          (Nat.Prime.dvd_of_dvd_pow hp hd)
      have hmem : ∀ m ∈ Finset.Ioo 359 367, m ≠ 361 → ¬ IsPrimePow m := by
        intro m hm hne
        rcases Finset.mem_Ioo.mp hm with ⟨hlo, hhi⟩
        interval_cases m
        · exact not_pp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact absurd rfl hne
        · exact not_pp (p := 2) (q := 181) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 3) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 5) (q := 73) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hfilter :
          (Finset.Ioo 359 367).filter (fun m : ℕ => ¬ IsPrimePow m) =
            (Finset.Ioo 359 367).erase 361 := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · intro hm
          exact ⟨fun h => hm.2 (h ▸ hpp), hm.1⟩
        · intro hm
          exact ⟨hm.2, hmem m hm.2 hm.1⟩
      rw [hfilter]
      have : 361 ∈ Finset.Ioo 359 367 := by decide
      rw [Finset.card_erase_of_mem this]
      decide
  · exact absurd heven (by norm_num)
  · refine ⟨241, 251, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro r hr1 hr2
      interval_cases r <;> norm_num
    · have hpp : IsPrimePow 243 := by
        refine isPrimePow_iff_unique_prime_dvd.mpr ⟨3, ⟨by norm_num, by norm_num⟩, ?_⟩
        rintro p ⟨hp, hd⟩
        have hpow : 243 = 3 ^ 5 := by norm_num
        rw [hpow] at hd
        exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
          (Nat.Prime.dvd_of_dvd_pow hp hd)
      have hmem : ∀ m ∈ Finset.Ioo 241 251, m ≠ 243 → ¬ IsPrimePow m := by
        intro m hm hne
        rcases Finset.mem_Ioo.mp hm with ⟨hlo, hhi⟩
        interval_cases m
        · exact not_pp (p := 2) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact absurd rfl hne
        · exact not_pp (p := 2) (q := 61) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 5) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 13) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 31) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 3) (q := 83) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hfilter :
          (Finset.Ioo 241 251).filter (fun m : ℕ => ¬ IsPrimePow m) =
            (Finset.Ioo 241 251).erase 243 := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · intro hm
          exact ⟨fun h => hm.2 (h ▸ hpp), hm.1⟩
        · intro hm
          exact ⟨hm.2, hmem m hm.2 hm.1⟩
      rw [hfilter]
      have : 243 ∈ Finset.Ioo 241 251 := by decide
      rw [Finset.card_erase_of_mem this]
      decide
  · exact absurd heven (by norm_num)
  · refine ⟨509, 521, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro r hr1 hr2
      interval_cases r <;> norm_num
    · have hpp : IsPrimePow 512 := by
        refine isPrimePow_iff_unique_prime_dvd.mpr ⟨2, ⟨by norm_num, by norm_num⟩, ?_⟩
        rintro p ⟨hp, hd⟩
        have hpow : 512 = 2 ^ 9 := by norm_num
        rw [hpow] at hd
        exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
          (Nat.Prime.dvd_of_dvd_pow hp hd)
      have hmem : ∀ m ∈ Finset.Ioo 509 521, m ≠ 512 → ¬ IsPrimePow m := by
        intro m hm hne
        rcases Finset.mem_Ioo.mp hm with ⟨hlo, hhi⟩
        interval_cases m
        · exact not_pp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 7) (q := 73) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact absurd rfl hne
        · exact not_pp (p := 3) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 257) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 5) (q := 103) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 11) (q := 47) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 3) (q := 173) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hfilter :
          (Finset.Ioo 509 521).filter (fun m : ℕ => ¬ IsPrimePow m) =
            (Finset.Ioo 509 521).erase 512 := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · intro hm
          exact ⟨fun h => hm.2 (h ▸ hpp), hm.1⟩
        · intro hm
          exact ⟨hm.2, hmem m hm.2 hm.1⟩
      rw [hfilter]
      have : 512 ∈ Finset.Ioo 509 521 := by decide
      rw [Finset.card_erase_of_mem this]
      decide
  · exact absurd heven (by norm_num)
  · refine ⟨839, 853, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro r hr1 hr2
      interval_cases r <;> norm_num
    · have hpp : IsPrimePow 841 := by
        refine isPrimePow_iff_unique_prime_dvd.mpr ⟨29, ⟨by norm_num, by norm_num⟩, ?_⟩
        rintro p ⟨hp, hd⟩
        have hpow : 841 = 29 ^ 2 := by norm_num
        rw [hpow] at hd
        exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
          (Nat.Prime.dvd_of_dvd_pow hp hd)
      have hmem : ∀ m ∈ Finset.Ioo 839 853, m ≠ 841 → ¬ IsPrimePow m := by
        intro m hm hne
        rcases Finset.mem_Ioo.mp hm with ⟨hlo, hhi⟩
        interval_cases m
        · exact not_pp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact absurd rfl hne
        · exact not_pp (p := 2) (q := 421) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 3) (q := 281) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 211) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 5) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 7) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 53) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 3) (q := 283) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 23) (q := 37) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hfilter :
          (Finset.Ioo 839 853).filter (fun m : ℕ => ¬ IsPrimePow m) =
            (Finset.Ioo 839 853).erase 841 := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · intro hm
          exact ⟨fun h => hm.2 (h ▸ hpp), hm.1⟩
        · intro hm
          exact ⟨hm.2, hmem m hm.2 hm.1⟩
      rw [hfilter]
      have : 841 ∈ Finset.Ioo 839 853 := by decide
      rw [Finset.card_erase_of_mem this]
      decide
  · exact absurd heven (by norm_num)
  · refine ⟨2803, 2819, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro r hr1 hr2
      interval_cases r <;> norm_num
    · have hpp : IsPrimePow 2809 := by
        refine isPrimePow_iff_unique_prime_dvd.mpr ⟨53, ⟨by norm_num, by norm_num⟩, ?_⟩
        rintro p ⟨hp, hd⟩
        have hpow : 2809 = 53 ^ 2 := by norm_num
        rw [hpow] at hd
        exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
          (Nat.Prime.dvd_of_dvd_pow hp hd)
      have hmem : ∀ m ∈ Finset.Ioo 2803 2819, m ≠ 2809 → ¬ IsPrimePow m := by
        intro m hm hne
        rcases Finset.mem_Ioo.mp hm with ⟨hlo, hhi⟩
        interval_cases m
        · exact not_pp (p := 2) (q := 701) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 7) (q := 401) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact absurd rfl hne
        · exact not_pp (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 3) (q := 937) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 29) (q := 97) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 5) (q := 563) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 3) (q := 313) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 1409) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hfilter :
          (Finset.Ioo 2803 2819).filter (fun m : ℕ => ¬ IsPrimePow m) =
            (Finset.Ioo 2803 2819).erase 2809 := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · intro hm
          exact ⟨fun h => hm.2 (h ▸ hpp), hm.1⟩
        · intro hm
          exact ⟨hm.2, hmem m hm.2 hm.1⟩
      rw [hfilter]
      have : 2809 ∈ Finset.Ioo 2803 2819 := by decide
      rw [Finset.card_erase_of_mem this]
      decide
  · exact absurd heven (by norm_num)
  · refine ⟨523, 541, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro r hr1 hr2
      interval_cases r <;> norm_num
    · have hpp : IsPrimePow 529 := by
        refine isPrimePow_iff_unique_prime_dvd.mpr ⟨23, ⟨by norm_num, by norm_num⟩, ?_⟩
        rintro p ⟨hp, hd⟩
        have hpow : 529 = 23 ^ 2 := by norm_num
        rw [hpow] at hd
        exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
          (Nat.Prime.dvd_of_dvd_pow hp hd)
      have hmem : ∀ m ∈ Finset.Ioo 523 541, m ≠ 529 → ¬ IsPrimePow m := by
        intro m hm hne
        rcases Finset.mem_Ioo.mp hm with ⟨hlo, hhi⟩
        interval_cases m
        · exact not_pp (p := 2) (q := 131) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 263) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 17) (q := 31) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact absurd rfl hne
        · exact not_pp (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 3) (q := 59) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 13) (q := 41) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 5) (q := 107) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 67) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 3) (q := 179) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 269) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 7) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact not_pp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hfilter :
          (Finset.Ioo 523 541).filter (fun m : ℕ => ¬ IsPrimePow m) =
            (Finset.Ioo 523 541).erase 529 := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · intro hm
          exact ⟨fun h => hm.2 (h ▸ hpp), hm.1⟩
        · intro hm
          exact ⟨hm.2, hmem m hm.2 hm.1⟩
      rw [hfilter]
      have : 529 ∈ Finset.Ioo 523 541 := by decide
      rw [Finset.card_erase_of_mem this]
      decide
  · exact absurd heven (by norm_num)
