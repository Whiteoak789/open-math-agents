import OMAReductions.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1_H2_R1_H2_R1_H1_R1

theorem OMA.solution :
    OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro K _ _ degree hfin hdeg _ basis
  have h1 : Module.finrank ℤ (NumberField.RingOfIntegers K) = degree := by
    simpa using Module.finrank_eq_card_basis basis
  have h2 : Module.finrank ℤ (NumberField.RingOfIntegers K) = Module.finrank ℚ K :=
    NumberField.RingOfIntegers.rank K
  omega
