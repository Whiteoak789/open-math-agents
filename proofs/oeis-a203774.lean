import OMAStatements.S_oeis_a203774

open OMA.S_oeis_a203774 Nat Finset Real Complex

theorem OMA.solution : type_of% @OMA.S_oeis_a203774.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let S (m : ℕ) : ℕ := (m + 1) * ∏ k ∈ Icc 1 m, (k ^ 2 + (m + 1) ^ 2)
  have hvpos (k : ℕ) : 0 < v k := prod_pos fun j hj => prod_pos fun _ _ => by
    have := (mem_Icc.1 hj).1; exact Nat.add_pos_right _ (pow_pos (by omega) 2)
  have hpair (N : ℕ) : ∀ r : ℕ, ∏ j ∈ Icc 1 (2 * r + 1), ((j / 2) ^ 2 + N ^ 2) =
      N ^ 2 * (∏ k ∈ Icc 1 r, (k ^ 2 + N ^ 2)) ^ 2 := fun r => by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show 2 * (r + 1) + 1 = 2 * r + 3 by ring, prod_Icc_succ_top (by omega), prod_Icc_succ_top (by omega), ih,
        prod_Icc_succ_top (by omega), show (2 * r + 2) / 2 = r + 1 by omega, show (2 * r + 3) / 2 = r + 1 by omega]; ring
  have ha : a (m + 1) = (S m : ℝ) := by
    unfold a
    have hvr : v (2 * (m + 1)) = v (2 * m + 1) * S m ^ 2 := by
      unfold v
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, prod_Icc_succ_top (by omega), Nat.add_sub_cancel,
        show (2 * m + 1 + 1) / 2 = m + 1 by omega, hpair (m + 1) m]; dsimp [S]; ring
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, hvr, cast_mul, cast_pow,
      mul_div_cancel_left₀ _ (mod_cast (hvpos _).ne'), sqrt_sq (cast_nonneg _)]
  have gshift (z : ℂ) (hz : ∀ k : ℕ, z + k ≠ 0) : ∀ r : ℕ, Gamma (z + (r + 1 : ℕ)) = (∏ k ∈ Icc 1 r, (z + k)) * Gamma (z + 1) := fun r => by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [prod_Icc_succ_top (by omega), show z + ((r + 1 + 1 : ℕ) : ℂ) = z + ((r + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
        Gamma_add_one _ (hz (r + 1)), ih]; ring
  set z : ℂ := I * ((m + 1 : ℕ) : ℂ)
  have hne (s : ℂ) (hs : s = 1 ∨ s = -1) (k : ℕ) : s * z + k ≠ 0 := fun h => by
    have hi := congrArg Complex.im h
    rcases hs with rfl | rfl <;> simp [z] at hi <;> linarith [show (0 : ℝ) < m + 1 by positivity]
  have hA := gshift z (by simpa using hne 1 (Or.inl rfl)) m
  have hB := gshift (-z) (by simpa using hne (-1) (Or.inr rfl)) m
  have hG : Gamma (z + 1) * Gamma (-z + 1) = z * ((Real.pi : ℂ) / (Complex.sinh (((m + 1 : ℕ) : ℂ) * Real.pi) * I)) := by
    rw [Gamma_add_one _ (by simpa using hne 1 (Or.inl rfl) 0), show -z + 1 = 1 - z by ring, mul_assoc,
      Complex.Gamma_mul_Gamma_one_sub, show (Real.pi : ℂ) * z = ((m + 1 : ℕ) : ℂ) * Real.pi * I by dsimp [z]; ring,
      Complex.sin_mul_I]
  have hpp : (∏ k ∈ Icc 1 m, (z + k)) * (∏ k ∈ Icc 1 m, (-z + k)) = ∏ k ∈ Icc 1 m, ((k : ℂ) ^ 2 + ((m + 1 : ℕ) : ℂ) ^ 2) := by
    rw [← prod_mul_distrib]; refine prod_congr rfl fun k _ => ?_
    dsimp [z]; linear_combination -(((m + 1 : ℕ) : ℂ) ^ 2) * I_sq
  have hsh : Complex.sinh (((m + 1 : ℕ) : ℂ) * Real.pi) ≠ 0 := by
    rw [show ((m + 1 : ℕ) : ℂ) * Real.pi = ((((m + 1 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sinh]
    exact Complex.ofReal_ne_zero.2 fun h => (by positivity : ((m + 1 : ℕ) : ℝ) * Real.pi ≠ 0) (Real.sinh_eq_zero.1 h)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [ha, show (((S m : ℕ) : ℝ) : ℂ) = ((m + 1 : ℕ) : ℂ) * ∏ k ∈ Icc 1 m, ((k : ℂ) ^ 2 + ((m + 1 : ℕ) : ℂ) ^ 2) by dsimp [S]; norm_cast,
    show (1 - I) * ((m + 1 : ℕ) : ℂ) = -z + ((m + 1 : ℕ) : ℂ) by dsimp [z]; ring,
    show (1 + I) * ((m + 1 : ℕ) : ℂ) = z + ((m + 1 : ℕ) : ℂ) by dsimp [z]; ring, hA, hB, ← hpp]
  have hI := Complex.I_ne_zero
  calc ((m + 1 : ℕ) : ℂ) * ((∏ k ∈ Icc 1 m, (z + k)) * ∏ k ∈ Icc 1 m, (-z + k))
      = (∏ k ∈ Icc 1 m, (-z + k)) * (∏ k ∈ Icc 1 m, (z + k)) * (Gamma (z + 1) * Gamma (-z + 1)) *
          Complex.sinh (((m + 1 : ℕ) : ℂ) * Real.pi) / Real.pi := by rw [hG]; dsimp [z]; field_simp
    _ = _ := by ring
