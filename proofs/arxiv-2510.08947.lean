import OMAStatements.S_arxiv_2510_08947

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_08947.main := by
  intro d α q τ hd hα hq hqlt h0 hrec
  let c : ℝ := (d : ℝ) - α - q * ((d : ℝ) - 2)
  have hc : 0 < c := by
    have : (0 : ℝ) < (d : ℝ) - 2 := by have : (3 : ℝ) ≤ d := mod_cast hd; linarith
    have := (lt_div_iff₀ this).1 hqlt; linarith
  have hstep : ∀ j : ℕ, τ (j + 1) - τ j = q ^ j * c := fun j => by
    induction j with
    | zero => rw [hrec 0, h0]; simp only [pow_zero, one_mul, c]; ring
    | succ n ih => linear_combination hrec (n + 1) - hrec n + q * ih
  refine ⟨strictMono_nat_of_lt_succ fun n => by linarith [hstep n, mul_pos (pow_pos hq n) hc], ?_⟩
  intro t ht hcase
  have hex : ∃ j : ℕ, t ≤ τ j := by
    by_cases hq1 : q < 1
    · let L : ℝ := (2 - α) / (1 - q)
      have hL : L = L * q + 2 - α := by
        have h1q : 1 - q ≠ 0 := by linarith
        simp only [L]; field_simp [h1q]; ring
      have hcl : ∀ j : ℕ, L - τ j = q ^ j * (L - τ 0) := fun j => by
        induction j with
        | zero => simp
        | succ n ih => rw [hrec n]; linear_combination hL + q * ih
      have hLt : 0 < L - t := sub_pos.2 (hcase hq1)
      have hL0 : 0 < L - τ 0 := by linarith
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hLt hL0) hq1
      exact ⟨n, by linarith [hcl n, (lt_div_iff₀ hL0).1 hn]⟩
    · have hlin : ∀ j : ℕ, τ 0 + j * c ≤ τ j := fun j => by
        induction j with
        | zero => simp
        | succ n ih => push_cast; nlinarith [hstep n, one_le_pow₀ (not_lt.1 hq1) (n := n)]
      obtain ⟨n, hn⟩ := exists_nat_gt ((t - τ 0) / c)
      exact ⟨n, by linarith [hlin n, (div_lt_iff₀ hc).1 hn]⟩
  classical
  have hpos : 0 < Nat.find hex := Nat.pos_of_ne_zero fun e => by linarith [e ▸ Nat.find_spec hex]
  exact ⟨Nat.find hex, hpos, Nat.find_spec hex, not_le.1 (Nat.find_min hex (by omega))⟩
