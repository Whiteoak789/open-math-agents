import OMAStatements.S_mo_359065

-- Original proof by @FelixGraeber in https://github.com/lefttosolve2/open-math-agents/pull/171293 (batch head 48462a5be58395e9cc334baf298478c1246ea1a1).

open OMA.S_mo_359065 Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359065.main) := by
  intro hyp
  have lim : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' <| (eventually_ge_atTop 1).mono fun n hn =>
      (div_self (by positivity : (n : ℝ) ≠ 0)).symm
  obtain ⟨C, _, hc⟩ := hyp (1 / 2) (by norm_num) (by norm_num) (fun _ => 0) id
    (fun _ => by norm_num) tendsto_const_nhds lim
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  set n := 2 * N + 1
  have hn : Odd n := ⟨N, rfl⟩
  have hne : (n : ℝ) ≠ 0 := by positivity
  have hb := hN n (by omega)
  simp only [id, div_self hne, sub_self, abs_zero, add_zero, mul_zero, abs_nonpos_iff] at hb
  let W (k : ℕ) := n.choose k * n ^ (n - k) * n.descFactorial k * 2 ^ k
  have hW (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      weight n n k (1 / 2) 0 * (2 : ℝ) ^ n = W k := by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [weight, if_pos hkn, ← show (2 : ℝ) ^ (n - k) * 2 ^ k = 2 ^ n by
      rw [← pow_add, Nat.sub_add_cancel hkn]]
    norm_num [W, mul_pow, div_pow]; field_simp
  have hodd : Odd (∑ k ∈ Finset.range (n + 1), W k) := by
    rw [Finset.sum_range_succ']
    exact (Finset.even_sum _ fun k _ => even_iff_two_dvd.mpr
      (dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _)).add_odd (by simpa [W] using hn.pow)
  have hS0 : ((∑ k ∈ Finset.range (n + 1), W k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show _ ≠ 0 by rcases hodd with ⟨m, hm⟩; omega)
  have hmean : mean n n (1 / 2) 0 = (∑ k ∈ Finset.range (n + 1), k * W k : ℕ) /
      (∑ k ∈ Finset.range (n + 1), W k : ℕ) := by
    rw [mean, ← mul_div_mul_right _ _ (by positivity : (2 : ℝ) ^ n ≠ 0), Finset.sum_mul,
      Finset.sum_mul]
    push_cast
    congr 1 <;> refine Finset.sum_congr rfl fun k hk => ?_
    · rw [mul_assoc, hW k hk]
    · exact hW k hk
  rw [hmean] at hb
  have hnn : 2 * ∑ k ∈ Finset.range (n + 1), k * W k = n * ∑ k ∈ Finset.range (n + 1), W k := by
    have h1 : (2 : ℝ) * (∑ k ∈ Finset.range (n + 1), k * W k : ℕ) =
        (n : ℝ) * (∑ k ∈ Finset.range (n + 1), W k : ℕ) := by
      field_simp [hS0, hne] at hb; linarith
    exact_mod_cast h1
  exact (Nat.not_even_iff_odd.mpr (hn.mul hodd)) (hnn ▸ even_two_mul _)
