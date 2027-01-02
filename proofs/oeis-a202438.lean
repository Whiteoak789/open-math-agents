import OMAStatements.S_oeis_a202438

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a202438.main := by
  intro a hAB n
  let b (m : ℕ) : ℤ := ∑ k ∈ Finset.range (m + 1), if k * (k + 1) / 2 = m then 9 ^ k * (2 * (k : ℤ) + 1) * (-1) ^ m else 0
  let A7 : PowerSeries (ZMod 7) := map (Int.castRingHom (ZMod 7)) (mk a)
  let B7 : PowerSeries (ZMod 7) := map (Int.castRingHom (ZMod 7)) (mk b)
  have hA7B7 : A7 ^ 3 * B7 = 1 := by simpa [A7, B7, b] using congrArg (map (Int.castRingHom (ZMod 7))) hAB
  have hkey : A7 = B7 ^ 2 * A7 ^ 7 := by
    calc A7 = A7 * (A7 ^ 3 * B7) ^ 2 := by rw [hA7B7, one_pow, mul_one]
      _ = B7 ^ 2 * A7 ^ 7 := by ring
  have hFrob (m : ℕ) (hm : ¬ 7 ∣ m) : coeff m (A7 ^ 7) = 0 := by
    haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
    have hsq : expand 7 (by decide) A7 = A7 ^ 7 := by
      simpa only [ZMod.frobenius_zmod, MvPowerSeries.map_id, RingHom.id_apply, expand] using
        MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 7) 7 (by decide) (f := A7)
    rw [← hsq, coeff_expand, if_neg hm]
  have hB7z (m : ℕ) (h0 : m % 7 ≠ 0) (h1 : m % 7 ≠ 1) (h3 : m % 7 ≠ 3) : coeff m B7 = 0 := by
    simp only [B7, coeff_map, coeff_mk, eq_intCast]
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).2 (Finset.dvd_sum fun k _ => ?_)
    split_ifs with hk
    · subst hk
      have hev : 2 * (k * (k + 1) / 2) = k * (k + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
      have h7k : (7 : ℤ) ∣ 2 * (k : ℤ) + 1 := by
        have hmod : (k * (k + 1)) % 7 = (2 * (k * (k + 1) / 2)) % 7 := by rw [hev]
        have hr := Nat.mod_lt k (by decide : 0 < 7)
        rw [Nat.mul_mod, Nat.add_mod] at hmod
        interval_cases hkr : k % 7 <;> simp at hmod <;> first | omega | exact ⟨2 * ((k / 7 : ℕ) : ℤ) + 1, by omega⟩
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h7k _) _
    · exact dvd_zero _
  have hB7sq (m : ℕ) (hm5 : m % 7 = 5) : coeff m (B7 ^ 2) = 0 := by
    rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j => coeff i B7 * coeff j B7)]
    refine Finset.sum_eq_zero fun i hi => ?_
    have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    by_cases h : i % 7 = 0 ∨ i % 7 = 1 ∨ i % 7 = 3
    · rw [hB7z (m - i) (by omega) (by omega) (by omega), mul_zero]
    · push Not at h; rw [hB7z i h.1 h.2.1 h.2.2, zero_mul]
  have hzero : coeff (7 * n + 5) A7 = 0 := by
    rw [hkey, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j => coeff i (B7 ^ 2) * coeff j (A7 ^ 7))]
    refine Finset.sum_eq_zero fun i hi => ?_
    have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    by_cases hj : 7 ∣ 7 * n + 5 - i
    · rw [hB7sq i (by obtain ⟨q, hq⟩ := hj; omega), zero_mul]
    · rw [hFrob _ hj, mul_zero]
  simp only [A7, coeff_map, coeff_mk, eq_intCast] at hzero
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).1 hzero
