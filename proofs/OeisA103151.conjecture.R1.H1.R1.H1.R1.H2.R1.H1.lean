import OMAReductions.R_OeisA103151_conjecture_R1_H1_R1_H1_R1_H2_R1

-- Credit: @PythonProgrammer77

/-- A single gcd detects every possible small divisor. -/
private def testPrime (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 10000 ∧ n.gcd (Nat.factorial 100) = 1)

private lemma prime_tested {n : ℕ} (h : testPrime n) : n.Prime := by
  unfold testPrime at h
  obtain ⟨h2, hlt, hg⟩ := of_decide_eq_true h
  refine Nat.prime_def_le_sqrt.mpr ⟨h2, ?_⟩
  intro d hd hs hdn
  have hs' : n.sqrt < 100 := Nat.sqrt_lt.mpr hlt
  have hdf : d ∣ Nat.factorial 100 := Nat.dvd_factorial (by omega) (by omega)
  have he := Nat.dvd_gcd hdn hdf
  rw [hg, Nat.dvd_one] at he
  omega

/-- Each center in this progression has a prime pair at displacement at most 14.
This includes centers with a small prime representation. -/
private theorem short_pairs : ∀ i : Fin 67,
    let m := 405 + 6 * i.val
    ∃ j : Fin 14,
      let k := j.val + 1
      k.Coprime m ∧
        ((97 < m - 2 * k ∧ testPrime (m - 2 * k) ∧ testPrime (m + 4 * k)) ∨
         (97 < m - 4 * k ∧ testPrime (m + 2 * k) ∧ testPrime (m - 4 * k))) := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro m hlo hhi hodd _ hthree _
  let i : Fin 67 := ⟨(m - 405) / 6, by omega⟩
  have hm : 405 + 6 * i.val = m := by dsimp [i]; omega
  have h := short_pairs i
  dsimp only at h
  rw [hm] at h
  obtain ⟨j, hj⟩ := h
  refine ⟨j.val + 1, Nat.succ_pos _, hj.1, ?_⟩
  rcases hj.2 with ⟨hlt, hp, hq⟩ | ⟨hlt, hp, hq⟩
  · exact Or.inl ⟨hlt, prime_tested hp, prime_tested hq⟩
  · exact Or.inr ⟨hlt, prime_tested hp, prime_tested hq⟩
