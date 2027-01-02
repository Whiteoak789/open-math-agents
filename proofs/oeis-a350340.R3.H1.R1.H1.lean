import OMAReductions.R_oeis_a350340_R3_H1_R1

open OMA.S_oeis_a350340

theorem OMA.solution : OMA.R_oeis_a350340_R3_H1_R1.H1 := by
  have hone : (1 : ℕ).primeFactors = ∅ := by
    ext p
    simp only [Finset.notMem_empty, iff_false]
    intro hp
    rw [Nat.mem_primeFactors] at hp
    rcases hp with ⟨hpp, hdv, _⟩
    exact Nat.not_prime_one (Nat.dvd_one.mp hdv ▸ hpp)
  have ha : a 0 = 1 := by
    unfold a
    have hset : {k : ℕ | Good 0 k} = {1} := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hk
        rcases hk with ⟨hsq, hcard, _⟩
        have hempty : k.primeFactors = ∅ := Finset.card_eq_zero.mp hcard
        have hk01 : k = 0 ∨ k = 1 := by
          by_contra h
          push Not at h
          have hmem : k.minFac ∈ k.primeFactors := by
            rw [Nat.mem_primeFactors]
            exact ⟨Nat.minFac_prime (by omega : k ≠ 1), Nat.minFac_dvd k, h.1⟩
          simp [hempty] at hmem
        rcases hk01 with rfl | rfl
        · have hunit : IsUnit (2 : ℕ) := hsq 2 (dvd_zero _)
          simp at hunit
        · rfl
      · rintro rfl
        refine ⟨IsUnit.squarefree isUnit_one, ?_, ?_⟩
        · simp [hone]
        · intro p hp q hq
          simp [hone] at hp
    rw [hset]
    exact csInf_singleton 1
  change Nat.minFac (a 0) ≤ Nat.minFac (a 1)
  rw [ha, Nat.minFac_one]
  have hpos : 0 < Nat.minFac (a 1) := Nat.minFac_pos (a 1)
  omega
