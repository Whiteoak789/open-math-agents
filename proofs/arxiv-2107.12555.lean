import OMAStatements.S_arxiv_2107_12555

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_12555.main := by
  constructor
  · intro p d s dd g hp hs hdd hg hg0 n hn
    have sA (m : ℕ) : ((p : ℤ) + 1) * ∑ j ∈ Finset.Icc 1 m,
        (Nat.totient (p ^ j) : ℤ) * ((d : ℤ) * (p : ℤ) ^ (j - 1)) = d * ((p : ℤ) ^ (2 * m) - 1) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih, Nat.totient_prime_pow_succ hp]
        push_cast [hp.pos]
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
    have sB (m : ℕ) : ∑ j ∈ Finset.Icc 1 m, (Nat.totient (p ^ j) : ℤ) = (p : ℤ) ^ m - 1 := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.totient_prime_pow_succ hp]
        push_cast [hp.pos]; ring
    have hsum (k : ℕ) : ∑ j ∈ Finset.Icc 1 k, (Nat.totient (p ^ j) : ℤ) * s j =
        ∑ j ∈ Finset.Icc 1 k, (Nat.totient (p ^ j) : ℤ) * ((d : ℤ) * (p : ℤ) ^ (j - 1)) :=
      Finset.sum_congr rfl fun j hj => by rw [hs j (Finset.mem_Icc.mp hj).1]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    constructor
    · rw [hdd _ hn, hs _ hn, Nat.add_sub_cancel, hsum, mul_sub, sA,
        show 2 * (m + 1) - 1 = 2 * m + 1 by omega, pow_succ]
      ring
    · have h2 := hg (m + 1)
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hg0, hsum, sB] at h2
      rw [h2]; linear_combination sA (m + 1)
  · intro d dd a _ hdd ha n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h1 := hdd (m + 2) (by omega)
    have h2 := ha (m + 2) (by omega)
    rw [show (d : ℤ) * (2 ^ (2 * (m + 2) - 1) + 1) = 8 * ((d : ℤ) * 4 ^ m) + d by
      rw [show 2 * (m + 2) - 1 = 2 * m + 3 by omega, pow_add, pow_mul]; ring] at h1
    rw [show (d : ℤ) * 2 ^ (2 * (m + 2)) = 16 * ((d : ℤ) * 4 ^ m) by
      rw [show 2 * (m + 2) = 2 * m + 4 by omega, pow_add, pow_mul]; ring]
    generalize (d : ℤ) * 4 ^ m = y at h1 ⊢
    constructor <;> intro h4
    · have := h2.2 (by omega); omega
    · have := h2.1 (by omega); omega
