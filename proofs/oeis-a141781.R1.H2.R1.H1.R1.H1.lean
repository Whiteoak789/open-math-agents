import OMAReductions.R_oeis_a141781_R1_H2_R1_H1_R1

-- Step oeis-a141781.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a141781.R1.H2.R1.H1.R1
-- Credit: @PythonProgrammer77
-- H1 := ∀ k : ℕ,     let a := 60001*2^k     (∑ i ∈ range (2*a), (1 + Nat.nth Nat.Prime i)) - 1 < 2*a*(2*a*(22+2*k)+1) ∧     2*a*(2*a*(22+2*k)+1) < 2^(39+3*k)

open Finset

/-- Each prime power in a binomial coefficient is at most the row number.
Summing that estimate across the row bounds the total by a power of N. -/
private theorem row_bound {N : ℕ} (pos : 0 < N) :
    2 ^ N ≤ (N + 1) * N ^ Nat.count Nat.Prime (N + 1) := by
  rw [← Nat.sum_range_choose]
  calc
    _ ≤ ∑ _j ∈ range (N + 1), N ^ Nat.count Nat.Prime (N + 1) := by
      refine sum_le_sum fun j hj => ?_
      have nonzero := (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hj))).ne'
      let S := (N.choose j).factorization.support
      have sub : S ⊆ (range (N + 1)).filter Nat.Prime := by
        intro p hp
        have nz := Finsupp.mem_support_iff.mp hp
        refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), ?_⟩
        · exact le_of_not_gt fun gt => nz (Nat.factorization_choose_eq_zero_of_lt gt)
        · exact of_not_not fun np => nz (Nat.factorization_eq_zero_of_not_prime _ np)
      calc
        _ = ∏ p ∈ S, p ^ (N.choose j).factorization p :=
          (Nat.prod_factorization_pow_eq_self nonzero).symm
        _ ≤ N ^ S.card :=
          prod_le_pow_card _ _ _ fun _ _ => Nat.pow_factorization_choose_le pos
        _ ≤ _ := Nat.pow_le_pow_right pos (by
          rw [Nat.count_eq_card_filter_range]
          exact card_le_card sub)
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

/-- At least m primes occur by m*e whenever the product plus one is below 2^e. -/
private theorem count_lower {m e : ℕ} (pos : 0 < m*e) (small : m*e + 1 < 2^e) :
    m ≤ Nat.count Nat.Prime (m*e + 1) := by
  by_contra! few
  let r := Nat.count Nat.Prime (m*e + 1)
  apply (row_bound pos).not_gt
  calc
    (m*e+1)*(m*e)^r < 2^e * (2^e)^r :=
      Nat.mul_lt_mul_of_lt_of_le small (Nat.pow_le_pow_left (by omega) _) (by positivity)
    _ = 2 ^ (e * (r+1)) := by rw [pow_mul, pow_succ, Nat.mul_comm]
    _ ≤ 2 ^ (m*e) := by
      rw [Nat.mul_comm m e]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left e few)

theorem OMA.solution : OMA.R_oeis_a141781_R1_H2_R1_H1_R1.H1 := by
  intro k a
  let e := 22 + 2*k
  have p : 0 < 2^k := by positivity
  have ebd : e ≤ 22*2^k := by
    have := Nat.lt_two_pow_self (n := k)
    dsimp only [e]
    omega
  have mpos : 0 < 2*a := by dsimp [a]; positivity
  have small : 2*a*e + 1 < 2^e := by
    have h := Nat.mul_le_mul_left (2*a) ebd
    have grow : 2*a*(22*2^k) = 2640044*(2^k * 2^k) := by dsimp [a]; ring
    rw [grow] at h
    have expand : 2^e = 4194304*(2^k * 2^k) := by
      dsimp only [e]
      rw [pow_add, two_mul, pow_add]
      rfl
    rw [expand]
    have := Nat.mul_pos p p
    omega
  have count := count_lower (m := 2*a) (e := e) (by dsimp [e]; positivity) small
  constructor
  · have total : (∑ i ∈ range (2*a), (1 + Nat.nth Nat.Prime i)) ≤ 2*a*(2*a*e+1) := by
      calc
        _ ≤ ∑ _i ∈ range (2*a), (2*a*e+1) := by
          refine sum_le_sum fun i hi => ?_
          have := Nat.nth_lt_of_lt_count ((mem_range.mp hi).trans_le count)
          omega
        _ = _ := by rw [sum_const, card_range, smul_eq_mul]
    have : 0 < 2*a*(2*a*e+1) := by positivity
    change _ < 2*a*(2*a*e+1)
    omega
  · have msmall : 2*a < 2^(17+k) := by
      dsimp [a]
      rw [pow_add]
      norm_num
      omega
    calc
      2*a*(2*a*e+1) < 2^(17+k)*2^e :=
        Nat.mul_lt_mul_of_lt_of_le msmall small.le (by positivity)
      _ = 2^(39+3*k) := by
        rw [← pow_add, show 17+k+e=39+3*k by dsimp [e]; omega]
