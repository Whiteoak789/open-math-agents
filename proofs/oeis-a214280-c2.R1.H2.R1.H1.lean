import OMAReductions.R_oeis_a214280_c2_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib

-- Target: oeis-a214280-c2.R1.H2.R1.H1
-- Credit: @derek1403 (parent split), @adavidzh (R1), N. J. A. Sloane (OEIS).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/440300
-- Source: https://oeis.org/A214280
-- Gemini Neon proposed the chain and structural argument. Codex supplied the
-- Lucas certificates and checked the exact imported statement.
-- Lucas checker adapted from https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a306861.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean
-- Credit: @xterLeVrai, PR #430229, for the Lucas checker.
namespace Chain214280
open OMA.S_oeis_a214280_c2

private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) (h1 : 1 < p) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    have : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this


private def cChain (p₀ : ℕ) : ℕ → ℕ
  | 0     => p₀
  | k + 1 => 2 * cChain p₀ k + 1

-- ============================================================================
-- 2. Structural Chain Lemmas
-- ============================================================================

private lemma cChain_strictMono {p₀ : ℕ} (hp₀ : 0 < p₀) : StrictMono (cChain p₀) := by
  refine strictMono_nat_of_lt_succ ?_
  intro k
  simp only [cChain]
  have hk : 0 < cChain p₀ k := by
    induction k with
    | zero => exact hp₀
    | succ m ih => simp [cChain]
  omega

private lemma cChain_descendant {p₀ n : ℕ}
    (hprime : ∀ k ≤ n, (cChain p₀ k).Prime) :
    ∀ k, 1 ≤ k → k ≤ n → Descendant p₀ (cChain p₀ k) := by
  intro k hk1 hkn
  induction k with
  | zero => omega
  | succ m ih =>
    have hstep : Step (cChain p₀ m) (cChain p₀ (m + 1)) := by
      exact ⟨hprime (m + 1) hkn, Or.inr rfl⟩
    rcases m with _ | m'
    · exact Relation.TransGen.single hstep
    · have hprev : Descendant p₀ (cChain p₀ (m' + 1)) :=
        ih (by omega) (by omega)
      exact Relation.TransGen.tail hprev hstep

/-- Main structural lemma: a prime Cunningham chain of length `n + 1` yields
    a set of `n` distinct descendants of `p₀`. -/
private lemma exists_descendants_of_cChain {p₀ n : ℕ}
    (hprime : ∀ k ≤ n, (cChain p₀ k).Prime) :
    p₀.Prime ∧ ∃ s : Finset ℕ, s.card = n ∧ ∀ q ∈ s, Descendant p₀ q := by
  have hp₀ : p₀.Prime := hprime 0 (Nat.zero_le n)
  refine ⟨hp₀, (Finset.Icc 1 n).image (cChain p₀), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (cChain_strictMono hp₀.pos).injective]
    simp
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    exact cChain_descendant hprime k hk.1 hk.2


private lemma prime_12789290021 : Nat.Prime 12789290021 := by
  apply lucas_prime 12789290021 11 [2, 2, 5, 13, 467, 105331]
  · norm_num
  · norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro q h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · set_option maxRecDepth 100000 in decide

private lemma prime_25578580043 : Nat.Prime 25578580043 := by
  apply lucas_prime 25578580043 2 [2, 12789290021]
  · norm_num
  · norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro q h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_12789290021
  · set_option maxRecDepth 100000 in decide

private lemma prime_665043081119 : Nat.Prime 665043081119 := by
  apply lucas_prime 665043081119 14 [2, 13, 25578580043]
  · norm_num
  · norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro q h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_25578580043
  · set_option maxRecDepth 100000 in decide

private def p0 : ℕ := 665043081119
private lemma cp0 : (cChain p0 0).Prime := prime_665043081119

private lemma cp1 : (cChain p0 1).Prime := by
  change (2 * cChain p0 0 + 1).Prime
  apply lucas_prime (2 * cChain p0 0 + 1) 7 [2, cChain p0 0]
  · have := cp0.two_le
    omega
  · simp [List.prod_cons]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro q h
    rcases h with rfl | rfl
    · exact Nat.prime_two
    · exact cp0
  · set_option maxRecDepth 100000 in decide

private lemma cp2 : (cChain p0 2).Prime := by
  change (2 * cChain p0 1 + 1).Prime
  apply lucas_prime (2 * cChain p0 1 + 1) 13 [2, cChain p0 1]
  · have := cp1.two_le
    omega
  · simp [List.prod_cons]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro q h
    rcases h with rfl | rfl
    · exact Nat.prime_two
    · exact cp1
  · set_option maxRecDepth 100000 in decide

private lemma cp3 : (cChain p0 3).Prime := by
  change (2 * cChain p0 2 + 1).Prime
  apply lucas_prime (2 * cChain p0 2 + 1) 7 [2, cChain p0 2]
  · have := cp2.two_le
    omega
  · simp [List.prod_cons]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro q h
    rcases h with rfl | rfl
    · exact Nat.prime_two
    · exact cp2
  · set_option maxRecDepth 100000 in decide

private lemma cp4 : (cChain p0 4).Prime := by
  change (2 * cChain p0 3 + 1).Prime
  apply lucas_prime (2 * cChain p0 3 + 1) 7 [2, cChain p0 3]
  · have := cp3.two_le
    omega
  · simp [List.prod_cons]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro q h
    rcases h with rfl | rfl
    · exact Nat.prime_two
    · exact cp3
  · set_option maxRecDepth 100000 in decide

private lemma cp5 : (cChain p0 5).Prime := by
  change (2 * cChain p0 4 + 1).Prime
  apply lucas_prime (2 * cChain p0 4 + 1) 13 [2, cChain p0 4]
  · have := cp4.two_le
    omega
  · simp [List.prod_cons]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro q h
    rcases h with rfl | rfl
    · exact Nat.prime_two
    · exact cp4
  · set_option maxRecDepth 100000 in decide

private lemma cp6 : (cChain p0 6).Prime := by
  change (2 * cChain p0 5 + 1).Prime
  apply lucas_prime (2 * cChain p0 5 + 1) 7 [2, cChain p0 5]
  · have := cp5.two_le
    omega
  · simp [List.prod_cons]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro q h
    rcases h with rfl | rfl
    · exact Nat.prime_two
    · exact cp5
  · set_option maxRecDepth 100000 in decide

private lemma cp7 : (cChain p0 7).Prime := by
  change (2 * cChain p0 6 + 1).Prime
  apply lucas_prime (2 * cChain p0 6 + 1) 7 [2, cChain p0 6]
  · have := cp6.two_le
    omega
  · simp [List.prod_cons]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro q h
    rcases h with rfl | rfl
    · exact Nat.prime_two
    · exact cp6
  · set_option maxRecDepth 100000 in decide

private lemma cp8 : (cChain p0 8).Prime := by
  change (2 * cChain p0 7 + 1).Prime
  apply lucas_prime (2 * cChain p0 7 + 1) 17 [2, cChain p0 7]
  · have := cp7.two_le
    omega
  · simp [List.prod_cons]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro q h
    rcases h with rfl | rfl
    · exact Nat.prime_two
    · exact cp7
  · set_option maxRecDepth 100000 in decide

private lemma cp9 : (cChain p0 9).Prime := by
  change (2 * cChain p0 8 + 1).Prime
  apply lucas_prime (2 * cChain p0 8 + 1) 7 [2, cChain p0 8]
  · have := cp8.two_le
    omega
  · simp [List.prod_cons]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro q h
    rcases h with rfl | rfl
    · exact Nat.prime_two
    · exact cp8
  · set_option maxRecDepth 100000 in decide

private lemma cp10 : (cChain p0 10).Prime := by
  change (2 * cChain p0 9 + 1).Prime
  apply lucas_prime (2 * cChain p0 9 + 1) 7 [2, cChain p0 9]
  · have := cp9.two_le
    omega
  · simp [List.prod_cons]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro q h
    rcases h with rfl | rfl
    · exact Nat.prime_two
    · exact cp9
  · set_option maxRecDepth 100000 in decide

private lemma all_prime : ∀ k ≤ 10, (cChain p0 k).Prime := by
  intro k hk
  interval_cases k
  · exact cp0
  · exact cp1
  · exact cp2
  · exact cp3
  · exact cp4
  · exact cp5
  · exact cp6
  · exact cp7
  · exact cp8
  · exact cp9
  · exact cp10

end Chain214280

theorem OMA.solution : OMA.R_oeis_a214280_c2_R1_H2_R1.H1 := by
  intro M _ hM
  obtain ⟨hp, s, hs, hd⟩ := Chain214280.exists_descendants_of_cChain Chain214280.all_prime
  exact ⟨_, hp, s, by rw [hs]; omega, hd⟩
