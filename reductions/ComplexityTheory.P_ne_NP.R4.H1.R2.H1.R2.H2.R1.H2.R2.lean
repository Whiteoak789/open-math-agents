import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2.R1.H2.R2 of step ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2.R1.H2
-- Average-case RSA least-significant-bit (plaintext parity) prediction hardness
-- implies average-case RSA inversion hardness.

/-!
# RSA least-significant-bit prediction hardness to full RSA inversion hardness

Under the little-endian binary decoding `val bs = bs.foldr (fun b acc => 2 * acc + cond b 1 0) 0`,
`(val bs).testBit 0 = bs.headD false` for every bitstring `bs`. Thus whenever an RSA inverter
`rsaInv` outputs a bitstring whose decoded value equals the plaintext `x`, taking the single head
bit `(rsaInv ...).headD false` predicts the plaintext parity `x.testBit 0` with no greater
error rate. Hence average-case hardness of predicting the RSA least-significant bit implies
average-case hardness of inverting RSA.
-/
namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1_H2_R2

open ComplexityTheory Turing Computability

private lemma testBit_zero_val (bs : List Bool) :
    (bs.foldr (fun b acc => 2 * acc + cond b 1 0) 0).testBit 0 = bs.headD false := by
  cases bs with
  | nil => rfl
  | cons b tl =>
    simp only [List.foldr_cons, List.headD_cons]
    cases b <;> simp [Nat.testBit_zero]

/-- Average-case hardness of predicting the RSA plaintext least-significant bit `x.testBit 0`
from `(m, N, pub, x^pub % N, r)`. -/
def H1 : Prop :=
  let B := List Bool
  let I := ℕ × B × B × B × B
  let encRSA := fun p : I =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
      p.2.2.1.map some ++ [none] ++ p.2.2.2.1.map some ++ [none] ++ p.2.2.2.2.map some
  ∃ e : ℕ, ∀ (lsbPred : I → Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime encRSA (fun b => [b]) lsbPred) →
    ∃ M : ℕ, ∀ m ≥ M,
      let P := (Finset.range (2 ^ m)).filter Nat.Prime
      let PP := (P ×ˢ P).filter (fun pq => pq.1 ≠ pq.2)
      let E := (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime
      1 / (m : ℚ) ^ e ≤
        (∑ pq ∈ PP, ∑ pub ∈ E, ∑ r : Fin (coins.eval m) → Bool,
          (((Finset.range (pq.1 * pq.2)).filter fun x =>
            lsbPred (m, encodeNat (pq.1 * pq.2), encodeNat pub,
              encodeNat (x ^ pub % (pq.1 * pq.2)), List.ofFn r) ≠ x.testBit 0).card : ℚ) /
            ((pq.1 * pq.2 : ℕ) : ℚ)) /
          ((PP.card * E.card * 2 ^ coins.eval m : ℕ) : ℚ)

/-- Extracting the head bit `(rsaInv p).headD false` from a polynomial-time RSA inverter
preserves polynomial-time TM2 computability. -/
def H2 : Prop :=
  let B := List Bool
  let I := ℕ × B × B × B × B
  let encRSA := fun p : I =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
      p.2.2.1.map some ++ [none] ++ p.2.2.2.1.map some ++ [none] ++ p.2.2.2.2.map some
  ∀ rsaInv : I → B, Nonempty (TM2ComputableInPolyTime encRSA id rsaInv) →
    Nonempty (TM2ComputableInPolyTime encRSA (fun b => [b]) (fun p => (rsaInv p).headD false))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1.H2 := by
  rintro ⟨e, hLSB⟩ hHead
  refine ⟨e, fun rsaInv coins hInv => ?_⟩
  obtain ⟨M, hM⟩ := hLSB (fun p => (rsaInv p).headD false) coins (hHead rsaInv hInv)
  refine ⟨M, fun m hm => ?_⟩
  apply (hM m hm).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun pq _ => Finset.sum_le_sum fun pub _ => Finset.sum_le_sum fun r _ => ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, fun heq => hx.2 ?_⟩
    exact (testBit_zero_val _).symm.trans (congrArg (fun n => n.testBit 0) heq)

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1_H2_R2
