import OMAReductions.R_OeisA135508_conjecture_R3_H3_R1_H2_R1
import Mathlib

-- Step OeisA135508.conjecture.R3.H3.R1.H2.R1.H1: combines the child proofs already on main through reduction OeisA135508.conjecture.R3.H3.R1.H2.R1.H1.R1.
-- Sources: proofs/OeisA135508.conjecture.R3.H3.R1.H2.R1.H1.R1.H1.lean, proofs/OeisA135508.conjecture.R3.H3.R1.H2.R1.H1.R1.H2.lean

-- From reductions/OeisA135508.conjecture.R3.H3.R1.H2.R1.H1.R1.lean
section RollupReduction
/-!
Bisect H1 band (305, 610] at m = 457.
-/

namespace OMA.R_OeisA135508_conjecture_R3_H3_R1_H2_R1_H1_R1

open OeisA135508

def H1 : Prop :=
  ∀ m : ℕ, 305 < m → m ≤ 457 → (m + 2).Prime →
    m.primeFactorsList.length = 3 → m < m.minFac^4 →
    ∃ q s : ℕ, q.Prime ∧ q ∣ m ∧ s.Prime ∧ s < m ∧ ¬ (s - 2).Prime ∧ q ∣ s + 2

def H2 : Prop :=
  ∀ m : ℕ, 457 < m → m ≤ 610 → (m + 2).Prime →
    m.primeFactorsList.length = 3 → m < m.minFac^4 →
    ∃ q s : ℕ, q.Prime ∧ q ∣ m ∧ s.Prime ∧ s < m ∧ ¬ (s - 2).Prime ∧ q ∣ s + 2

theorem rollup_reduction_main : H1 → H2 → OMA.R_OeisA135508_conjecture_R3_H3_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 457
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA135508_conjecture_R3_H3_R1_H2_R1_H1_R1
end RollupReduction

-- From proofs/OeisA135508.conjecture.R3.H3.R1.H2.R1.H1.R1.H1.lean
section RollupPart1
/-! In this interval the three hypotheses force m = 455 = 5 * 7 * 13.
The divisor 5 admits the witness 3. -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private lemma only_case (m : ℕ) (hl : 305 < m) (hu : m ≤ 457) (hp : (m + 2).Prime)
    (hf : m.primeFactorsList.length = 3) (hb : m < m.minFac^4) : m = 455 := by
  have h : ∀ i : Fin 152, let k := i.val + 306; (k + 2).Prime → k.primeFactorsList.length = 3 → k < k.minFac^4 → k = 455 := by
    decide +kernel
  have hi := h ⟨m-306, by omega⟩
  dsimp only at hi
  rw [Nat.sub_add_cancel (by omega : 306 ≤ m)] at hi
  exact hi hp hf hb

private theorem rollup_child_1 : OMA.R_OeisA135508_conjecture_R3_H3_R1_H2_R1_H1_R1.H1 := by
  intro m hl hu hp hf hb
  have hm := only_case m hl hu hp hf hb
  subst m
  exact ⟨5, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
end RollupPart1

-- From proofs/OeisA135508.conjecture.R3.H3.R1.H2.R1.H1.R1.H2.lean
section RollupPart2
/-! Every eligible m here has a factor of 5 or 11. These two
divisors have witnesses 3 and 53 respectively. -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private lemma small_factor (m : ℕ) (hl : 457 < m) (hu : m ≤ 610) (hp : (m + 2).Prime)
    (hf : m.primeFactorsList.length = 3) (hb : m < m.minFac^4) : 5 ∣ m ∨ 11 ∣ m := by
  have h : ∀ i : Fin 153, let k := i.val + 458; (k + 2).Prime → k.primeFactorsList.length = 3 → k < k.minFac^4 → 5 ∣ k ∨ 11 ∣ k := by
    decide +kernel
  have hi := h ⟨m-458, by omega⟩
  dsimp only at hi
  rw [Nat.sub_add_cancel (by omega : 458 ≤ m)] at hi
  exact hi hp hf hb

private theorem rollup_child_2 : OMA.R_OeisA135508_conjecture_R3_H3_R1_H2_R1_H1_R1.H2 := by
  intro m hl hu hp hf hb
  rcases small_factor m hl hu hp hf hb with h | h
  · exact ⟨5, 3, by decide, h, by decide, by omega, by decide, by decide⟩
  · exact ⟨11, 53, by decide, h, by decide, by omega, by decide, by decide⟩
end RollupPart2

theorem OMA.solution : OMA.R_OeisA135508_conjecture_R3_H3_R1_H2_R1.H1 := OMA.R_OeisA135508_conjecture_R3_H3_R1_H2_R1_H1_R1.rollup_reduction_main rollup_child_1 rollup_child_2
