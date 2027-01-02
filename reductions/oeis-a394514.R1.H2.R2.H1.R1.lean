import OMAReductions.R_oeis_a394514_R1_H2_R2
import Mathlib

/-!
For the exceptional set in #302135 by @HoganV, count low outputs by
value and high outputs by index. The former give distinct nonprime
labels k missed through time 2k. This uses the parent's prefix facts
(credited there to @faddat) and requires no surjectivity assumption.

Source: https://oeis.org/A394514 (Scott R. Shannon).
Statement by Sudharsan Rajendiran. Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a394514_R1_H2_R2_H1_R1

open OMA.S_oeis_a394514 Finset

-- Credit: @MBimrose
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f3eb8e8cffebd21a019d67c068064d5945387ea9/reductions/Erdos425.erdos_425.parts.ii.R4.lean#L316-L323 (via LTS Wiki)
private lemma sqrt_div_four_pow (n i : ℕ) : Nat.sqrt (n / 4 ^ i) * 2 ^ i ≤ Nat.sqrt n := by
  apply Nat.le_sqrt.2
  have h := Nat.sqrt_le' (n / 4 ^ i)
  have h4 : (4:ℕ) ^ i = 2 ^ i * 2 ^ i := by rw [← mul_pow]; norm_num
  calc Nat.sqrt (n / 4 ^ i) * 2 ^ i * (Nat.sqrt (n / 4 ^ i) * 2 ^ i)
      = Nat.sqrt (n / 4 ^ i) ^ 2 * 4 ^ i := by rw [h4]; ring
    _ ≤ n / 4 ^ i * 4 ^ i := Nat.mul_le_mul_right _ h
    _ ≤ n := Nat.div_mul_le_self n _

private lemma accumulate (P : ℕ → Prop) [DecidablePred P] (C : ℕ)
    (block : ∀ n : ℕ, ((Ioc (n / 4) n).filter P).card ≤ C * n.sqrt) (n : ℕ) :
    ((Ioc 0 n).filter P).card ≤ 2 * C * n.sqrt := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn]
    have earlier := ih (n/4) (by omega)
    have half : (n/4).sqrt * 2 ≤ n.sqrt := by simpa using sqrt_div_four_pow n 1
    have pay : 2 * C * (n/4).sqrt ≤ C * n.sqrt := by
      calc
        _ = C * ((n/4).sqrt * 2) := by ring
        _ ≤ _ := Nat.mul_le_mul_left C half
    have cover : (Ioc 0 n).filter P ⊆
        (Ioc 0 (n/4)).filter P ∪ (Ioc (n/4) n).filter P := by
      intro i hi
      obtain ⟨h, hp⟩ := mem_filter.mp hi
      obtain ⟨hl, hu⟩ := mem_Ioc.mp h
      rcases le_or_gt i (n/4) with le | lt
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, le⟩, hp⟩))
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt, hu⟩, hp⟩))
    calc
      _ ≤ _ := card_le_card cover
      _ ≤ _ := card_union_le _ _
      _ ≤ C * n.sqrt + C * n.sqrt := Nat.add_le_add (earlier.trans pay) (block n)
      _ = _ := by ring

/-- Count nonprime labels missing their own deadlines, whether or
not they ever occur later. Each window needs only a finite prefix. -/
def H1 : Prop := ∃ C : ℕ, ∀ n : ℕ,
    ((Ioc (n/4) n).filter fun k =>
      ¬ k.Prime ∧ ∀ i ∈ Icc 1 (2*k), a i ≠ k).card ≤ C * n.sqrt

/-- An independent estimate in index windows for large outputs. -/
def H2 : Prop := ∃ D : ℕ, ∀ n : ℕ,
    ((Ioc (n/4) n).filter fun j =>
      ¬ (a j).Prime ∧ 4*j < a j).card ≤ D * n.sqrt

theorem main : H1 → H2 → OMA.R_oeis_a394514_R1_H2_R2.H1 := by
  rintro ⟨C, hC⟩ ⟨D, hD⟩
  refine ⟨2 * (C + D), fun n => ?_⟩
  let low := fun j : ℕ => ¬ (a j).Prime ∧ 2 * a j < j
  let high := fun j : ℕ => ¬ (a j).Prime ∧ 4 * j < a j
  let late := fun k : ℕ => ¬ k.Prime ∧ ∀ i ∈ Icc 1 (2*k), a i ≠ k
  have cost : ((Icc 2 n).filter low).card ≤ ((Ioc 0 n).filter late).card := by
    apply card_le_card_of_injOn a
    · intro j hj
      obtain ⟨h, hp, small⟩ := mem_filter.mp hj
      obtain ⟨hj, hj'⟩ := mem_Icc.mp h
      have pos := OMA.R_oeis_a394514_R1_H2_R2.pos (i := j) (by omega)
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨pos, by omega⟩, hp, ?_⟩
      intro i hi he
      obtain ⟨hil, hiu⟩ := mem_Icc.mp hi
      have e := OMA.R_oeis_a394514_R1_H2_R2.inj hil (by omega) he
      omega
    · intro i hi j hj he
      have hi' := (mem_Icc.mp (mem_filter.mp hi).1).1
      have hj' := (mem_Icc.mp (mem_filter.mp hj).1).1
      exact OMA.R_oeis_a394514_R1_H2_R2.inj (by omega) (by omega) he
  have cover : ((Icc 2 n).filter fun j =>
      ¬ (a j).Prime ∧ (2 * a j < j ∨ 4 * j < a j)) ⊆
      (Icc 2 n).filter low ∪ (Ioc 0 n).filter high := by
    intro j hj
    obtain ⟨h, hp, small | big⟩ := mem_filter.mp hj
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨h, hp, small⟩))
    · obtain ⟨hl, hu⟩ := mem_Icc.mp h
      exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hu⟩, hp, big⟩))
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ _ := card_union_le _ _
    _ ≤ 2*C*n.sqrt + 2*D*n.sqrt :=
      Nat.add_le_add (cost.trans (accumulate late C hC n)) (accumulate high D hD n)
    _ = _ := by ring

end OMA.R_oeis_a394514_R1_H2_R2_H1_R1
