import OMAReductions.R_oeis_a284026_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

open OMA.S_oeis_a284026

private def frc (x : ℕ) (F : ℕ → Bool) : Bool :=
  Nat.rec (F 0) (fun n _ => F (n + 1)) x

private theorem frc_eq (x : ℕ) (F : ℕ → Bool) : frc x F = F x := by cases x <;> rfl

/-- The rule, written with and/or/xor on the four neighbours `p q r s` and the cell `c`. -/
private theorem rule (c p q r s : Bool) :
    (782 : ℕ).testBit (c.toNat + 2 * (p.toNat + q.toNat + r.toNat + s.toNat)) =
      (((p && q) && (r && s)) || (((((p ^^ q) || (r ^^ s)) || c) ||
        (((p && q) || (r && s)) || ((p ^^ q) && (r ^^ s)))) ^^
        (((p && q) || (r && s)) || ((p ^^ q) && (r ^^ s))))) := by
  cases c <;> cases p <;> cases q <;> cases r <;> cases s <;> decide

/-- Ones at `(a, b)` for `1 ≤ a ≤ n`, `1 ≤ b ≤ 661`, in rows of length 663. -/
private def box : ℕ → ℕ
  | 0 => 0
  | n + 1 => box n ||| ((2 ^ 661 - 1) <<< ((n + 1) * 663 + 1))

private theorem box_spec (k : ℕ) : ∀ n, (box n).testBit k = true ↔
    ∃ a, 1 ≤ a ∧ a ≤ n ∧ a * 663 + 1 ≤ k ∧ k < a * 663 + 662 := by
  intro n
  induction n with
  | zero =>
    simp only [box, Nat.zero_testBit]
    constructor
    · intro h; exact absurd h (by decide)
    · rintro ⟨a, h1, h2, -⟩; omega
  | succ n ih =>
    rw [box, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft, Bool.and_eq_true,
      Nat.testBit_two_pow_sub_one, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro (⟨a, h1, h2, h3, h4⟩ | ⟨h1, h2⟩)
      · exact ⟨a, h1, by omega, h3, h4⟩
      · exact ⟨n + 1, by omega, le_refl _, by omega, by omega⟩
    · rintro ⟨a, h1, h2, h3, h4⟩
      rcases Nat.lt_or_ge n a with h5 | h5
      · obtain rfl : a = n + 1 := by omega
        exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inl ⟨a, h1, h5, h3, h4⟩

/-- One step on the whole grid, stored as one number. -/
private def stf (x : ℕ) : ℕ :=
  let p := x >>> 663
  let q := x <<< 663
  let r := x >>> 1
  let s := x <<< 1
  (((p &&& q) &&& (r &&& s)) ||| (((((p ^^^ q) ||| (r ^^^ s)) ||| x) |||
        (((p &&& q) ||| (r &&& s)) ||| ((p ^^^ q) &&& (r ^^^ s)))) ^^^
        (((p &&& q) ||| (r &&& s)) ||| ((p ^^^ q) &&& (r ^^^ s))))) &&& box 661

private def stp (B x : ℕ) (K : ℕ → Bool) : Bool :=
  frc ((((((x >>> 663) &&& (x <<< 663)) &&& ((x >>> 1) &&& (x <<< 1)))) |||
      ((((((x >>> 663) ^^^ (x <<< 663)) ||| ((x >>> 1) ^^^ (x <<< 1))) ||| x) |||
        ((((x >>> 663) &&& (x <<< 663)) ||| ((x >>> 1) &&& (x <<< 1))) |||
          (((x >>> 663) ^^^ (x <<< 663)) &&& ((x >>> 1) ^^^ (x <<< 1))))) ^^^
        ((((x >>> 663) &&& (x <<< 663)) ||| ((x >>> 1) &&& (x <<< 1))) |||
          (((x >>> 663) ^^^ (x <<< 663)) &&& ((x >>> 1) ^^^ (x <<< 1)))))) &&& B) K

private theorem stp_eq (x : ℕ) (K : ℕ → Bool) : stp (box 661) x K = K (stf x) := by
  simp only [stp, frc_eq, stf]

private theorem stf_in (x a b : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ 661) (h3 : 1 ≤ b) (h4 : b ≤ 661) :
    (stf x).testBit (a * 663 + b) = (782 : ℕ).testBit ((x.testBit (a * 663 + b)).toNat +
      2 * ((x.testBit ((a + 1) * 663 + b)).toNat + (x.testBit ((a - 1) * 663 + b)).toNat +
        (x.testBit (a * 663 + (b + 1))).toNat + (x.testBit (a * 663 + (b - 1))).toNat)) := by
  have hb : (box 661).testBit (a * 663 + b) = true :=
    (box_spec _ _).mpr ⟨a, h1, h2, by omega, by omega⟩
  have e1 : 663 + (a * 663 + b) = (a + 1) * 663 + b := by omega
  have e2 : a * 663 + b - 663 = (a - 1) * 663 + b := by omega
  have e3 : 1 + (a * 663 + b) = a * 663 + (b + 1) := by omega
  have e4 : a * 663 + b - 1 = a * 663 + (b - 1) := by omega
  have e5 : decide (a * 663 + b ≥ 663) = true := decide_eq_true (by omega)
  have e6 : decide (a * 663 + b ≥ 1) = true := decide_eq_true (by omega)
  rw [rule]
  simp only [stf, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, hb, e1, e2, e3, e4, e5, e6, Bool.and_true, Bool.true_and]

private theorem stf_out (x a b : ℕ) (h : a = 0 ∨ a = 662 ∨ b = 0 ∨ b = 662) (ha : a ≤ 662)
    (hb : b ≤ 662) : (stf x).testBit (a * 663 + b) = false := by
  have h1 : (box 661).testBit (a * 663 + b) = false := by
    rw [Bool.eq_false_iff]
    intro h2
    obtain ⟨c, h3, h4, h5, h6⟩ := (box_spec _ _).mp h2
    omega
  simp only [stf, Nat.testBit_and, h1, Bool.and_false]

/-- The pattern spreads by at most one cell per step. -/
private theorem supp : ∀ (t : ℕ) (i j : ℤ), ((t : ℤ) < i ∨ i < -(t : ℤ) ∨ (t : ℤ) < j ∨ j < -(t : ℤ)) →
    cell 782 t i j = false := by
  intro t
  induction t with
  | zero => intro i j h; simp only [cell, decide_eq_false_iff_not]; push_cast at h; omega
  | succ t ih =>
    intro i j h
    push_cast at h
    simp only [cell]
    rw [ih i j (by omega), ih (i + 1) j (by omega), ih (i - 1) j (by omega), ih i (j + 1) (by omega),
      ih i (j - 1) (by omega)]
    decide

/-- `x` stores the pattern at time `t`, correct except within `t - 330` cells of the border. -/
private def Good (t x : ℕ) : Prop := ∀ a b : ℕ, t ≤ a + 330 → a ≤ 662 ∧ a + t ≤ 992 →
  t ≤ b + 330 → b ≤ 662 ∧ b + t ≤ 992 → x.testBit (a * 663 + b) = cell 782 t ((a : ℤ) - 331) ((b : ℤ) - 331)

private theorem good_step (t x : ℕ) (h : Good t x) : Good (t + 1) (stf x) := by
  intro a b h1 h2 h3 h4
  by_cases hin : 1 ≤ a ∧ a ≤ 661 ∧ 1 ≤ b ∧ b ≤ 661
  · obtain ⟨g1, g2, g3, g4⟩ := hin
    rw [stf_in x a b g1 g2 g3 g4, h a b (by omega) (by omega) (by omega) (by omega),
      h (a + 1) b (by omega) (by omega) (by omega) (by omega),
      h (a - 1) b (by omega) (by omega) (by omega) (by omega),
      h a (b + 1) (by omega) (by omega) (by omega) (by omega),
      h a (b - 1) (by omega) (by omega) (by omega) (by omega)]
    simp only [cell]
    rw [show (((a + 1 : ℕ) : ℤ) - 331) = (a : ℤ) - 331 + 1 by push_cast; ring,
      show (((a - 1 : ℕ) : ℤ) - 331) = (a : ℤ) - 331 - 1 by push_cast [g1]; ring,
      show (((b + 1 : ℕ) : ℤ) - 331) = (b : ℤ) - 331 + 1 by push_cast; ring,
      show (((b - 1 : ℕ) : ℤ) - 331) = (b : ℤ) - 331 - 1 by push_cast [g3]; ring]
  · rw [stf_out x a b (by omega) (by omega) (by omega)]
    exact (supp (t + 1) _ _ (by push_cast; omega)).symm

private theorem good_zero : Good 0 (1 <<< (331 * 663 + 331)) := by
  intro a b _ h2 _ h4
  simp only [cell, Nat.testBit_shiftLeft]
  by_cases h : a = 331 ∧ b = 331
  · obtain ⟨rfl, rfl⟩ := h; decide
  · have h0 : ¬ ((a : ℤ) - 331 = 0 ∧ (b : ℤ) - 331 = 0) := by omega
    rw [decide_eq_false h0, Bool.and_eq_false_iff]
    by_cases h5 : a * 663 + b ≥ 331 * 663 + 331
    · right
      rw [← Nat.pow_zero 2, Nat.testBit_two_pow, decide_eq_false_iff_not]
      omega
    · exact Or.inl (decide_eq_false h5)

/-- Run `f` steps from time `t`; from time 322 on, test the cell whenever `t % 4 = 1`. -/
private def run (B : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, t, x => (bif Nat.beq (t % 4) 1 && Nat.blt 322 t then
      Nat.beq ((x >>> 222437) % 2) 1 else true) && stp B x fun y => run B f (t + 1) y

private theorem run_spec : ∀ f t x, Good t x → run (box 661) f t x = true → ∀ s, t ≤ s → s < t + f →
    322 < s → s ≤ 648 → s % 4 = 1 → cell 782 s 4 1 = true := by
  intro f
  induction f with
  | zero => intro t x _ _ s h1 h2; omega
  | succ f ih =>
    intro t x hg h s h1 h2 h3 h4 h5
    simp only [run, stp_eq, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h6
    · have h7 := h.1
      rw [show (Nat.beq (t % 4) 1 && Nat.blt 322 t) = true by
        rw [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq]; exact ⟨h5, h3⟩, cond_true, Nat.beq_eq] at h7
      have h8 := hg 335 332 (by omega) (by omega) (by omega) (by omega)
      rw [show ((335 : ℕ) : ℤ) - 331 = 4 by norm_num, show ((332 : ℕ) : ℤ) - 331 = 1 by norm_num] at h8
      rw [← h8, Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, h7]
      decide
    · exact ih (t + 1) (stf x) (good_step t x hg) h.2 s h6 (by omega) h3 h4 h5

set_option maxRecDepth 100000 in
private theorem run_ok : frc (box 661) (fun B => run B 649 0 (1 <<< (331 * 663 + 331))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a284026_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro t h1 h2 h3
  have h := run_ok
  rw [frc_eq] at h
  rw [run_spec 649 0 _ good_zero h (t + 4) (by omega) (by omega) (by omega) (by omega) (by omega),
    run_spec 649 0 _ good_zero h t (by omega) (by omega) (by omega) (by omega) (by omega)]
