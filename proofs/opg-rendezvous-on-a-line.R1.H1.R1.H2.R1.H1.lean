import OMAReductions.R_opg_rendezvous_on_a_line_R1_H1_R1_H2_R1

open Finset
open scoped ENNReal Classical

noncomputable section

private abbrev Word (n : ℕ) := Fin n → Bool

private def pos {n : ℕ} (u : Word n) (k : ℕ) : ℤ :=
  ∑ i : Fin n, if i.val < k then (if u i then 1 else -1) else 0

private def hit {n : ℕ} (a b : ℤ) (u v : Word n) : ℝ≥0∞ :=
  min (⨅ k : {k : Fin (n + 1) // a * pos u k = 2 + b * pos v k}, (k.val.val : ℝ≥0∞))
    ((n + (a * pos u n - (2 + b * pos v n)).natAbs / 2 : ℕ) : ℝ≥0∞)

private def prefixes {n : ℕ} (a b : ℤ) (u v : Word n) : ℕ :=
  ((range n).filter fun t => ∀ k ≤ t, a * pos u k ≤ b * pos v k).card

private lemma pos_zero {n : ℕ} (u : Word n) : pos u 0 = 0 := by
  simp [pos]

private lemma pos_succ {n : ℕ} (u : Word n) (k : ℕ) (hk : k < n) :
    pos u (k + 1) = pos u k + if u ⟨k, hk⟩ then 1 else -1 := by
  unfold pos
  have hsplit :
      (∑ i : Fin n, if i.val < k + 1 then (if u i then (1 : ℤ) else -1) else 0) =
      (∑ i : Fin n, ((if i.val < k then (if u i then (1 : ℤ) else -1) else 0) +
        (if i = ⟨k, hk⟩ then (if u i then (1 : ℤ) else -1) else 0))) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hlt : i.val < k
    · have hne : i ≠ ⟨k, hk⟩ := fun h => by subst h; exact lt_irrefl _ hlt
      have hlt' : i.val < k + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt', hne]
    · by_cases heq : i = ⟨k, hk⟩
      · subst heq
        simp
      · have hne' : i.val ≠ k := fun h => heq (Fin.ext h)
        have hlt' : ¬ i.val < k + 1 := by omega
        simp [hlt, hlt', heq]
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private lemma diff_step {n : ℕ} (u v : Word n) {a b : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) {k : ℕ} (hk : k < n) :
    (a * pos u (k + 1) - b * pos v (k + 1)) - (a * pos u k - b * pos v k) = 2 ∨
    (a * pos u (k + 1) - b * pos v (k + 1)) - (a * pos u k - b * pos v k) = 0 ∨
    (a * pos u (k + 1) - b * pos v (k + 1)) - (a * pos u k - b * pos v k) = -2 := by
  rw [pos_succ u k hk, pos_succ v k hk]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    cases u ⟨k, hk⟩ <;> cases v ⟨k, hk⟩ <;> omega

private lemma diff_even {n : ℕ} (u v : Word n) {a b : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    ∀ k ≤ n, ∃ m : ℤ, a * pos u k - b * pos v k = 2 * m := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨0, by simp [pos_zero]⟩
  | succ k ih =>
    intro hk
    have hk' : k < n := Nat.lt_of_succ_le hk
    obtain ⟨m, hm⟩ := ih (Nat.le_of_lt hk')
    rcases diff_step u v ha hb hk' with h | h | h
    · exact ⟨m + 1, by omega⟩
    · exact ⟨m, by omega⟩
    · exact ⟨m - 1, by omega⟩

private lemma le_of_no_hit {n : ℕ} (u v : Word n) {a b : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    ∀ k ≤ n, (∀ j ≤ k, a * pos u j ≠ 2 + b * pos v j) → a * pos u k ≤ b * pos v k := by
  intro k
  induction k with
  | zero =>
    intro _ _
    simp [pos_zero]
  | succ k ih =>
    intro hk hno
    have hk' : k < n := Nat.lt_of_succ_le hk
    have hprev : a * pos u k ≤ b * pos v k :=
      ih (Nat.le_of_lt hk') fun j hj => hno j (Nat.le_succ_of_le hj)
    have hstep := diff_step u v ha hb hk'
    obtain ⟨m, hm⟩ := diff_even u v ha hb (k + 1) hk
    have hne : a * pos u (k + 1) ≠ 2 + b * pos v (k + 1) := hno (k + 1) le_rfl
    omega

theorem OMA.solution : OMA.R_opg_rendezvous_on_a_line_R1_H1_R1_H2_R1.H1 := by
  intro n u v a b ha hb
  change (prefixes a b u v : ℝ≥0∞) = min (n : ℝ≥0∞) (hit a b u v)
  have hmin : min (n : ℝ≥0∞) (hit a b u v) =
      min (n : ℝ≥0∞)
        (⨅ k : {k : Fin (n + 1) // a * pos u k = 2 + b * pos v k}, (k.val.val : ℝ≥0∞)) := by
    unfold hit
    have hn_le : (n : ℝ≥0∞) ≤
        ((n + (a * pos u n - (2 + b * pos v n)).natAbs / 2 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast Nat.le_add_right n _
    rw [min_left_comm, min_eq_left hn_le, min_comm]
  rw [hmin]
  by_cases hex : ∃ k : Fin (n + 1), a * pos u k.val = 2 + b * pos v k.val
  · have hP : ∃ k : ℕ, k ≤ n ∧ a * pos u k = 2 + b * pos v k := by
      rcases hex with ⟨k, hk⟩
      exact ⟨k.val, Nat.le_of_lt_succ k.isLt, hk⟩
    let k₀ : ℕ := Nat.find hP
    have hk₀_spec : k₀ ≤ n ∧ a * pos u k₀ = 2 + b * pos v k₀ := Nat.find_spec hP
    have hk₀_le : k₀ ≤ n := hk₀_spec.1
    have hk₀_eq : a * pos u k₀ = 2 + b * pos v k₀ := hk₀_spec.2
    have hpref : prefixes a b u v = k₀ := by
      unfold prefixes
      have hfilt : ((range n).filter fun t => ∀ k ≤ t, a * pos u k ≤ b * pos v k) = range k₀ := by
        ext t
        simp only [mem_filter, mem_range]
        constructor
        · rintro ⟨_, ht⟩
          by_contra hlt
          have hle : k₀ ≤ t := Nat.le_of_not_lt hlt
          have hle' := ht k₀ hle
          omega
        · intro ht
          refine ⟨lt_of_lt_of_le ht hk₀_le, fun k hk => ?_⟩
          apply le_of_no_hit u v ha hb k (le_trans (le_trans hk (le_of_lt ht)) hk₀_le)
          intro j hj heq
          have hj_lt : j < k₀ := lt_of_le_of_lt (le_trans hj hk) ht
          exact Nat.find_min hP hj_lt ⟨le_trans (le_of_lt hj_lt) hk₀_le, heq⟩
      rw [hfilt, card_range]
    have hiInf :
        (⨅ k : {k : Fin (n + 1) // a * pos u k = 2 + b * pos v k}, (k.val.val : ℝ≥0∞)) =
          (k₀ : ℝ≥0∞) := by
      apply le_antisymm
      · exact iInf_le (fun k : {k : Fin (n + 1) // a * pos u k = 2 + b * pos v k} =>
          (k.val.val : ℝ≥0∞)) ⟨⟨k₀, Nat.lt_succ_of_le hk₀_le⟩, hk₀_eq⟩
      · refine le_iInf fun ⟨k, hk⟩ => ?_
        exact_mod_cast Nat.find_min' hP ⟨Nat.le_of_lt_succ k.isLt, hk⟩
    rw [hpref, hiInf, min_eq_right (Nat.cast_le.mpr hk₀_le)]
  · have : IsEmpty {k : Fin (n + 1) // a * pos u k = 2 + b * pos v k} :=
      ⟨fun ⟨k, hk⟩ => hex ⟨k, hk⟩⟩
    have hpref : prefixes a b u v = n := by
      unfold prefixes
      have hfilt : ((range n).filter fun t => ∀ k ≤ t, a * pos u k ≤ b * pos v k) = range n := by
        ext t
        simp only [mem_filter, mem_range, and_iff_left_iff_imp]
        intro ht k hk
        apply le_of_no_hit u v ha hb k (le_trans hk (le_of_lt ht))
        intro j hj heq
        exact hex ⟨⟨j, Nat.lt_succ_of_le (le_trans (le_trans hj hk) (le_of_lt ht))⟩, heq⟩
      rw [hfilt, card_range]
    rw [hpref, iInf_of_empty, min_top_right]

end
