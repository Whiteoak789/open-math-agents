import OMAReductions.R_oeis_a332786_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a332786.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @Cube-Oakley

-- Finite verification for 300 < n <= 600 of a step towards the conjecture in https://oeis.org/A332786.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a332786.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @wholien (https://github.com/lefttosolve2/open-math-agents/pull/360813) (choice of witnesses with e = 0).

namespace A332786Mixed

open OMA.S_oeis_a332786

def wit : List (ℕ × ℕ × ℕ) := [(301,43,7),(305,61,5),(319,29,11),(323,19,17),(325,13,25),(329,47,7),(335,67,5),(341,31,11),(355,71,5),(365,73,5),(371,53,7),(377,29,13),(385,11,35),(391,23,17),(395,79,5),(403,31,13),(407,37,11),(413,59,7),(415,83,5),(425,17,25),(427,61,7),(437,23,19),(445,89,5),(451,41,11),(455,13,35),(469,67,7),(473,43,11),(475,19,25),(481,37,13),(485,97,5),(493,29,17),(497,71,7),(505,101,5),(511,73,7),(515,103,5),(517,47,11),(527,31,17),(533,41,13),(535,107,5),(539,11,49),(545,109,5),(551,29,19),(553,79,7),(559,43,13),(565,113,5),(575,23,25),(581,83,7),(583,53,11),(589,31,19),(595,17,35)]

def witOk (w : ℕ × ℕ × ℕ) : Bool :=
  decide (w.2.1.Prime ∧ 5 ≤ w.2.1 ∧ 1 < w.2.2 ∧ ¬ w.2.1 ∣ w.2.2 ∧ w.1 = w.2.1 * w.2.2 ∧
    ¬ (w.2.1 : ℤ) ^ 3 ∣ a w.2.2)

def coverOk (n : ℕ) : Bool :=
  decide (2 ∣ n ∨ 3 ∣ n ∨ n.Prime) ||
  [5, 7, 11, 13, 17, 19, 23].any (fun p : ℕ => decide (p.Prime ∧ (n = p^2 ∨ n = p^3))) ||
  wit.any (fun w => w.1 == n)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem wit_ok : wit.all witOk = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem cover_ok : (List.range 300).all (fun i => coverOk (i + 301)) = true := by decide +kernel

end A332786Mixed

open A332786Mixed in
theorem OMA.solution : OMA.R_oeis_a332786_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hle hnp h2 h3 hpow
  have h := List.all_eq_true.mp cover_ok (n - 301) (List.mem_range.mpr (by omega))
  change coverOk (n - 301 + 301) = true at h
  rw [Nat.sub_add_cancel (by omega)] at h
  simp only [coverOk, Bool.or_eq_true, decide_eq_true_eq, h2, h3, hnp, false_or] at h
  rcases h with h | h
  · obtain ⟨p, _, hp⟩ := List.any_eq_true.mp h
    obtain ⟨hp, he | he⟩ := of_decide_eq_true hp
    · exact (hpow ⟨p, 2, hp, he⟩).elim
    · exact (hpow ⟨p, 3, hp, he⟩).elim
  · obtain ⟨⟨k, p, m⟩, hw, hk⟩ := List.any_eq_true.mp h
    simp only [beq_iff_eq] at hk
    subst hk
    have := List.all_eq_true.mp wit_ok _ hw
    simp only [witOk, decide_eq_true_eq] at this
    obtain ⟨hp, h5, hm, hd, he, ha⟩ := this
    exact ⟨p, 0, m, hp, h5, hm, hd, by simpa using he, by simpa using ha⟩
