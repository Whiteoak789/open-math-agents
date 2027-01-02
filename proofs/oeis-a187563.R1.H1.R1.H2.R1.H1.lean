import OMAReductions.R_oeis_a187563_R1_H1_R1_H2_R1

-- Step oeis-a187563.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a187563.R1.H1.R1.H2.R1
-- Credit: @Cube-Oakley
-- H1 := ∀ p : ℕ, 300 < p → p ≤ 600 → (p.Prime ∧ ¬ ∃ k : ℕ, k < p ∧ (p * (p - k) - 1).Prime ∧ (p * (p - k) + 1).Prime) →       (p = 5 ∨ p = 11 ∨ p = 13 ∨ p = 31 ∨ p = 37 ∨ p = 53 ∨ p = 61 ∨ p = 73 ∨ p = 79 ∨       p = 97 ∨ p = 127)

-- For each of the 47 primes p in (300, 600] we give m ≤ p such that p*m-1 and p*m+1 are
-- twin primes (so k = p - m works), verifying the conjecture of https://oeis.org/A187563.

namespace OMA.P_oeis_a187563_R1_H1_R1_H2_R1_H1

/-- Primality test valid for 625 < n < 625^2. -/
def big (n : ℕ) : Bool :=
  decide (625 < n) && decide (n < 625 ^ 2) && (Nat.gcd n (Nat.factorial 625) == 1)

theorem big_sound {n : ℕ} (h : big n = true) : n.Prime := by
  simp only [big, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hc : 625 < n.minFac := (Nat.coprime_factorial_iff (by omega)).mp h3
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega) hn
  have := Nat.pow_le_pow_left hc.le 2
  omega

def wit : List (ℕ × ℕ) := [(307, 150), (311, 102), (313, 6), (317, 210), (331, 30), (337, 24), (347, 6), (349, 108), (353, 90), (359, 72), (367, 150), (373, 6), (379, 12), (383, 30), (389, 120), (397, 6), (401, 120), (409, 168), (419, 42), (421, 42), (431, 18), (433, 396), (439, 90), (443, 6), (449, 252), (457, 30), (461, 30), (463, 66), (467, 6), (479, 78), (487, 66), (491, 18), (499, 78), (503, 24), (509, 30), (521, 78), (523, 210), (541, 30), (547, 156), (557, 90), (563, 216), (569, 12), (571, 48), (577, 6), (587, 156), (593, 6), (599, 48)]

def ok (w : ℕ × ℕ) : Bool :=
  decide (0 < w.2) && decide (w.2 ≤ w.1) && big (w.1 * w.2 - 1) && big (w.1 * w.2 + 1)

def covered (p : ℕ) : Bool := decide (¬ p.Prime) || wit.any (fun w => w.1 == p)

theorem hok : wit.all ok = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem hcov : ((List.range 300).all fun i => covered (301 + i)) = true := by decide +kernel

theorem exists_wit (p : ℕ) (h1 : 300 < p) (h2 : p ≤ 600) (hp : p.Prime) :
    ∃ k : ℕ, k < p ∧ (p * (p - k) - 1).Prime ∧ (p * (p - k) + 1).Prime := by
  have hc := List.all_eq_true.mp hcov (p - 301) (List.mem_range.mpr (by omega))
  rw [show 301 + (p - 301) = p by omega] at hc
  simp only [covered, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨q, m⟩, hm, hq⟩ := hc.resolve_left (not_not.mpr hp)
  simp only at hq
  subst hq
  have hw := List.all_eq_true.mp hok _ hm
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨m0, m1⟩, a⟩, b⟩ := hw
  refine ⟨q - m, by omega, ?_⟩
  rw [show q - (q - m) = m by omega]
  exact ⟨big_sound a, big_sound b⟩

end OMA.P_oeis_a187563_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a187563_R1_H1_R1_H2_R1.H1 := by
  intro p h1 h2 ⟨hp, hk⟩
  exact absurd (OMA.P_oeis_a187563_R1_H1_R1_H2_R1_H1.exists_wit p h1 h2 hp) hk
