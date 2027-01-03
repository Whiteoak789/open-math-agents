import OMAReductions.R_oeis_a224274_R1_H2_R1_H1_R1_H2_R1

-- Step oeis-a224274.R1.H2.R1.H1.R1.H2.R1.H1
-- Credit: @Cube-Oakley

-- Finite verification for even 304 < n <= 608 of the conjecture in https://oeis.org/A224274.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a224274.R1.H2.R1.H1.R1.H1.lean (via LTS Wiki)
-- Credit: @justinehler
/-!
For 150 of the 152 even n in (304, 608] the table gives a prime power component and a
base-p carry in (m - 1) + 3 m, contradicting the carry hypothesis. The two survivors are
n = 344 (Lucas' theorem modulo 43) and n = 512 (the value is 3 modulo 4).
-/

namespace A224274RangeB

open Finset Nat

theorem a_eq_choose {n : ℕ} (hn : 0 < n) :
    OMA.S_oeis_a224274.a n = (4 * n - 1).choose (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have htop : 4 * (k + 1) - 1 = 4 * k + 3 := by omega
  have hsucc : 4 * k + 3 + 1 = 4 * (k + 1) := by omega
  have h := Nat.add_one_mul_choose_eq (4 * k + 3) k
  rw [hsucc] at h
  have hchoose : 4 * (4 * k + 3).choose k = (4 * (k + 1)).choose (k + 1) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  simp [OMA.S_oeis_a224274.a, htop, ← hchoose]

theorem prod_Ico_two_mul (f : ℕ → ℕ) :
    ∀ n : ℕ, 1 ≤ n →
      ∏ i ∈ Finset.Ico 1 (2 * n), f i =
        (∏ j ∈ Finset.range n, f (2 * j + 1)) * (∏ j ∈ Finset.Ico 1 n, f (2 * j))
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := prod_Ico_two_mul f (n + 1) (by omega)
    have h1 : 2 * (n + 2) = (2 * (n + 1) + 1) + 1 := by omega
    have h2 : 2 * (n + 1) + 1 = 2 * (n + 1) + 1 := rfl
    rw [h1, Finset.prod_Ico_succ_top (by omega), Finset.prod_Ico_succ_top (by omega), ih]
    conv_rhs => rw [Finset.prod_range_succ, Finset.prod_Ico_succ_top (by omega)]
    ring

theorem descFactorial_eq_prod_Ico (m k : ℕ) :
    (m + k).descFactorial k = ∏ i ∈ Finset.Ico 1 (k + 1), (m + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Ico_succ_top (by omega)]
    have hstep : (m + (k + 1)).descFactorial (k + 1) =
        (m + (k + 1)) * (m + k).descFactorial k := by
      have hsucc := Nat.succ_descFactorial_succ (m + k) k
      simpa [Nat.add_assoc] using hsucc
    rw [hstep, ih]
    ring

theorem choose_four_mul_two_mod_four {n : ℕ} (hn : 1 ≤ n) (heven : 2 ∣ n) :
    (4 * (2 * n) - 1).choose (2 * n - 1) ≡ (4 * n - 1).choose (n - 1) [MOD 4] := by
  have hL : (2 * n - 1)! * (4 * (2 * n) - 1).choose (2 * n - 1) =
      ∏ i ∈ Finset.Ico 1 (2 * n), (6 * n + i) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose (4 * (2 * n) - 1) (2 * n - 1)
    rw [← h1]
    have h2 := descFactorial_eq_prod_Ico (6 * n) (2 * n - 1)
    have ha : 6 * n + (2 * n - 1) = 4 * (2 * n) - 1 := by omega
    have hb : 2 * n - 1 + 1 = 2 * n := by omega
    simpa [ha, hb] using h2
  have hR : (n - 1)! * (4 * n - 1).choose (n - 1) =
      ∏ i ∈ Finset.Ico 1 n, (3 * n + i) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose (4 * n - 1) (n - 1)
    rw [← h1]
    have h2 := descFactorial_eq_prod_Ico (3 * n) (n - 1)
    have ha : 3 * n + (n - 1) = 4 * n - 1 := by omega
    have hb : n - 1 + 1 = n := by omega
    simpa [ha, hb] using h2
  have hfacL : (2 * n - 1)! = ∏ i ∈ Finset.Ico 1 (2 * n), i := by
    have h := descFactorial_eq_prod_Ico 0 (2 * n - 1)
    have hb : 2 * n - 1 + 1 = 2 * n := by omega
    simpa [hb, Nat.descFactorial_self] using h
  have hfacR : (n - 1)! = ∏ i ∈ Finset.Ico 1 n, i := by
    have h := descFactorial_eq_prod_Ico 0 (n - 1)
    have hb : n - 1 + 1 = n := by omega
    simpa [hb, Nat.descFactorial_self] using h
  have hsplitL := prod_Ico_two_mul (fun i => 6 * n + i) n hn
  have hsplitF := prod_Ico_two_mul (fun i => i) n hn
  have hevL : ∏ j ∈ Finset.Ico 1 n, (6 * n + 2 * j) =
      2 ^ (n - 1) * ∏ j ∈ Finset.Ico 1 n, (3 * n + j) := by
    calc ∏ j ∈ Finset.Ico 1 n, (6 * n + 2 * j)
        = ∏ j ∈ Finset.Ico 1 n, (2 * (3 * n + j)) := by
            refine Finset.prod_congr rfl fun j _ => by ring
      _ = (∏ _j ∈ Finset.Ico 1 n, 2) * ∏ j ∈ Finset.Ico 1 n, (3 * n + j) :=
            Finset.prod_mul_distrib
      _ = 2 ^ (n - 1) * ∏ j ∈ Finset.Ico 1 n, (3 * n + j) := by
            simp [Finset.prod_const, Nat.card_Ico]
  have hevF : ∏ j ∈ Finset.Ico 1 n, (2 * j) =
      2 ^ (n - 1) * ∏ j ∈ Finset.Ico 1 n, j := by
    calc ∏ j ∈ Finset.Ico 1 n, (2 * j)
        = (∏ _j ∈ Finset.Ico 1 n, 2) * ∏ j ∈ Finset.Ico 1 n, j :=
            Finset.prod_mul_distrib
      _ = 2 ^ (n - 1) * ∏ j ∈ Finset.Ico 1 n, j := by
            simp [Finset.prod_const, Nat.card_Ico]
  set P := ∏ j ∈ Finset.range n, (2 * j + 1)
  set Q := ∏ j ∈ Finset.range n, (6 * n + (2 * j + 1))
  have heq : (2 ^ (n - 1) * (n - 1)!) * ((4 * (2 * n) - 1).choose (2 * n - 1) * P) =
      (2 ^ (n - 1) * (n - 1)!) * ((4 * n - 1).choose (n - 1) * Q) := by
    have hL' : (2 * n - 1)! * (4 * (2 * n) - 1).choose (2 * n - 1) =
        Q * (2 ^ (n - 1) * ((n - 1)! * (4 * n - 1).choose (n - 1))) := by
      rw [hL, hsplitL, hevL, hR]
    have hF' : (2 * n - 1)! = P * (2 ^ (n - 1) * (n - 1)!) := by
      rw [hfacL, hsplitF, hevF, ← hfacR]
    rw [hF'] at hL'
    linarith
  have hcancel : (4 * (2 * n) - 1).choose (2 * n - 1) * P =
      (4 * n - 1).choose (n - 1) * Q :=
    Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by positivity) (Nat.factorial_pos _)) heq
  have hQP : Q ≡ P [MOD 4] := by
    refine Nat.ModEq.prod fun j _ => ?_
    obtain ⟨t, ht⟩ := heven
    rw [Nat.ModEq]
    omega
  have hPcop : Nat.Coprime P 4 := by
    have hodd : Odd P := by
      refine Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one fun j _ => ?_
      exact ⟨j, by ring⟩
    have : Nat.Coprime P 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
      obtain ⟨k, hk⟩ := hodd; omega).symm
    exact this.pow_right 2
  have hmod : (4 * (2 * n) - 1).choose (2 * n - 1) * P ≡
      (4 * n - 1).choose (n - 1) * P [MOD 4] := by
    rw [hcancel]
    exact Nat.ModEq.mul_left _ hQP
  exact hmod.cancel_right_of_coprime hPcop.symm

theorem choose_four_pow_two_mod_four :
    ∀ e : ℕ, 1 ≤ e → (4 * 2 ^ e - 1).choose (2 ^ e - 1) ≡ 3 [MOD 4]
  | 0, h => by omega
  | 1, _ => by
    change (7 : ℕ).choose 3 ≡ 3 [MOD 4]
    norm_num [Nat.ModEq, Nat.choose]
  | e + 2, _ => by
    have ih := choose_four_pow_two_mod_four (e + 1) (by omega)
    have hstep := choose_four_mul_two_mod_four (n := 2 ^ (e + 1)) Nat.one_le_two_pow
      ⟨2 ^ e, by ring⟩
    have hpow : 2 * 2 ^ (e + 1) = 2 ^ (e + 2) := by ring
    rw [hpow] at hstep
    exact hstep.trans ih

theorem choose_mod_prime_step {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) :
    (4 * (p * m) - 1).choose (p * m - 1) ≡ (4 * m - 1).choose (m - 1) [MOD p] := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have htop : 4 * (p * m) - 1 = (p - 1) + p * (4 * m - 1) := by
    have : 1 ≤ 4 * m := by omega
    zify [hp, this, show 1 ≤ 4 * (p * m) by nlinarith]
    ring
  have hbot : p * m - 1 = (p - 1) + p * (m - 1) := by
    zify [hp, hm, show 1 ≤ p * m by nlinarith]
    ring
  have hmod1 : (4 * (p * m) - 1) % p = p - 1 := by
    rw [htop, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hdiv1 : (4 * (p * m) - 1) / p = 4 * m - 1 := by
    rw [htop, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by omega), zero_add]
  have hmod2 : (p * m - 1) % p = p - 1 := by
    rw [hbot, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hdiv2 : (p * m - 1) / p = m - 1 := by
    rw [hbot, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by omega), zero_add]
  have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := p) (n := 4 * (p * m) - 1) (k := p * m - 1)
  simpa [hmod1, hdiv1, hmod2, hdiv2] using hluc

/-- Certificates `(p, e, m, j)` for `n = 306 + 2 i`; `p = 0` marks a survivor. -/
def tab : List (ℕ × ℕ × ℕ × ℕ) := [
  (2, 1, 153, 4), (2, 2, 77, 3), (2, 1, 155, 5), (2, 3, 39, 3), (2, 1, 157, 3), (2, 2, 79, 3), (2, 1, 159, 3), (2, 6, 5, 3),
  (2, 1, 161, 6), (2, 2, 81, 5), (2, 1, 163, 6), (2, 3, 41, 4), (2, 1, 165, 3), (2, 2, 83, 5), (2, 1, 167, 3), (2, 4, 21, 3),
  (2, 1, 169, 4), (2, 2, 85, 3), (19, 1, 18, 1), (0, 0, 0, 0), (2, 1, 173, 3), (2, 2, 87, 3), (2, 1, 175, 3), (11, 1, 32, 1),
  (2, 1, 177, 5), (2, 2, 89, 4), (2, 1, 179, 5), (2, 3, 45, 3), (2, 1, 181, 3), (2, 2, 91, 5), (2, 1, 183, 3), (2, 4, 23, 3),
  (2, 1, 185, 4), (2, 2, 93, 3), (2, 1, 187, 5), (2, 3, 47, 3), (2, 1, 189, 3), (2, 2, 95, 3), (2, 1, 191, 3), (3, 1, 128, 4),
  (2, 1, 193, 7), (2, 2, 97, 6), (2, 1, 195, 7), (2, 3, 49, 5), (2, 1, 197, 3), (2, 2, 99, 6), (2, 1, 199, 3), (2, 4, 25, 4),
  (2, 1, 201, 4), (2, 2, 101, 3), (2, 1, 203, 7), (2, 3, 51, 5), (2, 1, 205, 3), (2, 2, 103, 3), (2, 1, 207, 3), (2, 5, 13, 3),
  (2, 1, 209, 5), (2, 2, 105, 4), (2, 1, 211, 5), (2, 3, 53, 3), (2, 1, 213, 3), (2, 2, 107, 7), (2, 1, 215, 3), (2, 4, 27, 5),
  (2, 1, 217, 4), (2, 2, 109, 3), (2, 1, 219, 5), (2, 3, 55, 3), (2, 1, 221, 3), (2, 2, 111, 3), (2, 1, 223, 3), (2, 6, 7, 3),
  (2, 1, 225, 6), (2, 2, 113, 5), (2, 1, 227, 6), (2, 3, 57, 4), (2, 1, 229, 3), (2, 2, 115, 5), (2, 1, 231, 3), (2, 4, 29, 3),
  (2, 1, 233, 4), (2, 2, 117, 3), (2, 1, 235, 7), (2, 3, 59, 5), (2, 1, 237, 3), (2, 2, 119, 3), (2, 1, 239, 3), (2, 5, 15, 3),
  (2, 1, 241, 5), (2, 2, 121, 4), (2, 1, 243, 5), (2, 3, 61, 3), (2, 1, 245, 3), (2, 2, 123, 5), (2, 1, 247, 3), (2, 4, 31, 3),
  (2, 1, 249, 4), (2, 2, 125, 3), (2, 1, 251, 5), (2, 3, 63, 3), (2, 1, 253, 3), (2, 2, 127, 3), (2, 1, 255, 3), (0, 0, 0, 0),
  (2, 1, 257, 9), (2, 2, 129, 8), (2, 1, 259, 9), (2, 3, 65, 7), (2, 1, 261, 3), (2, 2, 131, 8), (2, 1, 263, 3), (2, 4, 33, 6),
  (2, 1, 265, 4), (2, 2, 133, 3), (2, 1, 267, 9), (2, 3, 67, 7), (2, 1, 269, 3), (2, 2, 135, 3), (2, 1, 271, 3), (2, 5, 17, 5),
  (2, 1, 273, 5), (2, 2, 137, 4), (2, 1, 275, 5), (2, 3, 69, 3), (2, 1, 277, 3), (2, 2, 139, 8), (2, 1, 279, 3), (2, 4, 35, 6),
  (2, 1, 281, 4), (2, 2, 141, 3), (2, 1, 283, 5), (2, 3, 71, 3), (2, 1, 285, 3), (2, 2, 143, 3), (2, 1, 287, 3), (2, 6, 9, 4),
  (2, 1, 289, 6), (2, 2, 145, 5), (2, 1, 291, 6), (2, 3, 73, 4), (2, 1, 293, 3), (2, 2, 147, 5), (2, 1, 295, 3), (2, 4, 37, 3),
  (2, 1, 297, 4), (2, 2, 149, 3), (2, 1, 299, 9), (2, 3, 75, 7), (2, 1, 301, 3), (2, 2, 151, 3), (2, 1, 303, 3), (2, 5, 19, 5)]

def okRow (n : ℕ) (r : ℕ × ℕ × ℕ × ℕ) : Bool :=
  if r.1 = 0 then n == 344 || n == 512 else
    decide (r.1.Prime ∧ 0 < r.2.1 ∧ ¬ r.1 ∣ r.2.2.1 ∧ n = r.1 ^ r.2.1 * r.2.2.1 ∧ 0 < r.2.2.2 ∧
      ¬ ((r.2.2.1 - 1) % r.1 ^ r.2.2.2 + (3 * r.2.2.1) % r.1 ^ r.2.2.2 < r.1 ^ r.2.2.2))

set_option maxRecDepth 100000 in
theorem tab_ok : (List.range 152).all (fun i => okRow (306 + 2 * i) (tab.getD i (0, 0, 0, 0))) = true := by
  decide +kernel

theorem row_spec (n : ℕ) (r : ℕ × ℕ × ℕ × ℕ) (h : okRow n r = true)
    (hc : ∀ p e m j : ℕ, p.Prime → 0 < e → ¬ p ∣ m → n = p ^ e * m → 0 < j →
      (m - 1) % p ^ j + (3 * m) % p ^ j < p ^ j) : n = 344 ∨ n = 512 := by
  unfold okRow at h
  split_ifs at h
  · simpa using h
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := of_decide_eq_true h
    exact absurd (hc _ _ _ _ h1 h2 h3 h4 h5) h6

theorem solve : OMA.R_oeis_a224274_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi heven hcarry hcong
  obtain ⟨t, ht⟩ := heven
  obtain ⟨i, hi, hn⟩ : ∃ i, i < 152 ∧ n = 306 + 2 * i := ⟨(n - 306) / 2, by omega, by omega⟩
  have hrow := List.all_eq_true.1 tab_ok i (List.mem_range.2 hi)
  rw [← hn] at hrow
  rw [a_eq_choose (by omega)] at hcong
  rcases row_spec n _ hrow hcarry with rfl | rfl
  · have : Fact (Nat.Prime 43) := ⟨by decide⟩
    have hluc1 := choose_mod_prime_step (p := 43) (m := 8) (by decide)
    have h1 : (1375 : ℕ).choose 343 ≡ 1 [MOD 43] := hcong.of_dvd (by decide)
    have h3 : (31 : ℕ).choose 7 ≡ 1 [MOD 43] := hluc1.symm.trans h1
    have hc : (31 : ℕ).choose 7 = 2629575 := by
      have := Nat.descFactorial_eq_factorial_mul_choose 31 7
      have e1 : (31 : ℕ).descFactorial 7 = 13253058000 := by decide
      have e2 : (7 : ℕ).factorial = 5040 := by decide
      rw [e1, e2] at this
      omega
    rw [hc] at h3
    norm_num [Nat.ModEq] at h3
  · have hmod4 := choose_four_pow_two_mod_four 9 (by norm_num)
    have h1 : (4 * 2 ^ 9 - 1).choose (2 ^ 9 - 1) ≡ 1 [MOD 4] := hcong.of_dvd (by decide)
    have : 3 ≡ 1 [MOD 4] := hmod4.symm.trans h1
    norm_num [Nat.ModEq] at this

end A224274RangeB

theorem OMA.solution : OMA.R_oeis_a224274_R1_H2_R1_H1_R1_H2_R1.H1 := A224274RangeB.solve
