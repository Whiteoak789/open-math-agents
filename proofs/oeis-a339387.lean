import OMAStatements.S_oeis_a339387
import Mathlib

open OMA.S_oeis_a339387 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a339387.main := by
  let D n k : ℤ := ((quotient n k % n : ℕ) : ℤ) - ((quotient n k % k : ℕ) : ℤ)
  have res {n k g a b : ℕ} (hg : 0 < g) (hn : n = g * a) (hk : k = g * b) (h : n.gcd k = g) :
      quotient n k % k = b * (a % g) ∧ quotient n k % n = a * (b % g) := by
    have hq : quotient n k = a * b := by
      unfold quotient; have h1 := Nat.gcd_mul_lcm n k; rw [h, hn, hk] at h1
      rw [h, show Nat.lcm n k = g * (a * b) from Nat.eq_of_mul_eq_mul_left hg (by rw [hn, hk, h1]; ring), Nat.mul_div_cancel_left _ hg]
    rw [hq, hk, hn]
    exact ⟨by rw [show a * b = b * a by ring, show g * b = b * g by ring, Nat.mul_mod_mul_left], by rw [show g * a = a * g by ring, Nat.mul_mod_mul_left]⟩
  have pair {n k g a b : ℕ} (hg : 0 < g) (ha : n = g * a) (hb : k = g * b) (h : n.gcd k = g) (hab : b ≤ a) :
      D n k + D n (n - k) = (a : ℤ) * ((b % g : ℕ) + ((a - b) % g : ℕ) - (a % g : ℕ)) := by
    obtain ⟨r1, r2⟩ := res hg ha hb h
    obtain ⟨s1, s2⟩ := res hg ha (show n - k = g * (a - b) by rw [ha, hb, Nat.mul_sub])
      (by rw [Nat.gcd_self_sub_right (by rw [ha, hb]; exact Nat.mul_le_mul_left g hab), h])
    dsimp only [D]; rw [r1, r2, s1, s2]; push_cast [Nat.cast_sub hab]; ring
  intro n hn heq
  rw [Nat.squarefree_iff_prime_squarefree]
  rintro p hp ⟨c, hc⟩
  have hp2 := hp.two_le; have hc0 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have htot : ((fixed n : ℕ) : ℤ) - ((varying n : ℕ) : ℤ) = ∑ k ∈ Ico 1 (n + 1), D n k := by
    unfold fixed varying; dsimp only [D]; push_cast; rw [← sum_sub_distrib]
  rw [heq, sub_self, sum_Ico_succ_top (by omega), show D n n = 0 by dsimp [D]; ring, add_zero] at htot
  have hrefl : ∑ k ∈ Ico 1 n, D n (n - k) = ∑ k ∈ Ico 1 n, D n k := by
    rw [sum_Ico_reflect (D n) 1 (show n ≤ n + 1 by omega), show n + 1 - n = 1 by omega, Nat.add_sub_cancel]
  have h2 : ∑ k ∈ Ico 1 n, (D n k + D n (n - k)) = 0 := by rw [sum_add_distrib, hrefl, ← htot]; ring
  have hpos : 0 < ∑ k ∈ Ico 1 n, (D n k + D n (n - k)) := by
    refine sum_pos' (fun k hk => ?_) ⟨p, mem_Ico.2 ⟨by omega, by rw [hc]; nlinarith⟩, ?_⟩
    · rw [mem_Ico] at hk; obtain ⟨a, ha⟩ := Nat.gcd_dvd_left n k; obtain ⟨b, hb⟩ := Nat.gcd_dvd_right n k
      have hg := Nat.gcd_pos_of_pos_left k hn
      have hab : b ≤ a := Nat.le_of_mul_le_mul_left (show n.gcd k * b ≤ n.gcd k * a by omega) hg
      rw [pair hg ha hb rfl hab]
      have h := Nat.add_mod b (a - b) (n.gcd k); rw [Nat.add_sub_cancel' hab] at h
      have := Nat.mod_le (b % n.gcd k + (a - b) % n.gcd k) (n.gcd k)
      exact mul_nonneg (by positivity) (by omega)
    · rw [pair (by omega) (show n = p * (p * c) by rw [hc, mul_assoc]) (mul_one p).symm
        (Nat.gcd_eq_right ⟨p * c, by rw [hc, mul_assoc]⟩) (by nlinarith), Nat.mul_mod_right, Nat.one_mod_eq_one.2 (by omega)]
      exact mul_pos (by positivity) (by omega)
  linarith
