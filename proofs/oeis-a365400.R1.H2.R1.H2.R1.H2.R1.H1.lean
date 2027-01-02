import OMAReductions.R_oeis_a365400_R1_H2_R1_H2_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_oeis_a365400_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p n hp hpn hshort
  let d := n + 1 - p
  have hd : d ^ 2 < n := by simpa [d] using hshort
  have hpos : 0 < n := by omega
  have hempty :
      ((Ioc p n).filter fun x =>
        (x / x.minFac).Prime ∧ p + x / x.minFac ≤ x + 1) = ∅ := by
    rw [filter_eq_empty_iff]
    intro x hx hcond
    obtain ⟨hq, hineq⟩ := hcond
    have hxI : p < x ∧ x ≤ n := mem_Ioc.mp hx
    let r := x.minFac
    have hrprime : r.Prime := Nat.minFac_prime (by omega : x ≠ 1)
    have hr2 : 2 ≤ r := hrprime.two_le
    have hdvd : r ∣ x := Nat.minFac_dvd x
    let q := x / r
    have hxeq : r * q = x := Nat.mul_div_cancel' hdvd
    have hqprime : q.Prime := by simpa [q, r] using hq
    have hq2 : 2 ≤ q := hqprime.two_le
    have hrle : r ≤ q :=
      Nat.minFac_le_of_dvd hq2 ⟨r, by rw [← hxeq, Nat.mul_comm]⟩
    have hsum : p + q ≤ x + 1 := by simpa [q, r] using hineq
    have hqle : q ≤ x + 1 := by omega
    have hple : p ≤ x + 1 - q := Nat.le_sub_of_add_le hsum
    have hdiff : p - 1 ≤ x - q := by omega
    have hxsub : x - q = q * (r - 1) := by
      have hxqr : x = q * r := by rw [← hxeq, Nat.mul_comm]
      rw [hxqr, Nat.mul_sub_left_distrib, Nat.mul_one]
    have hpr : p - 1 ≤ q * (r - 1) := by simpa [hxsub] using hdiff
    have hprod : r * (p - 1) ≤ n * (r - 1) := by
      calc
        r * (p - 1) ≤ r * (q * (r - 1)) := Nat.mul_le_mul_left _ hpr
        _ = x * (r - 1) := by rw [← Nat.mul_assoc, hxeq]
        _ ≤ n * (r - 1) := Nat.mul_le_mul_right _ hxI.2
    have hnd : n ≤ r * d := by
      have hsum' : n + r * (p - 1) ≤ r * n := by
        calc
          n + r * (p - 1) ≤ n + n * (r - 1) := Nat.add_le_add_left hprod n
          _ = n * ((r - 1) + 1) := by rw [Nat.add_comm n, ← Nat.mul_succ]
          _ = n * r := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
          _ = r * n := Nat.mul_comm _ _
      have hsub : n ≤ r * n - r * (p - 1) := Nat.le_sub_of_add_le hsum'
      have hfac : r * n - r * (p - 1) = r * (n - (p - 1)) :=
        (Nat.mul_sub_left_distrib r n (p - 1)).symm
      have hd_eq : n - (p - 1) = d := by
        dsimp [d]
        omega
      rw [hfac, hd_eq] at hsub
      exact hsub
    have hrr : r * r ≤ n := by
      calc
        r * r ≤ r * q := Nat.mul_le_mul_left _ hrle
        _ = x := hxeq
        _ ≤ n := hxI.2
    have hrd : r ≤ d := by
      have hmul : n * r ≤ n * d := by
        calc
          n * r ≤ (r * d) * r := Nat.mul_le_mul_right _ hnd
          _ = r * r * d := by ring
          _ ≤ n * d := Nat.mul_le_mul_right _ hrr
      exact Nat.le_of_mul_le_mul_left hmul hpos
    have hsq : n ≤ d * d := by
      calc
        n ≤ r * d := hnd
        _ ≤ d * d := Nat.mul_le_mul_right _ hrd
    exact absurd hsq (not_le_of_gt (by simpa [pow_two] using hd))
  simp only [hempty, Finset.card_empty, Nat.add_zero]
  exact Nat.monotone_primeCounting (Nat.le_of_lt hpn)
