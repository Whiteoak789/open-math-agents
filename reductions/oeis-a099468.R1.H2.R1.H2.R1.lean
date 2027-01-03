import OMAReductions.R_oeis_a099468_R1_H2_R1

-- Reduction oeis-a099468.R1.H2.R1.H2.R1 of step oeis-a099468.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

/-! The odd range `430 < n ≤ 10^6` is proved here by kernel computation (`finite_range`). For
every odd `n` there other than the listed terms, a search over `k ≥ 1` finds a value
`p = m n k < 2 n` whose primality is certified by `1 < p < (B + 1)^2` and `gcd p Q = 1`, where
every `r ≤ B` divides `Q` (`Q = B!` for `B = 128` or `B = 4096`, computed by a product tree).
The checked range is split into 100 chunks of 5000 odd numbers, each closed by `decide +kernel`.
The two hypotheses are the finite range `10^6 < n ≤ 10^7` and the open tail `n > 10^7`, both
stated as the existence of a prime value `m n k < 2 n`. -/

namespace OMA.R_oeis_a099468_R1_H2_R1_H2_R1

open OMA.S_oeis_a099468

/-- Finite range: every odd `10^6 < n ≤ 10^7` has a prime value `m n k < 2 n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000000 < n → n ≤ 10000000 → Odd n → ∃ k : ℕ, m n k < 2 * n ∧ (m n k).Prime

/-- Open tail: every odd `n > 10^7` has a prime value `m n k < 2 n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000000 < n → Odd n → ∃ k : ℕ, m n k < 2 * n ∧ (m n k).Prime

/-- A product tree `T d lo = lo * (lo + 1) * ... * (lo + 2 ^ d - 1)` is divisible by each factor. -/
theorem tree_dvd (T : ℕ → ℕ → ℕ) (h0 : ∀ lo, T 0 lo = lo)
    (hs : ∀ d lo, T (d + 1) lo = T d lo * T d (lo + 2 ^ d)) :
    ∀ d lo r, lo ≤ r → r < lo + 2 ^ d → r ∣ T d lo := by
  intro d
  induction d with
  | zero =>
    intro lo r h1 h2
    have : r = lo := by simp at h2; omega
    subst this
    rw [h0]
  | succ d ih =>
    intro lo r h1 h2
    rw [hs]
    by_cases h : r < lo + 2 ^ d
    · exact Dvd.dvd.mul_right (ih lo r h1 h) _
    · exact Dvd.dvd.mul_left (ih (lo + 2 ^ d) r (by omega) (by rw [pow_succ] at h2; omega)) _

/-- `128!` as a product tree is divisible by every `1 ≤ r ≤ 128`. -/
theorem Q1_dvd : ∀ r, 1 ≤ r → r ≤ 128 → r ∣ @Nat.rec (fun _ => ℕ → ℕ) (fun lo => lo)
    (fun d ih lo => Nat.mul (ih lo) (ih (Nat.add lo (Nat.pow 2 d)))) 7 1 :=
  fun r h1 h2 => tree_dvd (fun d lo => @Nat.rec (fun _ => ℕ → ℕ) (fun lo => lo)
    (fun d ih lo => Nat.mul (ih lo) (ih (Nat.add lo (Nat.pow 2 d)))) d lo)
    (fun _ => rfl) (fun _ _ => rfl) 7 1 r h1 (by norm_num; omega)

/-- `4096!` as a product tree is divisible by every `1 ≤ r ≤ 4096`. -/
theorem Q2_dvd : ∀ r, 1 ≤ r → r ≤ 4096 → r ∣ @Nat.rec (fun _ => ℕ → ℕ) (fun lo => lo)
    (fun d ih lo => Nat.mul (ih lo) (ih (Nat.add lo (Nat.pow 2 d)))) 12 1 :=
  fun r h1 h2 => tree_dvd (fun d lo => @Nat.rec (fun _ => ℕ → ℕ) (fun lo => lo)
    (fun d ih lo => Nat.mul (ih lo) (ih (Nat.add lo (Nat.pow 2 d)))) d lo)
    (fun _ => rfl) (fun _ _ => rfl) 12 1 r h1 (by norm_num; omega)

/-- A number coprime to a multiple of every `r ≤ B` and below `(B + 1) ^ 2` is prime. -/
theorem prime_of_coprime (B Q p : ℕ) (hQ : ∀ r, 1 ≤ r → r ≤ B → r ∣ Q) (h1 : 1 < p)
    (h2 : p < (B + 1) * (B + 1)) (h3 : Nat.gcd p Q = 1) : p.Prime := by
  by_contra hp
  have hq := Nat.minFac_prime (show p ≠ 1 by omega)
  have hdvd := Nat.minFac_dvd p
  have hsq := Nat.minFac_sq_le_self (show 0 < p by omega) hp
  have hle : p.minFac ≤ B := by nlinarith
  have hg := Nat.dvd_gcd hdvd (hQ p.minFac hq.one_lt.le hle)
  rw [h3] at hg
  exact hq.one_lt.ne' (Nat.dvd_one.1 hg)

/-- The two-tier prime certificate. -/
theorem isPrime_cert (Q1 Q2 : ℕ) (hQ1 : ∀ r, 1 ≤ r → r ≤ 128 → r ∣ Q1)
    (hQ2 : ∀ r, 1 ≤ r → r ≤ 4096 → r ∣ Q2) (p : ℕ)
    (h : (Nat.blt 1 p && ((Nat.blt p 16641 && Nat.beq (Nat.gcd p Q1) 1) ||
      (Nat.blt p 16785409 && Nat.beq (Nat.gcd p Q2) 1))) = true) : p.Prime := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := h
  · exact prime_of_coprime 128 Q1 p hQ1 h1 (by norm_num; omega) h3
  · exact prime_of_coprime 4096 Q2 p hQ2 h1 (by norm_num; omega) h3

/-- A search `F fuel k` over `k, k + 1, ...` succeeding on a certified prime refutes `Good n`. -/
theorem findK_sound (P : ℕ → Bool) (hP : ∀ p, P p = true → p.Prime) (n : ℕ)
    (F : ℕ → ℕ → Bool) (h0 : ∀ k, F 0 k = false)
    (hs : ∀ fuel k, F (fuel + 1) k = (Nat.blt (m n k) (2 * n) && (P (m n k) || F fuel (k + 1)))) :
    ∀ fuel k, F fuel k = true → ¬ Good n := by
  intro fuel
  induction fuel with
  | zero => intro k h; rw [h0] at h; exact absurd h Bool.false_ne_true
  | succ fuel ih =>
    intro k h hg
    rw [hs] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
    obtain ⟨hlt, hp | hrest⟩ := h
    · exact hg k hlt (hP _ hp)
    · exact ih (k + 1) hrest hg

/-- The listed terms above `430`. -/
theorem term_sound (n : ℕ)
    (h : (Nat.blt n 5134 && (Nat.beq n 477 || Nat.beq n 525 || Nat.beq n 681 || Nat.beq n 891 ||
      Nat.beq n 1143 || Nat.beq n 1221 || Nat.beq n 1851 || Nat.beq n 1965 || Nat.beq n 2415 ||
      Nat.beq n 5133)) = true) : n ∈ terms := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h.2 with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> subst h <;>
    simp [terms]

/-- Soundness of the per-number check: a listed term, or a certified prime value. -/
theorem check_sound (P : ℕ → Bool) (hP : ∀ p, P p = true → p.Prime) (n : ℕ)
    (h : ((Nat.blt n 5134 && (Nat.beq n 477 || Nat.beq n 525 || Nat.beq n 681 ||
      Nat.beq n 891 || Nat.beq n 1143 || Nat.beq n 1221 || Nat.beq n 1851 || Nat.beq n 1965 ||
      Nat.beq n 2415 || Nat.beq n 5133)) ||
      @Nat.rec (fun _ => ℕ → Bool) (fun _ => false)
        (fun _ ih k => Nat.blt (Nat.add n (Nat.mul (Nat.mul 2 k) (Nat.sub k 1))) (Nat.mul 2 n) &&
          (P (Nat.add n (Nat.mul (Nat.mul 2 k) (Nat.sub k 1))) || ih (Nat.succ k))) n 1) = true)
    (hg : Good n) : n ∈ terms := by
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact term_sound n h
  · exact absurd hg (findK_sound P hP n (fun fuel k => @Nat.rec (fun _ => ℕ → Bool)
      (fun _ => false) (fun _ ih k => Nat.blt (Nat.add n (Nat.mul (Nat.mul 2 k) (Nat.sub k 1)))
        (Nat.mul 2 n) && (P (Nat.add n (Nat.mul (Nat.mul 2 k) (Nat.sub k 1))) || ih (Nat.succ k)))
      fuel k) (fun _ => rfl) (fun _ _ => rfl) n 1 h)

/-- A conjunction `R c` of `C (base + 2 j)` over `j < c` gives each conjunct. -/
theorem range_sound (C : ℕ → Bool) (base : ℕ) (R : ℕ → Bool)
    (hs : ∀ c, R (c + 1) = (C (base + 2 * c) && R c)) :
    ∀ c, R c = true → ∀ j < c, C (base + 2 * j) = true := by
  intro c
  induction c with
  | zero => intro _ j hj; omega
  | succ c ih =>
    intro h j hj
    rw [hs, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact ih h.2 j hj
    · exact h.1

/-- 100 chunks of 5000 odd numbers from `431` cover the odd `430 < n ≤ 10^6`. -/
theorem combine (C : ℕ → Bool) (hC : ∀ n, C n = true → Good n → n ∈ terms)
    (hchunks : ∀ i, i < 100 → @Nat.rec (fun _ => Bool) true
      (fun c ih => C (Nat.add (431 + 10000 * i) (Nat.mul 2 c)) && ih) 5000 = true)
    (n : ℕ) (h1 : 430 < n) (h2 : n ≤ 1000000) (ho : Odd n) (hg : Good n) : n ∈ terms := by
  obtain ⟨j, rfl⟩ := ho
  have hr := range_sound C (431 + 10000 * ((j - 215) / 5000))
    (fun c => @Nat.rec (fun _ => Bool) true
      (fun c ih => C (Nat.add (431 + 10000 * ((j - 215) / 5000)) (Nat.mul 2 c)) && ih) c)
    (fun _ => rfl) 5000 (hchunks ((j - 215) / 5000) (by omega)) ((j - 215) % 5000)
    (Nat.mod_lt _ (by norm_num))
  have e : 431 + 10000 * ((j - 215) / 5000) + 2 * ((j - 215) % 5000) = 2 * j + 1 := by omega
  rw [e] at hr
  exact hC _ hr hg

theorem forall_lt_100 (P : ℕ → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11)
    (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) (h16 : P 16) (h17 : P 17) (h18 : P 18)
    (h19 : P 19) (h20 : P 20) (h21 : P 21) (h22 : P 22) (h23 : P 23) (h24 : P 24) (h25 : P 25)
    (h26 : P 26) (h27 : P 27) (h28 : P 28) (h29 : P 29) (h30 : P 30) (h31 : P 31) (h32 : P 32)
    (h33 : P 33) (h34 : P 34) (h35 : P 35) (h36 : P 36) (h37 : P 37) (h38 : P 38) (h39 : P 39)
    (h40 : P 40) (h41 : P 41) (h42 : P 42) (h43 : P 43) (h44 : P 44) (h45 : P 45) (h46 : P 46)
    (h47 : P 47) (h48 : P 48) (h49 : P 49) (h50 : P 50) (h51 : P 51) (h52 : P 52) (h53 : P 53)
    (h54 : P 54) (h55 : P 55) (h56 : P 56) (h57 : P 57) (h58 : P 58) (h59 : P 59) (h60 : P 60)
    (h61 : P 61) (h62 : P 62) (h63 : P 63) (h64 : P 64) (h65 : P 65) (h66 : P 66) (h67 : P 67)
    (h68 : P 68) (h69 : P 69) (h70 : P 70) (h71 : P 71) (h72 : P 72) (h73 : P 73) (h74 : P 74)
    (h75 : P 75) (h76 : P 76) (h77 : P 77) (h78 : P 78) (h79 : P 79) (h80 : P 80) (h81 : P 81)
    (h82 : P 82) (h83 : P 83) (h84 : P 84) (h85 : P 85) (h86 : P 86) (h87 : P 87) (h88 : P 88)
    (h89 : P 89) (h90 : P 90) (h91 : P 91) (h92 : P 92) (h93 : P 93) (h94 : P 94) (h95 : P 95)
    (h96 : P 96) (h97 : P 97) (h98 : P 98) (h99 : P 99) : ∀ i, i < 100 → P i
  | 0, _ => h0
  | 1, _ => h1
  | 2, _ => h2
  | 3, _ => h3
  | 4, _ => h4
  | 5, _ => h5
  | 6, _ => h6
  | 7, _ => h7
  | 8, _ => h8
  | 9, _ => h9
  | 10, _ => h10
  | 11, _ => h11
  | 12, _ => h12
  | 13, _ => h13
  | 14, _ => h14
  | 15, _ => h15
  | 16, _ => h16
  | 17, _ => h17
  | 18, _ => h18
  | 19, _ => h19
  | 20, _ => h20
  | 21, _ => h21
  | 22, _ => h22
  | 23, _ => h23
  | 24, _ => h24
  | 25, _ => h25
  | 26, _ => h26
  | 27, _ => h27
  | 28, _ => h28
  | 29, _ => h29
  | 30, _ => h30
  | 31, _ => h31
  | 32, _ => h32
  | 33, _ => h33
  | 34, _ => h34
  | 35, _ => h35
  | 36, _ => h36
  | 37, _ => h37
  | 38, _ => h38
  | 39, _ => h39
  | 40, _ => h40
  | 41, _ => h41
  | 42, _ => h42
  | 43, _ => h43
  | 44, _ => h44
  | 45, _ => h45
  | 46, _ => h46
  | 47, _ => h47
  | 48, _ => h48
  | 49, _ => h49
  | 50, _ => h50
  | 51, _ => h51
  | 52, _ => h52
  | 53, _ => h53
  | 54, _ => h54
  | 55, _ => h55
  | 56, _ => h56
  | 57, _ => h57
  | 58, _ => h58
  | 59, _ => h59
  | 60, _ => h60
  | 61, _ => h61
  | 62, _ => h62
  | 63, _ => h63
  | 64, _ => h64
  | 65, _ => h65
  | 66, _ => h66
  | 67, _ => h67
  | 68, _ => h68
  | 69, _ => h69
  | 70, _ => h70
  | 71, _ => h71
  | 72, _ => h72
  | 73, _ => h73
  | 74, _ => h74
  | 75, _ => h75
  | 76, _ => h76
  | 77, _ => h77
  | 78, _ => h78
  | 79, _ => h79
  | 80, _ => h80
  | 81, _ => h81
  | 82, _ => h82
  | 83, _ => h83
  | 84, _ => h84
  | 85, _ => h85
  | 86, _ => h86
  | 87, _ => h87
  | 88, _ => h88
  | 89, _ => h89
  | 90, _ => h90
  | 91, _ => h91
  | 92, _ => h92
  | 93, _ => h93
  | 94, _ => h94
  | 95, _ => h95
  | 96, _ => h96
  | 97, _ => h97
  | 98, _ => h98
  | 99, _ => h99
  | _ + 100, h => absurd h (by omega)

set_option maxHeartbeats 100000000 in
/-- Every odd `430 < n ≤ 10^6` with the defining property is a listed term. -/
theorem finite_range (n : ℕ) (h1 : 430 < n) (h2 : n ≤ 1000000) (ho : Odd n) (hg : Good n) :
    n ∈ terms := by
  refine combine (fun x => (Nat.blt x 5134 && (Nat.beq x 477 || Nat.beq x 525 ||
      Nat.beq x 681 || Nat.beq x 891 || Nat.beq x 1143 || Nat.beq x 1221 || Nat.beq x 1851 ||
      Nat.beq x 1965 || Nat.beq x 2415 || Nat.beq x 5133)) ||
      @Nat.rec (fun _ => ℕ → Bool) (fun _ => false)
        (fun _ ih k => Nat.blt (Nat.add x (Nat.mul (Nat.mul 2 k) (Nat.sub k 1))) (Nat.mul 2 x) &&
          ((fun p => Nat.blt 1 p && ((Nat.blt p 16641 && Nat.beq (Nat.gcd p
              (@Nat.rec (fun _ => ℕ → ℕ) (fun lo => lo)
                (fun d ih lo => Nat.mul (ih lo) (ih (Nat.add lo (Nat.pow 2 d)))) 7 1)) 1) ||
            (Nat.blt p 16785409 && Nat.beq (Nat.gcd p
              (@Nat.rec (fun _ => ℕ → ℕ) (fun lo => lo)
                (fun d ih lo => Nat.mul (ih lo) (ih (Nat.add lo (Nat.pow 2 d)))) 12 1)) 1)))
            (Nat.add x (Nat.mul (Nat.mul 2 k) (Nat.sub k 1))) || ih (Nat.succ k))) x 1)
    (fun n h hg => check_sound _ (isPrime_cert _ _ Q1_dvd Q2_dvd) n h hg)
    (forall_lt_100 _
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    n h1 h2 ho hg
  all_goals decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a099468_R1_H2_R1.H2 := by
  intro h1 h2 n hn ho hg
  by_cases hle : n ≤ 1000000
  · exact finite_range n hn hle ho hg
  · by_cases hle2 : n ≤ 10000000
    · obtain ⟨k, hk, hp⟩ := h1 n (by omega) hle2 ho
      exact absurd hp (hg k hk)
    · obtain ⟨k, hk, hp⟩ := h2 n (by omega) ho
      exact absurd hp (hg k hk)

end OMA.R_oeis_a099468_R1_H2_R1_H2_R1
