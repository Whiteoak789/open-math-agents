import OMAReductions.R_OeisA232616_conjecture_3_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1

-- Step OeisA232616.conjecture_3.R1.H1.R2.H1.R1.H1.R2.H1.R1.H1.R1.H1: hypothesis H1 of reduction OeisA232616.conjecture_3.R1.H1.R2.H1.R1.H1.R2.H1.R1.H1.R1
-- Credit: @PythonProgrammer77
-- H1 := ∀ x z n t : ℕ, x ≤ 150 → 1 < x → 1 < z → 1 < n → ¬ 2 ∣ n → Even x → n % 8 = 1 →     ¬ IsSquare x → (x + n) % 3 = 0 →     ((x + n) % 5 = 0 ∨ (x + n) % 5 = 1 ∨ (x + n) % 5 = 4) →     n = t ^ 2 → (¬ ∃ a : ℕ, x = 2 ^ a) → (x.Coprime t → n ^ 2 < 16 * x) →     (¬ 3 ∣ x → (x ^ (n % 18) + n) % 27 = 0 ∨ (x ^ (n % 18) + n) % 27 = 9) →     x ^ n + n ≠ z ^ 2

-- Adapted from the splitting argument of my reduction
-- https://github.com/lefttosolve2/open-math-agents/pull/441773
-- The earlier complementary-factor method is from
-- https://github.com/lefttosolve2/open-math-agents/blob/f3eb8e8cffebd21a019d67c068064d5945387ea9/proofs/OeisA232616.conjecture_3.R1.H1.R2.H1.R1.H1.R2.H1.R1.H2.R1.H2.R1.H1.lean
private lemma complementary {A B g C D : ℕ} (hB : 0 < B) (hg : g ∣ B)
    (hp : A * B = C * D) (hd : B / g ∣ D) : C ∣ g * A := by
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, Nat.eq_of_mul_eq_mul_left hB ?_⟩
  calc
    B * (g * A) = (A * B) * g := by ring
    _ = C * (B / g * k) * g := by rw [hp, hk]
    _ = g * (B / g) * (C * k) := by ring
    _ = B * (C * k) := by rw [Nat.mul_div_cancel' hg]

private lemma split_pair {A B x n : ℕ} (ha : 0 < A) (hb : 0 < B)
    (hp : A * B = x ^ n) :
    ∃ a b : ℕ, a * b = x ∧ a ^ n ∣ (B - A) * A ∧ b ^ n ∣ (B - A) * B := by
  let g := A.gcd B
  have hg : 0 < g := Nat.gcd_pos_of_pos_left B ha
  have ga : g ∣ A := Nat.gcd_dvd_left _ _
  have gb : g ∣ B := Nat.gcd_dvd_right _ _
  have gd : g ∣ B - A := Nat.dvd_sub gb ga
  let a := (A / g).gcd x
  let b := x / a
  have he : a * b = x := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hp' : A * B = a ^ n * b ^ n := by rw [← mul_pow, he, hp]
  have hau : A / g ∣ x ^ n := hp ▸ dvd_mul_of_dvd_left (Nat.div_dvd_of_dvd ga) B
  have hbv : B / g ∣ x ^ n := hp ▸ dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd gb) A
  have hua : A / g ∣ a ^ n := by
    have h : gcd (A / g) (x ^ n) ∣ gcd (A / g) x ^ n := gcd_pow_right_dvd_pow_gcd
    rw [gcd_eq_nat_gcd, gcd_eq_nat_gcd, Nat.gcd_eq_left_iff_dvd.mpr hau] at h
    exact h
  have hvb : B / g ∣ b ^ n := by
    have huv : (A / g).Coprime (B / g) := Nat.coprime_div_gcd_div_gcd hg
    have hva : (B / g).Coprime a := huv.symm.coprime_dvd_right (Nat.gcd_dvd_left _ _)
    apply (hva.pow_right n).dvd_of_dvd_mul_left
    rw [← mul_pow, he]
    exact hbv
  refine ⟨a, b, he, (complementary hb gb hp' hvb).trans (Nat.mul_dvd_mul gd (dvd_refl _)), ?_⟩
  have hp'' : B * A = b ^ n * a ^ n := by rw [mul_comm B, hp', mul_comm]
  exact (complementary ha ga hp'' hua).trans (Nat.mul_dvd_mul gd (dvd_refl _))

/-- The two coefficients are complementary divisors of the square of the gap. -/
private lemma coefficients {x z n t : ℕ} (hx : 0 < x) (ht : n = t ^ 2)
    (hs : ¬ IsSquare x) (he : x ^ n + n = z ^ 2) :
    ∃ a b p q : ℕ, a * b = x ∧ a < b ∧ p * q = 4 * n ∧
      (b ^ n * q = a ^ n * p + 4 * n ∨ a ^ n * p = b ^ n * q + 4 * n) := by
  have hxp : 0 < x ^ n := pow_pos hx _
  have htz : t < z := by
    by_contra! hn
    have := Nat.pow_le_pow_left hn 2
    omega
  let A := z - t
  let B := z + t
  have hA : 0 < A := by dsimp [A]; omega
  have hB : 0 < B := by dsimp [B]; omega
  have hgap : B - A = 2 * t := by dsimp [A, B]; omega
  have hsum : A + t = z := by dsimp [A]; omega
  have hBA : B = A + 2 * t := by dsimp [A, B]; omega
  have hp : A * B = x ^ n := by
    rw [hBA]
    rw [← hsum] at he
    nlinarith only [he, ht]
  obtain ⟨a, b, hab, ⟨p, hpA⟩, ⟨q, hqB⟩⟩ := split_pair hA hB hp
  rw [hgap] at hpA hqB
  have hd : b ^ n * q = a ^ n * p + 4 * n := by
    rw [← hqB, ← hpA, hBA, ht]
    ring
  have hprod : p * q = 4 * n := by
    apply Nat.eq_of_mul_eq_mul_left hxp
    calc
      x ^ n * (p * q) = a ^ n * p * (b ^ n * q) := by rw [← hab, mul_pow]; ring
      _ = A * B * (4 * n) := by rw [← hpA, ← hqB, ht]; ring
      _ = x ^ n * (4 * n) := by rw [hp]
  rcases lt_trichotomy a b with h | h | h
  · exact ⟨a, b, p, q, hab, h, hprod, Or.inl hd⟩
  · exact (hs ⟨a, by rw [← hab, h]⟩).elim
  · exact ⟨b, a, q, p, (mul_comm _ _).trans hab, h, (mul_comm _ _).trans hprod, Or.inr hd⟩

private lemma growth {d e : ℕ} (hde : d ≤ e)
    (h0 : 8 * e * d ^ e < (d + 1) ^ e) (n : ℕ) (hn : e ≤ n) :
    8 * n * d ^ n < (d + 1) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => exact h0
  | succ n hn ih =>
    rw [pow_succ, pow_succ]
    calc
      8 * (n + 1) * (d ^ n * d) = 8 * ((n + 1) * d) * d ^ n := by ring
      _ ≤ 8 * (n * (d + 1)) * d ^ n := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_left
        nlinarith
      _ = 8 * n * d ^ n * (d + 1) := by ring
      _ < (d + 1) ^ n * (d + 1) := Nat.mul_lt_mul_of_pos_right ih (by omega)

private lemma too_far {a b n d : ℕ} (ha : 0 < a) (hab : a < b) (had : a ≤ d)
    (h : b ^ n ≤ 8 * n * a ^ n) (hpow : 8 * n * d ^ n < (d + 1) ^ n) : False := by
  have hcomp : (d + 1) * a ≤ b * d := by nlinarith
  have hpos : 0 < a ^ n := pow_pos ha _
  apply (Nat.not_lt_of_le (Nat.pow_le_pow_left hcomp n))
  rw [mul_pow, mul_pow]
  calc
    b ^ n * d ^ n ≤ 8 * n * a ^ n * d ^ n := Nat.mul_le_mul_right _ h
    _ = 8 * n * d ^ n * a ^ n := by ring
    _ < (d + 1) ^ n * a ^ n := Nat.mul_lt_mul_of_pos_right hpow hpos


private theorem small_exponents : ∀ i : Fin 149, ∀ j : Fin 3,
    let x := i.val + 2
    let n := (2 * j.val + 3) ^ 2
    Nat.sqrt (x ^ n + n) ^ 2 ≠ x ^ n + n := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA232616_conjecture_3_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro x z n t bound hx _ hn ho _ _ hs _ _ ht _ _ _ heq
  obtain ⟨a, b, p, q, prod, hab, hpq, hd⟩ := coefficients (by omega) ht hs heq
  have hsmall : a ≤ 11 := by
    by_contra! large
    have := Nat.mul_le_mul (show 12 ≤ a by omega) (show 13 ≤ b by omega)
    omega
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro h; rw [h, zero_mul] at prod; omega)
  have hq : 0 < q := Nat.pos_of_ne_zero (by intro he; rw [he, mul_zero] at hpq; omega)
  have hp : p ≤ 4 * n := Nat.le_of_dvd (by omega) ⟨q, hpq.symm⟩
  have hbound : b ^ n ≤ 8 * n * a ^ n := by
    calc
      b ^ n ≤ b ^ n * q := Nat.le_mul_of_pos_right _ hq
      _ ≤ a ^ n * p + 4 * n := by omega
      _ ≤ a ^ n * (4 * n) + a ^ n * (4 * n) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.le_mul_of_pos_left _ (pow_pos ha _))
      _ = 8 * n * a ^ n := by ring
  have limit : t < 9 := by
    by_contra! ht9
    have h81 : 81 ≤ n := by rw [ht]; exact Nat.pow_le_pow_left ht9 2
    exact too_far ha hab hsmall hbound
      (growth (d := 11) (e := 81) (by decide) (by decide +kernel) n h81)
  have htodd : t % 2 = 1 := by
    by_contra! he
    have h2 : 2 ∣ t := Nat.dvd_of_mod_eq_zero (by omega)
    apply ho
    rw [ht, sq]
    exact dvd_mul_of_dvd_left h2 t
  have ht3 : 3 ≤ t := by
    by_contra! hh
    have he := Nat.pow_le_pow_left (show t ≤ 1 by omega) 2
    omega
  let i : Fin 149 := ⟨x - 2, by omega⟩
  let j : Fin 3 := ⟨(t - 3) / 2, by omega⟩
  have check := small_exponents i j
  dsimp only at check
  rw [show i.val + 2 = x by dsimp [i]; omega,
    show 2 * j.val + 3 = t by dsimp [j]; omega, ← ht, heq, Nat.sqrt_eq'] at check
  exact check rfl
