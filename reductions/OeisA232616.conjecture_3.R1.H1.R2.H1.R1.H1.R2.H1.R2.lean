import OMAReductions.R_OeisA232616_conjecture_3_R1_H1_R2_H1_R1_H1_R2

-- Reduction OeisA232616.conjecture_3.R1.H1.R2.H1.R1.H1.R2.H1.R2 of step OeisA232616.conjecture_3.R1.H1.R2.H1.R1.H1.R2.H1
-- Credit: @PythonProgrammer77

namespace OMA.R_OeisA232616_conjecture_3_R1_H1_R2_H1_R1_H1_R2_H1_R2

-- Factor splitting, growth comparison and the modular obstruction are adapted from
-- https://github.com/lefttosolve2/open-math-agents/blob/f3eb8e8cffebd21a019d67c068064d5945387ea9/proofs/OeisA232616.conjecture_3.R1.H1.R2.H1.R1.H1.R2.H1.R1.H2.R1.H2.R1.H1.lean
-- The new bound q ≤ 2t handles a = 2. Scaling the growth test bounds b - a
-- in terms of a/n, and a rounded quotient uniquely determines q in either sign.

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


private lemma separated (n : ℕ) (hn : 9 ≤ n) : 2 * (4 * n) ^ 2 < 3 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 3]
    nlinarith [Nat.mul_le_mul_right n hn]

/-- Rounding fixes the smaller coefficient, even when the sign is unknown. -/
private lemma recover {A B p q c : ℕ} (hc : 0 < c) (hpq : p * q = c)
    (hB : 2 * c ^ 2 < B) (h : B * q = A * p + c ∨ A * p = B * q + c) :
    Nat.sqrt ((c * A + B / 2) / B) = q := by
  have hq : q ≤ c := Nat.le_of_dvd hc ⟨p, hpq.symm.trans (mul_comm _ _)⟩
  have he : c * q ≤ c ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left c hq
  have bd : B * (q * q) ≤ c * A + c * q ∧ c * A ≤ B * (q * q) + c * q := by
    have h₁ : A * p * q = c * A := by rw [← hpq]; ring
    have h₂ : B * q * q = B * (q * q) := mul_assoc _ _ _
    rcases h with h | h
    · rw [h, add_mul, h₁] at h₂
      omega
    · rw [h, add_mul, h₂] at h₁
      omega
  have heq : (c * A + B / 2) / B = q * q := by
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm (q * q)]; omega
    · rw [add_mul, one_mul, mul_comm (q * q)]; omega
  rw [heq, Nat.sqrt_eq]

/-- The scaled gap bound sharply reduces the number of candidates at large exponents. -/
private lemma narrow {a b n : ℕ} (ha : 0 < a) (hn : 0 < n)
    (h : b ^ n ≤ 8 * n * a ^ n) (hp : 8 * n * n ^ n < (n + 16) ^ n) :
    b - a ≤ 16 * a / n := by
  apply (Nat.le_div_iff_mul_le hn).mpr
  by_contra! hlarge
  have hcomp : (n + 16) * a ≤ b * n := by
    rw [Nat.sub_mul] at hlarge
    rw [add_mul, mul_comm n a]
    omega
  apply Nat.not_lt_of_le (Nat.pow_le_pow_left hcomp n)
  rw [mul_pow, mul_pow]
  calc
    b ^ n * n ^ n ≤ 8 * n * a ^ n * n ^ n := Nat.mul_le_mul_right _ h
    _ = 8 * n * n ^ n * a ^ n := by ring
    _ < (n + 16) ^ n * a ^ n := Nat.mul_lt_mul_of_pos_right hp (pow_pos ha _)

private lemma remainder_gap {A B p q c u : ℕ} (_hc : 0 < c) (hpq : p * q = c)
    (h : B * q = A * p + c ∨ A * p = B * q + c)
    (hq : q ≤ u)
    (lo : c * u < c * A % B) (hi : c * A % B + c * u < B) : False := by
  have he : c * q ≤ c * u := Nat.mul_le_mul_left c hq
  have hlt : c * q < B := by omega
  rcases h with h | h
  · have eq : c * A + c * q = B * (q * q) := by
      calc
        c * A + c * q = (A * p + c) * q := by rw [← hpq]; ring
        _ = B * (q * q) := by rw [← h, mul_assoc]
    have hm := congrArg (fun k => k % B) eq
    change (c * A + c * q) % B = B * (q * q) % B at hm
    rw [Nat.mul_mod_right, Nat.add_mod, Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt (show c * A % B + c * q < B by omega)] at hm
    omega
  · have eq : c * A = c * q + q * q * B := by
      calc
        c * A = (A * p) * q := by rw [← hpq]; ring
        _ = c * q + q * q * B := by rw [h]; ring
    rw [eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt] at lo
    omega

set_option maxHeartbeats 20000000 in
private theorem sieve : ∀ k : Fin 24,
    let n := (2 * k.val + 3) ^ 2
    8 * n * n ^ n < (n + 16) ^ n ∧
    ∀ i : Fin 238,
    let a := i.val + 2
    ∀ j : Fin (16 * a / n),
    let b := a + 1 + j.val
    let s := 4 * n * a ^ n % b ^ n
    let e := 4 * n * (2 * (2 * k.val + 3))
    e < s ∧ s + e < b ^ n := by
  decide +kernel

private lemma exclude {a b p q n t : ℕ} (hab : a < b) (hx : 1 < a * b)
    (hn : 1 < n) (ho : ¬ 2 ∣ n) (ht : n = t ^ 2) (hpq : p * q = 4 * n)
    (hd : b ^ n * q = a ^ n * p + 4 * n ∨ a ^ n * p = b ^ n * q + 4 * n) :
    3 ≤ t ∧ t % 2 = 1 ∧ b < 2 * a ∧ 0 < q ∧ q ≤ 2 * t ∧
    Nat.sqrt ((4 * n * a ^ n + b ^ n / 2) / b ^ n) = q ∧ 240 ≤ a := by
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
  have hn9 : 9 ≤ n := by rw [ht]; exact Nat.pow_le_pow_left ht3 2
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro he; rw [he, zero_mul] at hx; omega)
  have hq : 0 < q := Nat.pos_of_ne_zero (by intro he; rw [he, mul_zero] at hpq; omega)
  have hp : p ≤ 4 * n := Nat.le_of_dvd (by omega) ⟨q, hpq.symm⟩
  have hbound : b ^ n ≤ 8 * n * a ^ n := by
    calc
      b ^ n ≤ b ^ n * q := Nat.le_mul_of_pos_right _ hq
      _ ≤ a ^ n * p + 4 * n := by omega
      _ ≤ a ^ n * (4 * n) + a ^ n * (4 * n) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.le_mul_of_pos_left _ (pow_pos ha _))
      _ = 8 * n * a ^ n := by ring
  have hb : b < 2 * a := by
    have h2 := growth (d := 1) (e := 9) (by decide) (by decide) n hn9
    rw [one_pow, mul_one, show (1 : ℕ) + 1 = 2 by decide] at h2
    by_contra! hge
    have hle := (Nat.pow_le_pow_left hge n).trans hbound
    rw [mul_pow] at hle
    exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right h2 (pow_pos ha n)) hle
  have ha2 : 2 ≤ a := by omega
  have hB : 2 * (4 * n) ^ 2 < b ^ n :=
    (separated n hn9).trans_le (Nat.pow_le_pow_left (by omega) n)
  have hqp : q ≤ p := by
    by_contra! hl
    have hstep : b ^ n * (p + 1) ≤ b ^ n * q := Nat.mul_le_mul_left _ hl
    have hbase : a ^ n * p ≤ b ^ n * p :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hab.le _)
    have hc : 4 * n ≤ (4 * n) ^ 2 := by
      rw [sq]
      exact Nat.le_mul_of_pos_right _ (by omega)
    rw [mul_add, mul_one] at hstep
    omega
  have hqt : q ≤ 2 * t := by
    have hqq : q ^ 2 ≤ (2 * t) ^ 2 := by
      rw [sq, mul_pow, ← ht, show (2 : ℕ) ^ 2 = 4 by decide, ← hpq]
      exact Nat.mul_le_mul_right q hqp
    by_contra! hlt
    nlinarith only [hqq, hlt]
  refine ⟨ht3, htodd, hb, hq, hqt, recover (by omega) hpq hB hd, ?_⟩
  by_contra! hsmall
  have hlim : n < 2601 := by
    by_contra! hl
    exact too_far ha hab (show a ≤ 239 by omega) hbound (growth (d := 239)
      (e := 2601) (by decide) (by decide +kernel) n hl)
  have ht51 : t < 51 := by
    by_contra! h51
    have hle := Nat.pow_le_pow_left h51 2
    omega
  let k : Fin 24 := ⟨(t - 3) / 2, by omega⟩
  have hs := sieve k
  dsimp only at hs
  rw [show 2 * k.val + 3 = t by dsimp [k]; omega, ← ht] at hs
  have hgap := narrow ha (by omega) hbound hs.1
  let i : Fin 238 := ⟨a - 2, by omega⟩
  have hs' := hs.2 i
  rw [show i.val + 2 = a by dsimp [i]; omega] at hs'
  let j : Fin (16 * a / n) := ⟨b - (a + 1), by omega⟩
  have htest := hs' j
  rw [show a + 1 + j.val = b by dsimp [j]; omega] at htest
  exact remainder_gap (by omega) hpq hd hqt htest.1 htest.2

/-- An unconditional bound, without parity conditions on the base or any residue
filters. Both factors in the complementary splitting must be at least 240. -/
lemma base_lower_bound {x z n t : ℕ} (hx : 1 < x) (hn : 1 < n) (ho : ¬ 2 ∣ n)
    (ht : n = t ^ 2) (hs : ¬ IsSquare x) (he : x ^ n + n = z ^ 2) :
    57840 ≤ x := by
  obtain ⟨a, b, p, q, hab, hlt, hpq, hd⟩ := coefficients (by omega) ht hs he
  obtain ⟨_, _, _, _, _, _, ha⟩ := exclude hlt (hab.symm ▸ hx) hn ho ht hpq hd
  have h := Nat.mul_le_mul ha (show 241 ≤ b by omega)
  omega

def H1 : Prop :=
  ∀ a b t : ℕ, 240 ≤ a → a < b → b < 2 * a → 3 ≤ t → t % 2 = 1 →
    let n := t ^ 2
    let x := a * b
    let q := Nat.sqrt ((4 * n * a ^ n + b ^ n / 2) / b ^ n)
    0 < q → q ≤ 2 * t → q ∣ 4 * n →
    Even x → ¬ IsSquare x → (x + n) % 3 = 0 →
    ((x + n) % 5 = 0 ∨ (x + n) % 5 = 1 ∨ (x + n) % 5 = 4) →
    (¬ ∃ u : ℕ, x = 2 ^ u) → (x.Coprime t → n ^ 2 < 16 * x) →
    (¬ 3 ∣ x → (x ^ (n % 18) + n) % 27 = 0 ∨ (x ^ (n % 18) + n) % 27 = 9) →
    b ^ n * q ≠ a ^ n * (4 * n / q) + 4 * n

def H2 : Prop :=
  ∀ a b t : ℕ, 240 ≤ a → a < b → b < 2 * a → 3 ≤ t → t % 2 = 1 →
    let n := t ^ 2
    let x := a * b
    let q := Nat.sqrt ((4 * n * a ^ n + b ^ n / 2) / b ^ n)
    0 < q → q ≤ 2 * t → q ∣ 4 * n →
    Even x → ¬ IsSquare x → (x + n) % 3 = 0 →
    ((x + n) % 5 = 0 ∨ (x + n) % 5 = 1 ∨ (x + n) % 5 = 4) →
    (¬ ∃ u : ℕ, x = 2 ^ u) → (x.Coprime t → n ^ 2 < 16 * x) →
    (¬ 3 ∣ x → (x ^ (n % 18) + n) % 27 = 0 ∨ (x ^ (n % 18) + n) % 27 = 9) →
    a ^ n * (4 * n / q) ≠ b ^ n * q + 4 * n

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_3_R1_H1_R2_H1_R1_H1_R2.H1 := by
  intro h₁ h₂ x z n t hx _ hn ho hev _ hs h3 h5 ht hpow hsize h27 he
  obtain ⟨a, b, p, q, hab, hlt, hpq, hd⟩ := coefficients (by omega) ht hs he
  obtain ⟨ht3, htodd, hb, hq, hqt, hr, ha⟩ :=
    exclude hlt (hab.symm ▸ hx) hn ho ht hpq hd
  have hdvd : q ∣ 4 * n := ⟨p, hpq.symm.trans (mul_comm _ _)⟩
  have hdiv : 4 * n / q = p := by rw [← hpq, Nat.mul_div_cancel _ hq]
  rcases hd with h | h
  · have hne := h₁ a b t ha hlt hb ht3 htodd
    dsimp only at hne
    rw [← ht, hab, hr, hdiv] at hne
    exact hne hq hqt hdvd hev hs h3 h5 hpow hsize h27 h
  · have hne := h₂ a b t ha hlt hb ht3 htodd
    dsimp only at hne
    rw [← ht, hab, hr, hdiv] at hne
    exact hne hq hqt hdvd hev hs h3 h5 hpow hsize h27 h

end OMA.R_OeisA232616_conjecture_3_R1_H1_R2_H1_R1_H1_R2_H1_R2
