import OMAReductions.R_mo_412500_R2
-- Step mo-412500.R2.H2: combines the child proofs already on main through reduction mo-412500.R2.H2.R1.
-- Sources: proofs/mo-412500.R2.H2.R1.H1.lean, proofs/mo-412500.R2.H2.R1.H2.lean

-- From reductions/mo-412500.R2.H2.R1.lean
/-!
# Residue obstructions for the repunit square

Source: https://mathoverflow.net/questions/412500

Step `mo-412500.R2.H2` asks that `(p^r - 1)/(p - 1)` and `(p^r + 1)/2` are not both squares. The
first number is `1 + p + ⋯ + p^(r-1)`. If `p ≡ 1 (mod M)` then it is `≡ r (mod M)`. So it is not
a square when `r` is a non-residue modulo `M`. This applies to `M = 8` (always, as `p ≡ 1 (mod 8)`)
when `r ≡ 5 (mod 8)`, and to `M = 3, 5, 7` when `p ≡ 1 (mod M)` and `r` is a non-residue modulo
`M`. These cases are settled here (`H1`, theorem `residues`). The remaining cases stay open as
`H2`.
-/

namespace OMA.R_mo_412500_R2_H2_R1

private lemma gs {M p : ℕ} (hp : p % M = 1) (r : ℕ) :
    (∑ i ∈ Finset.range r, p ^ i) % M = r % M := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp, one_pow]
    exact (Nat.add_mod k 1 M).symm

private lemma sq_mod {M a r : ℕ} (hM : 0 < M) (h : (a * a) % M = r % M)
    (hbad : ∀ x < M, x * x % M ≠ r % M) : False :=
  hbad (a % M) (Nat.mod_lt _ hM) (by rw [← Nat.mul_mod]; exact h)

/-- The residue obstructions modulo `8`, `3`, `5` and `7`. -/
def H1 : Prop :=
  ∀ (p r : ℕ), Nat.Prime p → p % 8 = 1 → r % 4 = 1 →
    17 ≤ r → ¬ (3 ∣ r) → ¬ (5 ∣ r) → ¬ (7 ∣ r) → ¬ (11 ∣ r) → ¬ (13 ∣ r) →
    (r % 8 = 5 ∨ (p % 3 = 1 ∧ r % 3 = 2) ∨ (p % 5 = 1 ∧ (r % 5 = 2 ∨ r % 5 = 3)) ∨
      (p % 7 = 1 ∧ (r % 7 = 3 ∨ r % 7 = 5 ∨ r % 7 = 6))) →
    ¬ (IsSquare ((p ^ r - 1) / (p - 1)) ∧ IsSquare ((p ^ r + 1) / 2))

/-- The cases without these obstructions. -/
def H2 : Prop :=
  ∀ (p r : ℕ), Nat.Prime p → p % 8 = 1 → r % 4 = 1 →
    17 ≤ r → ¬ (3 ∣ r) → ¬ (5 ∣ r) → ¬ (7 ∣ r) → ¬ (11 ∣ r) → ¬ (13 ∣ r) →
    ¬ (r % 8 = 5 ∨ (p % 3 = 1 ∧ r % 3 = 2) ∨ (p % 5 = 1 ∧ (r % 5 = 2 ∨ r % 5 = 3)) ∨
      (p % 7 = 1 ∧ (r % 7 = 3 ∨ r % 7 = 5 ∨ r % 7 = 6))) →
    ¬ (IsSquare ((p ^ r - 1) / (p - 1)) ∧ IsSquare ((p ^ r + 1) / 2))

theorem residues : H1 := by
  intro p r hp hp8 _ _ _ _ _ _ _ hc ⟨⟨a, ha⟩, _⟩
  rw [← Nat.geomSum_eq hp.two_le] at ha
  have key : ∀ {M : ℕ}, p % M = 1 → (a * a) % M = r % M := fun hpM => by rw [← ha, gs hpM]
  rcases hc with h | ⟨h1, h⟩ | ⟨h1, h | h⟩ | ⟨h1, h | h | h⟩
  · exact sq_mod (by norm_num) (key hp8)
      (fun x hx => by rw [h]; exact (by decide : ∀ x < 8, x * x % 8 ≠ 5) x hx)
  · exact sq_mod (by norm_num) (key h1)
      (fun x hx => by rw [h]; exact (by decide : ∀ x < 3, x * x % 3 ≠ 2) x hx)
  · exact sq_mod (by norm_num) (key h1)
      (fun x hx => by rw [h]; exact (by decide : ∀ x < 5, x * x % 5 ≠ 2) x hx)
  · exact sq_mod (by norm_num) (key h1)
      (fun x hx => by rw [h]; exact (by decide : ∀ x < 5, x * x % 5 ≠ 3) x hx)
  · exact sq_mod (by norm_num) (key h1)
      (fun x hx => by rw [h]; exact (by decide : ∀ x < 7, x * x % 7 ≠ 3) x hx)
  · exact sq_mod (by norm_num) (key h1)
      (fun x hx => by rw [h]; exact (by decide : ∀ x < 7, x * x % 7 ≠ 5) x hx)
  · exact sq_mod (by norm_num) (key h1)
      (fun x hx => by rw [h]; exact (by decide : ∀ x < 7, x * x % 7 ≠ 6) x hx)

theorem rollup_reduce : H1 → H2 → OMA.R_mo_412500_R2.H2 := by
  intro h1 h2 p r hp hp8 hr4 hr17 h3 h5 h7 h11 h13
  by_cases h : r % 8 = 5 ∨ (p % 3 = 1 ∧ r % 3 = 2) ∨ (p % 5 = 1 ∧ (r % 5 = 2 ∨ r % 5 = 3)) ∨
      (p % 7 = 1 ∧ (r % 7 = 3 ∨ r % 7 = 5 ∨ r % 7 = 6))
  · exact h1 p r hp hp8 hr4 hr17 h3 h5 h7 h11 h13 h
  · exact h2 p r hp hp8 hr4 hr17 h3 h5 h7 h11 h13 h

end OMA.R_mo_412500_R2_H2_R1

-- From proofs/mo-412500.R2.H2.R1.H1.lean
section RollupPart1
-- Step mo-412500.R2.H2.R1.H1: direct alias of OMA.R_mo_412500_R2_H2_R1.residues
-- Credit: @xterLeVrai

private theorem rollup_child_1 : OMA.R_mo_412500_R2_H2_R1.H1 := OMA.R_mo_412500_R2_H2_R1.residues
end RollupPart1

-- From proofs/mo-412500.R2.H2.R1.H2.lean
section RollupPart2
/-!
# The odd repunit for a prime base

A square repunit would give a positive solution of the equation
`P x² - (P - 1) y² = 1` with `x` a positive power of `P`. Descent puts
`x` in a second-order recurrence. Its expansion modulo `P²` and an
addition identity then give a divisor larger than `P` but indivisible by `P²`.
-/

-- Credit: @Qwert-ly

namespace OMA.Repunit412500

private def orbit (P : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | n + 1 =>
    let z := orbit P n
    ((2 * P - 1) * z.1 + 2 * (P - 1) * z.2,
     2 * P * z.1 + (2 * P - 1) * z.2)

private def X (P : ℤ) (n : ℕ) : ℤ := (orbit P n).1

private def Y (P : ℤ) (n : ℕ) : ℤ := (orbit P n).2

private lemma x_zero (P : ℤ) : X P 0 = 1 := rfl

private lemma y_zero (P : ℤ) : Y P 0 = 1 := rfl

private lemma x_next (P : ℤ) (n : ℕ) :
    X P (n + 1) = (2 * P - 1) * X P n + 2 * (P - 1) * Y P n := rfl

private lemma y_next (P : ℤ) (n : ℕ) :
    Y P (n + 1) = 2 * P * X P n + (2 * P - 1) * Y P n := rfl

private lemma x_one (P : ℤ) : X P 1 = 4 * P - 3 := by
  rw [x_next P 0, x_zero, y_zero]
  ring

private lemma x_rec (P : ℤ) (n : ℕ) :
    X P (n + 2) = (4 * P - 2) * X P (n + 1) - X P n := by
  rw [x_next P (n + 1), x_next P n, y_next P n]
  ring

private lemma orbit_pos {P : ℤ} (hp : 5 ≤ P) (n : ℕ) :
    0 < X P n ∧ 0 < Y P n := by
  have ha : 0 < 2 * P - 1 := by omega
  have hb : 0 < P - 1 := by omega
  have hc : 0 < P := by omega
  induction n with
  | zero => simp [x_zero, y_zero]
  | succ n ih =>
    obtain ⟨hx, hy⟩ := ih
    rw [x_next, y_next]
    exact ⟨add_pos (mul_pos ha hx) (mul_pos (mul_pos (by norm_num) hb) hy),
      add_pos (mul_pos (mul_pos (by norm_num) hc) hx) (mul_pos ha hy)⟩

private lemma x_increasing {P : ℤ} (hp : 5 ≤ P) : StrictMono (X P) := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨hx, hy⟩ := orbit_pos hp n
  have h := mul_pos (show 0 < P - 1 by omega) (add_pos hx hy)
  rw [x_next]
  linarith only [h]

-- Multiplying by x + y gives small expressions for both inverse coordinates.
private lemma descend {P x y : ℤ} (hp : 5 ≤ P) (hx : 1 < x) (hy : 0 ≤ y)
    (he : P * x ^ 2 - (P - 1) * y ^ 2 = 1) :
    ∃ u v : ℤ, 0 < u ∧ u < x ∧ 0 ≤ v ∧ P * u ^ 2 - (P - 1) * v ^ 2 = 1 ∧
      (2 * P - 1) * u + 2 * (P - 1) * v = x ∧
      2 * P * u + (2 * P - 1) * v = y := by
  have hsum : 0 < x + y := by omega
  have hp1 : 0 < P - 1 := by omega
  have hgap : 0 < y - x := by
    have hid : (y - x) * ((P - 1) * (x + y)) = (x - 1) * (x + 1) := by
      linear_combination -he
    refine pos_of_mul_pos_left ?_ (mul_pos hp1 hsum).le
    rw [hid]
    exact mul_pos (by omega) (by omega)
  let u := (2 * P - 1) * x - 2 * (P - 1) * y
  let v := (2 * P - 1) * y - 2 * P * x
  refine ⟨u, v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hid : u * (x + y) = x * (y - x) + 2 := by
      dsimp only [u]
      linear_combination 2 * he
    refine pos_of_mul_pos_left ?_ hsum.le
    rw [hid]
    exact add_pos (mul_pos (by omega) hgap) (by norm_num)
  · have hid : x - u = 2 * (P - 1) * (y - x) := by
      dsimp only [u]
      ring
    apply sub_pos.mp
    rw [hid]
    exact mul_pos (mul_pos (by norm_num) hp1) hgap
  · have hid : v * (x + y) = y * (y - x) - 2 := by
      dsimp only [v]
      linear_combination -2 * he
    have hle := mul_le_mul_of_nonneg_left (show 1 ≤ y - x by omega) hy
    apply le_of_lt
    refine pos_of_mul_pos_left ?_ hsum.le
    rw [hid]
    linarith only [hle, show 3 ≤ y by omega]
  · dsimp only [u, v]
    linear_combination he
  · dsimp only [u, v]
    ring
  · dsimp only [u, v]
    ring

private lemma represent {P : ℤ} (hp : 5 ≤ P) (b : ℕ) :
    ∀ x y : ℤ, 0 < x → x ≤ (b : ℤ) → 0 ≤ y →
      P * x ^ 2 - (P - 1) * y ^ 2 = 1 → ∃ n, X P n = x ∧ Y P n = y := by
  induction b with
  | zero =>
    intro x y hx hb _ _
    omega
  | succ b ih =>
    intro x y hx hb hy he
    by_cases h : x = 1
    · subst x
      have hz : (P - 1) * ((y - 1) * (y + 1)) = 0 := by
        linear_combination -he
      have hz' := (mul_eq_zero.mp hz).resolve_left (by omega)
      have hy1 : y = 1 := by
        rcases mul_eq_zero.mp hz' with h1 | h1 <;> omega
      exact ⟨0, x_zero P, (y_zero P).trans hy1.symm⟩
    obtain ⟨u, v, hu, hux, hv, huv, h₁, h₂⟩ := descend hp (by omega : 1 < x) hy he
    obtain ⟨n, hn, hn'⟩ := ih u v hu (by omega) hv huv
    refine ⟨n + 1, ?_, ?_⟩
    · rw [x_next, hn, hn', h₁]
    · rw [y_next, hn, hn', h₂]

-- The sum at two indices spaced 2h + 1 apart has X h as a factor.
private lemma addition (P : ℤ) (h i : ℕ) :
    X P (i + (2 * h + 1)) + X P i =
      X P h * (X P (i + h + 1) + X P (i + h)) := by
  induction h using Nat.twoStepInduction generalizing i with
  | zero => simp [x_zero]
  | one =>
    change X P (i + 3) + X P i = X P 1 * (X P (i + 2) + X P (i + 1))
    rw [x_one P, x_rec P (i + 1), x_rec P i]
    ring
  | more h ih₀ ih₁ =>
    have ha := ih₁ (i + 1)
    have hb := ih₀ (i + 2)
    rw [show i + 1 + (2 * (h + 1) + 1) = i + (2 * h + 3) + 1 by omega,
        show i + 1 + (h + 1) = i + (h + 2) by omega] at ha
    rw [show i + 2 + (2 * h + 1) = i + (2 * h + 3) by omega,
        show i + 2 + h = i + (h + 2) by omega] at hb
    calc
      _ = (4 * P - 2) * (X P (i + (2 * h + 3) + 1) + X P (i + 1)) -
          (X P (i + (2 * h + 3)) + X P (i + 2)) := by
        rw [show i + (2 * (h + 2) + 1) = i + (2 * h + 3) + 2 by omega,
            x_rec P (i + (2 * h + 3)), x_rec P i]
        ring
      _ = _ := by
        rw [ha, hb, x_rec P h]
        ring

private lemma factor (P : ℤ) (h k : ℕ) :
    X P h ∣ X P (h + k * (2 * h + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let i := h + k * (2 * h + 1)
    have hs : X P h ∣ X P (i + (2 * h + 1)) + X P i :=
      ⟨_, addition P h i⟩
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact (dvd_add_left ih).mp hs

-- After changing signs the characteristic polynomial reduces to (T - 1)² modulo P.
private def scaled (P : ℤ) (n : ℕ) := 3 * (-1 : ℤ) ^ n * X P n

private def approxTerm (P : ℤ) (n : ℕ) :=
  (2 * (n : ℤ) + 1) * (3 - 2 * P * (n : ℤ) * ((n : ℤ) + 1))

private lemma scaled_rec (P : ℤ) (n : ℕ) :
    scaled P (n + 2) = (2 - 4 * P) * scaled P (n + 1) - scaled P n := by
  unfold scaled
  rw [x_rec P n, pow_succ (-1 : ℤ) (n + 1), pow_succ (-1 : ℤ) n]
  ring

private lemma approx_rec (P : ℤ) (n : ℕ) :
    (2 - 4 * P) * approxTerm P (n + 1) - approxTerm P n =
      approxTerm P (n + 2) +
        P ^ 2 * (8 * (2 * (n : ℤ) + 3) * ((n : ℤ) + 1) * ((n : ℤ) + 2)) := by
  unfold approxTerm
  push_cast
  ring

private lemma expansion (P : ℤ) (n : ℕ) :
    ∃ t : ℤ, scaled P n = approxTerm P n + P ^ 2 * t := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨0, ?_⟩
    norm_num [scaled, approxTerm, x_zero]
  | one =>
    refine ⟨0, ?_⟩
    unfold scaled approxTerm
    rw [x_one]
    push_cast
    ring
  | more n ih₀ ih₁ =>
    obtain ⟨u, hu⟩ := ih₀
    obtain ⟨v, hv⟩ := ih₁
    refine ⟨(2 - 4 * P) * v - u +
      8 * (2 * (n : ℤ) + 3) * ((n : ℤ) + 1) * ((n : ℤ) + 2), ?_⟩
    rw [scaled_rec, hv, hu]
    linear_combination approx_rec P n

private lemma index_dvd {P d : ℤ} {n : ℕ} (hx : d ∣ X P n)
    (hp : d ∣ P ^ 2) (hi : d ∣ P * (2 * (n : ℤ) + 1)) :
    d ∣ (2 * (n : ℤ) + 1) * 3 := by
  obtain ⟨t, ht⟩ := expansion P n
  have hid : (2 * (n : ℤ) + 1) * 3 =
      scaled P n + P * (2 * (n : ℤ) + 1) * (2 * (n : ℤ) * ((n : ℤ) + 1)) -
        P ^ 2 * t := by
    rw [ht]
    unfold approxTerm
    ring
  have hs : d ∣ scaled P n := dvd_mul_of_dvd_right hx (3 * (-1 : ℤ) ^ n)
  rw [hid]
  exact dvd_sub (dvd_add hs (dvd_mul_of_dvd_left hi _)) (dvd_mul_of_dvd_left hp _)

private lemma large_divisor {p m : ℕ} {z : ℤ} (hp : Nat.Prime p)
    (hlt : (p : ℤ) < z) (hd : z ∣ (p : ℤ) ^ m) : (p : ℤ) ^ 2 ∣ z := by
  have hz : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
  have hd' : z.toNat ∣ p ^ m := by
    apply Int.natCast_dvd_natCast.mp
    rw [hz, Nat.cast_pow]
    exact hd
  obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow hp).mp hd'
  have hgt : p < z.toNat := by omega
  rw [he] at hgt
  have he2 : 2 ≤ e := by
    by_contra h
    have hcases : e = 0 ∨ e = 1 := by omega
    rcases hcases with rfl | rfl
    · rw [pow_zero] at hgt
      have := hp.two_le
      omega
    · rw [pow_one] at hgt
      omega
  rw [← hz, he, Nat.cast_pow]
  exact pow_dvd_pow _ he2

private lemma no_power {p s m : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hodd : Odd p) (hm : 0 < m) (hs : X p s = (p : ℤ) ^ m) : False := by
  have hp3 : ¬ p ∣ 3 := fun hd => by
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  have hx : (p : ℤ) ∣ X p s := by
    rw [hs]
    exact dvd_pow_self _ hm.ne'
  have hidx : p ∣ (2 * s + 1) * 3 := by
    have ht := index_dvd hx (dvd_pow_self _ (by decide : 2 ≠ 0)) (dvd_mul_right _ _)
    exact_mod_cast ht
  obtain ⟨q, hq⟩ := (hp.dvd_mul.mp hidx).resolve_right hp3
  have hpq : Odd (p * q) := by
    rw [← hq]
    exact ⟨s, rfl⟩
  obtain ⟨k, hk⟩ := (Nat.odd_mul.mp hpq).2
  obtain ⟨h, hh⟩ := hodd
  have hs' : s = h + k * (2 * h + 1) := by
    rw [hk, hh] at hq
    have hid : (2 * h + 1) * (2 * k + 1) = 2 * (h + k * (2 * h + 1)) + 1 := by ring
    rw [hid] at hq
    omega
  have hd : X p h ∣ (p : ℤ) ^ m := by
    rw [← hs, hs']
    exact factor _ _ _
  have hlt : (p : ℤ) < X p h := by
    have hmono := x_increasing (by omega : (5 : ℤ) ≤ p)
    refine lt_of_lt_of_le ?_ (hmono.monotone (show 1 ≤ h by omega))
    rw [x_one]
    omega
  have hd2 := large_divisor hp hlt hd
  have hh' : 2 * (h : ℤ) + 1 = (p : ℤ) := by omega
  have hmul : (p : ℤ) ^ 2 ∣ (p : ℤ) * (2 * (h : ℤ) + 1) := by
    exact ⟨1, by rw [hh']; ring⟩
  have hbad := index_dvd hd2 (dvd_refl _) hmul
  rw [hh', sq] at hbad
  have hthree : (p : ℤ) ∣ 3 :=
    (mul_dvd_mul_iff_left (by omega : (p : ℤ) ≠ 0)).mp hbad
  apply hp3
  exact_mod_cast hthree

private lemma repunit {p r : ℕ} (hp : Nat.Prime p) (hp8 : p % 8 = 1)
    (hr4 : r % 4 = 1) (hr : 17 ≤ r) : ¬ IsSquare ((p ^ r - 1) / (p - 1)) := by
  rintro ⟨y, hy⟩
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  let m := r / 2
  have hm : 0 < m := by dsimp only [m]; omega
  have hrm : r = m * 2 + 1 := by dsimp only [m]; omega
  rw [← Nat.geomSum_eq hp.two_le] at hy
  have hsum : (∑ i ∈ Finset.range r, (p : ℤ) ^ i) = (y : ℤ) * y := by
    simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_mul] using
      congrArg (fun z : ℕ => (z : ℤ)) hy
  have hg := mul_geom_sum (p : ℤ) r
  rw [hsum, hrm, pow_succ, pow_mul] at hg
  have he : (p : ℤ) * ((p : ℤ) ^ m) ^ 2 - ((p : ℤ) - 1) * (y : ℤ) ^ 2 = 1 := by
    linear_combination -hg
  have hx : 0 < (p : ℤ) ^ m := pow_pos (by omega) _
  obtain ⟨s, hs, _⟩ := represent (by omega : (5 : ℤ) ≤ p) ((p : ℤ) ^ m).toNat
    ((p : ℤ) ^ m) y hx (by omega) (by omega) he
  exact no_power hp hp5 (Nat.odd_iff.mpr (by omega)) hm hs

end OMA.Repunit412500

private theorem rollup_child_2 : OMA.R_mo_412500_R2_H2_R1.H2 := by
  intro p r hp hp8 hr4 hr _ _ _ _ _ _ h
  exact OMA.Repunit412500.repunit hp hp8 hr4 hr h.1
end RollupPart2

theorem OMA.solution : OMA.R_mo_412500_R2.H2 :=
  OMA.R_mo_412500_R2_H2_R1.rollup_reduce rollup_child_1 rollup_child_2
