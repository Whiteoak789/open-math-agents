import OMAReductions.R_oeis_a141229_R1_H2_R1_H2_R1

-- Step oeis-a141229.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a141229.R1.H2.R1.H2.R1
-- Credit: @Cube-Oakley
-- H1 := ∀ p : ℕ, 300 < p → p ≤ 600 → p.Prime → InA001122 p → InSeq (p ^ 3)


-- If 2 is a primitive root modulo an odd prime p and p is not a Wieferich prime, then 2 is a
-- primitive root modulo p^3, so doubling has exactly four orbits modulo p^3 (classical lifting
-- of primitive roots, Gauss, Disquisitiones Arithmeticae; see
-- https://en.wikipedia.org/wiki/Primitive_root_modulo_n and https://oeis.org/A141229).
-- We verify by kernel evaluation that no integer in (300, 600] satisfies 2^(p-1) = 1 mod p^2.

namespace OMA.P_oeis_a141229_R1_H2_R1_H2_R1_H1

open OMA.S_oeis_a141229

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ee30b350a289e8b3cc2c6354a0ef9515691a723/proofs/oeis-a141229.R1.H2.R1.H1.lean#L10-L51 (via LTS Wiki)
-- Credit: @Stewasev (https://github.com/lefttosolve2/open-math-agents/pull/368133)
private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, b, m =>
    if b = 0 then 1 % m
    else
      let h := powModFuel fuel a (b / 2) m
      if b % 2 = 0 then (h * h) % m else (a * ((h * h) % m)) % m

private def powMod (a b m : ℕ) : ℕ := powModFuel 10 a b m

private theorem powModFuel_eq (fuel a b m : ℕ) (hb : b < 2 ^ fuel) :
    powModFuel fuel a b m = a ^ b % m := by
  induction fuel generalizing b with
  | zero =>
    have hb0 : b = 0 := by simp at hb; omega
    subst hb0; simp [powModFuel]
  | succ fuel ih =>
    unfold powModFuel
    split_ifs with hb0 hbe
    · subst hb0; simp
    · have hbd : b / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih (b / 2) hbd]
      have hsq : (a ^ (b / 2) % m * (a ^ (b / 2) % m)) % m = a ^ (b / 2 + b / 2) % m := by
        rw [← Nat.mul_mod, ← pow_add]
      rw [hsq]
      congr 2; omega
    · have hbd : b / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih (b / 2) hbd]
      have hsq : (a * ((a ^ (b / 2) % m * (a ^ (b / 2) % m)) % m)) % m =
          a ^ (b / 2 + b / 2 + 1) % m := by
        have h1 : (a ^ (b / 2) % m * (a ^ (b / 2) % m)) % m = a ^ (b / 2 + b / 2) % m := by
          rw [← Nat.mul_mod, ← pow_add]
        rw [h1, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ']
      rw [hsq]
      congr 2; omega

private theorem powMod_eq (a b m : ℕ) (hb : b < 1024) : powMod a b m = a ^ b % m :=
  powModFuel_eq 10 a b m (by omega)

private def nwBlock (lo : ℕ) : Bool :=
  (List.range 50).all fun i => powMod 2 (lo + i - 1) ((lo + i) ^ 2) != 1

private theorem nwBlock_sound {lo p : ℕ} (h : nwBlock lo = true) (h1 : lo ≤ p) (h2 : p < lo + 50)
    (h3 : p ≤ 600) : 2 ^ (p - 1) % p ^ 2 ≠ 1 := by
  rw [← powMod_eq 2 (p - 1) (p ^ 2) (by omega)]
  unfold nwBlock at h
  rw [List.all_eq_true] at h
  have := h (p - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (p - lo) = p by omega] at this
  simpa using this

private theorem nw0 : nwBlock 301 = true := by decide +kernel
private theorem nw1 : nwBlock 351 = true := by decide +kernel
private theorem nw2 : nwBlock 401 = true := by decide +kernel
private theorem nw3 : nwBlock 451 = true := by decide +kernel
private theorem nw4 : nwBlock 501 = true := by decide +kernel
private theorem nw5 : nwBlock 551 = true := by decide +kernel

private theorem not_wieferich_range (p : ℕ) (hlo : 300 < p) (hhi : p ≤ 600) :
    2 ^ (p - 1) % p ^ 2 ≠ 1 := by
  by_cases h0 : p < 351
  · exact nwBlock_sound nw0 (by omega) h0 hhi
  by_cases h1 : p < 401
  · exact nwBlock_sound nw1 (by omega) h1 hhi
  by_cases h2 : p < 451
  · exact nwBlock_sound nw2 (by omega) h2 hhi
  by_cases h3 : p < 501
  · exact nwBlock_sound nw3 (by omega) h3 hhi
  by_cases h4 : p < 551
  · exact nwBlock_sound nw4 (by omega) h4 hhi
  exact nwBlock_sound nw5 (by omega) (by omega) hhi

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3ee30b350a289e8b3cc2c6354a0ef9515691a723/proofs/oeis-a141229.R1.H2.R1.H1.lean#L417-L749 (via LTS Wiki)
-- Credit: @Stewasev (https://github.com/lefttosolve2/open-math-agents/pull/368133)
private theorem gcd_mod_self (a m : ℕ) : Nat.gcd (a % m) m = Nat.gcd a m :=
  (Nat.gcd_rec m a).symm.trans (Nat.gcd_comm m a)

private theorem mem_coset_self {m x : ℕ} (hm : 0 < m) (hx : x < m) : x ∈ coset m x := by
  refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, ?_⟩
  simp [Nat.mod_eq_of_lt hx]

private theorem gcd_mul_pow_two_of_odd {m : ℕ} (hm : Odd m) (x j : ℕ) :
    Nat.gcd (x * 2 ^ j) m = Nat.gcd x m := by
  have hcop : Nat.Coprime (2 ^ j) m := (Nat.coprime_comm.mp (Nat.coprime_two_right.mpr hm)).pow_left j
  refine Nat.dvd_antisymm ?_ ?_
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have hd1 : Nat.gcd (x * 2 ^ j) m ∣ x * 2 ^ j := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (x * 2 ^ j) m ∣ m := Nat.gcd_dvd_right _ _
    exact (hcop.symm.coprime_dvd_left hd2).dvd_of_dvd_mul_right hd1
  · exact Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)

private theorem coset_gcd {m x y : ℕ} (hm : Odd m) (hy : y ∈ coset m x) :
    Nat.gcd y m = Nat.gcd x m := by
  rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
  rw [gcd_mod_self, gcd_mul_pow_two_of_odd hm]

private theorem coset_ne_of_gcd_ne {m x y : ℕ} (hm : Odd m) (hx : x < m)
    (hgcd : Nat.gcd x m ≠ Nat.gcd y m) : coset m x ≠ coset m y := by
  intro heq
  have hmem : x ∈ coset m y := heq ▸ mem_coset_self hm.pos hx
  exact hgcd (coset_gcd hm hmem)

private theorem p_dvd_choose_two {p : ℕ} (hp : p.Prime) (hodd : Odd p) : p ∣ p.choose 2 := by
  rw [Nat.choose_two_right]
  have h2 : 2 ∣ p - 1 := by
    rcases hodd with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  rcases h2 with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [hk, ← Nat.mul_assoc, Nat.mul_comm p 2, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by omega)]

private theorem two_pow_not_one_mod_p3 {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1) :
    ((2 : ZMod (p ^ 3)) ^ (p * (p - 1))) ≠ 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 := by
    have : Fact p.Prime := ⟨hp⟩
    apply ZMod.pow_card_sub_one_eq_one
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by omega) hdvd
    rcases hodd with ⟨k, rfl⟩
    omega
  have hdvd1 : p ∣ 2 ^ (p - 1) - 1 := by
    have hpos : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
    have hcast : ((2 ^ (p - 1) - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hflt, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ p).mp hcast
  rcases hdvd1 with ⟨k, hk⟩
  have hpos : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
  have ha : 2 ^ (p - 1) = 1 + k * p := by rw [mul_comm k p]; omega
  have hndvd : ¬ p ∣ k := by
    intro ⟨m, hm⟩
    apply hnw
    have heq : 2 ^ (p - 1) = 1 + m * p ^ 2 := by
      rw [ha, hm]; ring
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by nlinarith)]
  intro hpow1
  have hpow : ((1 + k * p : ℕ) : ZMod (p ^ 3)) ^ p = 1 := by
    rw [← ha, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm (p - 1) p]
    exact hpow1
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, add_comm, add_pow] at hpow
  have hsum : ∑ i ∈ Finset.range (p + 1), ((k : ZMod (p ^ 3)) * (p : ZMod (p ^ 3))) ^ i *
      (1 : ZMod (p ^ 3)) ^ (p - i) * (p.choose i : ZMod (p ^ 3)) =
      1 + (k : ZMod (p ^ 3)) * (p : ZMod (p ^ 3)) ^ 2 := by
    have hsplit : Finset.range (p + 1) = insert 0 (insert 1 (Finset.Icc 2 p)) := by
      ext i; simp [Finset.mem_range, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hzero : ∑ i ∈ Finset.Icc 2 p, ((k : ZMod (p ^ 3)) * (p : ZMod (p ^ 3))) ^ i *
        (1 : ZMod (p ^ 3)) ^ (p - i) * (p.choose i : ZMod (p ^ 3)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hp3_dvd : p ^ 3 ∣ p ^ i * p.choose i := by
        by_cases hi2 : i = 2
        · subst hi2
          rcases p_dvd_choose_two hp hodd with ⟨m, hm⟩
          refine ⟨m, ?_⟩
          rw [hm]; ring
        · have hi3 : 3 ≤ i := by omega
          exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hi3) _
      have h0 : ((p ^ i * p.choose i : ℕ) : ZMod (p ^ 3)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hp3_dvd
      push_cast at h0
      calc
        ((k : ZMod (p ^ 3)) * (p : ZMod (p ^ 3))) ^ i * (1 : ZMod (p ^ 3)) ^ (p - i) *
            (p.choose i : ZMod (p ^ 3))
          = (k : ZMod (p ^ 3)) ^ i * ((p : ZMod (p ^ 3)) ^ i * (p.choose i : ZMod (p ^ 3))) := by
            rw [mul_pow, one_pow, mul_one]; ring
        _ = 0 := by rw [h0, mul_zero]
    rw [hzero, add_zero]
    simp only [pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_one, Nat.choose_one_right]
    ring
  rw [hsum] at hpow
  have hkp2 : ((k * p ^ 2 : ℕ) : ZMod (p ^ 3)) = 0 := by
    push_cast
    exact add_left_cancel (a := (1 : ZMod (p ^ 3))) (by rw [hpow, add_zero])
  have hdvd3 : p ^ 3 ∣ k * p ^ 2 := (ZMod.natCast_eq_zero_iff _ _).mp hkp2
  rcases hdvd3 with ⟨m, hm⟩
  have hpm : k = p * m := by
    have : k * p ^ 2 = (p * m) * p ^ 2 := by linarith
    exact Nat.eq_of_mul_eq_mul_right (by positivity) this
  exact hndvd ⟨m, hpm⟩

private theorem orderOf_two_unit_pow {p e : ℕ} [NeZero (p ^ e)] (hp : p.Prime) (hodd : Odd p)
    (hprim : orderOf (2 : ZMod p) = p - 1)
    (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1) (he1 : 1 ≤ e) (he3 : e ≤ 3) :
    orderOf (ZMod.unitOfCoprime 2 ((Nat.coprime_comm.mp (Nat.coprime_two_right.mpr hodd)).pow_right e)) =
      Fintype.card (ZMod (p ^ e))ˣ := by
  have hcop : Nat.Coprime 2 (p ^ e) := (Nat.coprime_comm.mp (Nat.coprime_two_right.mpr hodd)).pow_right e
  set u := ZMod.unitOfCoprime 2 hcop
  have hcard : Fintype.card (ZMod (p ^ e))ˣ = p ^ (e - 1) * (p - 1) := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega)]
  have hdvd_card : orderOf u ∣ p ^ (e - 1) * (p - 1) := by
    rw [← hcard]
    exact orderOf_dvd_card
  have hbase_dvd : p - 1 ∣ orderOf u := by
    rw [← hprim, orderOf_dvd_iff_pow_eq_one]
    have hu : (u : ZMod (p ^ e)) ^ orderOf u = 1 := by
      rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
    have h2 : (2 : ZMod (p ^ e)) ^ orderOf u = 1 := by simpa [u] using hu
    have hcast := congrArg (ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)) h2
    rw [map_pow, map_ofNat, map_one] at hcast
    exact hcast
  rcases hbase_dvd with ⟨d, hd⟩
  have hd_dvd : d ∣ p ^ (e - 1) := by
    rw [hd, mul_comm (p - 1) d] at hdvd_card
    exact (Nat.mul_dvd_mul_iff_right (by have := hp.two_le; omega : 0 < p - 1)).mp hdvd_card
  rw [hcard, hd]
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have he_cases : e = 1 ∨ e = 2 ∨ e = 3 := by omega
  rcases he_cases with rfl | rfl | rfl
  · simp at hd_dvd
    rw [hd_dvd]; ring
  · simp only [Nat.reduceSub, pow_one] at hd_dvd ⊢
    rcases (Nat.dvd_prime hp).mp hd_dvd with rfl | rfl
    · exfalso
      have hu : (u : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
        have := pow_orderOf_eq_one u
        rw [hd, mul_one] at this
        simpa using congrArg Units.val this
      have h2 : ((2 ^ (p - 1) : ℕ) : ZMod (p ^ 2)) = ((1 : ℕ) : ZMod (p ^ 2)) := by
        simpa [u] using hu
      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h2
      rw [Nat.mod_eq_of_lt (show 1 < p ^ 2 by have := hp.two_le; nlinarith)] at hmod
      exact hnw hmod
    · ring
  · simp only [Nat.reduceSub] at hd_dvd ⊢
    rcases (Nat.dvd_prime_pow hp).mp hd_dvd with ⟨j, hj2, rfl⟩
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl | rfl
    · exfalso
      have hu : (u : ZMod (p ^ 3)) ^ (p - 1) = 1 := by
        have := pow_orderOf_eq_one u
        rw [hd, pow_zero, mul_one] at this
        simpa using congrArg Units.val this
      have h2 : (2 : ZMod (p ^ 3)) ^ (p * (p - 1)) = 1 := by
        rw [mul_comm, pow_mul]
        have : (2 : ZMod (p ^ 3)) ^ (p - 1) = 1 := by simpa [u] using hu
        rw [this, one_pow]
      exact two_pow_not_one_mod_p3 hp hodd hnw h2
    · exfalso
      have hu : (u : ZMod (p ^ 3)) ^ (p * (p - 1)) = 1 := by
        have := pow_orderOf_eq_one u
        rw [hd, pow_one, mul_comm] at this
        simpa using congrArg Units.val this
      have h2 : (2 : ZMod (p ^ 3)) ^ (p * (p - 1)) = 1 := by simpa [u] using hu
      exact two_pow_not_one_mod_p3 hp hodd hnw h2
    · ring

private theorem exists_pow_two_mod {p e a b : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (he1 : 1 ≤ e) (he3 : e ≤ 3)
    (ha : Nat.Coprime a (p ^ e)) (hb : Nat.Coprime b (p ^ e)) :
    ∃ j < p ^ e, (a * 2 ^ j) % (p ^ e) = b % (p ^ e) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hcop2 : Nat.Coprime 2 (p ^ e) := (Nat.coprime_comm.mp (Nat.coprime_two_right.mpr hodd)).pow_right e
  set u := ZMod.unitOfCoprime 2 hcop2
  have hord : orderOf u = Fintype.card (ZMod (p ^ e))ˣ :=
    orderOf_two_unit_pow hp hodd hprim hnw he1 he3
  have hinj : Function.Injective (fun j : Fin (orderOf u) => u ^ j.1) := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    ext
    dsimp at hij ⊢
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : u ^ (j - i) = 1 := by
        have hsub : u ^ i * u ^ (j - i) = u ^ i * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, hij]
        exact mul_left_cancel hsub
      have hle := orderOf_le_of_pow_eq_one (by omega) h1
      omega
    · have h1 : u ^ (i - j) = 1 := by
        have hsub : u ^ j * u ^ (i - j) = u ^ j * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, hij]
        exact mul_left_cancel hsub
      have hle := orderOf_le_of_pow_eq_one (by omega) h1
      omega
  have hsurj : Function.Surjective (fun j : Fin (orderOf u) => u ^ j.1) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Fintype.card_fin, hord]⟩ |>.2
  set ua := ZMod.unitOfCoprime a ha
  set ub := ZMod.unitOfCoprime b hb
  rcases hsurj (ua⁻¹ * ub) with ⟨⟨j, hj⟩, hjeq⟩
  dsimp at hjeq
  have hlt : j < p ^ e := by
    have hcard_le : Fintype.card (ZMod (p ^ e))ˣ < p ^ e := by
      rw [ZMod.card_units_eq_totient]
      exact Nat.totient_lt (p ^ e) (by have := hp.two_le; exact one_lt_pow₀ (by omega) (by omega))
    omega
  refine ⟨j, hlt, ?_⟩
  have hmul : ua * u ^ j = ub := by
    rw [hjeq, mul_inv_cancel_left]
  have hval := congrArg Units.val hmul
  have hcast : ((a * 2 ^ j : ℕ) : ZMod (p ^ e)) = ((b : ℕ) : ZMod (p ^ e)) := by
    simpa [ua, ub, u] using hval
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast

private theorem coset_eq_of_unit_mul {p r u : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1)
    (hr : r ≤ 2) (hu : Nat.Coprime u (p ^ (3 - r))) :
    coset (p ^ 3) (p ^ r * u) = coset (p ^ 3) (p ^ r) := by
  have he1 : 1 ≤ 3 - r := by omega
  have he3 : 3 - r ≤ 3 := by omega
  have hp3 : p ^ 3 = p ^ r * p ^ (3 - r) := by rw [← pow_add]; congr 1; omega
  have hpow_le : p ^ (3 - r) ≤ p ^ 3 := Nat.pow_le_pow_right hp.pos (by omega)
  ext y
  simp only [coset, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hcop_uj : Nat.Coprime (u * 2 ^ j) (p ^ (3 - r)) :=
      hu.mul_left ((Nat.coprime_comm.mp (Nat.coprime_two_right.mpr hodd)).pow_left j |>.pow_right (3 - r))
    rcases exists_pow_two_mod hp hodd hprim hnw he1 he3 (Nat.coprime_one_left _) hcop_uj with ⟨k, hk, hkeq⟩
    refine ⟨k, lt_of_lt_of_le hk hpow_le, ?_⟩
    rw [one_mul] at hkeq
    rw [hp3, mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hkeq]
  · rintro ⟨j, hj, rfl⟩
    have hcop_2j : Nat.Coprime (2 ^ j) (p ^ (3 - r)) :=
      (Nat.coprime_comm.mp (Nat.coprime_two_right.mpr hodd)).pow_left j |>.pow_right (3 - r)
    rcases exists_pow_two_mod hp hodd hprim hnw he1 he3 hu hcop_2j with ⟨k, hk, hkeq⟩
    refine ⟨k, lt_of_lt_of_le hk hpow_le, ?_⟩
    rw [hp3, mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hkeq]

private theorem inSeq_of_non_wieferich {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hprim : orderOf (2 : ZMod p) = p - 1) (hnw : 2 ^ (p - 1) % p ^ 2 ≠ 1) :
    InSeq (p ^ 3) := by
  have hodd3 : Odd (p ^ 3) := hodd.pow
  refine ⟨hodd3, ?_⟩
  unfold A006694
  have hsub : 2 * ((p ^ 3 - 1) / 2) + 1 = p ^ 3 := by
    rcases hodd3 with ⟨m, hm⟩
    omega
  rw [hsub]
  suffices hnum : numCosets (p ^ 3) = 4 by omega
  unfold numCosets
  have himg : (Finset.range (p ^ 3)).image (coset (p ^ 3)) =
      {coset (p ^ 3) 0, coset (p ^ 3) 1, coset (p ^ 3) p, coset (p ^ 3) (p ^ 2)} := by
    ext c
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hx0 : x = 0
      · left; subst hx0; rfl
      · by_cases hp1 : ¬ p ∣ x
        · right; left
          have hcop : Nat.Coprime x (p ^ 3) :=
            (hp.coprime_iff_not_dvd.mpr hp1).symm.pow_right 3
          simpa using coset_eq_of_unit_mul hp hodd hprim hnw (r := 0) (by omega) hcop
        · push_neg at hp1
          rcases hp1 with ⟨u, rfl⟩
          by_cases hp2 : ¬ p ∣ u
          · right; right; left
            have hcop : Nat.Coprime u (p ^ 2) :=
              (hp.coprime_iff_not_dvd.mpr hp2).symm.pow_right 2
            simpa using coset_eq_of_unit_mul hp hodd hprim hnw (r := 1) (by omega) hcop
          · push_neg at hp2
            rcases hp2 with ⟨v, rfl⟩
            right; right; right
            have hndvd : ¬ p ∣ v := by
              rintro ⟨w, rfl⟩
              have hw0 : w = 0 := by
                by_contra hw
                have : p ^ 3 ≤ p * (p * (p * w)) := by
                  have : 1 ≤ w := by omega
                  calc p ^ 3 = p * (p * (p * 1)) := by ring
                    _ ≤ p * (p * (p * w)) := by gcongr
                omega
              subst hw0; simp at hx0
            have hcop : Nat.Coprime v (p ^ 1) :=
              (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right 1
            have heq : p * (p * v) = p ^ 2 * v := by ring
            rw [heq]
            simpa using coset_eq_of_unit_mul hp hodd hprim hnw (r := 2) (by omega) hcop
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, pow_pos hp.pos 3, rfl⟩
      · exact ⟨1, one_lt_pow₀ hp.one_lt (by omega), rfl⟩
      · exact ⟨p, by have := hp.two_le; calc p = p * 1 := by ring
          _ < p * p ^ 2 := by nlinarith
          _ = p ^ 3 := by ring, rfl⟩
      · exact ⟨p ^ 2, by have := hp.two_le; calc p ^ 2 = p ^ 2 * 1 := by ring
          _ < p ^ 2 * p := by nlinarith
          _ = p ^ 3 := by ring, rfl⟩
  rw [himg]
  have hp1 : 1 < p := hp.one_lt
  have hlt0 : 0 < p ^ 3 := pow_pos hp.pos 3
  have hlt1 : 1 < p ^ 3 := one_lt_pow₀ hp1 (by omega)
  have hltp : p < p ^ 3 := by
    have := hp.two_le
    calc p = p * 1 := by ring
      _ < p * p ^ 2 := by nlinarith
      _ = p ^ 3 := by ring
  have hltp2 : p ^ 2 < p ^ 3 := by
    have := hp.two_le
    calc p ^ 2 = p ^ 2 * 1 := by ring
      _ < p ^ 2 * p := by nlinarith
      _ = p ^ 3 := by ring
  have hg0 : Nat.gcd 0 (p ^ 3) = p ^ 3 := Nat.gcd_zero_left _
  have hg1 : Nat.gcd 1 (p ^ 3) = 1 := Nat.gcd_one_left _
  have hgp : Nat.gcd p (p ^ 3) = p := Nat.gcd_eq_left ⟨p ^ 2, by ring⟩
  have hgp2 : Nat.gcd (p ^ 2) (p ^ 3) = p ^ 2 := Nat.gcd_eq_left ⟨p, by ring⟩
  have hne01 : coset (p ^ 3) 0 ≠ coset (p ^ 3) 1 := coset_ne_of_gcd_ne hodd3 hlt0 (by rw [hg0, hg1]; omega)
  have hne0p : coset (p ^ 3) 0 ≠ coset (p ^ 3) p := coset_ne_of_gcd_ne hodd3 hlt0 (by rw [hg0, hgp]; omega)
  have hne0p2 : coset (p ^ 3) 0 ≠ coset (p ^ 3) (p ^ 2) := coset_ne_of_gcd_ne hodd3 hlt0 (by rw [hg0, hgp2]; omega)
  have hne1p : coset (p ^ 3) 1 ≠ coset (p ^ 3) p := coset_ne_of_gcd_ne hodd3 hlt1 (by rw [hg1, hgp]; omega)
  have hne1p2 : coset (p ^ 3) 1 ≠ coset (p ^ 3) (p ^ 2) := coset_ne_of_gcd_ne hodd3 hlt1 (by rw [hg1, hgp2]; have := hp.two_le; nlinarith)
  have hnepp2 : coset (p ^ 3) p ≠ coset (p ^ 3) (p ^ 2) := coset_ne_of_gcd_ne hodd3 hltp (by rw [hgp, hgp2]; have := hp.two_le; nlinarith)
  simp [Finset.card_insert_of_notMem, hne01, hne0p, hne0p2, hne1p, hne1p2, hnepp2]

end OMA.P_oeis_a141229_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a141229_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi hp hin
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  exact OMA.P_oeis_a141229_R1_H2_R1_H2_R1_H1.inSeq_of_non_wieferich hp hodd hin.2
    (OMA.P_oeis_a141229_R1_H2_R1_H2_R1_H1.not_wieferich_range p hlo hhi)
