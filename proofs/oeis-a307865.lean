import OMAStatements.S_oeis_a307865

open OMA.S_oeis_a307865 ArithmeticFunction

theorem OMA.solution : type_of% @OMA.S_oeis_a307865.main := by
  rintro n ⟨odd, large, composite, signs⟩
  set N := 2 * n + 1
  have sign (x : ZMod N) (hx : IsUnit x) : x ^ n = 1 ∨ x ^ n = -1 := by
    simpa [show (N - 1) / 2 = n by omega] using
      signs x.val ((ZMod.isUnit_iff_coprime ..).mp (by simpa using hx))
  have hexp : carmichael N ∣ 2 * n := by
    rw [carmichael_eq_exponent (by omega), Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro u; apply Units.ext
    change (u : ZMod N) ^ (2 * n) = 1
    rw [mul_comm, pow_mul]
    rcases sign u u.isUnit with h | h <;> simp [h]
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  set m := N / p
  have hm : N = p * m := (Nat.mul_div_cancel' (Nat.minFac_dvd N)).symm
  have hod := Nat.odd_mul.mp (hm ▸ odd)
  have : Fact (2 < p) := ⟨by have := hp.two_le; obtain ⟨t, ht⟩ := hod.1; omega⟩
  have : Fact (2 < m) := ⟨by
    have : m ≠ 1 := by rintro h; rw [h, mul_one] at hm; exact composite (hm ▸ hp)
    obtain ⟨t, ht⟩ := hod.2; omega⟩
  have hpm : p.Coprime m := hp.coprime_iff_not_dvd.mpr fun h => by
    have hd := (carmichael_dvd (show p ^ 2 ∣ N by rw [hm, sq]; exact Nat.mul_dvd_mul_left p h)).trans hexp
    rw [carmichael_pow_of_prime_ne_two 2 hp (by have := Fact.out (p := 2 < p); omega),
      Nat.totient_prime_pow_succ hp 1, pow_one] at hd
    have h1 : p ∣ 2 * n := (dvd_mul_right p (p - 1)).trans hd
    exact hp.not_dvd_one ((Nat.dvd_add_right h1).1 (show p ∣ 2 * n + 1 from Nat.minFac_dvd N))
  let e := (ZMod.ringEquivCongr hm).trans (ZMod.chineseRemainder hpm)
  rw [a, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b _ hb
  have hx : IsUnit (b : ZMod N) := (isUnit_pow_iff (by omega : n ≠ 0)).mp (hb ▸ isUnit_one.neg)
  let y : ZMod p × ZMod m := ((e b).1, 1)
  have hy : IsUnit y := Prod.isUnit_iff.mpr ⟨(Prod.isUnit_iff.mp (hx.map e)).1, isUnit_one⟩
  rcases sign (e.symm y) (hy.map e.symm) with h | h
  · have h1 : (b : ZMod p) ^ n = 1 := by simpa [y] using congrArg (Prod.fst ∘ e) h
    exact ZMod.neg_one_ne_one (n := p) (by simpa [h1] using (congrArg (Prod.fst ∘ e) hb).symm)
  · exact ZMod.neg_one_ne_one (n := m) (by simpa [y] using (congrArg (Prod.snd ∘ e) h).symm)
