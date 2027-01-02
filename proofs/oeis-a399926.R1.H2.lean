import OMAReductions.R_oeis_a399926_R1

-- Step oeis-a399926.R1.H2
-- Credit: @Cube-Oakley

-- Classical periodicity of the Kronecker symbol (c/.) modulo the discriminant,
-- a consequence of quadratic reciprocity. See https://en.wikipedia.org/wiki/Kronecker_symbol

namespace A399926Kronecker

open OMA.S_oeis_a399926

lemma recip (c : ℤ) (hc : c % 4 = 1) {b : ℕ} (hb : Odd b) :
    jacobiSym c b = jacobiSym (b : ℤ) c.natAbs := by
  obtain ⟨a, h | h⟩ : ∃ a : ℕ, c = a ∨ c = -a := ⟨_, Int.natAbs_eq c⟩ <;> subst h
  · rw [Int.natAbs_natCast]
    exact jacobiSym.quadratic_reciprocity_one_mod_four (by omega) hb
  · have ha : a % 4 = 3 := by omega
    have hao : Odd a := Nat.odd_iff.mpr (by omega)
    have hb2 : b % 2 = 1 := Nat.odd_iff.mp hb
    rw [jacobiSym.neg _ hb, jacobiSym.quadratic_reciprocity hao hb, ZMod.χ₄_eq_neg_one_pow hb2]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    have hodd : Odd (a / 2) := Nat.odd_iff.mpr (by omega)
    rw [pow_mul, hodd.neg_one_pow, ← mul_assoc, ← mul_pow]
    simp

lemma two_eq (c : ℤ) (hc : c % 4 = 1) : symbolAtTwo c = jacobiSym 2 c.natAbs := by
  have hao : Odd c.natAbs := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.at_two hao, ZMod.χ₈_nat_eq_if_mod_eight]
  unfold symbolAtTwo
  have h1 : c % 2 ≠ 0 := by omega
  have h2 : c.natAbs % 2 ≠ 0 := by omega
  have h3 : (c % 8 = 1 ∨ c % 8 = 7) ↔ (c.natAbs % 8 = 1 ∨ c.natAbs % 8 = 7) := by omega
  simp only [h1, h2, h3, if_false]

lemma kron_eq (c : ℤ) (hc : c % 4 = 1) {m : ℕ} (hm : m ≠ 0) :
    kronecker c m = jacobiSym (m : ℤ) c.natAbs := by
  have hmul := Nat.ordProj_mul_ordCompl_eq_self m 2
  have hodd : Odd (m / 2 ^ m.factorization 2) :=
    Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp (Nat.not_dvd_ordCompl Nat.prime_two hm))
  unfold kronecker
  rw [two_eq c hc, recip c hc hodd]
  conv_rhs => rw [← hmul]
  push_cast
  rw [jacobiSym.mul_left, jacobiSym.pow_left]

end A399926Kronecker

open OMA.S_oeis_a399926 A399926Kronecker in
theorem OMA.solution : OMA.R_oeis_a399926_R1.H2 := by
  intro c n m p hsq hn hdiv hcop hp hp2 hpm
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hc0 : c ≠ 0 := hsq.ne_zero
  by_cases hc : c % 4 = 1
  · rw [if_pos hc] at hdiv
    have hdn : c.natAbs ∣ n := Int.natCast_dvd.mp (Int.natAbs_dvd.mpr hdiv)
    rw [recip c hc hpo]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h1 : n = 1 := by simpa using hcop
      subst h1
      have : c.natAbs = 1 := Nat.dvd_one.mp hdn
      rw [this]
      simp [kronecker]
    · rw [kron_eq c hc hm.ne']
      apply jacobiSym.mod_left'
      exact_mod_cast (hpm.of_dvd hdn : p % c.natAbs = m % c.natAbs)
  · rw [if_neg hc] at hdiv
    have hdn : 4 * c.natAbs ∣ n := by
      have := Int.natAbs_dvd_natAbs.mpr hdiv
      simpa [Int.natAbs_mul] using this
    have h4 : 4 ∣ n := dvd_trans (dvd_mul_right 4 _) hdn
    have hmo : Odd m := by
      rw [Nat.odd_iff]
      have e1 : p % 2 = m % 2 := hpm.of_dvd (dvd_trans (by norm_num) h4)
      have := Nat.odd_iff.mp hpo
      omega
    have hf : m.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hmo)
    unfold kronecker
    rw [hf, pow_zero, one_mul, pow_zero, Nat.div_one, jacobiSym.mod_right c hpo,
      jacobiSym.mod_right c hmo, (hpm.of_dvd hdn : p % (4 * c.natAbs) = m % (4 * c.natAbs))]
