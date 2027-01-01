import OMAStatements.S_mo_361714_c2
import Mathlib

namespace X4_361714
open OMA.S_mo_361714_c2

theorem pow_mod4 {p : ℕ} (hp : Odd p) {x : ℤ} (hx : x % 2 = 1) : x ^ p % 4 = x % 4 := by
  rcases (show x % 4 = 1 ∨ x % 4 = 3 by omega) with h | h
  · have h1 : x ≡ 1 [ZMOD 4] := h
    have := h1.pow p
    rw [one_pow] at this
    rw [h]; exact this
  · have h1 : x ≡ -1 [ZMOD 4] := by rw [Int.ModEq, h]; rfl
    have := h1.pow p
    rw [hp.neg_one_pow] at this
    rw [h]; exact this

theorem cop {p : ℕ} (hp : p ≠ 0) {x y z : ℤ} (h : x ^ p + y ^ p + z ^ p = 0) (hxy : IsCoprime x y) : IsCoprime y z := by
  have h1 : IsCoprime (x ^ p) (y ^ p) := hxy.pow
  obtain ⟨u, v, h2⟩ := h1
  have h3 : IsCoprime (y ^ p) (z ^ p) := ⟨v - u, -u, by linear_combination h2 - u * h⟩
  exact (IsCoprime.pow_iff (Nat.pos_of_ne_zero hp) (Nat.pos_of_ne_zero hp)).1 h3

theorem core {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {x b y : ℤ} (hx : x ≠ 0) (hb : b ≠ 0) (hy : y ≠ 0)
    (h : x ^ p + b ^ p + y ^ p = 0) (hc : IsCoprime x b) (he : b % 2 = 0) : ∃ a b c : ℤ, FreyTriple p a b c := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have od : ∀ w : ℤ, IsCoprime w b → w % 2 = 1 := by
    intro w hw
    by_contra hc'
    have h2 : (2 : ℤ) ∣ 1 := by
      obtain ⟨u, v, huv⟩ := hw
      rw [← huv]
      exact dvd_add (Dvd.dvd.mul_left (by omega) _) (Dvd.dvd.mul_left (by omega) _)
    omega
  have hc2 : IsCoprime y b := (cop hp.ne_zero h hc).symm
  have hx1 := od x hc
  have hy1 := od y hc2
  have h4 : (4 : ℤ) ∣ b ^ p := by
    have : (2 : ℤ) ^ 2 ∣ b ^ p := (pow_dvd_pow_of_dvd (show (2 : ℤ) ∣ b by omega) 2).trans (pow_dvd_pow b (by omega))
    simpa using this
  have hx2 := pow_mod4 hodd hx1
  have hy2 := pow_mod4 hodd hy1
  rcases (show x % 4 = 3 ∨ y % 4 = 3 by omega) with h3 | h3
  · exact ⟨x, b, -y, hp, h5, hx, hb, neg_ne_zero.2 hy, hc, h3, he, by rw [hodd.neg_pow]; linear_combination h⟩
  · exact ⟨y, b, -x, hp, h5, hy, hb, neg_ne_zero.2 hx, hc2, h3, he, by rw [hodd.neg_pow]; linear_combination h⟩

end X4_361714

open X4_361714 OMA.S_mo_361714_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_361714_c2.main := by
  refine ⟨⟨fun hF => ?_, ?_⟩, ?_⟩
  · by_contra hno
    refine hF (FermatLastTheorem.of_odd_primes fun p hp hodd => ?_)
    by_cases h3 : p = 3
    · rw [h3]; exact fermatLastTheoremThree
    have h5 : 5 ≤ p := by
      have := hp.two_le
      obtain ⟨k, hk⟩ := hodd
      omega
    rw [fermatLastTheoremFor_iff_int]
    refine fermatLastTheoremWith_of_fermatLastTheoremWith_coprime fun a b c ha hb hc hg h => hno ⟨p, ?_⟩
    have h0 : a ^ p + b ^ p + (-c) ^ p = 0 := by rw [hodd.neg_pow]; linear_combination h
    have hg' : Finset.gcd ({a, b, -c} : Finset ℤ) id = 1 := by
      have hn : normalize (-c) = normalize c := normalize_eq_normalize (by simp) (by simp)
      rw [← hg]; simp only [Finset.gcd_insert, Finset.gcd_singleton, id, hn]
    have h1 := isCoprime_of_gcd_eq_one_of_FLT hg' h0
    have h2 := cop hp.ne_zero h0 h1
    have h0' : b ^ p + (-c) ^ p + a ^ p = 0 := by linear_combination h0
    have h4 := cop hp.ne_zero h0' h2
    have hc' : -c ≠ 0 := neg_ne_zero.2 hc
    by_cases e1 : b % 2 = 0
    · exact core hp h5 ha hb hc' h0 h1 e1
    by_cases e2 : a % 2 = 0
    · exact core hp h5 hc' ha hb (by linear_combination h0) h4 e2
    by_cases e3 : (-c) % 2 = 0
    · exact core hp h5 hb hc' ha h0' h2 e3
    exfalso
    have k1 := pow_mod4 hodd (show a % 2 = 1 by omega)
    have k2 := pow_mod4 hodd (show b % 2 = 1 by omega)
    have k3 := pow_mod4 hodd (show (-c) % 2 = 1 by omega)
    omega
  · rintro ⟨p, a, b, c, hp, h5, ha, hb, hc, -, -, -, h⟩ hF
    exact fermatLastTheoremFor_iff_int.1 (hF p (by omega)) a b c ha hb hc h
  · rintro p a b c ⟨hp, h5, ha, hb, hc, hab, ha3, hb2, h⟩
    have hodd : Odd p := hp.odd_of_ne_two (by omega)
    have h16 : (16 : ℤ) ∣ b ^ p := by
      have : (2 : ℤ) ^ 4 ∣ b ^ p := (pow_dvd_pow_of_dvd (show (2 : ℤ) ∣ b by omega) 4).trans (pow_dvd_pow b (by omega))
      simpa using this
    have hA4 := pow_mod4 hodd (show a % 2 = 1 by omega)
    obtain ⟨B, hB⟩ := h16
    obtain ⟨K, hK⟩ : (4 : ℤ) ∣ b ^ p - 1 - a ^ p := by omega
    have e2 : (freyCurve p a b).a₂ = K := by
      simp only [freyCurve]; rw [hK]; exact Int.mul_ediv_cancel_left _ (by norm_num)
    have e4 : (freyCurve p a b).a₄ = -(a ^ p * B) := by
      simp only [freyCurve]
      rw [hB, show a ^ p * (16 * B) = 16 * (a ^ p * B) by ring, Int.mul_ediv_cancel_left _ (by norm_num)]
    have e1 : (freyCurve p a b).a₁ = 1 := rfl
    have e3 : (freyCurve p a b).a₃ = 0 := rfl
    have e6 : (freyCurve p a b).a₆ = 0 := rfl
    have hD : 2 ^ 8 * (freyCurve p a b).Δ = (a * b * c) ^ (2 * p) := by
      have : (a * b * c) ^ (2 * p) = (a ^ p * b ^ p * (a ^ p + b ^ p)) ^ 2 := by rw [h]; ring
      rw [this, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
        e1, e2, e3, e4, e6]
      have hA : a ^ p = 16 * B - 1 - 4 * K := by linear_combination hB - hK
      rw [hB, hA]; ring
    have hc4 : (freyCurve p a b).c₄ = (a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2 := by
      rw [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, e1, e2, e3, e4]
      have hA : a ^ p = 16 * B - 1 - 4 * K := by linear_combination hB - hK
      rw [hB, hA]; ring
    refine ⟨fun x y => ?_, fun h0 => ?_, hD, fun q hq hqD hqc => ?_⟩
    · rw [WeierstrassCurve.Affine.equation_iff]
      simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
        WeierstrassCurve.map_a₆, e1, e2, e3, e4, e6]
      have hBq : (b : ℚ) ^ p = 16 * B := by exact_mod_cast hB
      have hKq : (b : ℚ) ^ p - 1 - a ^ p = 4 * K := by exact_mod_cast hK
      have hA : (a : ℚ) ^ p = 16 * B - 1 - 4 * K := by linear_combination hBq - hKq
      rw [hBq, hA]
      push_cast [hA]
      simp only [map_neg, map_mul, map_one, map_zero, map_pow, eq_intCast, hA]
      constructor
      · intro h; linear_combination 64 * h
      · intro h; linear_combination (1 / 64) * h
    · rw [h0, mul_zero] at hD
      exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero ha hb) hc) hD.symm
    · have hn : ¬ (q ∣ a ^ p ∧ q ∣ b ^ p) := fun hh =>
        hq.not_isUnit (hab.isUnit_of_dvd' (hq.dvd_of_dvd_pow hh.1) (hq.dvd_of_dvd_pow hh.2))
      rw [hc4] at hqc
      have h1 : q ∣ (a * b * c) ^ (2 * p) := by rw [← hD]; exact Dvd.dvd.mul_left hqD _
      rcases hq.dvd_or_dvd (hq.dvd_of_dvd_pow h1) with h2 | h2
      · rcases hq.dvd_or_dvd h2 with h3 | h3
        · have h4 : q ∣ a ^ p := dvd_pow h3 hp.ne_zero
          refine hn ⟨h4, hq.dvd_of_dvd_pow (n := 2) ?_⟩
          have := dvd_sub hqc (Dvd.dvd.mul_right h4 (a ^ p + b ^ p))
          convert this using 1; ring
        · have h4 : q ∣ b ^ p := dvd_pow h3 hp.ne_zero
          refine hn ⟨hq.dvd_of_dvd_pow (n := 2) ?_, h4⟩
          have := dvd_sub hqc (Dvd.dvd.mul_right h4 (a ^ p + b ^ p))
          convert this using 1; ring
      · have h4 : q ∣ a ^ p + b ^ p := by rw [h]; exact dvd_pow h2 hp.ne_zero
        refine hn ⟨hq.dvd_of_dvd_pow (n := 2) ?_, hq.dvd_of_dvd_pow (n := 2) ?_⟩
        · have := dvd_sub hqc (Dvd.dvd.mul_right h4 (b ^ p))
          convert this using 1; ring
        · have := dvd_sub hqc (Dvd.dvd.mul_right h4 (a ^ p))
          convert this using 1; ring
