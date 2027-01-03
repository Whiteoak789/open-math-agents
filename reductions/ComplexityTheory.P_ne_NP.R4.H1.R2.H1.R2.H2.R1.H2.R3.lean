import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2.R1.H2.R3 of step ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2.R1.H2
-- Average-case hardness of inverting iterated RSA (x ↦ x^(pub^2) % (p*q)) implies
-- average-case RSA inversion hardness via bijectivity of x ↦ x^pub % (p*q) and union bound.

/-!
# Iterated RSA inversion hardness to standard RSA inversion hardness

For distinct primes `p, q < 2^m` and a prime exponent `pub ∈ [2^m, 2^(m+1))`, the RSA
encryption map `E(x) = x^pub % (p * q)` is a bijection on `{0, ..., p * q - 1}` (since
`Nat.Coprime pub ((p - 1) * (q - 1))`, CRT gives an explicit inverse exponent `priv`).
Applying any single-step RSA inverter `f` twice computes `f(f(E(E(x))))`. Whenever
`f(f(E(E(x)))) ≠ x`, either `f(E(E(x))) ≠ E(x)` or `f(E(x)) ≠ x`. Since `E` permutes
`range (p * q)`, the failure count of `f ∘ f` on `E ∘ E` is at most twice the failure
count of `f` on `E`. Thus `1 / m^e` hardness for iterated RSA implies `1 / m^(e + 1)`
hardness for standard RSA.
-/
namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1_H2_R3

open ComplexityTheory Turing Computability

private lemma rsa_pow_mod_prime {p pub priv x : ℕ} (hp : p.Prime)
    (hinv : (pub * priv) % (p - 1) = 1) :
    (x ^ pub % p) ^ priv % p = x % p := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [← Nat.pow_mod, ← pow_mul]
  by_cases hdiv : p ∣ x
  · obtain ⟨k, rfl⟩ := hdiv
    have hpos : 0 < pub * priv := by
      by_contra h0
      have hze : pub * priv = 0 := by omega
      rw [hze, Nat.zero_mod] at hinv
      omega
    have hdvd : p ∣ (p * k) ^ (pub * priv) := dvd_pow (dvd_mul_right p k) hpos.ne'
    rw [Nat.dvd_iff_mod_eq_zero.mp hdvd, Nat.mul_mod_right]
  · have hcop : Nat.Coprime x p := ((hp.coprime_iff_not_dvd).mpr hdiv).symm
    have hq : pub * priv = (p - 1) * (pub * priv / (p - 1)) + 1 := by
      have := Nat.div_add_mod (pub * priv) (p - 1); omega
    rw [hq, pow_add, pow_one, pow_mul]
    have hflt : x ^ (p - 1) ≡ 1 [MOD p] := by
      have h := Nat.ModEq.pow_totient hcop
      rwa [Nat.totient_prime hp] at h
    have hpow := hflt.pow (pub * priv / (p - 1))
    rw [one_pow] at hpow
    have hmul := hpow.mul_right x
    rw [one_mul] at hmul
    exact hmul

private lemma rsa_enc_inj {p q pub : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hpub : pub.Prime) (hplt : p < pub) (hqlt : q < pub) :
    Set.InjOn (fun x => x ^ pub % (p * q)) (Finset.range (p * q) : Set ℕ) := by
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hphi_pos : 0 < (p - 1) * (q - 1) := Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_pos_of_lt hq.one_lt)
  have hcop_p1 : Nat.Coprime pub (p - 1) :=
    hpub.coprime_iff_not_dvd.mpr fun h => by
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) h; omega
  have hcop_q1 : Nat.Coprime pub (q - 1) :=
    hpub.coprime_iff_not_dvd.mpr fun h => by
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) h; omega
  have hcop_phi : Nat.Coprime pub ((p - 1) * (q - 1)) := hcop_p1.mul_right hcop_q1
  set φ := (p - 1) * (q - 1)
  set priv := (Nat.gcdA pub φ % (φ : ℤ)).toNat
  have hbez : ((pub : ℤ) * (priv : ℤ)) % (φ : ℤ) = 1 % (φ : ℤ) := by
    have hg : (pub : ℤ) * Nat.gcdA pub φ + (φ : ℤ) * Nat.gcdB pub φ = 1 := by
      have := Nat.gcd_eq_gcd_ab pub φ
      rw [hcop_phi.gcd_eq_one] at this
      exact this.symm
    have hnn : 0 ≤ Nat.gcdA pub φ % (φ : ℤ) := Int.emod_nonneg _ (by omega)
    have hpriv_z : (priv : ℤ) = Nat.gcdA pub φ % (φ : ℤ) := Int.toNat_of_nonneg hnn
    rw [hpriv_z, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have h1 : (pub : ℤ) * Nat.gcdA pub φ = 1 - (φ : ℤ) * Nat.gcdB pub φ := by linarith
    rw [h1, sub_eq_add_neg, show -((φ : ℤ) * Nat.gcdB pub φ) = (φ : ℤ) * (-Nat.gcdB pub φ) by ring,
        Int.add_mul_emod_self_left]
  have hinv_p : p ≠ 2 → (pub * priv) % (p - 1) = 1 := by
    intro hp2
    have hgt1 : 1 < p - 1 := by have := hp.two_le; omega
    have h1_mod : (1 : ℤ) % (φ : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by
      have hq1 : 1 ≤ q - 1 := by have := hq.two_le; omega
      have : 1 < φ := by dsimp only [φ]; nlinarith
      omega)
    rw [h1_mod] at hbez
    have hnat : (pub * priv) % φ = 1 := by
      have hbez' : ((pub * priv % φ : ℕ) : ℤ) = (1 : ℕ) := by
        simpa [Int.natCast_mul, Int.natCast_emod] using hbez
      exact_mod_cast hbez'
    have hdvd : (p - 1) ∣ φ := ⟨q - 1, rfl⟩
    have hmod := Nat.mod_mod_of_dvd (pub * priv) hdvd
    rw [hnat, Nat.mod_eq_of_lt hgt1] at hmod
    exact hmod.symm
  have hinv_q : q ≠ 2 → (pub * priv) % (q - 1) = 1 := by
    intro hq2
    have hgt1 : 1 < q - 1 := by have := hq.two_le; omega
    have h1_mod : (1 : ℤ) % (φ : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by
      have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
      have : 1 < φ := by dsimp only [φ]; nlinarith
      omega)
    rw [h1_mod] at hbez
    have hnat : (pub * priv) % φ = 1 := by
      have hbez' : ((pub * priv % φ : ℕ) : ℤ) = (1 : ℕ) := by
        simpa [Int.natCast_mul, Int.natCast_emod] using hbez
      exact_mod_cast hbez'
    have hdvd : (q - 1) ∣ φ := ⟨p - 1, mul_comm _ _⟩
    have hmod := Nat.mod_mod_of_dvd (pub * priv) hdvd
    rw [hnat, Nat.mod_eq_of_lt hgt1] at hmod
    exact hmod.symm
  have hdec : ∀ x < p * q, (x ^ pub % (p * q)) ^ priv % (p * q) = x := by
    intro x hx
    have hmp : (x ^ pub % (p * q)) ^ priv ≡ x [MOD p] := by
      have h1 : x ^ pub % (p * q) ≡ x ^ pub % p [MOD p] := by
        change (x ^ pub % (p * q)) % p = (x ^ pub % p) % p
        rw [Nat.mod_mod_of_dvd _ ⟨q, rfl⟩, Nat.mod_mod]
      have h2 := h1.pow priv
      exact h2.trans (by
        change (x ^ pub % p) ^ priv % p = x % p
        by_cases hp2 : p = 2
        · subst hp2
          have hpos : 0 < pub := hpub.pos
          have hpriv_pos : 0 < priv := by
            by_contra h0
            have hze : priv = 0 := by omega
            have h1_mod : (1 : ℤ) % (φ : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by
              have hq3 : 3 ≤ q := by have := hq.two_le; omega
              dsimp only [φ]; omega)
            rw [hze, Nat.cast_zero, mul_zero, Int.zero_emod, h1_mod] at hbez
            exact absurd hbez (by decide)
          rw [← Nat.pow_mod, ← pow_mul]
          rcases Nat.mod_two_eq_zero_or_one x with hx0 | hx1
          · rw [Nat.pow_mod, hx0, zero_pow (Nat.mul_pos hpos hpriv_pos).ne', Nat.zero_mod]
          · rw [Nat.pow_mod, hx1, one_pow]; rfl
        · exact rsa_pow_mod_prime hp (hinv_p hp2))
    have hmq : (x ^ pub % (p * q)) ^ priv ≡ x [MOD q] := by
      have h1 : x ^ pub % (p * q) ≡ x ^ pub % q [MOD q] := by
        change (x ^ pub % (p * q)) % q = (x ^ pub % q) % q
        rw [Nat.mod_mod_of_dvd _ ⟨p, mul_comm _ _⟩, Nat.mod_mod]
      have h2 := h1.pow priv
      exact h2.trans (by
        change (x ^ pub % q) ^ priv % q = x % q
        by_cases hq2 : q = 2
        · subst hq2
          have hpos : 0 < pub := hpub.pos
          have hpriv_pos : 0 < priv := by
            by_contra h0
            have hze : priv = 0 := by omega
            have h1_mod : (1 : ℤ) % (φ : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by
              have hp3 : 3 ≤ p := by have := hp.two_le; omega
              dsimp only [φ]; omega)
            rw [hze, Nat.cast_zero, mul_zero, Int.zero_emod, h1_mod] at hbez
            exact absurd hbez (by decide)
          rw [← Nat.pow_mod, ← pow_mul]
          rcases Nat.mod_two_eq_zero_or_one x with hx0 | hx1
          · rw [Nat.pow_mod, hx0, zero_pow (Nat.mul_pos hpos hpriv_pos).ne', Nat.zero_mod]
          · rw [Nat.pow_mod, hx1, one_pow]; rfl
        · exact rsa_pow_mod_prime hq (hinv_q hq2))
    have hmpq := (Nat.modEq_and_modEq_iff_modEq_mul hcop_pq).mp ⟨hmp, hmq⟩
    change (x ^ pub % (p * q)) ^ priv % (p * q) = x % (p * q) at hmpq
    rw [Nat.mod_eq_of_lt hx] at hmpq
    exact hmpq
  intro x hx y hy heq
  have hx' : x < p * q := Finset.mem_range.mp hx
  have hy' : y < p * q := Finset.mem_range.mp hy
  dsimp only at heq
  rw [← hdec x hx', ← hdec y hy', heq]

/-- Average-case hardness of inverting iterated RSA `x ↦ x ^ (pub * pub) % (p * q)`. -/
def H1 : Prop :=
  let B := List Bool
  let I := ℕ × B × B × B × B
  let encRSA := fun p : I =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
      p.2.2.1.map some ++ [none] ++ p.2.2.2.1.map some ++ [none] ++ p.2.2.2.2.map some
  let val : B → ℕ := List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
  ∃ e : ℕ, ∀ (dblInv : I → B) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime encRSA id dblInv) →
    ∃ M : ℕ, ∀ m ≥ M,
      let P := (Finset.range (2 ^ m)).filter Nat.Prime
      let PP := (P ×ˢ P).filter (fun pq => pq.1 ≠ pq.2)
      let E := (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime
      1 / (m : ℚ) ^ e ≤
        (∑ pq ∈ PP, ∑ pub ∈ E, ∑ r : Fin (coins.eval m) → Bool,
          (((Finset.range (pq.1 * pq.2)).filter fun x =>
            val (dblInv (m, encodeNat (pq.1 * pq.2), encodeNat pub,
              encodeNat (x ^ (pub * pub) % (pq.1 * pq.2)), List.ofFn r)) ≠ x).card : ℚ) /
            ((pq.1 * pq.2 : ℕ) : ℚ)) /
          ((PP.card * E.card * 2 ^ coins.eval m : ℕ) : ℚ)

/-- Applying a polynomial-time RSA inverter twice (stripping trailing zeros between calls
so `encodeNat (val y)` is passed to the second call) preserves polynomial-time TM2 computability. -/
def H2 : Prop :=
  let B := List Bool
  let I := ℕ × B × B × B × B
  let encRSA := fun p : I =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
      p.2.2.1.map some ++ [none] ++ p.2.2.2.1.map some ++ [none] ++ p.2.2.2.2.map some
  let val : B → ℕ := List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
  ∀ rsaInv : I → B, Nonempty (TM2ComputableInPolyTime encRSA id rsaInv) →
    Nonempty (TM2ComputableInPolyTime encRSA id (fun p =>
      let mid := encodeNat (val (rsaInv p))
      rsaInv (p.1, p.2.1, p.2.2.1, mid, p.2.2.2.2)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1.H2 := by
  rintro ⟨e, hDbl⟩ hComp
  refine ⟨e + 1, fun rsaInv coins hInv => ?_⟩
  let val : List Bool → ℕ := List.foldr (fun b acc => 2 * acc + cond b 1 0) 0
  let dblInv := fun p : ℕ × List Bool × List Bool × List Bool × List Bool =>
    let mid := encodeNat (val (rsaInv p))
    rsaInv (p.1, p.2.1, p.2.2.1, mid, p.2.2.2.2)
  obtain ⟨M, hM⟩ := hDbl dblInv coins (hComp rsaInv hInv)
  refine ⟨max M 2, fun m hm => ?_⟩
  have hmM : M ≤ m := le_trans (le_max_left M 2) hm
  have hm2 : 2 ≤ m := le_trans (le_max_right M 2) hm
  have hdbl_m := hM m hmM
  set P := (Finset.range (2 ^ m)).filter Nat.Prime
  set PP := (P ×ˢ P).filter (fun pq => pq.1 ≠ pq.2)
  set E := (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter Nat.Prime
  have hterm : ∀ pq ∈ PP, ∀ pub ∈ E, ∀ r : Fin (coins.eval m) → Bool,
      (((Finset.range (pq.1 * pq.2)).filter fun x =>
        val (dblInv (m, encodeNat (pq.1 * pq.2), encodeNat pub,
          encodeNat (x ^ (pub * pub) % (pq.1 * pq.2)), List.ofFn r)) ≠ x).card : ℚ) /
        ((pq.1 * pq.2 : ℕ) : ℚ) ≤
      2 * ((((Finset.range (pq.1 * pq.2)).filter fun x =>
        val (rsaInv (m, encodeNat (pq.1 * pq.2), encodeNat pub,
          encodeNat (x ^ pub % (pq.1 * pq.2)), List.ofFn r)) ≠ x).card : ℚ) /
        ((pq.1 * pq.2 : ℕ) : ℚ)) := by
    intro pq hpq pub hpub r
    have hmemPP := Finset.mem_filter.mp hpq
    have hne : pq.1 ≠ pq.2 := hmemPP.2
    obtain ⟨hp_mem, hq_mem⟩ := Finset.mem_product.mp hmemPP.1
    have hp : pq.1.Prime := (Finset.mem_filter.mp hp_mem).2
    have hq : pq.2.Prime := (Finset.mem_filter.mp hq_mem).2
    have hp_lt2m : pq.1 < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hp_mem).1
    have hq_lt2m : pq.2 < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hq_mem).1
    have hpub_p : pub.Prime := (Finset.mem_filter.mp hpub).2
    have h2m_le : 2 ^ m ≤ pub := (Finset.mem_Ico.mp (Finset.mem_filter.mp hpub).1).1
    set N := pq.1 * pq.2
    have hN_pos : 0 < N := Nat.mul_pos hp.pos hq.pos
    let enc : ℕ → ℕ := fun x => x ^ pub % N
    let f : ℕ → ℕ := fun y =>
      val (rsaInv (m, encodeNat N, encodeNat pub, encodeNat y, List.ofFn r))
    let S1 := (Finset.range N).filter fun x => f (enc x) ≠ x
    let S2 := (Finset.range N).filter fun x => f (enc (enc x)) ≠ enc x
    let SD := (Finset.range N).filter fun x =>
      val (dblInv (m, encodeNat N, encodeNat pub,
        encodeNat (x ^ (pub * pub) % N), List.ofFn r)) ≠ x
    have hsub : SD ⊆ S2 ∪ S1 := by
      intro x hx
      simp only [SD, Finset.mem_filter] at hx
      have hpow_eq : x ^ (pub * pub) % N = enc (enc x) := by
        dsimp only [enc]
        rw [pow_mul, Nat.pow_mod]
      rw [hpow_eq] at hx
      by_cases hmid : f (enc (enc x)) = enc x
      · apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨hx.1, ?_⟩
        intro hfx
        apply hx.2
        change f (f (enc (enc x))) = x
        rw [hmid, hfx]
      · apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨hx.1, hmid⟩
    have hinj : Set.InjOn enc (Finset.range N : Set ℕ) :=
      rsa_enc_inj hp hq hne hpub_p (lt_of_lt_of_le hp_lt2m h2m_le) (lt_of_lt_of_le hq_lt2m h2m_le)
    have hcard_S2 : S2.card ≤ S1.card := by
      have himg : S2.image enc ⊆ S1 := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        have hx' := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hN_pos), hx'.2⟩
      have hcard_eq : (S2.image enc).card = S2.card :=
        Finset.card_image_of_injOn (hinj.mono fun x hx => (Finset.mem_filter.mp hx).1)
      rw [← hcard_eq]
      exact Finset.card_le_card himg
    have hcard_le : SD.card ≤ 2 * S1.card := by
      calc SD.card ≤ (S2 ∪ S1).card := Finset.card_le_card hsub
        _ ≤ S2.card + S1.card := Finset.card_union_le _ _
        _ ≤ S1.card + S1.card := Nat.add_le_add_right hcard_S2 _
        _ = 2 * S1.card := by ring
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hcard_le
  have hsum_le :
      (∑ pq ∈ PP, ∑ pub ∈ E, ∑ r : Fin (coins.eval m) → Bool,
        (((Finset.range (pq.1 * pq.2)).filter fun x =>
          val (dblInv (m, encodeNat (pq.1 * pq.2), encodeNat pub,
            encodeNat (x ^ (pub * pub) % (pq.1 * pq.2)), List.ofFn r)) ≠ x).card : ℚ) /
          ((pq.1 * pq.2 : ℕ) : ℚ)) ≤
      2 * (∑ pq ∈ PP, ∑ pub ∈ E, ∑ r : Fin (coins.eval m) → Bool,
        (((Finset.range (pq.1 * pq.2)).filter fun x =>
          val (rsaInv (m, encodeNat (pq.1 * pq.2), encodeNat pub,
            encodeNat (x ^ pub % (pq.1 * pq.2)), List.ofFn r)) ≠ x).card : ℚ) /
          ((pq.1 * pq.2 : ℕ) : ℚ)) := by
    calc _ ≤ ∑ pq ∈ PP, ∑ pub ∈ E, ∑ r : Fin (coins.eval m) → Bool,
          2 * ((((Finset.range (pq.1 * pq.2)).filter fun x =>
            val (rsaInv (m, encodeNat (pq.1 * pq.2), encodeNat pub,
              encodeNat (x ^ pub % (pq.1 * pq.2)), List.ofFn r)) ≠ x).card : ℚ) /
            ((pq.1 * pq.2 : ℕ) : ℚ)) :=
          Finset.sum_le_sum fun pq hpq => Finset.sum_le_sum fun pub hpub =>
            Finset.sum_le_sum fun r _ => hterm pq hpq pub hpub r
      _ = _ := by simp only [← Finset.mul_sum]
  have hdiv_le :
      1 / (m : ℚ) ^ e ≤
      2 * ((∑ pq ∈ PP, ∑ pub ∈ E, ∑ r : Fin (coins.eval m) → Bool,
        (((Finset.range (pq.1 * pq.2)).filter fun x =>
          val (rsaInv (m, encodeNat (pq.1 * pq.2), encodeNat pub,
            encodeNat (x ^ pub % (pq.1 * pq.2)), List.ofFn r)) ≠ x).card : ℚ) /
          ((pq.1 * pq.2 : ℕ) : ℚ)) /
        ((PP.card * E.card * 2 ^ coins.eval m : ℕ) : ℚ)) := by
    have h1 := hdbl_m.trans (div_le_div_of_nonneg_right hsum_le (by positivity))
    simpa [mul_div_assoc] using h1
  have hm_ge2 : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm2
  have hm_pos : (0 : ℚ) < (m : ℚ) := by linarith
  have hme_pos : (0 : ℚ) < (m : ℚ) ^ e := by positivity
  have hstep : 1 / (m : ℚ) ^ (e + 1) ≤ (1 / 2 : ℚ) * (1 / (m : ℚ) ^ e) := by
    rw [pow_succ, show (1 / 2 : ℚ) * (1 / (m : ℚ) ^ e) = 1 / (2 * (m : ℚ) ^ e) by ring]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  linarith

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1_H2_R3
