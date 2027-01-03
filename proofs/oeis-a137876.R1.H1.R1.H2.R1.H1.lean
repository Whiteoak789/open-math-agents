import OMAReductions.R_oeis_a137876_R1_H1_R1_H2_R1

/-!
# OEIS A137876, multiples of three with 307 < m ≤ 614

For each t from 103 through 204 we certify consecutive primes p,q with
q = p + 6t. The first multiple of 18 strictly after p is interior, since
it is at most p + 18. Thus the half gap at this multiple is m = 3t.

Candidate endpoints from the A000230 table by Brian Kehrig with these
terms from Hugo Pfoertner (https://oeis.org/A000230/b000230.txt).
We need no minimality claim. We check both endpoints with Lucas
certificates and supply a proper divisor for every intervening odd number.

I reused the certificate method from my submission #443387 on A362466.
The generic verification lemmas are adapted from
https://github.com/lefttosolve2/open-math-agents/blob/edc7f7bcd87cc7adabb3a91ab2aab9adc690bbee/proofs/oeis-a362466.R1.H1.R1.H1.lean
with a larger bit bound.
-/

namespace A137876Gaps

private lemma beq_eq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

private lemma ne_of_beq_eq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
  intro heq
  subst heq
  have htrue : Nat.beq a a = true := by simp
  rw [htrue] at h
  cases h

private def blt (a b : ℕ) : Bool := Nat.ble (a + 1) b

private lemma lt_of_blt {a b : ℕ} (h : blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private def IsNextPrime (p q : ℕ) : Prop :=
  p < q ∧ q.Prime ∧ ∀ x : ℕ, p < x → x < q → ¬ x.Prime

private def checkOddChunk (cur : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds =>
    blt 1 d && (blt d cur && (Nat.beq (cur % d) 0 && checkOddChunk (cur + 2) ds))

private lemma checkOddChunk_sound :
    ∀ (ds : List ℕ) (cur : ℕ), checkOddChunk cur ds = true →
      ∀ j : ℕ, j < ds.length → ¬ (cur + 2 * j).Prime
  | [], _, _, j, hj => by simp at hj
  | d :: ds, cur, h, j, hj => by
    unfold checkOddChunk at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨h1d, hdcur, hmod, hrest⟩
    have h1d' : 1 < d := lt_of_blt h1d
    have hdcur' : d < cur := lt_of_blt hdcur
    have hmod' : cur % d = 0 := Nat.eq_of_beq_eq_true hmod
    cases j with
    | zero =>
      simp only [mul_zero, add_zero]
      intro hp
      have hdvd : d ∣ cur := Nat.dvd_of_mod_eq_zero hmod'
      rcases hp.eq_one_or_self_of_dvd d hdvd with heq | heq <;> omega
    | succ j' =>
      have hj' : j' < ds.length := by simpa using hj
      have hstep : cur + 2 * (j' + 1) = (cur + 2) + 2 * j' := by omega
      rw [hstep]
      exact checkOddChunk_sound ds (cur + 2) hrest j' hj'

private lemma odd_range_append {cur a b : ℕ}
    (ha : ∀ j : ℕ, j < a → ¬ (cur + 2 * j).Prime)
    (hb : ∀ j : ℕ, j < b → ¬ (cur + 2 * a + 2 * j).Prime) :
    ∀ j : ℕ, j < a + b → ¬ (cur + 2 * j).Prime := by
  intro j hj
  by_cases hja : j < a
  · exact ha j hja
  · have hsub : cur + 2 * j = cur + 2 * a + 2 * (j - a) := by omega
    rw [hsub]
    exact hb (j - a) (by omega)

private lemma isNextPrime_of_odd {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) (hlt : p < q)
    (hodd : ∀ j : ℕ, j < (q - p) / 2 - 1 → ¬ (p + 2 + 2 * j).Prime) :
    IsNextPrime p q := by
  refine ⟨hlt, hq, ?_⟩
  intro x hpx hxq hxp
  have hp2 : 2 < p := by
    have := hp.two_le
    omega
  rcases hxp.eq_two_or_odd with hx2 | hxodd
  · omega
  · have hstep : x = p + 2 + 2 * ((x - (p + 2)) / 2) := by omega
    rw [hstep] at hxp
    exact hodd ((x - (p + 2)) / 2) (by omega) hxp

private def powMod : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if Nat.beq e 0 then 1 % m
    else
      let r := powMod fuel ((b * b) % m) (e / 2) m
      if Nat.beq (e % 2) 1 then (b * r) % m else r

private lemma powMod_eq : ∀ (fuel b e m : ℕ), e < 2 ^ fuel →
    powMod fuel b e m = b ^ e % m
  | 0, b, e, m, h => by
    have he : e = 0 := by simpa using h
    subst he
    simp [powMod]
  | fuel + 1, b, e, m, h => by
    unfold powMod
    by_cases he : e = 0
    · subst he; simp
    · rw [beq_eq_false_of_ne he]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hhalf : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at h
        omega
      rw [powMod_eq fuel ((b * b) % m) (e / 2) m hhalf]
      have hsq : ((b * b) % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
        rw [← Nat.pow_mod, ← sq, ← pow_mul]
      rw [hsq]
      by_cases hodd : e % 2 = 1
      · have h1 : Nat.beq (e % 2) 1 = true := by rw [hodd]; rfl
        rw [h1]
        simp only [↓reduceIte]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ',
          show 2 * (e / 2) + 1 = e by omega]
      · rw [beq_eq_false_of_ne hodd]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show 2 * (e / 2) = e by omega]

private def prodPow : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e) :: fs => q ^ e * prodPow fs

private def allPrimes : List (ℕ × ℕ) → Prop
  | [] => True
  | (q, _) :: fs => q.Prime ∧ allPrimes fs

private lemma exists_mem_prime_dvd_of_prodPow :
    ∀ (fs : List (ℕ × ℕ)) (q : ℕ), allPrimes fs → q.Prime → q ∣ prodPow fs →
      ∃ qe ∈ fs, qe.1 = q
  | [], q, _, hq, hdvd =>
    absurd (Nat.dvd_one.mp hdvd) hq.ne_one
  | (r, e) :: fs, q, ⟨hr, hrest⟩, hq, hdvd => by
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hqr : q ∣ r := hq.dvd_of_dvd_pow h1
      rcases hr.eq_one_or_self_of_dvd q hqr with hq1 | hqe
      · exact absurd hq1 hq.ne_one
      · exact ⟨(r, e), by simp, hqe.symm⟩
    · obtain ⟨qe, hqe_mem, hqe_eq⟩ := exists_mem_prime_dvd_of_prodPow fs q hrest hq h2
      exact ⟨qe, by simp [hqe_mem], hqe_eq⟩

private def checkFacs (p a : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (q, _) :: fs =>
    !Nat.beq (powMod 60 a ((p - 1) / q) p) 1 && checkFacs p a fs

private lemma checkFacs_sound {p a : ℕ} (hpmax : p ≤ 1152921504606846975) :
    ∀ (fs : List (ℕ × ℕ)), checkFacs p a fs = true →
      ∀ qe ∈ fs, a ^ ((p - 1) / qe.1) % p ≠ 1
  | [], _, _, hmem => by simp at hmem
  | (q, e) :: fs, h, qe, hmem => by
    unfold checkFacs at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨hhead, hrest⟩
    rcases List.mem_cons.mp hmem with rfl | htail
    · have hbound : (p - 1) / q < 2 ^ 60 := by
        have hle : (p - 1) / q ≤ p - 1 := Nat.div_le_self _ _
        omega
      rw [← powMod_eq 60 a ((p - 1) / q) p hbound]
      exact ne_of_beq_eq_false hhead
    · exact checkFacs_sound hpmax fs hrest qe htail

private def checkLucas (p a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.ble 2 p &&
  (Nat.ble p 1152921504606846975 &&
  (Nat.beq (powMod 60 a (p - 1) p) 1 &&
  (Nat.beq (prodPow fs) (p - 1) &&
  checkFacs p a fs)))

private lemma prime_of_lucas {p a : ℕ} {fs : List (ℕ × ℕ)}
    (hchk : checkLucas p a fs = true) (hprimes : allPrimes fs) : p.Prime := by
  unfold checkLucas at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hp2b, hpmaxb, hpow1b, hprodb, hfacsb⟩
  have hp2 : 2 ≤ p := Nat.le_of_ble_eq_true hp2b
  have hpmax : p ≤ 1152921504606846975 := Nat.le_of_ble_eq_true hpmaxb
  have hpow1 : a ^ (p - 1) % p = 1 := by
    rw [← powMod_eq 60 a (p - 1) p (by omega)]
    exact Nat.eq_of_beq_eq_true hpow1b
  have hprod : prodPow fs = p - 1 := Nat.eq_of_beq_eq_true hprodb
  have hfacs := checkFacs_sound hpmax fs hfacsb
  haveI : NeZero p := ⟨by omega⟩
  have hp1 : 1 < p := by omega
  have hcast_eq : ∀ n : ℕ, (n : ZMod p) = 1 ↔ n % p = 1 := by
    intro n
    rw [show (1 : ZMod p) = ((1 : ℕ) : ZMod p) by norm_cast,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp1]
  have h1 : (a : ZMod p) ^ (p - 1) = 1 := by
    rw [← Nat.cast_pow, hcast_eq]
    exact hpow1
  let u : (ZMod p)ˣ := Units.mkOfMulEqOne (a : ZMod p) ((a : ZMod p) ^ (p - 2)) (by
    rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
    exact h1)
  have hu_pow : u ^ (p - 1) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact h1
  have hdvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hord : orderOf u = p - 1 := by
    have hle : orderOf u ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
    by_contra hne
    obtain ⟨k, hk⟩ := hdvd
    have hk2 : 2 ≤ k := by
      cases k with
      | zero => rw [mul_zero] at hk; omega
      | succ k' =>
        cases k' with
        | zero => exact absurd (by simpa using hk.symm) hne
        | succ _ => omega
    obtain ⟨q, hq_prime, hq_dvd_k⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have hq_dvd : q ∣ p - 1 := by rw [hk]; exact dvd_mul_of_dvd_right hq_dvd_k _
    have hq_dvd_prod : q ∣ prodPow fs := by rwa [hprod]
    obtain ⟨⟨r, e⟩, hmem, hreq⟩ := exists_mem_prime_dvd_of_prodPow fs q hprimes hq_prime hq_dvd_prod
    dsimp only at hreq
    subst r
    have hne1 := hfacs (q, e) hmem
    obtain ⟨m, hm⟩ := hq_dvd_k
    have hdiv : (p - 1) / q = orderOf u * m := by
      rw [hk, hm, show orderOf u * (q * m) = q * (orderOf u * m) by ring,
        Nat.mul_div_cancel_left _ hq_prime.pos]
    have hup : u ^ ((p - 1) / q) = 1 := by
      rw [hdiv, pow_mul, pow_orderOf_eq_one, one_pow]
    have hzp : (a : ZMod p) ^ ((p - 1) / q) = 1 := by
      have hval := congrArg Units.val hup
      rwa [Units.val_pow_eq_pow_val, Units.val_one] at hval
    rw [← Nat.cast_pow, hcast_eq] at hzp
    exact hne1 hzp
  have hdvd_tot : p - 1 ∣ p.totient := by
    rw [← hord, ← ZMod.card_units_eq_totient p]
    exact orderOf_dvd_card
  have htot_ge : p - 1 ≤ p.totient :=
    Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hdvd_tot
  by_contra hnp
  have hd_prime : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
  have hd_dvd : Nat.minFac p ∣ p := Nat.minFac_dvd p
  have hd_lt : Nat.minFac p < p :=
    lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd_dvd) (fun heq => hnp (heq ▸ hd_prime))
  have hd_pos : 0 < Nat.minFac p := hd_prime.pos
  have hsub : (Finset.range p).filter p.Coprime ⊆
      ((Finset.range p).erase 0).erase (Nat.minFac p) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase] at hx ⊢
    refine ⟨?_, ?_, hx.1⟩
    · intro hxd; subst hxd
      have hgcd : Nat.minFac p ∣ Nat.gcd p (Nat.minFac p) := Nat.dvd_gcd hd_dvd (dvd_refl _)
      rw [hx.2.gcd_eq_one] at hgcd
      exact hd_prime.ne_one (Nat.dvd_one.mp hgcd)
    · intro hx0; subst hx0
      have : p = 1 := by simpa using hx.2
      omega
  have hcard : p.totient ≤ (((Finset.range p).erase 0).erase (Nat.minFac p)).card := by
    rw [Nat.totient_eq_card_coprime]
    exact Finset.card_le_card hsub
  have h0_mem : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
  have hd_mem : Nat.minFac p ∈ (Finset.range p).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hd_lt⟩
  rw [Finset.card_erase_of_mem hd_mem, Finset.card_erase_of_mem h0_mem,
    Finset.card_range] at hcard
  omega


private def Span (a b : ℕ) : Prop :=
  ∀ t : ℕ, a ≤ t → t ≤ b → ∃ p q : ℕ, p.Prime ∧ IsNextPrime p q ∧ p + 6*t = q

private lemma join {a b c : ℕ} (left : Span a b) (right : Span (b+1) c) :
    Span a c := by
  intro t h k
  by_cases u : t ≤ b
  · exact left t h u
  · exact right t (by omega) k

private lemma pair (t : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpodd : p % 2 = 1) (hqodd : q % 2 = 1) (hlt : Nat.ble (p+1) q = true)
    (heq : p + 6*t = q)
    (hodd : ∀ j : ℕ, j < (q - p) / 2 - 1 → ¬ (p + 2 + 2 * j).Prime) :
    Span t t := by
  intro i hi hi'
  obtain rfl : i = t := le_antisymm hi' hi
  exact ⟨p, q, hp, isNextPrime_of_odd hp hq hpodd hqodd
    (Nat.le_of_ble_eq_true hlt) hodd, heq⟩

private lemma p2 : Nat.Prime 2 := Nat.prime_two
private lemma p3 : Nat.Prime 3 := prime_of_lucas (a := 2) (fs := [(2,1)]) rfl ⟨p2,trivial⟩
private lemma p5 : Nat.Prime 5 := prime_of_lucas (a := 2) (fs := [(2,2)]) rfl ⟨p2,trivial⟩
private lemma p7 : Nat.Prime 7 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1)]) rfl ⟨p2,p3,trivial⟩
private lemma p11 : Nat.Prime 11 := prime_of_lucas (a := 2) (fs := [(2,1),(5,1)]) rfl ⟨p2,p5,trivial⟩
private lemma p13 : Nat.Prime 13 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1)]) rfl ⟨p2,p3,trivial⟩
private lemma p17 : Nat.Prime 17 := prime_of_lucas (a := 3) (fs := [(2,4)]) rfl ⟨p2,trivial⟩
private lemma p19 : Nat.Prime 19 := prime_of_lucas (a := 2) (fs := [(2,1),(3,2)]) rfl ⟨p2,p3,trivial⟩
private lemma p23 : Nat.Prime 23 := prime_of_lucas (a := 5) (fs := [(2,1),(11,1)]) rfl ⟨p2,p11,trivial⟩
private lemma p29 : Nat.Prime 29 := prime_of_lucas (a := 2) (fs := [(2,2),(7,1)]) rfl ⟨p2,p7,trivial⟩
private lemma p31 : Nat.Prime 31 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(5,1)]) rfl ⟨p2,p3,p5,trivial⟩
private lemma p37 : Nat.Prime 37 := prime_of_lucas (a := 2) (fs := [(2,2),(3,2)]) rfl ⟨p2,p3,trivial⟩
private lemma p41 : Nat.Prime 41 := prime_of_lucas (a := 6) (fs := [(2,3),(5,1)]) rfl ⟨p2,p5,trivial⟩
private lemma p43 : Nat.Prime 43 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(7,1)]) rfl ⟨p2,p3,p7,trivial⟩
private lemma p47 : Nat.Prime 47 := prime_of_lucas (a := 5) (fs := [(2,1),(23,1)]) rfl ⟨p2,p23,trivial⟩
private lemma p53 : Nat.Prime 53 := prime_of_lucas (a := 2) (fs := [(2,2),(13,1)]) rfl ⟨p2,p13,trivial⟩
private lemma p59 : Nat.Prime 59 := prime_of_lucas (a := 2) (fs := [(2,1),(29,1)]) rfl ⟨p2,p29,trivial⟩
private lemma p61 : Nat.Prime 61 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(5,1)]) rfl ⟨p2,p3,p5,trivial⟩
private lemma p67 : Nat.Prime 67 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(11,1)]) rfl ⟨p2,p3,p11,trivial⟩
private lemma p71 : Nat.Prime 71 := prime_of_lucas (a := 7) (fs := [(2,1),(5,1),(7,1)]) rfl ⟨p2,p5,p7,trivial⟩
private lemma p73 : Nat.Prime 73 := prime_of_lucas (a := 5) (fs := [(2,3),(3,2)]) rfl ⟨p2,p3,trivial⟩
private lemma p79 : Nat.Prime 79 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(13,1)]) rfl ⟨p2,p3,p13,trivial⟩
private lemma p83 : Nat.Prime 83 := prime_of_lucas (a := 2) (fs := [(2,1),(41,1)]) rfl ⟨p2,p41,trivial⟩
private lemma p89 : Nat.Prime 89 := prime_of_lucas (a := 3) (fs := [(2,3),(11,1)]) rfl ⟨p2,p11,trivial⟩
private lemma p97 : Nat.Prime 97 := prime_of_lucas (a := 5) (fs := [(2,5),(3,1)]) rfl ⟨p2,p3,trivial⟩
private lemma p101 : Nat.Prime 101 := prime_of_lucas (a := 2) (fs := [(2,2),(5,2)]) rfl ⟨p2,p5,trivial⟩
private lemma p103 : Nat.Prime 103 := prime_of_lucas (a := 5) (fs := [(2,1),(3,1),(17,1)]) rfl ⟨p2,p3,p17,trivial⟩
private lemma p107 : Nat.Prime 107 := prime_of_lucas (a := 2) (fs := [(2,1),(53,1)]) rfl ⟨p2,p53,trivial⟩
private lemma p109 : Nat.Prime 109 := prime_of_lucas (a := 6) (fs := [(2,2),(3,3)]) rfl ⟨p2,p3,trivial⟩
private lemma p113 : Nat.Prime 113 := prime_of_lucas (a := 3) (fs := [(2,4),(7,1)]) rfl ⟨p2,p7,trivial⟩
private lemma p127 : Nat.Prime 127 := prime_of_lucas (a := 3) (fs := [(2,1),(3,2),(7,1)]) rfl ⟨p2,p3,p7,trivial⟩
private lemma p131 : Nat.Prime 131 := prime_of_lucas (a := 2) (fs := [(2,1),(5,1),(13,1)]) rfl ⟨p2,p5,p13,trivial⟩
private lemma p137 : Nat.Prime 137 := prime_of_lucas (a := 3) (fs := [(2,3),(17,1)]) rfl ⟨p2,p17,trivial⟩
private lemma p139 : Nat.Prime 139 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(23,1)]) rfl ⟨p2,p3,p23,trivial⟩
private lemma p149 : Nat.Prime 149 := prime_of_lucas (a := 2) (fs := [(2,2),(37,1)]) rfl ⟨p2,p37,trivial⟩
private lemma p151 : Nat.Prime 151 := prime_of_lucas (a := 6) (fs := [(2,1),(3,1),(5,2)]) rfl ⟨p2,p3,p5,trivial⟩
private lemma p157 : Nat.Prime 157 := prime_of_lucas (a := 5) (fs := [(2,2),(3,1),(13,1)]) rfl ⟨p2,p3,p13,trivial⟩
private lemma p163 : Nat.Prime 163 := prime_of_lucas (a := 2) (fs := [(2,1),(3,4)]) rfl ⟨p2,p3,trivial⟩
private lemma p167 : Nat.Prime 167 := prime_of_lucas (a := 5) (fs := [(2,1),(83,1)]) rfl ⟨p2,p83,trivial⟩
private lemma p173 : Nat.Prime 173 := prime_of_lucas (a := 2) (fs := [(2,2),(43,1)]) rfl ⟨p2,p43,trivial⟩
private lemma p179 : Nat.Prime 179 := prime_of_lucas (a := 2) (fs := [(2,1),(89,1)]) rfl ⟨p2,p89,trivial⟩
private lemma p181 : Nat.Prime 181 := prime_of_lucas (a := 2) (fs := [(2,2),(3,2),(5,1)]) rfl ⟨p2,p3,p5,trivial⟩
private lemma p191 : Nat.Prime 191 := prime_of_lucas (a := 19) (fs := [(2,1),(5,1),(19,1)]) rfl ⟨p2,p5,p19,trivial⟩
private lemma p193 : Nat.Prime 193 := prime_of_lucas (a := 5) (fs := [(2,6),(3,1)]) rfl ⟨p2,p3,trivial⟩
private lemma p197 : Nat.Prime 197 := prime_of_lucas (a := 2) (fs := [(2,2),(7,2)]) rfl ⟨p2,p7,trivial⟩
private lemma p199 : Nat.Prime 199 := prime_of_lucas (a := 3) (fs := [(2,1),(3,2),(11,1)]) rfl ⟨p2,p3,p11,trivial⟩
private lemma p211 : Nat.Prime 211 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(5,1),(7,1)]) rfl ⟨p2,p3,p5,p7,trivial⟩
private lemma p223 : Nat.Prime 223 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(37,1)]) rfl ⟨p2,p3,p37,trivial⟩
private lemma p227 : Nat.Prime 227 := prime_of_lucas (a := 2) (fs := [(2,1),(113,1)]) rfl ⟨p2,p113,trivial⟩
private lemma p229 : Nat.Prime 229 := prime_of_lucas (a := 6) (fs := [(2,2),(3,1),(19,1)]) rfl ⟨p2,p3,p19,trivial⟩
private lemma p233 : Nat.Prime 233 := prime_of_lucas (a := 3) (fs := [(2,3),(29,1)]) rfl ⟨p2,p29,trivial⟩
private lemma p239 : Nat.Prime 239 := prime_of_lucas (a := 7) (fs := [(2,1),(7,1),(17,1)]) rfl ⟨p2,p7,p17,trivial⟩
private lemma p241 : Nat.Prime 241 := prime_of_lucas (a := 7) (fs := [(2,4),(3,1),(5,1)]) rfl ⟨p2,p3,p5,trivial⟩
private lemma p251 : Nat.Prime 251 := prime_of_lucas (a := 6) (fs := [(2,1),(5,3)]) rfl ⟨p2,p5,trivial⟩
private lemma p257 : Nat.Prime 257 := prime_of_lucas (a := 3) (fs := [(2,8)]) rfl ⟨p2,trivial⟩
private lemma p263 : Nat.Prime 263 := prime_of_lucas (a := 5) (fs := [(2,1),(131,1)]) rfl ⟨p2,p131,trivial⟩
private lemma p269 : Nat.Prime 269 := prime_of_lucas (a := 2) (fs := [(2,2),(67,1)]) rfl ⟨p2,p67,trivial⟩
private lemma p271 : Nat.Prime 271 := prime_of_lucas (a := 6) (fs := [(2,1),(3,3),(5,1)]) rfl ⟨p2,p3,p5,trivial⟩
private lemma p277 : Nat.Prime 277 := prime_of_lucas (a := 5) (fs := [(2,2),(3,1),(23,1)]) rfl ⟨p2,p3,p23,trivial⟩
private lemma p281 : Nat.Prime 281 := prime_of_lucas (a := 3) (fs := [(2,3),(5,1),(7,1)]) rfl ⟨p2,p5,p7,trivial⟩
private lemma p283 : Nat.Prime 283 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(47,1)]) rfl ⟨p2,p3,p47,trivial⟩
private lemma p307 : Nat.Prime 307 := prime_of_lucas (a := 5) (fs := [(2,1),(3,2),(17,1)]) rfl ⟨p2,p3,p17,trivial⟩
private lemma p311 : Nat.Prime 311 := prime_of_lucas (a := 17) (fs := [(2,1),(5,1),(31,1)]) rfl ⟨p2,p5,p31,trivial⟩
private lemma p313 : Nat.Prime 313 := prime_of_lucas (a := 10) (fs := [(2,3),(3,1),(13,1)]) rfl ⟨p2,p3,p13,trivial⟩
private lemma p317 : Nat.Prime 317 := prime_of_lucas (a := 2) (fs := [(2,2),(79,1)]) rfl ⟨p2,p79,trivial⟩
private lemma p331 : Nat.Prime 331 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(5,1),(11,1)]) rfl ⟨p2,p3,p5,p11,trivial⟩
private lemma p337 : Nat.Prime 337 := prime_of_lucas (a := 10) (fs := [(2,4),(3,1),(7,1)]) rfl ⟨p2,p3,p7,trivial⟩
private lemma p347 : Nat.Prime 347 := prime_of_lucas (a := 2) (fs := [(2,1),(173,1)]) rfl ⟨p2,p173,trivial⟩
private lemma p353 : Nat.Prime 353 := prime_of_lucas (a := 3) (fs := [(2,5),(11,1)]) rfl ⟨p2,p11,trivial⟩
private lemma p359 : Nat.Prime 359 := prime_of_lucas (a := 7) (fs := [(2,1),(179,1)]) rfl ⟨p2,p179,trivial⟩
private lemma p373 : Nat.Prime 373 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(31,1)]) rfl ⟨p2,p3,p31,trivial⟩
private lemma p383 : Nat.Prime 383 := prime_of_lucas (a := 5) (fs := [(2,1),(191,1)]) rfl ⟨p2,p191,trivial⟩
private lemma p389 : Nat.Prime 389 := prime_of_lucas (a := 2) (fs := [(2,2),(97,1)]) rfl ⟨p2,p97,trivial⟩
private lemma p397 : Nat.Prime 397 := prime_of_lucas (a := 5) (fs := [(2,2),(3,2),(11,1)]) rfl ⟨p2,p3,p11,trivial⟩
private lemma p401 : Nat.Prime 401 := prime_of_lucas (a := 3) (fs := [(2,4),(5,2)]) rfl ⟨p2,p5,trivial⟩
private lemma p409 : Nat.Prime 409 := prime_of_lucas (a := 21) (fs := [(2,3),(3,1),(17,1)]) rfl ⟨p2,p3,p17,trivial⟩
private lemma p419 : Nat.Prime 419 := prime_of_lucas (a := 2) (fs := [(2,1),(11,1),(19,1)]) rfl ⟨p2,p11,p19,trivial⟩
private lemma p421 : Nat.Prime 421 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(5,1),(7,1)]) rfl ⟨p2,p3,p5,p7,trivial⟩
private lemma p431 : Nat.Prime 431 := prime_of_lucas (a := 7) (fs := [(2,1),(5,1),(43,1)]) rfl ⟨p2,p5,p43,trivial⟩
private lemma p433 : Nat.Prime 433 := prime_of_lucas (a := 5) (fs := [(2,4),(3,3)]) rfl ⟨p2,p3,trivial⟩
private lemma p439 : Nat.Prime 439 := prime_of_lucas (a := 15) (fs := [(2,1),(3,1),(73,1)]) rfl ⟨p2,p3,p73,trivial⟩
private lemma p443 : Nat.Prime 443 := prime_of_lucas (a := 2) (fs := [(2,1),(13,1),(17,1)]) rfl ⟨p2,p13,p17,trivial⟩
private lemma p449 : Nat.Prime 449 := prime_of_lucas (a := 3) (fs := [(2,6),(7,1)]) rfl ⟨p2,p7,trivial⟩
private lemma p457 : Nat.Prime 457 := prime_of_lucas (a := 13) (fs := [(2,3),(3,1),(19,1)]) rfl ⟨p2,p3,p19,trivial⟩
private lemma p461 : Nat.Prime 461 := prime_of_lucas (a := 2) (fs := [(2,2),(5,1),(23,1)]) rfl ⟨p2,p5,p23,trivial⟩
private lemma p463 : Nat.Prime 463 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(7,1),(11,1)]) rfl ⟨p2,p3,p7,p11,trivial⟩
private lemma p479 : Nat.Prime 479 := prime_of_lucas (a := 13) (fs := [(2,1),(239,1)]) rfl ⟨p2,p239,trivial⟩
private lemma p487 : Nat.Prime 487 := prime_of_lucas (a := 3) (fs := [(2,1),(3,5)]) rfl ⟨p2,p3,trivial⟩
private lemma p491 : Nat.Prime 491 := prime_of_lucas (a := 2) (fs := [(2,1),(5,1),(7,2)]) rfl ⟨p2,p5,p7,trivial⟩
private lemma p499 : Nat.Prime 499 := prime_of_lucas (a := 7) (fs := [(2,1),(3,1),(83,1)]) rfl ⟨p2,p3,p83,trivial⟩
private lemma p503 : Nat.Prime 503 := prime_of_lucas (a := 5) (fs := [(2,1),(251,1)]) rfl ⟨p2,p251,trivial⟩
private lemma p509 : Nat.Prime 509 := prime_of_lucas (a := 2) (fs := [(2,2),(127,1)]) rfl ⟨p2,p127,trivial⟩
private lemma p521 : Nat.Prime 521 := prime_of_lucas (a := 3) (fs := [(2,3),(5,1),(13,1)]) rfl ⟨p2,p5,p13,trivial⟩
private lemma p523 : Nat.Prime 523 := prime_of_lucas (a := 2) (fs := [(2,1),(3,2),(29,1)]) rfl ⟨p2,p3,p29,trivial⟩
private lemma p557 : Nat.Prime 557 := prime_of_lucas (a := 2) (fs := [(2,2),(139,1)]) rfl ⟨p2,p139,trivial⟩
private lemma p563 : Nat.Prime 563 := prime_of_lucas (a := 2) (fs := [(2,1),(281,1)]) rfl ⟨p2,p281,trivial⟩
private lemma p569 : Nat.Prime 569 := prime_of_lucas (a := 3) (fs := [(2,3),(71,1)]) rfl ⟨p2,p71,trivial⟩
private lemma p571 : Nat.Prime 571 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(5,1),(19,1)]) rfl ⟨p2,p3,p5,p19,trivial⟩
private lemma p577 : Nat.Prime 577 := prime_of_lucas (a := 5) (fs := [(2,6),(3,2)]) rfl ⟨p2,p3,trivial⟩
private lemma p593 : Nat.Prime 593 := prime_of_lucas (a := 3) (fs := [(2,4),(37,1)]) rfl ⟨p2,p37,trivial⟩
private lemma p599 : Nat.Prime 599 := prime_of_lucas (a := 7) (fs := [(2,1),(13,1),(23,1)]) rfl ⟨p2,p13,p23,trivial⟩
private lemma p601 : Nat.Prime 601 := prime_of_lucas (a := 7) (fs := [(2,3),(3,1),(5,2)]) rfl ⟨p2,p3,p5,trivial⟩
private lemma p607 : Nat.Prime 607 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(101,1)]) rfl ⟨p2,p3,p101,trivial⟩
private lemma p613 : Nat.Prime 613 := prime_of_lucas (a := 2) (fs := [(2,2),(3,2),(17,1)]) rfl ⟨p2,p3,p17,trivial⟩
private lemma p617 : Nat.Prime 617 := prime_of_lucas (a := 3) (fs := [(2,3),(7,1),(11,1)]) rfl ⟨p2,p7,p11,trivial⟩
private lemma p631 : Nat.Prime 631 := prime_of_lucas (a := 3) (fs := [(2,1),(3,2),(5,1),(7,1)]) rfl ⟨p2,p3,p5,p7,trivial⟩
private lemma p641 : Nat.Prime 641 := prime_of_lucas (a := 3) (fs := [(2,7),(5,1)]) rfl ⟨p2,p5,trivial⟩
private lemma p643 : Nat.Prime 643 := prime_of_lucas (a := 11) (fs := [(2,1),(3,1),(107,1)]) rfl ⟨p2,p3,p107,trivial⟩
private lemma p659 : Nat.Prime 659 := prime_of_lucas (a := 2) (fs := [(2,1),(7,1),(47,1)]) rfl ⟨p2,p7,p47,trivial⟩
private lemma p661 : Nat.Prime 661 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(5,1),(11,1)]) rfl ⟨p2,p3,p5,p11,trivial⟩
private lemma p673 : Nat.Prime 673 := prime_of_lucas (a := 5) (fs := [(2,5),(3,1),(7,1)]) rfl ⟨p2,p3,p7,trivial⟩
private lemma p683 : Nat.Prime 683 := prime_of_lucas (a := 5) (fs := [(2,1),(11,1),(31,1)]) rfl ⟨p2,p11,p31,trivial⟩
private lemma p709 : Nat.Prime 709 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(59,1)]) rfl ⟨p2,p3,p59,trivial⟩
private lemma p719 : Nat.Prime 719 := prime_of_lucas (a := 11) (fs := [(2,1),(359,1)]) rfl ⟨p2,p359,trivial⟩
private lemma p727 : Nat.Prime 727 := prime_of_lucas (a := 5) (fs := [(2,1),(3,1),(11,2)]) rfl ⟨p2,p3,p11,trivial⟩
private lemma p739 : Nat.Prime 739 := prime_of_lucas (a := 3) (fs := [(2,1),(3,2),(41,1)]) rfl ⟨p2,p3,p41,trivial⟩
private lemma p743 : Nat.Prime 743 := prime_of_lucas (a := 5) (fs := [(2,1),(7,1),(53,1)]) rfl ⟨p2,p7,p53,trivial⟩
private lemma p751 : Nat.Prime 751 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(5,3)]) rfl ⟨p2,p3,p5,trivial⟩
private lemma p761 : Nat.Prime 761 := prime_of_lucas (a := 6) (fs := [(2,3),(5,1),(19,1)]) rfl ⟨p2,p5,p19,trivial⟩
private lemma p769 : Nat.Prime 769 := prime_of_lucas (a := 11) (fs := [(2,8),(3,1)]) rfl ⟨p2,p3,trivial⟩
private lemma p797 : Nat.Prime 797 := prime_of_lucas (a := 2) (fs := [(2,2),(199,1)]) rfl ⟨p2,p199,trivial⟩
private lemma p809 : Nat.Prime 809 := prime_of_lucas (a := 3) (fs := [(2,3),(101,1)]) rfl ⟨p2,p101,trivial⟩
private lemma p821 : Nat.Prime 821 := prime_of_lucas (a := 2) (fs := [(2,2),(5,1),(41,1)]) rfl ⟨p2,p5,p41,trivial⟩
private lemma p823 : Nat.Prime 823 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(137,1)]) rfl ⟨p2,p3,p137,trivial⟩
private lemma p827 : Nat.Prime 827 := prime_of_lucas (a := 2) (fs := [(2,1),(7,1),(59,1)]) rfl ⟨p2,p7,p59,trivial⟩
private lemma p863 : Nat.Prime 863 := prime_of_lucas (a := 5) (fs := [(2,1),(431,1)]) rfl ⟨p2,p431,trivial⟩
private lemma p877 : Nat.Prime 877 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(73,1)]) rfl ⟨p2,p3,p73,trivial⟩
private lemma p881 : Nat.Prime 881 := prime_of_lucas (a := 3) (fs := [(2,4),(5,1),(11,1)]) rfl ⟨p2,p5,p11,trivial⟩
private lemma p887 : Nat.Prime 887 := prime_of_lucas (a := 5) (fs := [(2,1),(443,1)]) rfl ⟨p2,p443,trivial⟩
private lemma p911 : Nat.Prime 911 := prime_of_lucas (a := 17) (fs := [(2,1),(5,1),(7,1),(13,1)]) rfl ⟨p2,p5,p7,p13,trivial⟩
private lemma p919 : Nat.Prime 919 := prime_of_lucas (a := 7) (fs := [(2,1),(3,3),(17,1)]) rfl ⟨p2,p3,p17,trivial⟩
private lemma p937 : Nat.Prime 937 := prime_of_lucas (a := 5) (fs := [(2,3),(3,2),(13,1)]) rfl ⟨p2,p3,p13,trivial⟩
private lemma p941 : Nat.Prime 941 := prime_of_lucas (a := 2) (fs := [(2,2),(5,1),(47,1)]) rfl ⟨p2,p5,p47,trivial⟩
private lemma p947 : Nat.Prime 947 := prime_of_lucas (a := 2) (fs := [(2,1),(11,1),(43,1)]) rfl ⟨p2,p11,p43,trivial⟩
private lemma p953 : Nat.Prime 953 := prime_of_lucas (a := 3) (fs := [(2,3),(7,1),(17,1)]) rfl ⟨p2,p7,p17,trivial⟩
private lemma p967 : Nat.Prime 967 := prime_of_lucas (a := 5) (fs := [(2,1),(3,1),(7,1),(23,1)]) rfl ⟨p2,p3,p7,p23,trivial⟩
private lemma p1009 : Nat.Prime 1009 := prime_of_lucas (a := 11) (fs := [(2,4),(3,2),(7,1)]) rfl ⟨p2,p3,p7,trivial⟩
private lemma p1013 : Nat.Prime 1013 := prime_of_lucas (a := 3) (fs := [(2,2),(11,1),(23,1)]) rfl ⟨p2,p11,p23,trivial⟩
private lemma p1019 : Nat.Prime 1019 := prime_of_lucas (a := 2) (fs := [(2,1),(509,1)]) rfl ⟨p2,p509,trivial⟩
private lemma p1021 : Nat.Prime 1021 := prime_of_lucas (a := 10) (fs := [(2,2),(3,1),(5,1),(17,1)]) rfl ⟨p2,p3,p5,p17,trivial⟩
private lemma p1031 : Nat.Prime 1031 := prime_of_lucas (a := 14) (fs := [(2,1),(5,1),(103,1)]) rfl ⟨p2,p5,p103,trivial⟩
private lemma p1033 : Nat.Prime 1033 := prime_of_lucas (a := 5) (fs := [(2,3),(3,1),(43,1)]) rfl ⟨p2,p3,p43,trivial⟩
private lemma p1039 : Nat.Prime 1039 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(173,1)]) rfl ⟨p2,p3,p173,trivial⟩
private lemma p1049 : Nat.Prime 1049 := prime_of_lucas (a := 3) (fs := [(2,3),(131,1)]) rfl ⟨p2,p131,trivial⟩
private lemma p1061 : Nat.Prime 1061 := prime_of_lucas (a := 2) (fs := [(2,2),(5,1),(53,1)]) rfl ⟨p2,p5,p53,trivial⟩
private lemma p1069 : Nat.Prime 1069 := prime_of_lucas (a := 6) (fs := [(2,2),(3,1),(89,1)]) rfl ⟨p2,p3,p89,trivial⟩
private lemma p1087 : Nat.Prime 1087 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(181,1)]) rfl ⟨p2,p3,p181,trivial⟩
private lemma p1091 : Nat.Prime 1091 := prime_of_lucas (a := 2) (fs := [(2,1),(5,1),(109,1)]) rfl ⟨p2,p5,p109,trivial⟩
private lemma p1117 : Nat.Prime 1117 := prime_of_lucas (a := 2) (fs := [(2,2),(3,2),(31,1)]) rfl ⟨p2,p3,p31,trivial⟩
private lemma p1123 : Nat.Prime 1123 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(11,1),(17,1)]) rfl ⟨p2,p3,p11,p17,trivial⟩
private lemma p1129 : Nat.Prime 1129 := prime_of_lucas (a := 11) (fs := [(2,3),(3,1),(47,1)]) rfl ⟨p2,p3,p47,trivial⟩
private lemma p1163 : Nat.Prime 1163 := prime_of_lucas (a := 5) (fs := [(2,1),(7,1),(83,1)]) rfl ⟨p2,p7,p83,trivial⟩
private lemma p1171 : Nat.Prime 1171 := prime_of_lucas (a := 2) (fs := [(2,1),(3,2),(5,1),(13,1)]) rfl ⟨p2,p3,p5,p13,trivial⟩
private lemma p1187 : Nat.Prime 1187 := prime_of_lucas (a := 2) (fs := [(2,1),(593,1)]) rfl ⟨p2,p593,trivial⟩
private lemma p1201 : Nat.Prime 1201 := prime_of_lucas (a := 11) (fs := [(2,4),(3,1),(5,2)]) rfl ⟨p2,p3,p5,trivial⟩
private lemma p1217 : Nat.Prime 1217 := prime_of_lucas (a := 3) (fs := [(2,6),(19,1)]) rfl ⟨p2,p19,trivial⟩
private lemma p1223 : Nat.Prime 1223 := prime_of_lucas (a := 5) (fs := [(2,1),(13,1),(47,1)]) rfl ⟨p2,p13,p47,trivial⟩
private lemma p1231 : Nat.Prime 1231 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(5,1),(41,1)]) rfl ⟨p2,p3,p5,p41,trivial⟩
private lemma p1237 : Nat.Prime 1237 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(103,1)]) rfl ⟨p2,p3,p103,trivial⟩
private lemma p1249 : Nat.Prime 1249 := prime_of_lucas (a := 7) (fs := [(2,5),(3,1),(13,1)]) rfl ⟨p2,p3,p13,trivial⟩
private lemma p1277 : Nat.Prime 1277 := prime_of_lucas (a := 2) (fs := [(2,2),(11,1),(29,1)]) rfl ⟨p2,p11,p29,trivial⟩
private lemma p1283 : Nat.Prime 1283 := prime_of_lucas (a := 2) (fs := [(2,1),(641,1)]) rfl ⟨p2,p641,trivial⟩
private lemma p1291 : Nat.Prime 1291 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(5,1),(43,1)]) rfl ⟨p2,p3,p5,p43,trivial⟩
private lemma p1297 : Nat.Prime 1297 := prime_of_lucas (a := 10) (fs := [(2,4),(3,4)]) rfl ⟨p2,p3,trivial⟩
private lemma p1303 : Nat.Prime 1303 := prime_of_lucas (a := 6) (fs := [(2,1),(3,1),(7,1),(31,1)]) rfl ⟨p2,p3,p7,p31,trivial⟩
private lemma p1327 : Nat.Prime 1327 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(13,1),(17,1)]) rfl ⟨p2,p3,p13,p17,trivial⟩
private lemma p1361 : Nat.Prime 1361 := prime_of_lucas (a := 3) (fs := [(2,4),(5,1),(17,1)]) rfl ⟨p2,p5,p17,trivial⟩
private lemma p1381 : Nat.Prime 1381 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(5,1),(23,1)]) rfl ⟨p2,p3,p5,p23,trivial⟩
private lemma p1399 : Nat.Prime 1399 := prime_of_lucas (a := 13) (fs := [(2,1),(3,1),(233,1)]) rfl ⟨p2,p3,p233,trivial⟩
private lemma p1409 : Nat.Prime 1409 := prime_of_lucas (a := 3) (fs := [(2,7),(11,1)]) rfl ⟨p2,p11,trivial⟩
private lemma p1423 : Nat.Prime 1423 := prime_of_lucas (a := 3) (fs := [(2,1),(3,2),(79,1)]) rfl ⟨p2,p3,p79,trivial⟩
private lemma p1429 : Nat.Prime 1429 := prime_of_lucas (a := 6) (fs := [(2,2),(3,1),(7,1),(17,1)]) rfl ⟨p2,p3,p7,p17,trivial⟩
private lemma p1433 : Nat.Prime 1433 := prime_of_lucas (a := 3) (fs := [(2,3),(179,1)]) rfl ⟨p2,p179,trivial⟩
private lemma p1451 : Nat.Prime 1451 := prime_of_lucas (a := 2) (fs := [(2,1),(5,2),(29,1)]) rfl ⟨p2,p5,p29,trivial⟩
private lemma p1453 : Nat.Prime 1453 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(11,2)]) rfl ⟨p2,p3,p11,trivial⟩
private lemma p1471 : Nat.Prime 1471 := prime_of_lucas (a := 6) (fs := [(2,1),(3,1),(5,1),(7,2)]) rfl ⟨p2,p3,p5,p7,trivial⟩
private lemma p1481 : Nat.Prime 1481 := prime_of_lucas (a := 3) (fs := [(2,3),(5,1),(37,1)]) rfl ⟨p2,p5,p37,trivial⟩
private lemma p1487 : Nat.Prime 1487 := prime_of_lucas (a := 5) (fs := [(2,1),(743,1)]) rfl ⟨p2,p743,trivial⟩
private lemma p1493 : Nat.Prime 1493 := prime_of_lucas (a := 2) (fs := [(2,2),(373,1)]) rfl ⟨p2,p373,trivial⟩
private lemma p1523 : Nat.Prime 1523 := prime_of_lucas (a := 2) (fs := [(2,1),(761,1)]) rfl ⟨p2,p761,trivial⟩
private lemma p1543 : Nat.Prime 1543 := prime_of_lucas (a := 5) (fs := [(2,1),(3,1),(257,1)]) rfl ⟨p2,p3,p257,trivial⟩
private lemma p1549 : Nat.Prime 1549 := prime_of_lucas (a := 2) (fs := [(2,2),(3,2),(43,1)]) rfl ⟨p2,p3,p43,trivial⟩
private lemma p1559 : Nat.Prime 1559 := prime_of_lucas (a := 19) (fs := [(2,1),(19,1),(41,1)]) rfl ⟨p2,p19,p41,trivial⟩
private lemma p1571 : Nat.Prime 1571 := prime_of_lucas (a := 2) (fs := [(2,1),(5,1),(157,1)]) rfl ⟨p2,p5,p157,trivial⟩
private lemma p1579 : Nat.Prime 1579 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(263,1)]) rfl ⟨p2,p3,p263,trivial⟩
private lemma p1583 : Nat.Prime 1583 := prime_of_lucas (a := 5) (fs := [(2,1),(7,1),(113,1)]) rfl ⟨p2,p7,p113,trivial⟩
private lemma p1597 : Nat.Prime 1597 := prime_of_lucas (a := 11) (fs := [(2,2),(3,1),(7,1),(19,1)]) rfl ⟨p2,p3,p7,p19,trivial⟩
private lemma p1601 : Nat.Prime 1601 := prime_of_lucas (a := 3) (fs := [(2,6),(5,2)]) rfl ⟨p2,p5,trivial⟩
private lemma p1607 : Nat.Prime 1607 := prime_of_lucas (a := 5) (fs := [(2,1),(11,1),(73,1)]) rfl ⟨p2,p11,p73,trivial⟩
private lemma p1663 : Nat.Prime 1663 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(277,1)]) rfl ⟨p2,p3,p277,trivial⟩
private lemma p1667 : Nat.Prime 1667 := prime_of_lucas (a := 2) (fs := [(2,1),(7,2),(17,1)]) rfl ⟨p2,p7,p17,trivial⟩
private lemma p1697 : Nat.Prime 1697 := prime_of_lucas (a := 3) (fs := [(2,5),(53,1)]) rfl ⟨p2,p53,trivial⟩
private lemma p1723 : Nat.Prime 1723 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(7,1),(41,1)]) rfl ⟨p2,p3,p7,p41,trivial⟩
private lemma p1733 : Nat.Prime 1733 := prime_of_lucas (a := 2) (fs := [(2,2),(433,1)]) rfl ⟨p2,p433,trivial⟩
private lemma p1777 : Nat.Prime 1777 := prime_of_lucas (a := 5) (fs := [(2,4),(3,1),(37,1)]) rfl ⟨p2,p3,p37,trivial⟩
private lemma p1787 : Nat.Prime 1787 := prime_of_lucas (a := 2) (fs := [(2,1),(19,1),(47,1)]) rfl ⟨p2,p19,p47,trivial⟩
private lemma p1789 : Nat.Prime 1789 := prime_of_lucas (a := 6) (fs := [(2,2),(3,1),(149,1)]) rfl ⟨p2,p3,p149,trivial⟩
private lemma p1801 : Nat.Prime 1801 := prime_of_lucas (a := 11) (fs := [(2,3),(3,2),(5,2)]) rfl ⟨p2,p3,p5,trivial⟩
private lemma p1811 : Nat.Prime 1811 := prime_of_lucas (a := 6) (fs := [(2,1),(5,1),(181,1)]) rfl ⟨p2,p5,p181,trivial⟩
private lemma p1831 : Nat.Prime 1831 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(5,1),(61,1)]) rfl ⟨p2,p3,p5,p61,trivial⟩
private lemma p1877 : Nat.Prime 1877 := prime_of_lucas (a := 2) (fs := [(2,2),(7,1),(67,1)]) rfl ⟨p2,p7,p67,trivial⟩
private lemma p1901 : Nat.Prime 1901 := prime_of_lucas (a := 2) (fs := [(2,2),(5,2),(19,1)]) rfl ⟨p2,p5,p19,trivial⟩
private lemma p1931 : Nat.Prime 1931 := prime_of_lucas (a := 2) (fs := [(2,1),(5,1),(193,1)]) rfl ⟨p2,p5,p193,trivial⟩
private lemma p1933 : Nat.Prime 1933 := prime_of_lucas (a := 5) (fs := [(2,2),(3,1),(7,1),(23,1)]) rfl ⟨p2,p3,p7,p23,trivial⟩
private lemma p1949 : Nat.Prime 1949 := prime_of_lucas (a := 2) (fs := [(2,2),(487,1)]) rfl ⟨p2,p487,trivial⟩
private lemma p1973 : Nat.Prime 1973 := prime_of_lucas (a := 2) (fs := [(2,2),(17,1),(29,1)]) rfl ⟨p2,p17,p29,trivial⟩
private lemma p2017 : Nat.Prime 2017 := prime_of_lucas (a := 5) (fs := [(2,5),(3,2),(7,1)]) rfl ⟨p2,p3,p7,trivial⟩
private lemma p2027 : Nat.Prime 2027 := prime_of_lucas (a := 2) (fs := [(2,1),(1013,1)]) rfl ⟨p2,p1013,trivial⟩
private lemma p2069 : Nat.Prime 2069 := prime_of_lucas (a := 2) (fs := [(2,2),(11,1),(47,1)]) rfl ⟨p2,p11,p47,trivial⟩
private lemma p2099 : Nat.Prime 2099 := prime_of_lucas (a := 2) (fs := [(2,1),(1049,1)]) rfl ⟨p2,p1049,trivial⟩
private lemma p2137 : Nat.Prime 2137 := prime_of_lucas (a := 10) (fs := [(2,3),(3,1),(89,1)]) rfl ⟨p2,p3,p89,trivial⟩
private lemma p2153 : Nat.Prime 2153 := prime_of_lucas (a := 3) (fs := [(2,3),(269,1)]) rfl ⟨p2,p269,trivial⟩
private lemma p2161 : Nat.Prime 2161 := prime_of_lucas (a := 23) (fs := [(2,4),(3,3),(5,1)]) rfl ⟨p2,p3,p5,trivial⟩
private lemma p2179 : Nat.Prime 2179 := prime_of_lucas (a := 7) (fs := [(2,1),(3,2),(11,2)]) rfl ⟨p2,p3,p11,trivial⟩
private lemma p2239 : Nat.Prime 2239 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(373,1)]) rfl ⟨p2,p3,p373,trivial⟩
private lemma p2269 : Nat.Prime 2269 := prime_of_lucas (a := 2) (fs := [(2,2),(3,4),(7,1)]) rfl ⟨p2,p3,p7,trivial⟩
private lemma p2309 : Nat.Prime 2309 := prime_of_lucas (a := 2) (fs := [(2,2),(577,1)]) rfl ⟨p2,p577,trivial⟩
private lemma p2333 : Nat.Prime 2333 := prime_of_lucas (a := 2) (fs := [(2,2),(11,1),(53,1)]) rfl ⟨p2,p11,p53,trivial⟩
private lemma p2339 : Nat.Prime 2339 := prime_of_lucas (a := 2) (fs := [(2,1),(7,1),(167,1)]) rfl ⟨p2,p7,p167,trivial⟩
private lemma p2347 : Nat.Prime 2347 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(17,1),(23,1)]) rfl ⟨p2,p3,p17,p23,trivial⟩
private lemma p2351 : Nat.Prime 2351 := prime_of_lucas (a := 13) (fs := [(2,1),(5,2),(47,1)]) rfl ⟨p2,p5,p47,trivial⟩
private lemma p2381 : Nat.Prime 2381 := prime_of_lucas (a := 3) (fs := [(2,2),(5,1),(7,1),(17,1)]) rfl ⟨p2,p5,p7,p17,trivial⟩
private lemma p2411 : Nat.Prime 2411 := prime_of_lucas (a := 6) (fs := [(2,1),(5,1),(241,1)]) rfl ⟨p2,p5,p241,trivial⟩
private lemma p2417 : Nat.Prime 2417 := prime_of_lucas (a := 3) (fs := [(2,4),(151,1)]) rfl ⟨p2,p151,trivial⟩
private lemma p2447 : Nat.Prime 2447 := prime_of_lucas (a := 5) (fs := [(2,1),(1223,1)]) rfl ⟨p2,p1223,trivial⟩
private lemma p2531 : Nat.Prime 2531 := prime_of_lucas (a := 2) (fs := [(2,1),(5,1),(11,1),(23,1)]) rfl ⟨p2,p5,p11,p23,trivial⟩
private lemma p2549 : Nat.Prime 2549 := prime_of_lucas (a := 2) (fs := [(2,2),(7,2),(13,1)]) rfl ⟨p2,p7,p13,trivial⟩
private lemma p2551 : Nat.Prime 2551 := prime_of_lucas (a := 6) (fs := [(2,1),(3,1),(5,2),(17,1)]) rfl ⟨p2,p3,p5,p17,trivial⟩
private lemma p2609 : Nat.Prime 2609 := prime_of_lucas (a := 3) (fs := [(2,4),(163,1)]) rfl ⟨p2,p163,trivial⟩
private lemma p2617 : Nat.Prime 2617 := prime_of_lucas (a := 5) (fs := [(2,3),(3,1),(109,1)]) rfl ⟨p2,p3,p109,trivial⟩
private lemma p2693 : Nat.Prime 2693 := prime_of_lucas (a := 2) (fs := [(2,2),(673,1)]) rfl ⟨p2,p673,trivial⟩
private lemma p2711 : Nat.Prime 2711 := prime_of_lucas (a := 7) (fs := [(2,1),(5,1),(271,1)]) rfl ⟨p2,p5,p271,trivial⟩
private lemma p2753 : Nat.Prime 2753 := prime_of_lucas (a := 3) (fs := [(2,6),(43,1)]) rfl ⟨p2,p43,trivial⟩
private lemma p2767 : Nat.Prime 2767 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(461,1)]) rfl ⟨p2,p3,p461,trivial⟩
private lemma p2777 : Nat.Prime 2777 := prime_of_lucas (a := 3) (fs := [(2,3),(347,1)]) rfl ⟨p2,p347,trivial⟩
private lemma p2819 : Nat.Prime 2819 := prime_of_lucas (a := 2) (fs := [(2,1),(1409,1)]) rfl ⟨p2,p1409,trivial⟩
private lemma p2903 : Nat.Prime 2903 := prime_of_lucas (a := 5) (fs := [(2,1),(1451,1)]) rfl ⟨p2,p1451,trivial⟩
private lemma p2963 : Nat.Prime 2963 := prime_of_lucas (a := 2) (fs := [(2,1),(1481,1)]) rfl ⟨p2,p1481,trivial⟩
private lemma p3037 : Nat.Prime 3037 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(11,1),(23,1)]) rfl ⟨p2,p3,p11,p23,trivial⟩
private lemma p3067 : Nat.Prime 3067 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(7,1),(73,1)]) rfl ⟨p2,p3,p7,p73,trivial⟩
private lemma p3167 : Nat.Prime 3167 := prime_of_lucas (a := 5) (fs := [(2,1),(1583,1)]) rfl ⟨p2,p1583,trivial⟩
private lemma p3299 : Nat.Prime 3299 := prime_of_lucas (a := 2) (fs := [(2,1),(17,1),(97,1)]) rfl ⟨p2,p17,p97,trivial⟩
private lemma p3307 : Nat.Prime 3307 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(19,1),(29,1)]) rfl ⟨p2,p3,p19,p29,trivial⟩
private lemma p3323 : Nat.Prime 3323 := prime_of_lucas (a := 2) (fs := [(2,1),(11,1),(151,1)]) rfl ⟨p2,p11,p151,trivial⟩
private lemma p3347 : Nat.Prime 3347 := prime_of_lucas (a := 2) (fs := [(2,1),(7,1),(239,1)]) rfl ⟨p2,p7,p239,trivial⟩
private lemma p3359 : Nat.Prime 3359 := prime_of_lucas (a := 11) (fs := [(2,1),(23,1),(73,1)]) rfl ⟨p2,p23,p73,trivial⟩
private lemma p3373 : Nat.Prime 3373 := prime_of_lucas (a := 5) (fs := [(2,2),(3,1),(281,1)]) rfl ⟨p2,p3,p281,trivial⟩
private lemma p3389 : Nat.Prime 3389 := prime_of_lucas (a := 3) (fs := [(2,2),(7,1),(11,2)]) rfl ⟨p2,p7,p11,trivial⟩
private lemma p3463 : Nat.Prime 3463 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(577,1)]) rfl ⟨p2,p3,p577,trivial⟩
private lemma p3467 : Nat.Prime 3467 := prime_of_lucas (a := 2) (fs := [(2,1),(1733,1)]) rfl ⟨p2,p1733,trivial⟩
private lemma p3511 : Nat.Prime 3511 := prime_of_lucas (a := 7) (fs := [(2,1),(3,3),(5,1),(13,1)]) rfl ⟨p2,p3,p5,p13,trivial⟩
private lemma p3541 : Nat.Prime 3541 := prime_of_lucas (a := 7) (fs := [(2,2),(3,1),(5,1),(59,1)]) rfl ⟨p2,p3,p5,p59,trivial⟩
private lemma p3547 : Nat.Prime 3547 := prime_of_lucas (a := 2) (fs := [(2,1),(3,2),(197,1)]) rfl ⟨p2,p3,p197,trivial⟩
private lemma p3571 : Nat.Prime 3571 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(5,1),(7,1),(17,1)]) rfl ⟨p2,p3,p5,p7,p17,trivial⟩
private lemma p3593 : Nat.Prime 3593 := prime_of_lucas (a := 3) (fs := [(2,3),(449,1)]) rfl ⟨p2,p449,trivial⟩
private lemma p3719 : Nat.Prime 3719 := prime_of_lucas (a := 7) (fs := [(2,1),(11,1),(13,2)]) rfl ⟨p2,p11,p13,trivial⟩
private lemma p3797 : Nat.Prime 3797 := prime_of_lucas (a := 2) (fs := [(2,2),(13,1),(73,1)]) rfl ⟨p2,p13,p73,trivial⟩
private lemma p3803 : Nat.Prime 3803 := prime_of_lucas (a := 2) (fs := [(2,1),(1901,1)]) rfl ⟨p2,p1901,trivial⟩
private lemma p3821 : Nat.Prime 3821 := prime_of_lucas (a := 3) (fs := [(2,2),(5,1),(191,1)]) rfl ⟨p2,p5,p191,trivial⟩
private lemma p3851 : Nat.Prime 3851 := prime_of_lucas (a := 2) (fs := [(2,1),(5,2),(7,1),(11,1)]) rfl ⟨p2,p5,p7,p11,trivial⟩
private lemma p3863 : Nat.Prime 3863 := prime_of_lucas (a := 5) (fs := [(2,1),(1931,1)]) rfl ⟨p2,p1931,trivial⟩
private lemma p3911 : Nat.Prime 3911 := prime_of_lucas (a := 13) (fs := [(2,1),(5,1),(17,1),(23,1)]) rfl ⟨p2,p5,p17,p23,trivial⟩
private lemma p3917 : Nat.Prime 3917 := prime_of_lucas (a := 2) (fs := [(2,2),(11,1),(89,1)]) rfl ⟨p2,p11,p89,trivial⟩
private lemma p3929 : Nat.Prime 3929 := prime_of_lucas (a := 3) (fs := [(2,3),(491,1)]) rfl ⟨p2,p491,trivial⟩
private lemma p3947 : Nat.Prime 3947 := prime_of_lucas (a := 2) (fs := [(2,1),(1973,1)]) rfl ⟨p2,p1973,trivial⟩
private lemma p3967 : Nat.Prime 3967 := prime_of_lucas (a := 6) (fs := [(2,1),(3,1),(661,1)]) rfl ⟨p2,p3,p661,trivial⟩
private lemma p4013 : Nat.Prime 4013 := prime_of_lucas (a := 2) (fs := [(2,2),(17,1),(59,1)]) rfl ⟨p2,p17,p59,trivial⟩
private lemma p4051 : Nat.Prime 4051 := prime_of_lucas (a := 10) (fs := [(2,1),(3,4),(5,2)]) rfl ⟨p2,p3,p5,trivial⟩
private lemma p4057 : Nat.Prime 4057 := prime_of_lucas (a := 5) (fs := [(2,3),(3,1),(13,2)]) rfl ⟨p2,p3,p13,trivial⟩
private lemma p4093 : Nat.Prime 4093 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(11,1),(31,1)]) rfl ⟨p2,p3,p11,p31,trivial⟩
private lemma p4133 : Nat.Prime 4133 := prime_of_lucas (a := 2) (fs := [(2,2),(1033,1)]) rfl ⟨p2,p1033,trivial⟩
private lemma p4231 : Nat.Prime 4231 := prime_of_lucas (a := 3) (fs := [(2,1),(3,2),(5,1),(47,1)]) rfl ⟨p2,p3,p5,p47,trivial⟩
private lemma p4273 : Nat.Prime 4273 := prime_of_lucas (a := 5) (fs := [(2,4),(3,1),(89,1)]) rfl ⟨p2,p3,p89,trivial⟩
private lemma p4349 : Nat.Prime 4349 := prime_of_lucas (a := 2) (fs := [(2,2),(1087,1)]) rfl ⟨p2,p1087,trivial⟩
private lemma p4391 : Nat.Prime 4391 := prime_of_lucas (a := 14) (fs := [(2,1),(5,1),(439,1)]) rfl ⟨p2,p5,p439,trivial⟩
private lemma p4481 : Nat.Prime 4481 := prime_of_lucas (a := 3) (fs := [(2,7),(5,1),(7,1)]) rfl ⟨p2,p5,p7,trivial⟩
private lemma p4483 : Nat.Prime 4483 := prime_of_lucas (a := 2) (fs := [(2,1),(3,3),(83,1)]) rfl ⟨p2,p3,p83,trivial⟩
private lemma p4513 : Nat.Prime 4513 := prime_of_lucas (a := 7) (fs := [(2,5),(3,1),(47,1)]) rfl ⟨p2,p3,p47,trivial⟩
private lemma p4603 : Nat.Prime 4603 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(13,1),(59,1)]) rfl ⟨p2,p3,p13,p59,trivial⟩
private lemma p4703 : Nat.Prime 4703 := prime_of_lucas (a := 5) (fs := [(2,1),(2351,1)]) rfl ⟨p2,p2351,trivial⟩
private lemma p4733 : Nat.Prime 4733 := prime_of_lucas (a := 5) (fs := [(2,2),(7,1),(13,2)]) rfl ⟨p2,p7,p13,trivial⟩
private lemma p4751 : Nat.Prime 4751 := prime_of_lucas (a := 19) (fs := [(2,1),(5,3),(19,1)]) rfl ⟨p2,p5,p19,trivial⟩
private lemma p4783 : Nat.Prime 4783 := prime_of_lucas (a := 6) (fs := [(2,1),(3,1),(797,1)]) rfl ⟨p2,p3,p797,trivial⟩
private lemma p4801 : Nat.Prime 4801 := prime_of_lucas (a := 7) (fs := [(2,6),(3,1),(5,2)]) rfl ⟨p2,p3,p5,trivial⟩
private lemma p4931 : Nat.Prime 4931 := prime_of_lucas (a := 6) (fs := [(2,1),(5,1),(17,1),(29,1)]) rfl ⟨p2,p5,p17,p29,trivial⟩
private lemma p4993 : Nat.Prime 4993 := prime_of_lucas (a := 5) (fs := [(2,7),(3,1),(13,1)]) rfl ⟨p2,p3,p13,trivial⟩
private lemma p5059 : Nat.Prime 5059 := prime_of_lucas (a := 2) (fs := [(2,1),(3,2),(281,1)]) rfl ⟨p2,p3,p281,trivial⟩
private lemma p5099 : Nat.Prime 5099 := prime_of_lucas (a := 2) (fs := [(2,1),(2549,1)]) rfl ⟨p2,p2549,trivial⟩
private lemma p5189 : Nat.Prime 5189 := prime_of_lucas (a := 2) (fs := [(2,2),(1297,1)]) rfl ⟨p2,p1297,trivial⟩
private lemma p5333 : Nat.Prime 5333 := prime_of_lucas (a := 2) (fs := [(2,2),(31,1),(43,1)]) rfl ⟨p2,p31,p43,trivial⟩
private lemma p5351 : Nat.Prime 5351 := prime_of_lucas (a := 11) (fs := [(2,1),(5,2),(107,1)]) rfl ⟨p2,p5,p107,trivial⟩
private lemma p5393 : Nat.Prime 5393 := prime_of_lucas (a := 3) (fs := [(2,4),(337,1)]) rfl ⟨p2,p337,trivial⟩
private lemma p5581 : Nat.Prime 5581 := prime_of_lucas (a := 6) (fs := [(2,2),(3,2),(5,1),(31,1)]) rfl ⟨p2,p3,p5,p31,trivial⟩
private lemma p5689 : Nat.Prime 5689 := prime_of_lucas (a := 11) (fs := [(2,3),(3,2),(79,1)]) rfl ⟨p2,p3,p79,trivial⟩
private lemma p5711 : Nat.Prime 5711 := prime_of_lucas (a := 19) (fs := [(2,1),(5,1),(571,1)]) rfl ⟨p2,p5,p571,trivial⟩
private lemma p5839 : Nat.Prime 5839 := prime_of_lucas (a := 6) (fs := [(2,1),(3,1),(7,1),(139,1)]) rfl ⟨p2,p3,p7,p139,trivial⟩
private lemma p5903 : Nat.Prime 5903 := prime_of_lucas (a := 5) (fs := [(2,1),(13,1),(227,1)]) rfl ⟨p2,p13,p227,trivial⟩
private lemma p5927 : Nat.Prime 5927 := prime_of_lucas (a := 5) (fs := [(2,1),(2963,1)]) rfl ⟨p2,p2963,trivial⟩
private lemma p5953 : Nat.Prime 5953 := prime_of_lucas (a := 7) (fs := [(2,6),(3,1),(31,1)]) rfl ⟨p2,p3,p31,trivial⟩
private lemma p6133 : Nat.Prime 6133 := prime_of_lucas (a := 5) (fs := [(2,2),(3,1),(7,1),(73,1)]) rfl ⟨p2,p3,p7,p73,trivial⟩
private lemma p6173 : Nat.Prime 6173 := prime_of_lucas (a := 2) (fs := [(2,2),(1543,1)]) rfl ⟨p2,p1543,trivial⟩
private lemma p6271 : Nat.Prime 6271 := prime_of_lucas (a := 11) (fs := [(2,1),(3,1),(5,1),(11,1),(19,1)]) rfl ⟨p2,p3,p5,p11,p19,trivial⟩
private lemma p6277 : Nat.Prime 6277 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(523,1)]) rfl ⟨p2,p3,p523,trivial⟩
private lemma p6311 : Nat.Prime 6311 := prime_of_lucas (a := 7) (fs := [(2,1),(5,1),(631,1)]) rfl ⟨p2,p5,p631,trivial⟩
private lemma p6367 : Nat.Prime 6367 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(1061,1)]) rfl ⟨p2,p3,p1061,trivial⟩
private lemma p6389 : Nat.Prime 6389 := prime_of_lucas (a := 2) (fs := [(2,2),(1597,1)]) rfl ⟨p2,p1597,trivial⟩
private lemma p6481 : Nat.Prime 6481 := prime_of_lucas (a := 7) (fs := [(2,4),(3,4),(5,1)]) rfl ⟨p2,p3,p5,trivial⟩
private lemma p6491 : Nat.Prime 6491 := prime_of_lucas (a := 2) (fs := [(2,1),(5,1),(11,1),(59,1)]) rfl ⟨p2,p5,p11,p59,trivial⟩
private lemma p6637 : Nat.Prime 6637 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(7,1),(79,1)]) rfl ⟨p2,p3,p7,p79,trivial⟩
private lemma p6653 : Nat.Prime 6653 := prime_of_lucas (a := 2) (fs := [(2,2),(1663,1)]) rfl ⟨p2,p1663,trivial⟩
private lemma p6719 : Nat.Prime 6719 := prime_of_lucas (a := 11) (fs := [(2,1),(3359,1)]) rfl ⟨p2,p3359,trivial⟩
private lemma p6829 : Nat.Prime 6829 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(569,1)]) rfl ⟨p2,p3,p569,trivial⟩
private lemma p7177 : Nat.Prime 7177 := prime_of_lucas (a := 10) (fs := [(2,3),(3,1),(13,1),(23,1)]) rfl ⟨p2,p3,p13,p23,trivial⟩
private lemma p7187 : Nat.Prime 7187 := prime_of_lucas (a := 2) (fs := [(2,1),(3593,1)]) rfl ⟨p2,p3593,trivial⟩
private lemma p7351 : Nat.Prime 7351 := prime_of_lucas (a := 6) (fs := [(2,1),(3,1),(5,2),(7,2)]) rfl ⟨p2,p3,p5,p7,trivial⟩
private lemma p7489 : Nat.Prime 7489 := prime_of_lucas (a := 7) (fs := [(2,6),(3,2),(13,1)]) rfl ⟨p2,p3,p13,trivial⟩
private lemma p7529 : Nat.Prime 7529 := prime_of_lucas (a := 3) (fs := [(2,3),(941,1)]) rfl ⟨p2,p941,trivial⟩
private lemma p7591 : Nat.Prime 7591 := prime_of_lucas (a := 6) (fs := [(2,1),(3,1),(5,1),(11,1),(23,1)]) rfl ⟨p2,p3,p5,p11,p23,trivial⟩
private lemma p7603 : Nat.Prime 7603 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(7,1),(181,1)]) rfl ⟨p2,p3,p7,p181,trivial⟩
private lemma p7607 : Nat.Prime 7607 := prime_of_lucas (a := 5) (fs := [(2,1),(3803,1)]) rfl ⟨p2,p3803,trivial⟩
private lemma p7643 : Nat.Prime 7643 := prime_of_lucas (a := 2) (fs := [(2,1),(3821,1)]) rfl ⟨p2,p3821,trivial⟩
private lemma p7823 : Nat.Prime 7823 := prime_of_lucas (a := 5) (fs := [(2,1),(3911,1)]) rfl ⟨p2,p3911,trivial⟩
private lemma p7829 : Nat.Prime 7829 := prime_of_lucas (a := 2) (fs := [(2,2),(19,1),(103,1)]) rfl ⟨p2,p19,p103,trivial⟩
private lemma p7879 : Nat.Prime 7879 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(13,1),(101,1)]) rfl ⟨p2,p3,p13,p101,trivial⟩
private lemma p8081 : Nat.Prime 8081 := prime_of_lucas (a := 3) (fs := [(2,4),(5,1),(101,1)]) rfl ⟨p2,p5,p101,trivial⟩
private lemma p8089 : Nat.Prime 8089 := prime_of_lucas (a := 17) (fs := [(2,3),(3,1),(337,1)]) rfl ⟨p2,p3,p337,trivial⟩
private lemma p8167 : Nat.Prime 8167 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(1361,1)]) rfl ⟨p2,p3,p1361,trivial⟩
private lemma p8179 : Nat.Prime 8179 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(29,1),(47,1)]) rfl ⟨p2,p3,p29,p47,trivial⟩
private lemma p8363 : Nat.Prime 8363 := prime_of_lucas (a := 2) (fs := [(2,1),(37,1),(113,1)]) rfl ⟨p2,p37,p113,trivial⟩
private lemma p8447 : Nat.Prime 8447 := prime_of_lucas (a := 5) (fs := [(2,1),(41,1),(103,1)]) rfl ⟨p2,p41,p103,trivial⟩
private lemma p8467 : Nat.Prime 8467 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(17,1),(83,1)]) rfl ⟨p2,p3,p17,p83,trivial⟩
private lemma p8761 : Nat.Prime 8761 := prime_of_lucas (a := 23) (fs := [(2,3),(3,1),(5,1),(73,1)]) rfl ⟨p2,p3,p5,p73,trivial⟩
private lemma p8839 : Nat.Prime 8839 := prime_of_lucas (a := 3) (fs := [(2,1),(3,2),(491,1)]) rfl ⟨p2,p3,p491,trivial⟩
private lemma p8941 : Nat.Prime 8941 := prime_of_lucas (a := 6) (fs := [(2,2),(3,1),(5,1),(149,1)]) rfl ⟨p2,p3,p5,p149,trivial⟩
private lemma p8963 : Nat.Prime 8963 := prime_of_lucas (a := 2) (fs := [(2,1),(4481,1)]) rfl ⟨p2,p4481,trivial⟩
private lemma p9463 : Nat.Prime 9463 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(19,1),(83,1)]) rfl ⟨p2,p3,p19,p83,trivial⟩
private lemma p9631 : Nat.Prime 9631 := prime_of_lucas (a := 3) (fs := [(2,1),(3,2),(5,1),(107,1)]) rfl ⟨p2,p3,p5,p107,trivial⟩
private lemma p9689 : Nat.Prime 9689 := prime_of_lucas (a := 3) (fs := [(2,3),(7,1),(173,1)]) rfl ⟨p2,p7,p173,trivial⟩
private lemma p9791 : Nat.Prime 9791 := prime_of_lucas (a := 11) (fs := [(2,1),(5,1),(11,1),(89,1)]) rfl ⟨p2,p5,p11,p89,trivial⟩
private lemma p9859 : Nat.Prime 9859 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(31,1),(53,1)]) rfl ⟨p2,p3,p31,p53,trivial⟩
private lemma p10061 : Nat.Prime 10061 := prime_of_lucas (a := 3) (fs := [(2,2),(5,1),(503,1)]) rfl ⟨p2,p5,p503,trivial⟩
private lemma p10111 : Nat.Prime 10111 := prime_of_lucas (a := 12) (fs := [(2,1),(3,1),(5,1),(337,1)]) rfl ⟨p2,p3,p5,p337,trivial⟩
private lemma p10169 : Nat.Prime 10169 := prime_of_lucas (a := 3) (fs := [(2,3),(31,1),(41,1)]) rfl ⟨p2,p31,p41,trivial⟩
private lemma p10253 : Nat.Prime 10253 := prime_of_lucas (a := 2) (fs := [(2,2),(11,1),(233,1)]) rfl ⟨p2,p11,p233,trivial⟩
private lemma p10487 : Nat.Prime 10487 := prime_of_lucas (a := 5) (fs := [(2,1),(7,2),(107,1)]) rfl ⟨p2,p7,p107,trivial⟩
private lemma p10667 : Nat.Prime 10667 := prime_of_lucas (a := 2) (fs := [(2,1),(5333,1)]) rfl ⟨p2,p5333,trivial⟩
private lemma p10859 : Nat.Prime 10859 := prime_of_lucas (a := 2) (fs := [(2,1),(61,1),(89,1)]) rfl ⟨p2,p61,p89,trivial⟩
private lemma p10979 : Nat.Prime 10979 := prime_of_lucas (a := 2) (fs := [(2,1),(11,1),(499,1)]) rfl ⟨p2,p11,p499,trivial⟩
private lemma p11093 : Nat.Prime 11093 := prime_of_lucas (a := 2) (fs := [(2,2),(47,1),(59,1)]) rfl ⟨p2,p47,p59,trivial⟩
private lemma p11261 : Nat.Prime 11261 := prime_of_lucas (a := 2) (fs := [(2,2),(5,1),(563,1)]) rfl ⟨p2,p5,p563,trivial⟩
private lemma p11317 : Nat.Prime 11317 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(23,1),(41,1)]) rfl ⟨p2,p3,p23,p41,trivial⟩
private lemma p11471 : Nat.Prime 11471 := prime_of_lucas (a := 11) (fs := [(2,1),(5,1),(31,1),(37,1)]) rfl ⟨p2,p5,p31,p37,trivial⟩
private lemma p11633 : Nat.Prime 11633 := prime_of_lucas (a := 3) (fs := [(2,4),(727,1)]) rfl ⟨p2,p727,trivial⟩
private lemma p11801 : Nat.Prime 11801 := prime_of_lucas (a := 3) (fs := [(2,3),(5,2),(59,1)]) rfl ⟨p2,p5,p59,trivial⟩
private lemma p12041 : Nat.Prime 12041 := prime_of_lucas (a := 3) (fs := [(2,3),(5,1),(7,1),(43,1)]) rfl ⟨p2,p5,p7,p43,trivial⟩
private lemma p12109 : Nat.Prime 12109 := prime_of_lucas (a := 6) (fs := [(2,2),(3,1),(1009,1)]) rfl ⟨p2,p3,p1009,trivial⟩
private lemma p12163 : Nat.Prime 12163 := prime_of_lucas (a := 5) (fs := [(2,1),(3,1),(2027,1)]) rfl ⟨p2,p3,p2027,trivial⟩
private lemma p12391 : Nat.Prime 12391 := prime_of_lucas (a := 26) (fs := [(2,1),(3,1),(5,1),(7,1),(59,1)]) rfl ⟨p2,p3,p5,p7,p59,trivial⟩
private lemma p12541 : Nat.Prime 12541 := prime_of_lucas (a := 14) (fs := [(2,2),(3,1),(5,1),(11,1),(19,1)]) rfl ⟨p2,p3,p5,p11,p19,trivial⟩
private lemma p12569 : Nat.Prime 12569 := prime_of_lucas (a := 3) (fs := [(2,3),(1571,1)]) rfl ⟨p2,p1571,trivial⟩
private lemma p12611 : Nat.Prime 12611 := prime_of_lucas (a := 2) (fs := [(2,1),(5,1),(13,1),(97,1)]) rfl ⟨p2,p5,p13,p97,trivial⟩
private lemma p12689 : Nat.Prime 12689 := prime_of_lucas (a := 3) (fs := [(2,4),(13,1),(61,1)]) rfl ⟨p2,p13,p61,trivial⟩
private lemma p12809 : Nat.Prime 12809 := prime_of_lucas (a := 3) (fs := [(2,3),(1601,1)]) rfl ⟨p2,p1601,trivial⟩
private lemma p12823 : Nat.Prime 12823 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(2137,1)]) rfl ⟨p2,p3,p2137,trivial⟩
private lemma p12853 : Nat.Prime 12853 := prime_of_lucas (a := 5) (fs := [(2,2),(3,3),(7,1),(17,1)]) rfl ⟨p2,p3,p7,p17,trivial⟩
private lemma p12923 : Nat.Prime 12923 := prime_of_lucas (a := 2) (fs := [(2,1),(7,1),(13,1),(71,1)]) rfl ⟨p2,p7,p13,p71,trivial⟩
private lemma p13151 : Nat.Prime 13151 := prime_of_lucas (a := 13) (fs := [(2,1),(5,2),(263,1)]) rfl ⟨p2,p5,p263,trivial⟩
private lemma p14033 : Nat.Prime 14033 := prime_of_lucas (a := 3) (fs := [(2,4),(877,1)]) rfl ⟨p2,p877,trivial⟩
private lemma p14321 : Nat.Prime 14321 := prime_of_lucas (a := 3) (fs := [(2,4),(5,1),(179,1)]) rfl ⟨p2,p5,p179,trivial⟩
private lemma p14323 : Nat.Prime 14323 := prime_of_lucas (a := 5) (fs := [(2,1),(3,1),(7,1),(11,1),(31,1)]) rfl ⟨p2,p3,p7,p11,p31,trivial⟩
private lemma p14401 : Nat.Prime 14401 := prime_of_lucas (a := 11) (fs := [(2,6),(3,2),(5,2)]) rfl ⟨p2,p3,p5,trivial⟩
private lemma p14657 : Nat.Prime 14657 := prime_of_lucas (a := 3) (fs := [(2,6),(229,1)]) rfl ⟨p2,p229,trivial⟩
private lemma p14759 : Nat.Prime 14759 := prime_of_lucas (a := 17) (fs := [(2,1),(47,1),(157,1)]) rfl ⟨p2,p47,p157,trivial⟩
private lemma p14951 : Nat.Prime 14951 := prime_of_lucas (a := 19) (fs := [(2,1),(5,2),(13,1),(23,1)]) rfl ⟨p2,p5,p13,p23,trivial⟩
private lemma p15227 : Nat.Prime 15227 := prime_of_lucas (a := 2) (fs := [(2,1),(23,1),(331,1)]) rfl ⟨p2,p23,p331,trivial⟩
private lemma p15373 : Nat.Prime 15373 := prime_of_lucas (a := 2) (fs := [(2,2),(3,2),(7,1),(61,1)]) rfl ⟨p2,p3,p7,p61,trivial⟩
private lemma p15647 : Nat.Prime 15647 := prime_of_lucas (a := 5) (fs := [(2,1),(7823,1)]) rfl ⟨p2,p7823,trivial⟩
private lemma p15817 : Nat.Prime 15817 := prime_of_lucas (a := 5) (fs := [(2,3),(3,1),(659,1)]) rfl ⟨p2,p3,p659,trivial⟩
private lemma p16229 : Nat.Prime 16229 := prime_of_lucas (a := 2) (fs := [(2,2),(4057,1)]) rfl ⟨p2,p4057,trivial⟩
private lemma p16561 : Nat.Prime 16561 := prime_of_lucas (a := 7) (fs := [(2,4),(3,2),(5,1),(23,1)]) rfl ⟨p2,p3,p5,p23,trivial⟩
private lemma p16657 : Nat.Prime 16657 := prime_of_lucas (a := 5) (fs := [(2,4),(3,1),(347,1)]) rfl ⟨p2,p3,p347,trivial⟩
private lemma p17317 : Nat.Prime 17317 := prime_of_lucas (a := 2) (fs := [(2,2),(3,2),(13,1),(37,1)]) rfl ⟨p2,p3,p13,p37,trivial⟩
private lemma p17491 : Nat.Prime 17491 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(5,1),(11,1),(53,1)]) rfl ⟨p2,p3,p5,p11,p53,trivial⟩
private lemma p17713 : Nat.Prime 17713 := prime_of_lucas (a := 7) (fs := [(2,4),(3,3),(41,1)]) rfl ⟨p2,p3,p41,trivial⟩
private lemma p17863 : Nat.Prime 17863 := prime_of_lucas (a := 6) (fs := [(2,1),(3,1),(13,1),(229,1)]) rfl ⟨p2,p3,p13,p229,trivial⟩
private lemma p18413 : Nat.Prime 18413 := prime_of_lucas (a := 2) (fs := [(2,2),(4603,1)]) rfl ⟨p2,p4603,trivial⟩
private lemma p18593 : Nat.Prime 18593 := prime_of_lucas (a := 3) (fs := [(2,5),(7,1),(83,1)]) rfl ⟨p2,p7,p83,trivial⟩
private lemma p19379 : Nat.Prime 19379 := prime_of_lucas (a := 2) (fs := [(2,1),(9689,1)]) rfl ⟨p2,p9689,trivial⟩
private lemma p19391 : Nat.Prime 19391 := prime_of_lucas (a := 11) (fs := [(2,1),(5,1),(7,1),(277,1)]) rfl ⟨p2,p5,p7,p277,trivial⟩
private lemma p19699 : Nat.Prime 19699 := prime_of_lucas (a := 7) (fs := [(2,1),(3,1),(7,2),(67,1)]) rfl ⟨p2,p3,p7,p67,trivial⟩
private lemma p19813 : Nat.Prime 19813 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(13,1),(127,1)]) rfl ⟨p2,p3,p13,p127,trivial⟩
private lemma p20353 : Nat.Prime 20353 := prime_of_lucas (a := 5) (fs := [(2,7),(3,1),(53,1)]) rfl ⟨p2,p3,p53,trivial⟩
private lemma p20899 : Nat.Prime 20899 := prime_of_lucas (a := 2) (fs := [(2,1),(3,5),(43,1)]) rfl ⟨p2,p3,p43,trivial⟩
private lemma p21481 : Nat.Prime 21481 := prime_of_lucas (a := 13) (fs := [(2,3),(3,1),(5,1),(179,1)]) rfl ⟨p2,p3,p5,p179,trivial⟩
private lemma p21611 : Nat.Prime 21611 := prime_of_lucas (a := 2) (fs := [(2,1),(5,1),(2161,1)]) rfl ⟨p2,p5,p2161,trivial⟩
private lemma p21649 : Nat.Prime 21649 := prime_of_lucas (a := 14) (fs := [(2,4),(3,1),(11,1),(41,1)]) rfl ⟨p2,p3,p11,p41,trivial⟩
private lemma p21943 : Nat.Prime 21943 := prime_of_lucas (a := 5) (fs := [(2,1),(3,2),(23,1),(53,1)]) rfl ⟨p2,p3,p23,p53,trivial⟩
private lemma p22003 : Nat.Prime 22003 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(19,1),(193,1)]) rfl ⟨p2,p3,p19,p193,trivial⟩
private lemma p22079 : Nat.Prime 22079 := prime_of_lucas (a := 7) (fs := [(2,1),(7,1),(19,1),(83,1)]) rfl ⟨p2,p7,p19,p83,trivial⟩
private lemma p25603 : Nat.Prime 25603 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(17,1),(251,1)]) rfl ⟨p2,p3,p17,p251,trivial⟩
private lemma p25639 : Nat.Prime 25639 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(4273,1)]) rfl ⟨p2,p3,p4273,trivial⟩
private lemma p26393 : Nat.Prime 26393 := prime_of_lucas (a := 3) (fs := [(2,3),(3299,1)]) rfl ⟨p2,p3299,trivial⟩
private lemma p28069 : Nat.Prime 28069 := prime_of_lucas (a := 7) (fs := [(2,2),(3,1),(2339,1)]) rfl ⟨p2,p3,p2339,trivial⟩
private lemma p28219 : Nat.Prime 28219 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(4703,1)]) rfl ⟨p2,p3,p4703,trivial⟩
private lemma p28433 : Nat.Prime 28433 := prime_of_lucas (a := 3) (fs := [(2,4),(1777,1)]) rfl ⟨p2,p1777,trivial⟩
private lemma p29723 : Nat.Prime 29723 := prime_of_lucas (a := 2) (fs := [(2,1),(7,1),(11,1),(193,1)]) rfl ⟨p2,p7,p11,p193,trivial⟩
private lemma p29851 : Nat.Prime 29851 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(5,2),(199,1)]) rfl ⟨p2,p3,p5,p199,trivial⟩
private lemma p30391 : Nat.Prime 30391 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(5,1),(1013,1)]) rfl ⟨p2,p3,p5,p1013,trivial⟩
private lemma p30509 : Nat.Prime 30509 := prime_of_lucas (a := 2) (fs := [(2,2),(29,1),(263,1)]) rfl ⟨p2,p29,p263,trivial⟩
private lemma p31307 : Nat.Prime 31307 := prime_of_lucas (a := 2) (fs := [(2,1),(11,1),(1423,1)]) rfl ⟨p2,p11,p1423,trivial⟩
private lemma p32971 : Nat.Prime 32971 := prime_of_lucas (a := 11) (fs := [(2,1),(3,1),(5,1),(7,1),(157,1)]) rfl ⟨p2,p3,p5,p7,p157,trivial⟩
private lemma p33023 : Nat.Prime 33023 := prime_of_lucas (a := 5) (fs := [(2,1),(11,1),(19,1),(79,1)]) rfl ⟨p2,p11,p19,p79,trivial⟩
private lemma p33941 : Nat.Prime 33941 := prime_of_lucas (a := 2) (fs := [(2,2),(5,1),(1697,1)]) rfl ⟨p2,p5,p1697,trivial⟩
private lemma p35419 : Nat.Prime 35419 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(5903,1)]) rfl ⟨p2,p3,p5903,trivial⟩
private lemma p36551 : Nat.Prime 36551 := prime_of_lucas (a := 7) (fs := [(2,1),(5,2),(17,1),(43,1)]) rfl ⟨p2,p5,p17,p43,trivial⟩
private lemma p37369 : Nat.Prime 37369 := prime_of_lucas (a := 7) (fs := [(2,3),(3,3),(173,1)]) rfl ⟨p2,p3,p173,trivial⟩
private lemma p37663 : Nat.Prime 37663 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(6277,1)]) rfl ⟨p2,p3,p6277,trivial⟩
private lemma p38377 : Nat.Prime 38377 := prime_of_lucas (a := 5) (fs := [(2,3),(3,2),(13,1),(41,1)]) rfl ⟨p2,p3,p13,p41,trivial⟩
private lemma p38501 : Nat.Prime 38501 := prime_of_lucas (a := 2) (fs := [(2,2),(5,3),(7,1),(11,1)]) rfl ⟨p2,p5,p7,p11,trivial⟩
private lemma p40471 : Nat.Prime 40471 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(5,1),(19,1),(71,1)]) rfl ⟨p2,p3,p5,p19,p71,trivial⟩
private lemma p42677 : Nat.Prime 42677 := prime_of_lucas (a := 2) (fs := [(2,2),(47,1),(227,1)]) rfl ⟨p2,p47,p227,trivial⟩
private lemma p43063 : Nat.Prime 43063 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(7177,1)]) rfl ⟨p2,p3,p7177,trivial⟩
private lemma p45833 : Nat.Prime 45833 := prime_of_lucas (a := 5) (fs := [(2,3),(17,1),(337,1)]) rfl ⟨p2,p17,p337,trivial⟩
private lemma p46477 : Nat.Prime 46477 := prime_of_lucas (a := 2) (fs := [(2,2),(3,2),(1291,1)]) rfl ⟨p2,p3,p1291,trivial⟩
private lemma p47743 : Nat.Prime 47743 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(73,1),(109,1)]) rfl ⟨p2,p3,p73,p109,trivial⟩
private lemma p47797 : Nat.Prime 47797 := prime_of_lucas (a := 5) (fs := [(2,2),(3,1),(7,1),(569,1)]) rfl ⟨p2,p3,p7,p569,trivial⟩
private lemma p49481 : Nat.Prime 49481 := prime_of_lucas (a := 3) (fs := [(2,3),(5,1),(1237,1)]) rfl ⟨p2,p5,p1237,trivial⟩
private lemma p50051 : Nat.Prime 50051 := prime_of_lucas (a := 2) (fs := [(2,1),(5,2),(7,1),(11,1),(13,1)]) rfl ⟨p2,p5,p7,p11,p13,trivial⟩
private lemma p50129 : Nat.Prime 50129 := prime_of_lucas (a := 3) (fs := [(2,4),(13,1),(241,1)]) rfl ⟨p2,p13,p241,trivial⟩
private lemma p50497 : Nat.Prime 50497 := prime_of_lucas (a := 5) (fs := [(2,6),(3,1),(263,1)]) rfl ⟨p2,p3,p263,trivial⟩
private lemma p51413 : Nat.Prime 51413 := prime_of_lucas (a := 2) (fs := [(2,2),(12853,1)]) rfl ⟨p2,p12853,trivial⟩
private lemma p53093 : Nat.Prime 53093 := prime_of_lucas (a := 2) (fs := [(2,2),(13,1),(1021,1)]) rfl ⟨p2,p13,p1021,trivial⟩
private lemma p53569 : Nat.Prime 53569 := prime_of_lucas (a := 19) (fs := [(2,6),(3,3),(31,1)]) rfl ⟨p2,p3,p31,trivial⟩
private lemma p57397 : Nat.Prime 57397 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(4783,1)]) rfl ⟨p2,p3,p4783,trivial⟩
private lemma p57991 : Nat.Prime 57991 := prime_of_lucas (a := 6) (fs := [(2,1),(3,1),(5,1),(1933,1)]) rfl ⟨p2,p3,p5,p1933,trivial⟩
private lemma p58171 : Nat.Prime 58171 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(5,1),(7,1),(277,1)]) rfl ⟨p2,p3,p5,p7,p277,trivial⟩
private lemma p59447 : Nat.Prime 59447 := prime_of_lucas (a := 5) (fs := [(2,1),(29723,1)]) rfl ⟨p2,p29723,trivial⟩
private lemma p61493 : Nat.Prime 61493 := prime_of_lucas (a := 2) (fs := [(2,2),(15373,1)]) rfl ⟨p2,p15373,trivial⟩
private lemma p61687 : Nat.Prime 61687 := prime_of_lucas (a := 6) (fs := [(2,1),(3,2),(23,1),(149,1)]) rfl ⟨p2,p3,p23,p149,trivial⟩
private lemma p62297 : Nat.Prime 62297 := prime_of_lucas (a := 3) (fs := [(2,3),(13,1),(599,1)]) rfl ⟨p2,p13,p599,trivial⟩
private lemma p64717 : Nat.Prime 64717 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(5393,1)]) rfl ⟨p2,p3,p5393,trivial⟩
private lemma p65479 : Nat.Prime 65479 := prime_of_lucas (a := 7) (fs := [(2,1),(3,1),(7,1),(1559,1)]) rfl ⟨p2,p3,p7,p1559,trivial⟩
private lemma p66047 : Nat.Prime 66047 := prime_of_lucas (a := 5) (fs := [(2,1),(33023,1)]) rfl ⟨p2,p33023,trivial⟩
private lemma p66629 : Nat.Prime 66629 := prime_of_lucas (a := 2) (fs := [(2,2),(16657,1)]) rfl ⟨p2,p16657,trivial⟩
private lemma p67883 : Nat.Prime 67883 := prime_of_lucas (a := 2) (fs := [(2,1),(33941,1)]) rfl ⟨p2,p33941,trivial⟩
private lemma p69341 : Nat.Prime 69341 := prime_of_lucas (a := 3) (fs := [(2,2),(5,1),(3467,1)]) rfl ⟨p2,p5,p3467,trivial⟩
private lemma p69991 : Nat.Prime 69991 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(5,1),(2333,1)]) rfl ⟨p2,p3,p5,p2333,trivial⟩
private lemma p71059 : Nat.Prime 71059 := prime_of_lucas (a := 7) (fs := [(2,1),(3,1),(13,1),(911,1)]) rfl ⟨p2,p3,p13,p911,trivial⟩
private lemma p71119 : Nat.Prime 71119 := prime_of_lucas (a := 3) (fs := [(2,1),(3,4),(439,1)]) rfl ⟨p2,p3,p439,trivial⟩
private lemma p71593 : Nat.Prime 71593 := prime_of_lucas (a := 5) (fs := [(2,3),(3,1),(19,1),(157,1)]) rfl ⟨p2,p3,p19,p157,trivial⟩
private lemma p75253 : Nat.Prime 75253 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(6271,1)]) rfl ⟨p2,p3,p6271,trivial⟩
private lemma p76147 : Nat.Prime 76147 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(7,3),(37,1)]) rfl ⟨p2,p3,p7,p37,trivial⟩
private lemma p78191 : Nat.Prime 78191 := prime_of_lucas (a := 11) (fs := [(2,1),(5,1),(7,1),(1117,1)]) rfl ⟨p2,p5,p7,p1117,trivial⟩
private lemma p79039 : Nat.Prime 79039 := prime_of_lucas (a := 6) (fs := [(2,1),(3,2),(4391,1)]) rfl ⟨p2,p3,p4391,trivial⟩
private lemma p80629 : Nat.Prime 80629 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(6719,1)]) rfl ⟨p2,p3,p6719,trivial⟩
private lemma p81331 : Nat.Prime 81331 := prime_of_lucas (a := 12) (fs := [(2,1),(3,1),(5,1),(2711,1)]) rfl ⟨p2,p3,p5,p2711,trivial⟩
private lemma p85793 : Nat.Prime 85793 := prime_of_lucas (a := 3) (fs := [(2,5),(7,1),(383,1)]) rfl ⟨p2,p7,p383,trivial⟩
private lemma p86171 : Nat.Prime 86171 := prime_of_lucas (a := 7) (fs := [(2,1),(5,1),(7,1),(1231,1)]) rfl ⟨p2,p5,p7,p1231,trivial⟩
private lemma p87181 : Nat.Prime 87181 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(5,1),(1453,1)]) rfl ⟨p2,p3,p5,p1453,trivial⟩
private lemma p89041 : Nat.Prime 89041 := prime_of_lucas (a := 29) (fs := [(2,4),(3,1),(5,1),(7,1),(53,1)]) rfl ⟨p2,p3,p5,p7,p53,trivial⟩
private lemma p90631 : Nat.Prime 90631 := prime_of_lucas (a := 3) (fs := [(2,1),(3,2),(5,1),(19,1),(53,1)]) rfl ⟨p2,p3,p5,p19,p53,trivial⟩
private lemma p91513 : Nat.Prime 91513 := prime_of_lucas (a := 10) (fs := [(2,3),(3,2),(31,1),(41,1)]) rfl ⟨p2,p3,p31,p41,trivial⟩
private lemma p92179 : Nat.Prime 92179 := prime_of_lucas (a := 3) (fs := [(2,1),(3,4),(569,1)]) rfl ⟨p2,p3,p569,trivial⟩
private lemma p93629 : Nat.Prime 93629 := prime_of_lucas (a := 2) (fs := [(2,2),(89,1),(263,1)]) rfl ⟨p2,p89,p263,trivial⟩
private lemma p98963 : Nat.Prime 98963 := prime_of_lucas (a := 2) (fs := [(2,1),(49481,1)]) rfl ⟨p2,p49481,trivial⟩
private lemma p100103 : Nat.Prime 100103 := prime_of_lucas (a := 5) (fs := [(2,1),(50051,1)]) rfl ⟨p2,p50051,trivial⟩
private lemma p101513 : Nat.Prime 101513 := prime_of_lucas (a := 3) (fs := [(2,3),(12689,1)]) rfl ⟨p2,p12689,trivial⟩
private lemma p103657 : Nat.Prime 103657 := prime_of_lucas (a := 5) (fs := [(2,3),(3,1),(7,1),(617,1)]) rfl ⟨p2,p3,p7,p617,trivial⟩
private lemma p106187 : Nat.Prime 106187 := prime_of_lucas (a := 2) (fs := [(2,1),(53093,1)]) rfl ⟨p2,p53093,trivial⟩
private lemma p106279 : Nat.Prime 106279 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(17713,1)]) rfl ⟨p2,p3,p17713,trivial⟩
private lemma p109453 : Nat.Prime 109453 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(7,1),(1303,1)]) rfl ⟨p2,p3,p7,p1303,trivial⟩
private lemma p110569 : Nat.Prime 110569 := prime_of_lucas (a := 29) (fs := [(2,3),(3,1),(17,1),(271,1)]) rfl ⟨p2,p3,p17,p271,trivial⟩
private lemma p120647 : Nat.Prime 120647 := prime_of_lucas (a := 5) (fs := [(2,1),(179,1),(337,1)]) rfl ⟨p2,p179,p337,trivial⟩
private lemma p126223 : Nat.Prime 126223 := prime_of_lucas (a := 6) (fs := [(2,1),(3,1),(109,1),(193,1)]) rfl ⟨p2,p3,p109,p193,trivial⟩
private lemma p128857 : Nat.Prime 128857 := prime_of_lucas (a := 5) (fs := [(2,3),(3,1),(7,1),(13,1),(59,1)]) rfl ⟨p2,p3,p7,p13,p59,trivial⟩
private lemma p129341 : Nat.Prime 129341 := prime_of_lucas (a := 2) (fs := [(2,2),(5,1),(29,1),(223,1)]) rfl ⟨p2,p5,p29,p223,trivial⟩
private lemma p130687 : Nat.Prime 130687 := prime_of_lucas (a := 5) (fs := [(2,1),(3,1),(23,1),(947,1)]) rfl ⟨p2,p3,p23,p947,trivial⟩
private lemma p132019 : Nat.Prime 132019 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(22003,1)]) rfl ⟨p2,p3,p22003,trivial⟩
private lemma p132241 : Nat.Prime 132241 := prime_of_lucas (a := 11) (fs := [(2,4),(3,1),(5,1),(19,1),(29,1)]) rfl ⟨p2,p3,p5,p19,p29,trivial⟩
private lemma p135661 : Nat.Prime 135661 := prime_of_lucas (a := 10) (fs := [(2,2),(3,1),(5,1),(7,1),(17,1),(19,1)]) rfl ⟨p2,p3,p5,p7,p17,p19,trivial⟩
private lemma p138683 : Nat.Prime 138683 := prime_of_lucas (a := 2) (fs := [(2,1),(69341,1)]) rfl ⟨p2,p69341,trivial⟩
private lemma p143159 : Nat.Prime 143159 := prime_of_lucas (a := 7) (fs := [(2,1),(31,1),(2309,1)]) rfl ⟨p2,p31,p2309,trivial⟩
private lemma p152017 : Nat.Prime 152017 := prime_of_lucas (a := 10) (fs := [(2,4),(3,1),(3167,1)]) rfl ⟨p2,p3,p3167,trivial⟩
private lemma p152419 : Nat.Prime 152419 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(7,1),(19,1),(191,1)]) rfl ⟨p2,p3,p7,p19,p191,trivial⟩
private lemma p163171 : Nat.Prime 163171 := prime_of_lucas (a := 2) (fs := [(2,1),(3,2),(5,1),(7,2),(37,1)]) rfl ⟨p2,p3,p5,p7,p37,trivial⟩
private lemma p168037 : Nat.Prime 168037 := prime_of_lucas (a := 15) (fs := [(2,2),(3,1),(11,1),(19,1),(67,1)]) rfl ⟨p2,p3,p11,p19,p67,trivial⟩
private lemma p171233 : Nat.Prime 171233 := prime_of_lucas (a := 3) (fs := [(2,5),(5351,1)]) rfl ⟨p2,p5351,trivial⟩
private lemma p173263 : Nat.Prime 173263 := prime_of_lucas (a := 5) (fs := [(2,1),(3,1),(67,1),(431,1)]) rfl ⟨p2,p3,p67,p431,trivial⟩
private lemma p177131 : Nat.Prime 177131 := prime_of_lucas (a := 2) (fs := [(2,1),(5,1),(17713,1)]) rfl ⟨p2,p5,p17713,trivial⟩
private lemma p177739 : Nat.Prime 177739 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(11,1),(2693,1)]) rfl ⟨p2,p3,p11,p2693,trivial⟩
private lemma p180847 : Nat.Prime 180847 := prime_of_lucas (a := 6) (fs := [(2,1),(3,3),(17,1),(197,1)]) rfl ⟨p2,p3,p17,p197,trivial⟩
private lemma p181549 : Nat.Prime 181549 := prime_of_lucas (a := 6) (fs := [(2,2),(3,3),(41,2)]) rfl ⟨p2,p3,p41,trivial⟩
private lemma p183377 : Nat.Prime 183377 := prime_of_lucas (a := 3) (fs := [(2,4),(73,1),(157,1)]) rfl ⟨p2,p73,p157,trivial⟩
private lemma p186763 : Nat.Prime 186763 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(17,1),(1831,1)]) rfl ⟨p2,p3,p17,p1831,trivial⟩
private lemma p187003 : Nat.Prime 187003 := prime_of_lucas (a := 3) (fs := [(2,1),(3,3),(3463,1)]) rfl ⟨p2,p3,p3463,trivial⟩
private lemma p187843 : Nat.Prime 187843 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(31307,1)]) rfl ⟨p2,p3,p31307,trivial⟩
private lemma p190129 : Nat.Prime 190129 := prime_of_lucas (a := 19) (fs := [(2,4),(3,1),(17,1),(233,1)]) rfl ⟨p2,p3,p17,p233,trivial⟩
private lemma p192161 : Nat.Prime 192161 := prime_of_lucas (a := 3) (fs := [(2,5),(5,1),(1201,1)]) rfl ⟨p2,p5,p1201,trivial⟩
private lemma p209569 : Nat.Prime 209569 := prime_of_lucas (a := 7) (fs := [(2,5),(3,1),(37,1),(59,1)]) rfl ⟨p2,p3,p37,p59,trivial⟩
private lemma p209987 : Nat.Prime 209987 := prime_of_lucas (a := 2) (fs := [(2,1),(7,1),(53,1),(283,1)]) rfl ⟨p2,p7,p53,p283,trivial⟩
private lemma p214021 : Nat.Prime 214021 := prime_of_lucas (a := 2) (fs := [(2,2),(3,2),(5,1),(29,1),(41,1)]) rfl ⟨p2,p3,p5,p29,p41,trivial⟩
private lemma p214811 : Nat.Prime 214811 := prime_of_lucas (a := 2) (fs := [(2,1),(5,1),(21481,1)]) rfl ⟨p2,p5,p21481,trivial⟩
private lemma p219937 : Nat.Prime 219937 := prime_of_lucas (a := 5) (fs := [(2,5),(3,1),(29,1),(79,1)]) rfl ⟨p2,p3,p29,p79,trivial⟩
private lemma p229589 : Nat.Prime 229589 := prime_of_lucas (a := 2) (fs := [(2,2),(57397,1)]) rfl ⟨p2,p57397,trivial⟩
private lemma p236653 : Nat.Prime 236653 := prime_of_lucas (a := 5) (fs := [(2,2),(3,1),(13,1),(37,1),(41,1)]) rfl ⟨p2,p3,p13,p37,p41,trivial⟩
private lemma p243577 : Nat.Prime 243577 := prime_of_lucas (a := 5) (fs := [(2,3),(3,2),(17,1),(199,1)]) rfl ⟨p2,p3,p17,p199,trivial⟩
private lemma p247853 : Nat.Prime 247853 := prime_of_lucas (a := 3) (fs := [(2,2),(11,1),(43,1),(131,1)]) rfl ⟨p2,p11,p43,p131,trivial⟩
private lemma p248293 : Nat.Prime 248293 := prime_of_lucas (a := 6) (fs := [(2,2),(3,3),(11,2),(19,1)]) rfl ⟨p2,p3,p11,p19,trivial⟩
private lemma p255217 : Nat.Prime 255217 := prime_of_lucas (a := 11) (fs := [(2,4),(3,1),(13,1),(409,1)]) rfl ⟨p2,p3,p13,p409,trivial⟩
private lemma p256181 : Nat.Prime 256181 := prime_of_lucas (a := 2) (fs := [(2,2),(5,1),(12809,1)]) rfl ⟨p2,p5,p12809,trivial⟩
private lemma p257783 : Nat.Prime 257783 := prime_of_lucas (a := 5) (fs := [(2,1),(7,1),(18413,1)]) rfl ⟨p2,p7,p18413,trivial⟩
private lemma p259219 : Nat.Prime 259219 := prime_of_lucas (a := 2) (fs := [(2,1),(3,2),(14401,1)]) rfl ⟨p2,p3,p14401,trivial⟩
private lemma p285049 : Nat.Prime 285049 := prime_of_lucas (a := 11) (fs := [(2,3),(3,2),(37,1),(107,1)]) rfl ⟨p2,p3,p37,p107,trivial⟩
private lemma p286733 : Nat.Prime 286733 := prime_of_lucas (a := 2) (fs := [(2,2),(97,1),(739,1)]) rfl ⟨p2,p97,p739,trivial⟩
private lemma p300823 : Nat.Prime 300823 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(181,1),(277,1)]) rfl ⟨p2,p3,p181,p277,trivial⟩
private lemma p301127 : Nat.Prime 301127 := prime_of_lucas (a := 5) (fs := [(2,1),(7,1),(137,1),(157,1)]) rfl ⟨p2,p7,p137,p157,trivial⟩
private lemma p301657 : Nat.Prime 301657 := prime_of_lucas (a := 10) (fs := [(2,3),(3,1),(12569,1)]) rfl ⟨p2,p3,p12569,trivial⟩
private lemma p303293 : Nat.Prime 303293 := prime_of_lucas (a := 2) (fs := [(2,2),(11,1),(61,1),(113,1)]) rfl ⟨p2,p11,p61,p113,trivial⟩
private lemma p311041 : Nat.Prime 311041 := prime_of_lucas (a := 7) (fs := [(2,8),(3,5),(5,1)]) rfl ⟨p2,p3,p5,trivial⟩
private lemma p321313 : Nat.Prime 321313 := prime_of_lucas (a := 7) (fs := [(2,5),(3,1),(3347,1)]) rfl ⟨p2,p3,p3347,trivial⟩
private lemma p329591 : Nat.Prime 329591 := prime_of_lucas (a := 13) (fs := [(2,1),(5,1),(23,1),(1433,1)]) rfl ⟨p2,p5,p23,p1433,trivial⟩
private lemma p333419 : Nat.Prime 333419 := prime_of_lucas (a := 2) (fs := [(2,1),(47,1),(3547,1)]) rfl ⟨p2,p47,p3547,trivial⟩
private lemma p337871 : Nat.Prime 337871 := prime_of_lucas (a := 14) (fs := [(2,1),(5,1),(13,1),(23,1),(113,1)]) rfl ⟨p2,p5,p13,p23,p113,trivial⟩
private lemma p342467 : Nat.Prime 342467 := prime_of_lucas (a := 2) (fs := [(2,1),(171233,1)]) rfl ⟨p2,p171233,trivial⟩
private lemma p347671 : Nat.Prime 347671 := prime_of_lucas (a := 7) (fs := [(2,1),(3,2),(5,1),(3863,1)]) rfl ⟨p2,p3,p5,p3863,trivial⟩
private lemma p349039 : Nat.Prime 349039 := prime_of_lucas (a := 3) (fs := [(2,1),(3,2),(19391,1)]) rfl ⟨p2,p3,p19391,trivial⟩
private lemma p367201 : Nat.Prime 367201 := prime_of_lucas (a := 11) (fs := [(2,5),(3,3),(5,2),(17,1)]) rfl ⟨p2,p3,p5,p17,trivial⟩
private lemma p373783 : Nat.Prime 373783 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(62297,1)]) rfl ⟨p2,p3,p62297,trivial⟩
private lemma p376529 : Nat.Prime 376529 := prime_of_lucas (a := 3) (fs := [(2,4),(101,1),(233,1)]) rfl ⟨p2,p101,p233,trivial⟩
private lemma p377327 : Nat.Prime 377327 := prime_of_lucas (a := 5) (fs := [(2,1),(37,1),(5099,1)]) rfl ⟨p2,p37,p5099,trivial⟩
private lemma p388727 : Nat.Prime 388727 := prime_of_lucas (a := 5) (fs := [(2,1),(13,1),(14951,1)]) rfl ⟨p2,p13,p14951,trivial⟩
private lemma p391283 : Nat.Prime 391283 := prime_of_lucas (a := 2) (fs := [(2,1),(31,1),(6311,1)]) rfl ⟨p2,p31,p6311,trivial⟩
private lemma p400759 : Nat.Prime 400759 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(17,1),(3929,1)]) rfl ⟨p2,p3,p17,p3929,trivial⟩
private lemma p420799 : Nat.Prime 420799 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(7,1),(43,1),(233,1)]) rfl ⟨p2,p3,p7,p43,p233,trivial⟩
private lemma p430811 : Nat.Prime 430811 := prime_of_lucas (a := 2) (fs := [(2,1),(5,1),(67,1),(643,1)]) rfl ⟨p2,p5,p67,p643,trivial⟩
private lemma p465433 : Nat.Prime 465433 := prime_of_lucas (a := 7) (fs := [(2,3),(3,1),(11,1),(41,1),(43,1)]) rfl ⟨p2,p3,p11,p41,p43,trivial⟩
private lemma p495707 : Nat.Prime 495707 := prime_of_lucas (a := 2) (fs := [(2,1),(247853,1)]) rfl ⟨p2,p247853,trivial⟩
private lemma p515429 : Nat.Prime 515429 := prime_of_lucas (a := 2) (fs := [(2,2),(128857,1)]) rfl ⟨p2,p128857,trivial⟩
private lemma p522749 : Nat.Prime 522749 := prime_of_lucas (a := 2) (fs := [(2,2),(130687,1)]) rfl ⟨p2,p130687,trivial⟩
private lemma p533033 : Nat.Prime 533033 := prime_of_lucas (a := 3) (fs := [(2,3),(66629,1)]) rfl ⟨p2,p66629,trivial⟩
private lemma p583339 : Nat.Prime 583339 := prime_of_lucas (a := 10) (fs := [(2,1),(3,1),(7,1),(17,1),(19,1),(43,1)]) rfl ⟨p2,p3,p7,p17,p19,p43,trivial⟩
private lemma p600623 : Nat.Prime 600623 := prime_of_lucas (a := 5) (fs := [(2,1),(11,1),(23,1),(1187,1)]) rfl ⟨p2,p11,p23,p1187,trivial⟩
private lemma p625529 : Nat.Prime 625529 := prime_of_lucas (a := 3) (fs := [(2,3),(78191,1)]) rfl ⟨p2,p78191,trivial⟩
private lemma p675743 : Nat.Prime 675743 := prime_of_lucas (a := 5) (fs := [(2,1),(337871,1)]) rfl ⟨p2,p337871,trivial⟩
private lemma p688433 : Nat.Prime 688433 := prime_of_lucas (a := 3) (fs := [(2,4),(17,1),(2531,1)]) rfl ⟨p2,p17,p2531,trivial⟩
private lemma p699791 : Nat.Prime 699791 := prime_of_lucas (a := 14) (fs := [(2,1),(5,1),(7,1),(13,1),(769,1)]) rfl ⟨p2,p5,p7,p13,p769,trivial⟩
private lemma p731047 : Nat.Prime 731047 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(37,2),(89,1)]) rfl ⟨p2,p3,p37,p89,trivial⟩
private lemma p747053 : Nat.Prime 747053 := prime_of_lucas (a := 2) (fs := [(2,2),(186763,1)]) rfl ⟨p2,p186763,trivial⟩
private lemma p765749 : Nat.Prime 765749 := prime_of_lucas (a := 2) (fs := [(2,2),(17,1),(11261,1)]) rfl ⟨p2,p17,p11261,trivial⟩
private lemma p782083 : Nat.Prime 782083 := prime_of_lucas (a := 2) (fs := [(2,1),(3,3),(7,1),(2069,1)]) rfl ⟨p2,p3,p7,p2069,trivial⟩
private lemma p804511 : Nat.Prime 804511 := prime_of_lucas (a := 11) (fs := [(2,1),(3,2),(5,1),(7,1),(1277,1)]) rfl ⟨p2,p3,p5,p7,p1277,trivial⟩
private lemma p865741 : Nat.Prime 865741 := prime_of_lucas (a := 6) (fs := [(2,2),(3,1),(5,1),(47,1),(307,1)]) rfl ⟨p2,p3,p5,p47,p307,trivial⟩
private lemma p874889 : Nat.Prime 874889 := prime_of_lucas (a := 3) (fs := [(2,3),(7,1),(17,1),(919,1)]) rfl ⟨p2,p7,p17,p919,trivial⟩
private lemma p911873 : Nat.Prime 911873 := prime_of_lucas (a := 3) (fs := [(2,9),(13,1),(137,1)]) rfl ⟨p2,p13,p137,trivial⟩
private lemma p927373 : Nat.Prime 927373 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(109,1),(709,1)]) rfl ⟨p2,p3,p109,p709,trivial⟩
private lemma p955139 : Nat.Prime 955139 := prime_of_lucas (a := 6) (fs := [(2,1),(61,1),(7829,1)]) rfl ⟨p2,p61,p7829,trivial⟩
private lemma p969721 : Nat.Prime 969721 := prime_of_lucas (a := 19) (fs := [(2,3),(3,1),(5,1),(8081,1)]) rfl ⟨p2,p3,p5,p8081,trivial⟩
private lemma p976483 : Nat.Prime 976483 := prime_of_lucas (a := 2) (fs := [(2,1),(3,3),(13,2),(107,1)]) rfl ⟨p2,p3,p13,p107,trivial⟩
private lemma p1067749 : Nat.Prime 1067749 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(11,1),(8089,1)]) rfl ⟨p2,p3,p11,p8089,trivial⟩
private lemma p1094531 : Nat.Prime 1094531 := prime_of_lucas (a := 6) (fs := [(2,1),(5,1),(109453,1)]) rfl ⟨p2,p5,p109453,trivial⟩
private lemma p1116053 : Nat.Prime 1116053 := prime_of_lucas (a := 2) (fs := [(2,2),(7,1),(23,1),(1733,1)]) rfl ⟨p2,p7,p23,p1733,trivial⟩
private lemma p1152181 : Nat.Prime 1152181 := prime_of_lucas (a := 10) (fs := [(2,2),(3,2),(5,1),(37,1),(173,1)]) rfl ⟨p2,p3,p5,p37,p173,trivial⟩
private lemma p1201247 : Nat.Prime 1201247 := prime_of_lucas (a := 5) (fs := [(2,1),(600623,1)]) rfl ⟨p2,p600623,trivial⟩
private lemma p1262231 : Nat.Prime 1262231 := prime_of_lucas (a := 11) (fs := [(2,1),(5,1),(126223,1)]) rfl ⟨p2,p5,p126223,trivial⟩
private lemma p1420577 : Nat.Prime 1420577 := prime_of_lucas (a := 3) (fs := [(2,5),(103,1),(431,1)]) rfl ⟨p2,p103,p431,trivial⟩
private lemma p1564159 : Nat.Prime 1564159 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(103,1),(2531,1)]) rfl ⟨p2,p3,p103,p2531,trivial⟩
private lemma p1732631 : Nat.Prime 1732631 := prime_of_lucas (a := 23) (fs := [(2,1),(5,1),(173263,1)]) rfl ⟨p2,p5,p173263,trivial⟩
private lemma p1749779 : Nat.Prime 1749779 := prime_of_lucas (a := 2) (fs := [(2,1),(874889,1)]) rfl ⟨p2,p874889,trivial⟩
private lemma p1804381 : Nat.Prime 1804381 := prime_of_lucas (a := 18) (fs := [(2,2),(3,1),(5,1),(17,1),(29,1),(61,1)]) rfl ⟨p2,p3,p5,p17,p29,p61,trivial⟩
private lemma p1815491 : Nat.Prime 1815491 := prime_of_lucas (a := 2) (fs := [(2,1),(5,1),(181549,1)]) rfl ⟨p2,p5,p181549,trivial⟩
private lemma p1852171 : Nat.Prime 1852171 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(5,1),(107,1),(577,1)]) rfl ⟨p2,p3,p5,p107,p577,trivial⟩
private lemma p1863269 : Nat.Prime 1863269 := prime_of_lucas (a := 2) (fs := [(2,2),(11,1),(17,1),(47,1),(53,1)]) rfl ⟨p2,p11,p17,p47,p53,trivial⟩
private lemma p1905017 : Nat.Prime 1905017 := prime_of_lucas (a := 3) (fs := [(2,3),(19,1),(83,1),(151,1)]) rfl ⟨p2,p19,p83,p151,trivial⟩
private lemma p1927879 : Nat.Prime 1927879 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(321313,1)]) rfl ⟨p2,p3,p321313,trivial⟩
private lemma p1976987 : Nat.Prime 1976987 := prime_of_lucas (a := 2) (fs := [(2,1),(11,1),(73,1),(1231,1)]) rfl ⟨p2,p11,p73,p1231,trivial⟩
private lemma p2030257 : Nat.Prime 2030257 := prime_of_lucas (a := 5) (fs := [(2,4),(3,2),(23,1),(613,1)]) rfl ⟨p2,p3,p23,p613,trivial⟩
private lemma p2074913 : Nat.Prime 2074913 := prime_of_lucas (a := 3) (fs := [(2,5),(7,1),(59,1),(157,1)]) rfl ⟨p2,p7,p59,p157,trivial⟩
private lemma p2082599 : Nat.Prime 2082599 := prime_of_lucas (a := 7) (fs := [(2,1),(7,2),(79,1),(269,1)]) rfl ⟨p2,p7,p79,p269,trivial⟩
private lemma p2181349 : Nat.Prime 2181349 := prime_of_lucas (a := 2) (fs := [(2,2),(3,2),(13,1),(59,1),(79,1)]) rfl ⟨p2,p3,p13,p59,p79,trivial⟩
private lemma p2232107 : Nat.Prime 2232107 := prime_of_lucas (a := 2) (fs := [(2,1),(1116053,1)]) rfl ⟨p2,p1116053,trivial⟩
private lemma p2355247 : Nat.Prime 2355247 := prime_of_lucas (a := 5) (fs := [(2,1),(3,2),(23,1),(5689,1)]) rfl ⟨p2,p3,p23,p5689,trivial⟩
private lemma p2677393 : Nat.Prime 2677393 := prime_of_lucas (a := 7) (fs := [(2,4),(3,2),(18593,1)]) rfl ⟨p2,p3,p18593,trivial⟩
private lemma p2729569 : Nat.Prime 2729569 := prime_of_lucas (a := 11) (fs := [(2,5),(3,1),(28433,1)]) rfl ⟨p2,p3,p28433,trivial⟩
private lemma p2736889 : Nat.Prime 2736889 := prime_of_lucas (a := 29) (fs := [(2,3),(3,1),(7,1),(11,1),(1481,1)]) rfl ⟨p2,p3,p7,p11,p1481,trivial⟩
private lemma p3079093 : Nat.Prime 3079093 := prime_of_lucas (a := 5) (fs := [(2,2),(3,1),(59,1),(4349,1)]) rfl ⟨p2,p3,p59,p4349,trivial⟩
private lemma p3198199 : Nat.Prime 3198199 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(533033,1)]) rfl ⟨p2,p3,p533033,trivial⟩
private lemma p3459409 : Nat.Prime 3459409 := prime_of_lucas (a := 11) (fs := [(2,4),(3,1),(97,1),(743,1)]) rfl ⟨p2,p3,p97,p743,trivial⟩
private lemma p3684193 : Nat.Prime 3684193 := prime_of_lucas (a := 5) (fs := [(2,5),(3,1),(38377,1)]) rfl ⟨p2,p3,p38377,trivial⟩
private lemma p3744953 : Nat.Prime 3744953 := prime_of_lucas (a := 3) (fs := [(2,3),(23,1),(20353,1)]) rfl ⟨p2,p23,p20353,trivial⟩
private lemma p3967973 : Nat.Prime 3967973 := prime_of_lucas (a := 2) (fs := [(2,2),(103,1),(9631,1)]) rfl ⟨p2,p103,p9631,trivial⟩
private lemma p4020773 : Nat.Prime 4020773 := prime_of_lucas (a := 2) (fs := [(2,2),(7,1),(17,1),(8447,1)]) rfl ⟨p2,p7,p17,p8447,trivial⟩
private lemma p4154209 : Nat.Prime 4154209 := prime_of_lucas (a := 7) (fs := [(2,5),(3,1),(109,1),(397,1)]) rfl ⟨p2,p3,p109,p397,trivial⟩
private lemma p4778183 : Nat.Prime 4778183 := prime_of_lucas (a := 5) (fs := [(2,1),(163,1),(14657,1)]) rfl ⟨p2,p163,p14657,trivial⟩
private lemma p4781389 : Nat.Prime 4781389 := prime_of_lucas (a := 10) (fs := [(2,2),(3,1),(19,1),(67,1),(313,1)]) rfl ⟨p2,p3,p19,p67,p313,trivial⟩
private lemma p4911539 : Nat.Prime 4911539 := prime_of_lucas (a := 2) (fs := [(2,1),(17,1),(19,1),(7603,1)]) rfl ⟨p2,p17,p19,p7603,trivial⟩
private lemma p5352419 : Nat.Prime 5352419 := prime_of_lucas (a := 2) (fs := [(2,1),(593,1),(4513,1)]) rfl ⟨p2,p593,p4513,trivial⟩
private lemma p5396959 : Nat.Prime 5396959 := prime_of_lucas (a := 7) (fs := [(2,1),(3,2),(7,2),(29,1),(211,1)]) rfl ⟨p2,p3,p7,p29,p211,trivial⟩
private lemma p5434421 : Nat.Prime 5434421 := prime_of_lucas (a := 2) (fs := [(2,2),(5,1),(163,1),(1667,1)]) rfl ⟨p2,p5,p163,p1667,trivial⟩
private lemma p5510137 : Nat.Prime 5510137 := prime_of_lucas (a := 5) (fs := [(2,3),(3,1),(229589,1)]) rfl ⟨p2,p3,p229589,trivial⟩
private lemma p5702819 : Nat.Prime 5702819 := prime_of_lucas (a := 2) (fs := [(2,1),(11,1),(259219,1)]) rfl ⟨p2,p11,p259219,trivial⟩
private lemma p5703307 : Nat.Prime 5703307 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(7,2),(19,1),(1021,1)]) rfl ⟨p2,p3,p7,p19,p1021,trivial⟩
private lemma p5918093 : Nat.Prime 5918093 := prime_of_lucas (a := 2) (fs := [(2,2),(937,1),(1579,1)]) rfl ⟨p2,p937,p1579,trivial⟩
private lemma p6388463 : Nat.Prime 6388463 := prime_of_lucas (a := 5) (fs := [(2,1),(947,1),(3373,1)]) rfl ⟨p2,p947,p3373,trivial⟩
private lemma p6757973 : Nat.Prime 6757973 := prime_of_lucas (a := 2) (fs := [(2,2),(13,3),(769,1)]) rfl ⟨p2,p13,p769,trivial⟩
private lemma p6786509 : Nat.Prime 6786509 := prime_of_lucas (a := 3) (fs := [(2,2),(97,1),(17491,1)]) rfl ⟨p2,p97,p17491,trivial⟩
private lemma p6969793 : Nat.Prime 6969793 := prime_of_lucas (a := 5) (fs := [(2,6),(3,1),(31,1),(1171,1)]) rfl ⟨p2,p3,p31,p1171,trivial⟩
private lemma p7939081 : Nat.Prime 7939081 := prime_of_lucas (a := 14) (fs := [(2,3),(3,3),(5,1),(7351,1)]) rfl ⟨p2,p3,p5,p7351,trivial⟩
private lemma p8041547 : Nat.Prime 8041547 := prime_of_lucas (a := 2) (fs := [(2,1),(4020773,1)]) rfl ⟨p2,p4020773,trivial⟩
private lemma p8329423 : Nat.Prime 8329423 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(17,1),(127,1),(643,1)]) rfl ⟨p2,p3,p17,p127,p643,trivial⟩
private lemma p8725397 : Nat.Prime 8725397 := prime_of_lucas (a := 2) (fs := [(2,2),(2181349,1)]) rfl ⟨p2,p2181349,trivial⟩
private lemma p9465317 : Nat.Prime 9465317 := prime_of_lucas (a := 2) (fs := [(2,2),(7,1),(101,1),(3347,1)]) rfl ⟨p2,p7,p101,p3347,trivial⟩
private lemma p9980237 : Nat.Prime 9980237 := prime_of_lucas (a := 2) (fs := [(2,2),(7,1),(431,1),(827,1)]) rfl ⟨p2,p7,p431,p827,trivial⟩
private lemma p10754369 : Nat.Prime 10754369 := prime_of_lucas (a := 3) (fs := [(2,6),(168037,1)]) rfl ⟨p2,p168037,trivial⟩
private lemma p10769287 : Nat.Prime 10769287 := prime_of_lucas (a := 5) (fs := [(2,1),(3,1),(11,1),(163171,1)]) rfl ⟨p2,p3,p11,p163171,trivial⟩
private lemma p10826287 : Nat.Prime 10826287 := prime_of_lucas (a := 17) (fs := [(2,1),(3,1),(1804381,1)]) rfl ⟨p2,p3,p1804381,trivial⟩
private lemma p10826887 : Nat.Prime 10826887 := prime_of_lucas (a := 5) (fs := [(2,1),(3,1),(7,1),(257783,1)]) rfl ⟨p2,p3,p7,p257783,trivial⟩
private lemma p10837283 : Nat.Prime 10837283 := prime_of_lucas (a := 2) (fs := [(2,1),(499,1),(10859,1)]) rfl ⟨p2,p499,p10859,trivial⟩
private lemma p10868843 : Nat.Prime 10868843 := prime_of_lucas (a := 2) (fs := [(2,1),(5434421,1)]) rfl ⟨p2,p5434421,trivial⟩
private lemma p11113027 : Nat.Prime 11113027 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(1852171,1)]) rfl ⟨p2,p3,p1852171,trivial⟩
private lemma p11409137 : Nat.Prime 11409137 := prime_of_lucas (a := 3) (fs := [(2,4),(499,1),(1429,1)]) rfl ⟨p2,p499,p1429,trivial⟩
private lemma p12764443 : Nat.Prime 12764443 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(263,1),(8089,1)]) rfl ⟨p2,p3,p263,p8089,trivial⟩
private lemma p13515947 : Nat.Prime 13515947 := prime_of_lucas (a := 2) (fs := [(2,1),(6757973,1)]) rfl ⟨p2,p6757973,trivial⟩
private lemma p13876223 : Nat.Prime 13876223 := prime_of_lucas (a := 5) (fs := [(2,1),(23,1),(301657,1)]) rfl ⟨p2,p23,p301657,trivial⟩
private lemma p14276069 : Nat.Prime 14276069 := prime_of_lucas (a := 2) (fs := [(2,2),(19,1),(187843,1)]) rfl ⟨p2,p19,p187843,trivial⟩
private lemma p14457451 : Nat.Prime 14457451 := prime_of_lucas (a := 15) (fs := [(2,1),(3,1),(5,2),(7,3),(281,1)]) rfl ⟨p2,p3,p5,p7,p281,trivial⟩
private lemma p14695391 : Nat.Prime 14695391 := prime_of_lucas (a := 21) (fs := [(2,1),(5,1),(23,1),(181,1),(353,1)]) rfl ⟨p2,p5,p23,p181,p353,trivial⟩
private lemma p15699829 : Nat.Prime 15699829 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(79,1),(16561,1)]) rfl ⟨p2,p3,p79,p16561,trivial⟩
private lemma p16064359 : Nat.Prime 16064359 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(2677393,1)]) rfl ⟨p2,p3,p2677393,trivial⟩
private lemma p16522393 : Nat.Prime 16522393 := prime_of_lucas (a := 5) (fs := [(2,3),(3,1),(688433,1)]) rfl ⟨p2,p3,p688433,trivial⟩
private lemma p18385699 : Nat.Prime 18385699 := prime_of_lucas (a := 10) (fs := [(2,1),(3,1),(59,1),(167,1),(311,1)]) rfl ⟨p2,p3,p59,p167,p311,trivial⟩
private lemma p18668303 : Nat.Prime 18668303 := prime_of_lucas (a := 5) (fs := [(2,1),(613,1),(15227,1)]) rfl ⟨p2,p613,p15227,trivial⟩
private lemma p18670177 : Nat.Prime 18670177 := prime_of_lucas (a := 5) (fs := [(2,5),(3,5),(7,4)]) rfl ⟨p2,p3,p7,trivial⟩
private lemma p18772177 : Nat.Prime 18772177 := prime_of_lucas (a := 10) (fs := [(2,4),(3,1),(47,1),(53,1),(157,1)]) rfl ⟨p2,p3,p47,p53,p157,trivial⟩
private lemma p19087489 : Nat.Prime 19087489 := prime_of_lucas (a := 23) (fs := [(2,7),(3,4),(7,1),(263,1)]) rfl ⟨p2,p3,p7,p263,trivial⟩
private lemma p19633727 : Nat.Prime 19633727 := prime_of_lucas (a := 7) (fs := [(2,1),(7,1),(19,1),(31,1),(2381,1)]) rfl ⟨p2,p7,p19,p31,p2381,trivial⟩
private lemma p20323781 : Nat.Prime 20323781 := prime_of_lucas (a := 2) (fs := [(2,2),(5,1),(29,1),(67,1),(523,1)]) rfl ⟨p2,p5,p29,p67,p523,trivial⟩
private lemma p21193463 : Nat.Prime 21193463 := prime_of_lucas (a := 5) (fs := [(2,1),(149,1),(71119,1)]) rfl ⟨p2,p149,p71119,trivial⟩
private lemma p21640987 : Nat.Prime 21640987 := prime_of_lucas (a := 2) (fs := [(2,1),(3,3),(400759,1)]) rfl ⟨p2,p3,p400759,trivial⟩
private lemma p21737687 : Nat.Prime 21737687 := prime_of_lucas (a := 5) (fs := [(2,1),(10868843,1)]) rfl ⟨p2,p10868843,trivial⟩
private lemma p22813229 : Nat.Prime 22813229 := prime_of_lucas (a := 2) (fs := [(2,2),(5703307,1)]) rfl ⟨p2,p5703307,trivial⟩
private lemma p24752789 : Nat.Prime 24752789 := prime_of_lucas (a := 2) (fs := [(2,2),(1009,1),(6133,1)]) rfl ⟨p2,p1009,p6133,trivial⟩
private lemma p25386139 : Nat.Prime 25386139 := prime_of_lucas (a := 2) (fs := [(2,1),(3,2),(179,1),(7879,1)]) rfl ⟨p2,p3,p179,p7879,trivial⟩
private lemma p25493297 : Nat.Prime 25493297 := prime_of_lucas (a := 3) (fs := [(2,4),(37,1),(43063,1)]) rfl ⟨p2,p37,p43063,trivial⟩
private lemma p26266099 : Nat.Prime 26266099 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(1789,1),(2447,1)]) rfl ⟨p2,p3,p1789,p2447,trivial⟩
private lemma p26394469 : Nat.Prime 26394469 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(37,1),(59447,1)]) rfl ⟨p2,p3,p37,p59447,trivial⟩
private lemma p28325573 : Nat.Prime 28325573 := prime_of_lucas (a := 2) (fs := [(2,2),(11,1),(37,1),(127,1),(137,1)]) rfl ⟨p2,p11,p37,p127,p137,trivial⟩
private lemma p29305411 : Nat.Prime 29305411 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(5,1),(19,1),(51413,1)]) rfl ⟨p2,p3,p5,p19,p51413,trivial⟩
private lemma p30656959 : Nat.Prime 30656959 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(479,1),(10667,1)]) rfl ⟨p2,p3,p479,p10667,trivial⟩
private lemma p31298963 : Nat.Prime 31298963 := prime_of_lucas (a := 2) (fs := [(2,1),(239,1),(65479,1)]) rfl ⟨p2,p239,p65479,trivial⟩
private lemma p31364941 : Nat.Prime 31364941 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(5,1),(522749,1)]) rfl ⟨p2,p3,p5,p522749,trivial⟩
private lemma p31666909 : Nat.Prime 31666909 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(7,1),(13,1),(47,1),(617,1)]) rfl ⟨p2,p3,p7,p13,p47,p617,trivial⟩
private lemma p33535813 : Nat.Prime 33535813 := prime_of_lucas (a := 5) (fs := [(2,2),(3,1),(109,1),(25639,1)]) rfl ⟨p2,p3,p109,p25639,trivial⟩
private lemma p33587731 : Nat.Prime 33587731 := prime_of_lucas (a := 3) (fs := [(2,1),(3,3),(5,1),(11,1),(43,1),(263,1)]) rfl ⟨p2,p3,p5,p11,p43,p263,trivial⟩
private lemma p34383641 : Nat.Prime 34383641 := prime_of_lucas (a := 3) (fs := [(2,3),(5,1),(113,1),(7607,1)]) rfl ⟨p2,p5,p113,p7607,trivial⟩
private lemma p36308647 : Nat.Prime 36308647 := prime_of_lucas (a := 3) (fs := [(2,1),(3,2),(11,1),(183377,1)]) rfl ⟨p2,p3,p11,p183377,trivial⟩
private lemma p39634613 : Nat.Prime 39634613 := prime_of_lucas (a := 2) (fs := [(2,2),(23,1),(430811,1)]) rfl ⟨p2,p23,p430811,trivial⟩
private lemma p41993863 : Nat.Prime 41993863 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(107,1),(149,1),(439,1)]) rfl ⟨p2,p3,p107,p149,p439,trivial⟩
private lemma p47634487 : Nat.Prime 47634487 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(7939081,1)]) rfl ⟨p2,p3,p7939081,trivial⟩
private lemma p47871157 : Nat.Prime 47871157 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(79,1),(50497,1)]) rfl ⟨p2,p3,p79,p50497,trivial⟩
private lemma p57297061 : Nat.Prime 57297061 := prime_of_lucas (a := 6) (fs := [(2,2),(3,2),(5,1),(67,1),(4751,1)]) rfl ⟨p2,p3,p5,p67,p4751,trivial⟩
private lemma p63049717 : Nat.Prime 63049717 := prime_of_lucas (a := 2) (fs := [(2,2),(3,2),(23,1),(76147,1)]) rfl ⟨p2,p3,p23,p76147,trivial⟩
private lemma p66726713 : Nat.Prime 66726713 := prime_of_lucas (a := 3) (fs := [(2,3),(13,1),(43,2),(347,1)]) rfl ⟨p2,p13,p43,p347,trivial⟩
private lemma p67478119 : Nat.Prime 67478119 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(953,1),(11801,1)]) rfl ⟨p2,p3,p953,p11801,trivial⟩
private lemma p79027759 : Nat.Prime 79027759 := prime_of_lucas (a := 3) (fs := [(2,1),(3,3),(607,1),(2411,1)]) rfl ⟨p2,p3,p607,p2411,trivial⟩
private lemma p94087219 : Nat.Prime 94087219 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(73,1),(214811,1)]) rfl ⟨p2,p3,p73,p214811,trivial⟩
private lemma p98123183 : Nat.Prime 98123183 := prime_of_lucas (a := 5) (fs := [(2,1),(19,1),(29,1),(89041,1)]) rfl ⟨p2,p19,p29,p89041,trivial⟩
private lemma p107338607 : Nat.Prime 107338607 := prime_of_lucas (a := 5) (fs := [(2,1),(3307,1),(16229,1)]) rfl ⟨p2,p3307,p16229,trivial⟩
private lemma p109633879 : Nat.Prime 109633879 := prime_of_lucas (a := 3) (fs := [(2,1),(3,3),(2030257,1)]) rfl ⟨p2,p3,p2030257,trivial⟩
private lemma p110709923 : Nat.Prime 110709923 := prime_of_lucas (a := 2) (fs := [(2,1),(19,1),(41,1),(71059,1)]) rfl ⟨p2,p19,p41,p71059,trivial⟩
private lemma p116273021 : Nat.Prime 116273021 := prime_of_lucas (a := 3) (fs := [(2,2),(5,1),(151,1),(38501,1)]) rfl ⟨p2,p5,p151,p38501,trivial⟩
private lemma p118169521 : Nat.Prime 118169521 := prime_of_lucas (a := 22) (fs := [(2,4),(3,1),(5,1),(7,1),(31,1),(2269,1)]) rfl ⟨p2,p3,p5,p7,p31,p2269,trivial⟩
private lemma p118817663 : Nat.Prime 118817663 := prime_of_lucas (a := 5) (fs := [(2,1),(191,1),(311041,1)]) rfl ⟨p2,p191,p311041,trivial⟩
private lemma p120768667 : Nat.Prime 120768667 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(37,1),(661,1),(823,1)]) rfl ⟨p2,p3,p37,p661,p823,trivial⟩
private lemma p129192559 : Nat.Prime 129192559 := prime_of_lucas (a := 11) (fs := [(2,1),(3,1),(11,1),(41,1),(47743,1)]) rfl ⟨p2,p3,p11,p41,p47743,trivial⟩
private lemma p130486891 : Nat.Prime 130486891 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(5,1),(197,1),(22079,1)]) rfl ⟨p2,p3,p5,p197,p22079,trivial⟩
private lemma p131524331 : Nat.Prime 131524331 := prime_of_lucas (a := 2) (fs := [(2,1),(5,1),(7,2),(47,1),(5711,1)]) rfl ⟨p2,p5,p7,p47,p5711,trivial⟩
private lemma p133453427 : Nat.Prime 133453427 := prime_of_lucas (a := 2) (fs := [(2,1),(66726713,1)]) rfl ⟨p2,p66726713,trivial⟩
private lemma p143345491 : Nat.Prime 143345491 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(5,1),(4778183,1)]) rfl ⟨p2,p3,p5,p4778183,trivial⟩
private lemma p152011061 : Nat.Prime 152011061 := prime_of_lucas (a := 2) (fs := [(2,2),(5,1),(101,1),(75253,1)]) rfl ⟨p2,p5,p101,p75253,trivial⟩
private lemma p159231559 : Nat.Prime 159231559 := prime_of_lucas (a := 15) (fs := [(2,1),(3,1),(71,1),(373783,1)]) rfl ⟨p2,p3,p71,p373783,trivial⟩
private lemma p182505833 : Nat.Prime 182505833 := prime_of_lucas (a := 3) (fs := [(2,3),(22813229,1)]) rfl ⟨p2,p22813229,trivial⟩
private lemma p185607491 : Nat.Prime 185607491 := prime_of_lucas (a := 2) (fs := [(2,1),(5,1),(71,1),(197,1),(1327,1)]) rfl ⟨p2,p5,p71,p197,p1327,trivial⟩
private lemma p186488551 : Nat.Prime 186488551 := prime_of_lucas (a := 3) (fs := [(2,1),(3,2),(5,2),(83,1),(4993,1)]) rfl ⟨p2,p3,p5,p83,p4993,trivial⟩
private lemma p188189647 : Nat.Prime 188189647 := prime_of_lucas (a := 5) (fs := [(2,1),(3,1),(31364941,1)]) rfl ⟨p2,p3,p31364941,trivial⟩
private lemma p190874891 : Nat.Prime 190874891 := prime_of_lucas (a := 2) (fs := [(2,1),(5,1),(19087489,1)]) rfl ⟨p2,p5,p19087489,trivial⟩
private lemma p215004679 : Nat.Prime 215004679 := prime_of_lucas (a := 6) (fs := [(2,1),(3,1),(7,1),(17,1),(301127,1)]) rfl ⟨p2,p3,p7,p17,p301127,trivial⟩
private lemma p220536599 : Nat.Prime 220536599 := prime_of_lucas (a := 23) (fs := [(2,1),(6173,1),(17863,1)]) rfl ⟨p2,p6173,p17863,trivial⟩
private lemma p239056997 : Nat.Prime 239056997 := prime_of_lucas (a := 2) (fs := [(2,2),(31,1),(1927879,1)]) rfl ⟨p2,p31,p1927879,trivial⟩
private lemma p241004083 : Nat.Prime 241004083 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(11,1),(1091,1),(3347,1)]) rfl ⟨p2,p3,p11,p1091,p3347,trivial⟩
private lemma p260284699 : Nat.Prime 260284699 := prime_of_lucas (a := 11) (fs := [(2,1),(3,3),(23,1),(209569,1)]) rfl ⟨p2,p3,p23,p209569,trivial⟩
private lemma p286390127 : Nat.Prime 286390127 := prime_of_lucas (a := 5) (fs := [(2,1),(11,1),(17,1),(765749,1)]) rfl ⟨p2,p11,p17,p765749,trivial⟩
private lemma p295584013 : Nat.Prime 295584013 := prime_of_lucas (a := 2) (fs := [(2,2),(3,3),(2736889,1)]) rfl ⟨p2,p3,p2736889,trivial⟩
private lemma p298606397 : Nat.Prime 298606397 := prime_of_lucas (a := 2) (fs := [(2,2),(11,1),(6786509,1)]) rfl ⟨p2,p11,p6786509,trivial⟩
private lemma p344127529 : Nat.Prime 344127529 := prime_of_lucas (a := 23) (fs := [(2,3),(3,4),(31,1),(37,1),(463,1)]) rfl ⟨p2,p3,p31,p37,p463,trivial⟩
private lemma p345550253 : Nat.Prime 345550253 := prime_of_lucas (a := 2) (fs := [(2,2),(23,1),(37,1),(101513,1)]) rfl ⟨p2,p23,p37,p101513,trivial⟩
private lemma p365011667 : Nat.Prime 365011667 := prime_of_lucas (a := 2) (fs := [(2,1),(182505833,1)]) rfl ⟨p2,p182505833,trivial⟩
private lemma p385062311 : Nat.Prime 385062311 := prime_of_lucas (a := 7) (fs := [(2,1),(5,1),(2609,1),(14759,1)]) rfl ⟨p2,p5,p2609,p14759,trivial⟩
private lemma p405317623 : Nat.Prime 405317623 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(31,1),(643,1),(3389,1)]) rfl ⟨p2,p3,p31,p643,p3389,trivial⟩
private lemma p453087461 : Nat.Prime 453087461 := prime_of_lucas (a := 3) (fs := [(2,2),(5,1),(7,1),(53,1),(227,1),(269,1)]) rfl ⟨p2,p5,p7,p53,p227,p269,trivial⟩
private lemma p470412737 : Nat.Prime 470412737 := prime_of_lucas (a := 3) (fs := [(2,6),(53,1),(138683,1)]) rfl ⟨p2,p53,p138683,trivial⟩
private lemma p476344871 : Nat.Prime 476344871 := prime_of_lucas (a := 7) (fs := [(2,1),(5,1),(47634487,1)]) rfl ⟨p2,p5,p47634487,trivial⟩
private lemma p481107919 : Nat.Prime 481107919 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(313,1),(256181,1)]) rfl ⟨p2,p3,p313,p256181,trivial⟩
private lemma p498016811 : Nat.Prime 498016811 := prime_of_lucas (a := 2) (fs := [(2,1),(5,1),(61,1),(727,1),(1123,1)]) rfl ⟨p2,p5,p61,p727,p1123,trivial⟩
private lemma p614612683 : Nat.Prime 614612683 := prime_of_lucas (a := 3) (fs := [(2,1),(3,2),(503,1),(67883,1)]) rfl ⟨p2,p3,p503,p67883,trivial⟩
private lemma p669632101 : Nat.Prime 669632101 := prime_of_lucas (a := 6) (fs := [(2,2),(3,1),(5,2),(2232107,1)]) rfl ⟨p2,p3,p5,p2232107,trivial⟩
private lemma p697638127 : Nat.Prime 697638127 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(116273021,1)]) rfl ⟨p2,p3,p116273021,trivial⟩
private lemma p713803451 : Nat.Prime 713803451 := prime_of_lucas (a := 2) (fs := [(2,1),(5,2),(14276069,1)]) rfl ⟨p2,p5,p14276069,trivial⟩
private lemma p830883583 : Nat.Prime 830883583 := prime_of_lucas (a := 3) (fs := [(2,1),(3,6),(29,1),(43,1),(457,1)]) rfl ⟨p2,p3,p29,p43,p457,trivial⟩
private lemma p860072947 : Nat.Prime 860072947 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(143345491,1)]) rfl ⟨p2,p3,p143345491,trivial⟩
private lemma p947928763 : Nat.Prime 947928763 := prime_of_lucas (a := 29) (fs := [(2,1),(3,2),(11,2),(23,1),(127,1),(149,1)]) rfl ⟨p2,p3,p11,p23,p127,p149,trivial⟩
private lemma p991343581 : Nat.Prime 991343581 := prime_of_lucas (a := 6) (fs := [(2,2),(3,1),(5,1),(16522393,1)]) rfl ⟨p2,p3,p5,p16522393,trivial⟩
private lemma p1095901799 : Nat.Prime 1095901799 := prime_of_lucas (a := 11) (fs := [(2,1),(19,1),(113,1),(255217,1)]) rfl ⟨p2,p19,p113,p255217,trivial⟩
private lemma p1182336053 : Nat.Prime 1182336053 := prime_of_lucas (a := 2) (fs := [(2,2),(295584013,1)]) rfl ⟨p2,p295584013,trivial⟩
private lemma p1348569623 : Nat.Prime 1348569623 := prime_of_lucas (a := 5) (fs := [(2,1),(41,1),(761,1),(21611,1)]) rfl ⟨p2,p41,p761,p21611,trivial⟩
private lemma p1524885007 : Nat.Prime 1524885007 := prime_of_lucas (a := 7) (fs := [(2,1),(3,1),(17,1),(43,1),(347671,1)]) rfl ⟨p2,p3,p17,p43,p347671,trivial⟩
private lemma p1531117493 : Nat.Prime 1531117493 := prime_of_lucas (a := 2) (fs := [(2,2),(12823,1),(29851,1)]) rfl ⟨p2,p12823,p29851,trivial⟩
private lemma p1550777329 : Nat.Prime 1550777329 := prime_of_lucas (a := 11) (fs := [(2,4),(3,2),(10769287,1)]) rfl ⟨p2,p3,p10769287,trivial⟩
private lemma p1603494677 : Nat.Prime 1603494677 := prime_of_lucas (a := 2) (fs := [(2,2),(7,1),(47,1),(631,1),(1931,1)]) rfl ⟨p2,p7,p47,p631,p1931,trivial⟩
private lemma p1782082949 : Nat.Prime 1782082949 := prime_of_lucas (a := 2) (fs := [(2,2),(37,1),(79,1),(152419,1)]) rfl ⟨p2,p37,p79,p152419,trivial⟩
private lemma p1784286641 : Nat.Prime 1784286641 := prime_of_lucas (a := 3) (fs := [(2,4),(5,1),(23,1),(969721,1)]) rfl ⟨p2,p5,p23,p969721,trivial⟩
private lemma p1889387333 : Nat.Prime 1889387333 := prime_of_lucas (a := 2) (fs := [(2,2),(7,1),(67478119,1)]) rfl ⟨p2,p7,p67478119,trivial⟩
private lemma p2143690379 : Nat.Prime 2143690379 := prime_of_lucas (a := 2) (fs := [(2,1),(17,1),(63049717,1)]) rfl ⟨p2,p17,p63049717,trivial⟩
private lemma p2191803599 : Nat.Prime 2191803599 := prime_of_lucas (a := 13) (fs := [(2,1),(1095901799,1)]) rfl ⟨p2,p1095901799,trivial⟩
private lemma p2364214819 : Nat.Prime 2364214819 := prime_of_lucas (a := 7) (fs := [(2,1),(3,1),(7,2),(8041547,1)]) rfl ⟨p2,p3,p7,p8041547,trivial⟩
private lemma p2370334097 : Nat.Prime 2370334097 := prime_of_lucas (a := 5) (fs := [(2,4),(13,1),(61,1),(127,1),(1471,1)]) rfl ⟨p2,p13,p61,p127,p1471,trivial⟩
private lemma p2630919419 : Nat.Prime 2630919419 := prime_of_lucas (a := 2) (fs := [(2,1),(67,1),(19633727,1)]) rfl ⟨p2,p67,p19633727,trivial⟩
private lemma p2638093919 : Nat.Prime 2638093919 := prime_of_lucas (a := 13) (fs := [(2,1),(1381,1),(955139,1)]) rfl ⟨p2,p1381,p955139,trivial⟩
private lemma p2739754097 : Nat.Prime 2739754097 := prime_of_lucas (a := 3) (fs := [(2,4),(19,1),(37,1),(243577,1)]) rfl ⟨p2,p19,p37,p243577,trivial⟩
private lemma p2914006831 : Nat.Prime 2914006831 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(5,1),(7,1),(13876223,1)]) rfl ⟨p2,p3,p5,p7,p13876223,trivial⟩
private lemma p3031360361 : Nat.Prime 3031360361 := prime_of_lucas (a := 11) (fs := [(2,3),(5,1),(7,1),(10826287,1)]) rfl ⟨p2,p5,p7,p10826287,trivial⟩
private lemma p3155063887 : Nat.Prime 3155063887 := prime_of_lucas (a := 17) (fs := [(2,1),(3,6),(13,1),(19,1),(8761,1)]) rfl ⟨p2,p3,p13,p19,p8761,trivial⟩
private lemma p3214968353 : Nat.Prime 3214968353 := prime_of_lucas (a := 3) (fs := [(2,5),(317,1),(557,1),(569,1)]) rfl ⟨p2,p317,p557,p569,trivial⟩
private lemma p3730654957 : Nat.Prime 3730654957 := prime_of_lucas (a := 11) (fs := [(2,2),(3,1),(7,1),(71,1),(625529,1)]) rfl ⟨p2,p3,p7,p71,p625529,trivial⟩
private lemma p3847260913 : Nat.Prime 3847260913 := prime_of_lucas (a := 5) (fs := [(2,4),(3,1),(11,1),(41,1),(43,1),(4133,1)]) rfl ⟨p2,p3,p11,p41,p43,p4133,trivial⟩
private lemma p5315340007 : Nat.Prime 5315340007 := prime_of_lucas (a := 3) (fs := [(2,1),(3,2),(37,1),(1697,1),(4703,1)]) rfl ⟨p2,p3,p37,p1697,p4703,trivial⟩
private lemma p5894141159 : Nat.Prime 5894141159 := prime_of_lucas (a := 7) (fs := [(2,1),(36551,1),(80629,1)]) rfl ⟨p2,p36551,p80629,trivial⟩
private lemma p6485081969 : Nat.Prime 6485081969 := prime_of_lucas (a := 3) (fs := [(2,4),(405317623,1)]) rfl ⟨p2,p405317623,trivial⟩
private lemma p6852768443 : Nat.Prime 6852768443 := prime_of_lucas (a := 2) (fs := [(2,1),(13,1),(17,1),(23,1),(67,1),(10061,1)]) rfl ⟨p2,p13,p17,p23,p67,p10061,trivial⟩
private lemma p6982098311 : Nat.Prime 6982098311 := prime_of_lucas (a := 11) (fs := [(2,1),(5,1),(11,1),(4013,1),(15817,1)]) rfl ⟨p2,p5,p11,p4013,p15817,trivial⟩
private lemma p7471405913 : Nat.Prime 7471405913 := prime_of_lucas (a := 3) (fs := [(2,3),(1601,1),(583339,1)]) rfl ⟨p2,p1601,p583339,trivial⟩
private lemma p7840231967 : Nat.Prime 7840231967 := prime_of_lucas (a := 5) (fs := [(2,1),(7,2),(89,1),(151,1),(5953,1)]) rfl ⟨p2,p7,p89,p151,p5953,trivial⟩
private lemma p8716580669 : Nat.Prime 8716580669 := prime_of_lucas (a := 2) (fs := [(2,2),(191,1),(11409137,1)]) rfl ⟨p2,p191,p11409137,trivial⟩
private lemma p10272184207 : Nat.Prime 10272184207 := prime_of_lucas (a := 5) (fs := [(2,1),(3,1),(19,1),(1549,1),(58171,1)]) rfl ⟨p2,p3,p19,p1549,p58171,trivial⟩
private lemma p10950350011 : Nat.Prime 10950350011 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(5,1),(365011667,1)]) rfl ⟨p2,p3,p5,p365011667,trivial⟩
private lemma p11057608097 : Nat.Prime 11057608097 := prime_of_lucas (a := 3) (fs := [(2,5),(345550253,1)]) rfl ⟨p2,p345550253,trivial⟩
private lemma p17391003401 : Nat.Prime 17391003401 := prime_of_lucas (a := 3) (fs := [(2,3),(5,2),(17,1),(863,1),(5927,1)]) rfl ⟨p2,p5,p17,p863,p5927,trivial⟩
private lemma p17677108307 : Nat.Prime 17677108307 := prime_of_lucas (a := 2) (fs := [(2,1),(11,1),(13,2),(43,1),(110569,1)]) rfl ⟨p2,p11,p13,p43,p110569,trivial⟩
private lemma p19357333979 : Nat.Prime 19357333979 := prime_of_lucas (a := 2) (fs := [(2,1),(14323,1),(675743,1)]) rfl ⟨p2,p14323,p675743,trivial⟩
private lemma p19410462553 : Nat.Prime 19410462553 := prime_of_lucas (a := 7) (fs := [(2,3),(3,1),(13,2),(37,1),(129341,1)]) rfl ⟨p2,p3,p13,p37,p129341,trivial⟩
private lemma p22929344497 : Nat.Prime 22929344497 := prime_of_lucas (a := 7) (fs := [(2,4),(3,2),(159231559,1)]) rfl ⟨p2,p3,p159231559,trivial⟩
private lemma p24102720619 : Nat.Prime 24102720619 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(967,1),(4154209,1)]) rfl ⟨p2,p3,p967,p4154209,trivial⟩
private lemma p24308956043 : Nat.Prime 24308956043 := prime_of_lucas (a := 2) (fs := [(2,1),(7,1),(199,1),(8725397,1)]) rfl ⟨p2,p7,p199,p8725397,trivial⟩
private lemma p29198401483 : Nat.Prime 29198401483 := prime_of_lucas (a := 5) (fs := [(2,1),(3,1),(37,1),(131524331,1)]) rfl ⟨p2,p3,p37,p131524331,trivial⟩
private lemma p30809947349 : Nat.Prime 30809947349 := prime_of_lucas (a := 2) (fs := [(2,2),(17,1),(453087461,1)]) rfl ⟨p2,p17,p453087461,trivial⟩
private lemma p35405032111 : Nat.Prime 35405032111 := prime_of_lucas (a := 11) (fs := [(2,1),(3,1),(5,1),(7,1),(31,1),(59,1),(92179,1)]) rfl ⟨p2,p3,p5,p7,p31,p59,p92179,trivial⟩
private lemma p39889940371 : Nat.Prime 39889940371 := prime_of_lucas (a := 10) (fs := [(2,1),(3,1),(5,1),(7,1),(31,1),(173,1),(35419,1)]) rfl ⟨p2,p3,p5,p7,p31,p173,p35419,trivial⟩
private lemma p41116610659 : Nat.Prime 41116610659 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(6852768443,1)]) rfl ⟨p2,p3,p6852768443,trivial⟩
private lemma p43407483463 : Nat.Prime 43407483463 := prime_of_lucas (a := 3) (fs := [(2,1),(3,2),(7,1),(31,1),(11113027,1)]) rfl ⟨p2,p3,p7,p31,p11113027,trivial⟩
private lemma p43457819963 : Nat.Prime 43457819963 := prime_of_lucas (a := 2) (fs := [(2,1),(29723,1),(731047,1)]) rfl ⟨p2,p29723,p731047,trivial⟩
private lemma p45200100961 : Nat.Prime 45200100961 := prime_of_lucas (a := 13) (fs := [(2,5),(3,2),(5,1),(7,3),(91513,1)]) rfl ⟨p2,p3,p5,p7,p91513,trivial⟩
private lemma p48617912087 : Nat.Prime 48617912087 := prime_of_lucas (a := 5) (fs := [(2,1),(24308956043,1)]) rfl ⟨p2,p24308956043,trivial⟩
private lemma p48762039817 : Nat.Prime 48762039817 := prime_of_lucas (a := 10) (fs := [(2,3),(3,2),(7,1),(37,1),(151,1),(17317,1)]) rfl ⟨p2,p3,p7,p37,p151,p17317,trivial⟩
private lemma p53826719263 : Nat.Prime 53826719263 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(47,1),(190874891,1)]) rfl ⟨p2,p3,p47,p190874891,trivial⟩
private lemma p55580592317 : Nat.Prime 55580592317 := prime_of_lucas (a := 2) (fs := [(2,2),(23,1),(107,1),(1487,1),(3797,1)]) rfl ⟨p2,p23,p107,p1487,p3797,trivial⟩
private lemma p58437849733 : Nat.Prime 58437849733 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(2347,1),(2074913,1)]) rfl ⟨p2,p3,p2347,p2074913,trivial⟩
private lemma p67481143241 : Nat.Prime 67481143241 := prime_of_lucas (a := 3) (fs := [(2,3),(5,1),(7,1),(241004083,1)]) rfl ⟨p2,p5,p7,p241004083,trivial⟩
private lemma p68374646377 : Nat.Prime 68374646377 := prime_of_lucas (a := 5) (fs := [(2,3),(3,1),(23,1),(1523,1),(81331,1)]) rfl ⟨p2,p3,p23,p1523,p81331,trivial⟩
private lemma p72233731013 : Nat.Prime 72233731013 := prime_of_lucas (a := 2) (fs := [(2,2),(163,1),(8941,1),(12391,1)]) rfl ⟨p2,p163,p8941,p12391,trivial⟩
private lemma p86915639927 : Nat.Prime 86915639927 := prime_of_lucas (a := 5) (fs := [(2,1),(43457819963,1)]) rfl ⟨p2,p43457819963,trivial⟩
private lemma p91410504611 : Nat.Prime 91410504611 := prime_of_lucas (a := 2) (fs := [(2,1),(5,1),(19,1),(481107919,1)]) rfl ⟨p2,p5,p19,p481107919,trivial⟩
private lemma p96201537343 : Nat.Prime 96201537343 := prime_of_lucas (a := 6) (fs := [(2,1),(3,1),(523,1),(30656959,1)]) rfl ⟨p2,p3,p523,p30656959,trivial⟩
private lemma p99549335117 : Nat.Prime 99549335117 := prime_of_lucas (a := 2) (fs := [(2,2),(7,2),(11,1),(3511,1),(13151,1)]) rfl ⟨p2,p7,p11,p3511,p13151,trivial⟩
private lemma p100493271499 : Nat.Prime 100493271499 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(89,1),(188189647,1)]) rfl ⟨p2,p3,p89,p188189647,trivial⟩
private lemma p102026915983 : Nat.Prime 102026915983 := prime_of_lucas (a := 3) (fs := [(2,1),(3,3),(1889387333,1)]) rfl ⟨p2,p3,p1889387333,trivial⟩
private lemma p102770398999 : Nat.Prime 102770398999 := prime_of_lucas (a := 6) (fs := [(2,1),(3,4),(29,1),(47,1),(465433,1)]) rfl ⟨p2,p3,p29,p47,p465433,trivial⟩
private lemma p103694163059 : Nat.Prime 103694163059 := prime_of_lucas (a := 2) (fs := [(2,1),(2777,1),(18670177,1)]) rfl ⟨p2,p2777,p18670177,trivial⟩
private lemma p106541108143 : Nat.Prime 106541108143 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(7,1),(14321,1),(177131,1)]) rfl ⟨p2,p3,p7,p14321,p177131,trivial⟩
private lemma p110424371773 : Nat.Prime 110424371773 := prime_of_lucas (a := 6) (fs := [(2,2),(3,1),(11,1),(13,1),(193,1),(333419,1)]) rfl ⟨p2,p3,p11,p13,p193,p333419,trivial⟩
private lemma p110920832623 : Nat.Prime 110920832623 := prime_of_lucas (a := 3) (fs := [(2,1),(3,3),(1039,1),(1976987,1)]) rfl ⟨p2,p3,p1039,p1976987,trivial⟩
private lemma p114261874481 : Nat.Prime 114261874481 := prime_of_lucas (a := 3) (fs := [(2,4),(5,1),(13,1),(157,1),(699791,1)]) rfl ⟨p2,p5,p13,p157,p699791,trivial⟩
private lemma p115369928587 : Nat.Prime 115369928587 := prime_of_lucas (a := 2) (fs := [(2,1),(3,4),(11,1),(37,1),(1749779,1)]) rfl ⟨p2,p3,p11,p37,p1749779,trivial⟩
private lemma p134195048789 : Nat.Prime 134195048789 := prime_of_lucas (a := 2) (fs := [(2,2),(47,1),(713803451,1)]) rfl ⟨p2,p47,p713803451,trivial⟩
private lemma p170373449899 : Nat.Prime 170373449899 := prime_of_lucas (a := 11) (fs := [(2,1),(3,3),(3155063887,1)]) rfl ⟨p2,p3,p3155063887,trivial⟩
private lemma p177364008869 : Nat.Prime 177364008869 := prime_of_lucas (a := 2) (fs := [(2,2),(3067,1),(14457451,1)]) rfl ⟨p2,p3067,p14457451,trivial⟩
private lemma p180636925031 : Nat.Prime 180636925031 := prime_of_lucas (a := 17) (fs := [(2,1),(5,1),(1723,1),(2819,1),(3719,1)]) rfl ⟨p2,p5,p1723,p2819,p3719,trivial⟩
private lemma p199949676061 : Nat.Prime 199949676061 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(5,1),(10111,1),(329591,1)]) rfl ⟨p2,p3,p5,p10111,p329591,trivial⟩
private lemma p228091699439 : Nat.Prime 228091699439 := prime_of_lucas (a := 7) (fs := [(2,1),(229,1),(498016811,1)]) rfl ⟨p2,p229,p498016811,trivial⟩
private lemma p232074685457 : Nat.Prime 232074685457 := prime_of_lucas (a := 3) (fs := [(2,4),(31,1),(127,1),(3684193,1)]) rfl ⟨p2,p31,p127,p3684193,trivial⟩
private lemma p245333189369 : Nat.Prime 245333189369 := prime_of_lucas (a := 3) (fs := [(2,3),(277,1),(110709923,1)]) rfl ⟨p2,p277,p110709923,trivial⟩
private lemma p262413023029 : Nat.Prime 262413023029 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(13,1),(29,1),(67,1),(865741,1)]) rfl ⟨p2,p3,p13,p29,p67,p865741,trivial⟩
private lemma p277774964113 : Nat.Prime 277774964113 := prime_of_lucas (a := 5) (fs := [(2,4),(3,1),(227,1),(25493297,1)]) rfl ⟨p2,p3,p227,p25493297,trivial⟩
private lemma p278448635243 : Nat.Prime 278448635243 := prime_of_lucas (a := 2) (fs := [(2,1),(1249,1),(8839,1),(12611,1)]) rfl ⟨p2,p1249,p8839,p12611,trivial⟩
private lemma p343261948739 : Nat.Prime 343261948739 := prime_of_lucas (a := 2) (fs := [(2,1),(29,1),(163,1),(36308647,1)]) rfl ⟨p2,p29,p163,p36308647,trivial⟩
private lemma p348432011623 : Nat.Prime 348432011623 := prime_of_lucas (a := 5) (fs := [(2,1),(3,2),(19357333979,1)]) rfl ⟨p2,p3,p19357333979,trivial⟩
private lemma p354749163541 : Nat.Prime 354749163541 := prime_of_lucas (a := 7) (fs := [(2,2),(3,1),(5,1),(11471,1),(515429,1)]) rfl ⟨p2,p3,p5,p11471,p515429,trivial⟩
private lemma p368970562333 : Nat.Prime 368970562333 := prime_of_lucas (a := 2) (fs := [(2,2),(3,2),(71593,1),(143159,1)]) rfl ⟨p2,p3,p71593,p143159,trivial⟩
private lemma p391953361829 : Nat.Prime 391953361829 := prime_of_lucas (a := 2) (fs := [(2,2),(7,1),(61,1),(137,1),(151,1),(11093,1)]) rfl ⟨p2,p7,p61,p137,p151,p11093,trivial⟩
private lemma p443622716297 : Nat.Prime 443622716297 := prime_of_lucas (a := 3) (fs := [(2,3),(2551,1),(21737687,1)]) rfl ⟨p2,p2551,p21737687,trivial⟩
private lemma p443797640653 : Nat.Prime 443797640653 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(43,1),(860072947,1)]) rfl ⟨p2,p3,p43,p860072947,trivial⟩
private lemma p457955461553 : Nat.Prime 457955461553 := prime_of_lucas (a := 3) (fs := [(2,4),(23,1),(3389,1),(367201,1)]) rfl ⟨p2,p23,p3389,p367201,trivial⟩
private lemma p600194537461 : Nat.Prime 600194537461 := prime_of_lucas (a := 10) (fs := [(2,2),(3,2),(5,1),(7,1),(476344871,1)]) rfl ⟨p2,p3,p5,p7,p476344871,trivial⟩
private lemma p664930826743 : Nat.Prime 664930826743 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(7,1),(13,1),(29,1),(41993863,1)]) rfl ⟨p2,p3,p7,p13,p29,p41993863,trivial⟩
private lemma p868834412507 : Nat.Prime 868834412507 := prime_of_lucas (a := 2) (fs := [(2,1),(17,1),(19,1),(461,1),(727,1),(4013,1)]) rfl ⟨p2,p17,p19,p461,p727,p4013,trivial⟩
private lemma p1044700840067 : Nat.Prime 1044700840067 := prime_of_lucas (a := 2) (fs := [(2,1),(13,1),(149,1),(8179,1),(32971,1)]) rfl ⟨p2,p13,p149,p8179,p32971,trivial⟩
private lemma p1123165739651 : Nat.Prime 1123165739651 := prime_of_lucas (a := 6) (fs := [(2,1),(5,2),(73,1),(3571,1),(86171,1)]) rfl ⟨p2,p5,p73,p3571,p86171,trivial⟩
private lemma p1130634650429 : Nat.Prime 1130634650429 := prime_of_lucas (a := 2) (fs := [(2,2),(97,1),(2914006831,1)]) rfl ⟨p2,p97,p2914006831,trivial⟩
private lemma p1300083004613 : Nat.Prime 1300083004613 := prime_of_lucas (a := 2) (fs := [(2,2),(7,1),(187003,1),(248293,1)]) rfl ⟨p2,p7,p187003,p248293,trivial⟩
private lemma p1475882249333 : Nat.Prime 1475882249333 := prime_of_lucas (a := 2) (fs := [(2,2),(368970562333,1)]) rfl ⟨p2,p368970562333,trivial⟩
private lemma p1532476701341 : Nat.Prime 1532476701341 := prime_of_lucas (a := 2) (fs := [(2,2),(5,1),(13,1),(5894141159,1)]) rfl ⟨p2,p5,p13,p5894141159,trivial⟩
private lemma p1714207340281 : Nat.Prime 1714207340281 := prime_of_lucas (a := 11) (fs := [(2,3),(3,1),(5,1),(179,1),(449,1),(177739,1)]) rfl ⟨p2,p3,p5,p179,p449,p177739,trivial⟩
private lemma p1823114305447 : Nat.Prime 1823114305447 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(7,1),(43407483463,1)]) rfl ⟨p2,p3,p7,p43407483463,trivial⟩
private lemma p2082816697883 : Nat.Prime 2082816697883 := prime_of_lucas (a := 2) (fs := [(2,1),(23,1),(37,1),(25603,1),(47797,1)]) rfl ⟨p2,p23,p37,p25603,p47797,trivial⟩
private lemma p2148858120989 : Nat.Prime 2148858120989 := prime_of_lucas (a := 2) (fs := [(2,2),(23,1),(179,1),(130486891,1)]) rfl ⟨p2,p23,p179,p130486891,trivial⟩
private lemma p2624130230291 : Nat.Prime 2624130230291 := prime_of_lucas (a := 2) (fs := [(2,1),(5,1),(262413023029,1)]) rfl ⟨p2,p5,p262413023029,trivial⟩
private lemma p2764872783581 : Nat.Prime 2764872783581 := prime_of_lucas (a := 3) (fs := [(2,2),(5,1),(43,1),(3214968353,1)]) rfl ⟨p2,p5,p43,p3214968353,trivial⟩
private lemma p3064953402683 : Nat.Prime 3064953402683 := prime_of_lucas (a := 2) (fs := [(2,1),(1532476701341,1)]) rfl ⟨p2,p1532476701341,trivial⟩
private lemma p3092143624907 : Nat.Prime 3092143624907 := prime_of_lucas (a := 2) (fs := [(2,1),(7,1),(233,1),(947928763,1)]) rfl ⟨p2,p7,p233,p947928763,trivial⟩
private lemma p3133128694309 : Nat.Prime 3133128694309 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(3167,1),(7187,1),(11471,1)]) rfl ⟨p2,p3,p3167,p7187,p11471,trivial⟩
private lemma p3149768601451 : Nat.Prime 3149768601451 := prime_of_lucas (a := 10) (fs := [(2,1),(3,3),(5,2),(9859,1),(236653,1)]) rfl ⟨p2,p3,p5,p9859,p236653,trivial⟩
private lemma p3234100622849 : Nat.Prime 3234100622849 := prime_of_lucas (a := 3) (fs := [(2,9),(223,1),(28325573,1)]) rfl ⟨p2,p223,p28325573,trivial⟩
private lemma p3743404775137 : Nat.Prime 3743404775137 := prime_of_lucas (a := 7) (fs := [(2,5),(3,2),(13,1),(2017,1),(495707,1)]) rfl ⟨p2,p3,p13,p2017,p495707,trivial⟩
private lemma p3887952822643 : Nat.Prime 3887952822643 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(7,1),(269,1),(344127529,1)]) rfl ⟨p2,p3,p7,p269,p344127529,trivial⟩
private lemma p3922577571959 : Nat.Prime 3922577571959 := prime_of_lucas (a := 7) (fs := [(2,1),(17,1),(115369928587,1)]) rfl ⟨p2,p17,p115369928587,trivial⟩
private lemma p4153838986343 : Nat.Prime 4153838986343 := prime_of_lucas (a := 5) (fs := [(2,1),(107,1),(19410462553,1)]) rfl ⟨p2,p107,p19410462553,trivial⟩
private lemma p4165633395149 : Nat.Prime 4165633395149 := prime_of_lucas (a := 2) (fs := [(2,2),(43,1),(4931,1),(4911539,1)]) rfl ⟨p2,p43,p4931,p4911539,trivial⟩
private lemma p4165633395767 : Nat.Prime 4165633395767 := prime_of_lucas (a := 5) (fs := [(2,1),(2082816697883,1)]) rfl ⟨p2,p2082816697883,trivial⟩
private lemma p4887018710477 : Nat.Prime 4887018710477 := prime_of_lucas (a := 3) (fs := [(2,2),(7,2),(211,1),(118169521,1)]) rfl ⟨p2,p7,p211,p118169521,trivial⟩
private lemma p5043845602099 : Nat.Prime 5043845602099 := prime_of_lucas (a := 2) (fs := [(2,1),(3,3),(79,1),(1182336053,1)]) rfl ⟨p2,p3,p79,p1182336053,trivial⟩
private lemma p5560639368721 : Nat.Prime 5560639368721 := prime_of_lucas (a := 11) (fs := [(2,4),(3,1),(5,1),(109,1),(3037,1),(69991,1)]) rfl ⟨p2,p3,p5,p109,p3037,p69991,trivial⟩
private lemma p6003864973391 : Nat.Prime 6003864973391 := prime_of_lucas (a := 19) (fs := [(2,1),(5,1),(233,1),(6829,1),(377327,1)]) rfl ⟨p2,p5,p233,p6829,p377327,trivial⟩
private lemma p6361952415233 : Nat.Prime 6361952415233 := prime_of_lucas (a := 3) (fs := [(2,9),(397,1),(31298963,1)]) rfl ⟨p2,p397,p31298963,trivial⟩
private lemma p6626766309731 : Nat.Prime 6626766309731 := prime_of_lucas (a := 2) (fs := [(2,1),(5,1),(7,2),(631,1),(3307,1),(6481,1)]) rfl ⟨p2,p5,p7,p631,p3307,p6481,trivial⟩
private lemma p6848300648573 : Nat.Prime 6848300648573 := prime_of_lucas (a := 2) (fs := [(2,2),(67,1),(1583,1),(1801,1),(8963,1)]) rfl ⟨p2,p67,p1583,p1801,p8963,trivial⟩
private lemma p7523389121753 : Nat.Prime 7523389121753 := prime_of_lucas (a := 3) (fs := [(2,3),(7,1),(8363,1),(16064359,1)]) rfl ⟨p2,p7,p8363,p16064359,trivial⟩
private lemma p9483480841753 : Nat.Prime 9483480841753 := prime_of_lucas (a := 5) (fs := [(2,3),(3,4),(79,1),(137,1),(1019,1),(1327,1)]) rfl ⟨p2,p3,p79,p137,p1019,p1327,trivial⟩
private lemma p9483480842389 : Nat.Prime 9483480842389 := prime_of_lucas (a := 6) (fs := [(2,2),(3,1),(7,1),(19,1),(29,1),(2239,1),(91513,1)]) rfl ⟨p2,p3,p7,p19,p29,p2239,p91513,trivial⟩
private lemma p9787731507761 : Nat.Prime 9787731507761 := prime_of_lucas (a := 3) (fs := [(2,4),(5,1),(106187,1),(1152181,1)]) rfl ⟨p2,p5,p106187,p1152181,trivial⟩
private lemma p9787731508409 : Nat.Prime 9787731508409 := prime_of_lucas (a := 3) (fs := [(2,3),(7,1),(109,1),(1603494677,1)]) rfl ⟨p2,p7,p109,p1603494677,trivial⟩
private lemma p10653514291843 : Nat.Prime 10653514291843 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(19,3),(331,1),(782083,1)]) rfl ⟨p2,p3,p19,p331,p782083,trivial⟩
private lemma p10653514292503 : Nat.Prime 10653514292503 := prime_of_lucas (a := 3) (fs := [(2,1),(3,3),(61687,1),(3198199,1)]) rfl ⟨p2,p3,p61687,p3198199,trivial⟩
private lemma p11092083262301 : Nat.Prime 11092083262301 := prime_of_lucas (a := 2) (fs := [(2,2),(5,2),(110920832623,1)]) rfl ⟨p2,p5,p110920832623,trivial⟩
private lemma p12467518317013 : Nat.Prime 12467518317013 := prime_of_lucas (a := 5) (fs := [(2,2),(3,1),(11,1),(229,1),(431,1),(491,1),(1949,1)]) rfl ⟨p2,p3,p11,p229,p431,p491,p1949,trivial⟩
private lemma p12644461143649 : Nat.Prime 12644461143649 := prime_of_lucas (a := 7) (fs := [(2,5),(3,2),(28069,1),(1564159,1)]) rfl ⟨p2,p3,p28069,p1564159,trivial⟩
private lemma p12644461144279 : Nat.Prime 12644461144279 := prime_of_lucas (a := 6) (fs := [(2,1),(3,3),(19,1),(23,1),(389,2),(3541,1)]) rfl ⟨p2,p3,p19,p23,p389,p3541,trivial⟩
private lemma p13696601297147 : Nat.Prime 13696601297147 := prime_of_lucas (a := 2) (fs := [(2,1),(6848300648573,1)]) rfl ⟨p2,p6848300648573,trivial⟩
private lemma p14141685364577 : Nat.Prime 14141685364577 := prime_of_lucas (a := 3) (fs := [(2,5),(7,1),(11,1),(61,1),(94087219,1)]) rfl ⟨p2,p7,p11,p61,p94087219,trivial⟩
private lemma p14141685365219 : Nat.Prime 14141685365219 := prime_of_lucas (a := 2) (fs := [(2,1),(31,1),(228091699439,1)]) rfl ⟨p2,p31,p228091699439,trivial⟩
private lemma p14254848574943 : Nat.Prime 14254848574943 := prime_of_lucas (a := 5) (fs := [(2,1),(43,1),(1283,1),(129192559,1)]) rfl ⟨p2,p43,p1283,p129192559,trivial⟩
private lemma p14625811760939 : Nat.Prime 14625811760939 := prime_of_lucas (a := 2) (fs := [(2,1),(7,1),(1044700840067,1)]) rfl ⟨p2,p7,p1044700840067,trivial⟩
private lemma p15712145060693 : Nat.Prime 15712145060693 := prime_of_lucas (a := 2) (fs := [(2,2),(739,1),(5315340007,1)]) rfl ⟨p2,p739,p5315340007,trivial⟩
private lemma p15712145061383 : Nat.Prime 15712145061383 := prime_of_lucas (a := 5) (fs := [(2,1),(7,1),(11,1),(102026915983,1)]) rfl ⟨p2,p7,p11,p102026915983,trivial⟩
private lemma p15921325569889 : Nat.Prime 15921325569889 := prime_of_lucas (a := 7) (fs := [(2,5),(3,2),(6637,1),(8329423,1)]) rfl ⟨p2,p3,p6637,p8329423,trivial⟩
private lemma p17532465164111 : Nat.Prime 17532465164111 := prime_of_lucas (a := 7) (fs := [(2,1),(5,1),(13,1),(271,1),(4801,1),(103657,1)]) rfl ⟨p2,p5,p13,p271,p4801,p103657,trivial⟩
private lemma p18691113008663 : Nat.Prime 18691113008663 := prime_of_lucas (a := 5) (fs := [(2,1),(2355247,1),(3967973,1)]) rfl ⟨p2,p2355247,p3967973,trivial⟩
private lemma p18691113009329 : Nat.Prime 18691113009329 := prime_of_lucas (a := 3) (fs := [(2,4),(149,1),(7840231967,1)]) rfl ⟨p2,p149,p7840231967,trivial⟩
private lemma p19786638118631 : Nat.Prime 19786638118631 := prime_of_lucas (a := 13) (fs := [(2,1),(5,1),(227,1),(8716580669,1)]) rfl ⟨p2,p5,p227,p8716580669,trivial⟩
private lemma p19786638119333 : Nat.Prime 19786638119333 := prime_of_lucas (a := 2) (fs := [(2,2),(7,1),(23,1),(79039,1),(388727,1)]) rfl ⟨p2,p7,p23,p79039,p388727,trivial⟩
private lemma p23333096984797 : Nat.Prime 23333096984797 := prime_of_lucas (a := 5) (fs := [(2,2),(3,2),(61,1),(28219,1),(376529,1)]) rfl ⟨p2,p3,p61,p28219,p376529,trivial⟩
private lemma p23333096985493 : Nat.Prime 23333096985493 := prime_of_lucas (a := 5) (fs := [(2,2),(3,1),(7,1),(277774964113,1)]) rfl ⟨p2,p3,p7,p277774964113,trivial⟩
private lemma p24923033918059 : Nat.Prime 24923033918059 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(4153838986343,1)]) rfl ⟨p2,p3,p4153838986343,trivial⟩
private lemma p24923033918683 : Nat.Prime 24923033918683 := prime_of_lucas (a := 23) (fs := [(2,1),(3,1),(17,1),(53,1),(71,1),(103,1),(149,1),(4231,1)]) rfl ⟨p2,p3,p17,p53,p71,p103,p149,p4231,trivial⟩
private lemma p26456514142099 : Nat.Prime 26456514142099 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(19,1),(232074685457,1)]) rfl ⟨p2,p3,p19,p232074685457,trivial⟩
private lemma p26456514142771 : Nat.Prime 26456514142771 := prime_of_lucas (a := 2) (fs := [(2,1),(3,2),(5,1),(17,1),(29,1),(313,1),(1905017,1)]) rfl ⟨p2,p3,p5,p17,p29,p313,p1905017,trivial⟩
private lemma p29361821428141 : Nat.Prime 29361821428141 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(5,1),(31,1),(601,1),(26266099,1)]) rfl ⟨p2,p3,p5,p31,p601,p26266099,trivial⟩
private lemma p30236507704253 : Nat.Prime 30236507704253 := prime_of_lucas (a := 2) (fs := [(2,2),(59,1),(21649,1),(5918093,1)]) rfl ⟨p2,p59,p21649,p5918093,trivial⟩
private lemma p30236507704937 : Nat.Prime 30236507704937 := prime_of_lucas (a := 5) (fs := [(2,3),(13,1),(1559,1),(186488551,1)]) rfl ⟨p2,p13,p1559,p186488551,trivial⟩
private lemma p31331286943091 : Nat.Prime 31331286943091 := prime_of_lucas (a := 2) (fs := [(2,1),(5,1),(3133128694309,1)]) rfl ⟨p2,p5,p3133128694309,trivial⟩
private lemma p33182878454983 : Nat.Prime 33182878454983 := prime_of_lucas (a := 3) (fs := [(2,1),(3,2),(41,1),(157,1),(286390127,1)]) rfl ⟨p2,p3,p41,p157,p286390127,trivial⟩
private lemma p37970994487033 : Nat.Prime 37970994487033 := prime_of_lucas (a := 5) (fs := [(2,3),(3,2),(23,1),(22929344497,1)]) rfl ⟨p2,p3,p23,p22929344497,trivial⟩
private lemma p37970994487711 : Nat.Prime 37970994487711 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(5,1),(19,1),(173,1),(385062311,1)]) rfl ⟨p2,p3,p5,p19,p173,p385062311,trivial⟩
private lemma p38851387948831 : Nat.Prime 38851387948831 := prime_of_lucas (a := 6) (fs := [(2,1),(3,1),(5,1),(2753,1),(470412737,1)]) rfl ⟨p2,p3,p5,p2753,p470412737,trivial⟩
private lemma p40869325310291 : Nat.Prime 40869325310291 := prime_of_lucas (a := 2) (fs := [(2,1),(5,1),(31,1),(3917,1),(5059,1),(6653,1)]) rfl ⟨p2,p5,p31,p3917,p5059,p6653,trivial⟩
private lemma p42610475373269 : Nat.Prime 42610475373269 := prime_of_lucas (a := 2) (fs := [(2,2),(11,1),(4051,1),(239056997,1)]) rfl ⟨p2,p11,p4051,p239056997,trivial⟩
private lemma p42610475374013 : Nat.Prime 42610475374013 := prime_of_lucas (a := 2) (fs := [(2,2),(7,1),(13,1),(6367,1),(18385699,1)]) rfl ⟨p2,p7,p13,p6367,p18385699,trivial⟩
private lemma p49639993268989 : Nat.Prime 49639993268989 := prime_of_lucas (a := 6) (fs := [(2,2),(3,1),(43,1),(96201537343,1)]) rfl ⟨p2,p3,p43,p96201537343,trivial⟩
private lemma p49639993269703 : Nat.Prime 49639993269703 := prime_of_lucas (a := 5) (fs := [(2,1),(3,1),(11,2),(68374646377,1)]) rfl ⟨p2,p3,p11,p68374646377,trivial⟩
private lemma p52256501179481 : Nat.Prime 52256501179481 := prime_of_lucas (a := 3) (fs := [(2,3),(5,1),(13,1),(100493271499,1)]) rfl ⟨p2,p5,p13,p100493271499,trivial⟩
private lemma p54916086007427 : Nat.Prime 54916086007427 := prime_of_lucas (a := 2) (fs := [(2,1),(7,1),(3922577571959,1)]) rfl ⟨p2,p7,p3922577571959,trivial⟩
private lemma p54916086008081 : Nat.Prime 54916086008081 := prime_of_lucas (a := 3) (fs := [(2,4),(5,1),(11,2),(503,1),(1381,1),(8167,1)]) rfl ⟨p2,p5,p11,p503,p1381,p8167,trivial⟩
private lemma p67381285952467 : Nat.Prime 67381285952467 := prime_of_lucas (a := 2) (fs := [(2,1),(3,2),(3743404775137,1)]) rfl ⟨p2,p3,p3743404775137,trivial⟩
private lemma p70099348325843 : Nat.Prime 70099348325843 := prime_of_lucas (a := 2) (fs := [(2,1),(11,1),(1163,1),(2739754097,1)]) rfl ⟨p2,p11,p1163,p2739754097,trivial⟩
private lemma p70099348326599 : Nat.Prime 70099348326599 := prime_of_lucas (a := 7) (fs := [(2,1),(31,1),(1130634650429,1)]) rfl ⟨p2,p31,p1130634650429,trivial⟩
private lemma p71725203416827 : Nat.Prime 71725203416827 := prime_of_lucas (a := 3) (fs := [(2,1),(3,3),(257,1),(809,1),(6388463,1)]) rfl ⟨p2,p3,p257,p809,p6388463,trivial⟩
private lemma p72754125472709 : Nat.Prime 72754125472709 := prime_of_lucas (a := 2) (fs := [(2,2),(41,1),(443622716297,1)]) rfl ⟨p2,p41,p443622716297,trivial⟩
private lemma p90874329411493 : Nat.Prime 90874329411493 := prime_of_lucas (a := 2) (fs := [(2,2),(3,2),(11,1),(89,1),(7529,1),(342467,1)]) rfl ⟨p2,p3,p11,p89,p7529,p342467,trivial⟩
private lemma p90874329412297 : Nat.Prime 90874329412297 := prime_of_lucas (a := 5) (fs := [(2,3),(3,1),(1094531,1),(3459409,1)]) rfl ⟨p2,p3,p1094531,p3459409,trivial⟩
private lemma p96547415652697 : Nat.Prime 96547415652697 := prime_of_lucas (a := 10) (fs := [(2,3),(3,1),(89,1),(45200100961,1)]) rfl ⟨p2,p3,p89,p45200100961,trivial⟩
private lemma p111113196467011 : Nat.Prime 111113196467011 := prime_of_lucas (a := 7) (fs := [(2,1),(3,1),(5,1),(41,1),(59,1),(1531117493,1)]) rfl ⟨p2,p3,p5,p41,p59,p1531117493,trivial⟩
private lemma p111113196467731 : Nat.Prime 111113196467731 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(5,1),(29,1),(151,1),(20899,1),(40471,1)]) rfl ⟨p2,p3,p5,p29,p151,p20899,p40471,trivial⟩
private lemma p122334066111863 : Nat.Prime 122334066111863 := prime_of_lucas (a := 5) (fs := [(2,1),(11,1),(5560639368721,1)]) rfl ⟨p2,p11,p5560639368721,trivial⟩
private lemma p122334066112259 : Nat.Prime 122334066112259 := prime_of_lucas (a := 6) (fs := [(2,1),(7,1),(11,1),(13,2),(131,1),(1811,1),(19813,1)]) rfl ⟨p2,p7,p11,p13,p131,p1811,p19813,trivial⟩
private lemma p122888788332727 : Nat.Prime 122888788332727 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(13,1),(31,1),(887,1),(57297061,1)]) rfl ⟨p2,p3,p13,p31,p887,p57297061,trivial⟩
private lemma p140085225001801 : Nat.Prime 140085225001801 := prime_of_lucas (a := 19) (fs := [(2,3),(3,2),(5,2),(13,1),(23,1),(260284699,1)]) rfl ⟨p2,p3,p5,p13,p23,p260284699,trivial⟩
private lemma p140085225002533 : Nat.Prime 140085225002533 := prime_of_lucas (a := 5) (fs := [(2,2),(3,1),(3851,1),(3031360361,1)]) rfl ⟨p2,p3,p3851,p3031360361,trivial⟩
private lemma p143282994823909 : Nat.Prime 143282994823909 := prime_of_lucas (a := 6) (fs := [(2,2),(3,2),(101,1),(863,1),(5393,1),(8467,1)]) rfl ⟨p2,p3,p101,p863,p5393,p8467,trivial⟩
private lemma p143282994824647 : Nat.Prime 143282994824647 := prime_of_lucas (a := 6) (fs := [(2,1),(3,3),(167,1),(3323,1),(4781389,1)]) rfl ⟨p2,p3,p167,p3323,p4781389,trivial⟩
private lemma p143679495784681 : Nat.Prime 143679495784681 := prime_of_lucas (a := 7) (fs := [(2,3),(3,3),(5,1),(3967,1),(33535813,1)]) rfl ⟨p2,p3,p5,p3967,p33535813,trivial⟩
private lemma p143679495785389 : Nat.Prime 143679495785389 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(43,1),(278448635243,1)]) rfl ⟨p2,p3,p43,p278448635243,trivial⟩
private lemma p144895907074481 : Nat.Prime 144895907074481 := prime_of_lucas (a := 3) (fs := [(2,4),(5,1),(17,1),(106541108143,1)]) rfl ⟨p2,p5,p17,p106541108143,trivial⟩
private lemma p144895907075243 : Nat.Prime 144895907075243 := prime_of_lucas (a := 2) (fs := [(2,1),(1597,1),(1787,1),(25386139,1)]) rfl ⟨p2,p1597,p1787,p25386139,trivial⟩
private lemma p145508250945419 : Nat.Prime 145508250945419 := prime_of_lucas (a := 2) (fs := [(2,1),(72754125472709,1)]) rfl ⟨p2,p72754125472709,trivial⟩
private lemma p145508250946169 : Nat.Prime 145508250946169 := prime_of_lucas (a := 6) (fs := [(2,3),(11,1),(151,1),(10950350011,1)]) rfl ⟨p2,p11,p151,p10950350011,trivial⟩
private lemma p156100489308167 : Nat.Prime 156100489308167 := prime_of_lucas (a := 5) (fs := [(2,1),(13,1),(6003864973391,1)]) rfl ⟨p2,p13,p6003864973391,trivial⟩
private lemma p156100489308893 : Nat.Prime 156100489308893 := prime_of_lucas (a := 2) (fs := [(2,2),(449,1),(86915639927,1)]) rfl ⟨p2,p449,p86915639927,trivial⟩
private lemma p167562568339237 : Nat.Prime 167562568339237 := prime_of_lucas (a := 2) (fs := [(2,2),(3,2),(7,1),(664930826743,1)]) rfl ⟨p2,p3,p7,p664930826743,trivial⟩
private lemma p215419286940769 : Nat.Prime 215419286940769 := prime_of_lucas (a := 11) (fs := [(2,5),(3,2),(1217,1),(614612683,1)]) rfl ⟨p2,p3,p1217,p614612683,trivial⟩
private lemma p218209405436543 : Nat.Prime 218209405436543 := prime_of_lucas (a := 5) (fs := [(2,1),(13,1),(151,1),(55580592317,1)]) rfl ⟨p2,p13,p151,p55580592317,trivial⟩
private lemma p218209405437449 : Nat.Prime 218209405437449 := prime_of_lucas (a := 3) (fs := [(2,3),(151,1),(180636925031,1)]) rfl ⟨p2,p151,p180636925031,trivial⟩
private lemma p244668132223727 : Nat.Prime 244668132223727 := prime_of_lucas (a := 5) (fs := [(2,1),(122334066111863,1)]) rfl ⟨p2,p122334066111863,trivial⟩
private lemma p244668132224519 : Nat.Prime 244668132224519 := prime_of_lucas (a := 11) (fs := [(2,1),(122334066112259,1)]) rfl ⟨p2,p122334066112259,trivial⟩
private lemma p309715100117419 : Nat.Prime 309715100117419 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(19,1),(85793,1),(31666909,1)]) rfl ⟨p2,p3,p19,p85793,p31666909,trivial⟩
private lemma p309715100118217 : Nat.Prime 309715100118217 := prime_of_lucas (a := 11) (fs := [(2,3),(3,6),(13,1),(19,1),(215004679,1)]) rfl ⟨p2,p3,p13,p19,p215004679,trivial⟩
private lemma p423683030575549 : Nat.Prime 423683030575549 := prime_of_lucas (a := 2) (fs := [(2,2),(3,2),(103,1),(114261874481,1)]) rfl ⟨p2,p3,p103,p114261874481,trivial⟩
private lemma p423683030576317 : Nat.Prime 423683030576317 := prime_of_lucas (a := 11) (fs := [(2,2),(3,1),(7,1),(5043845602099,1)]) rfl ⟨p2,p3,p7,p5043845602099,trivial⟩
private lemma p466216655385973 : Nat.Prime 466216655385973 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(38851387948831,1)]) rfl ⟨p2,p3,p38851387948831,trivial⟩
private lemma p469789142849483 : Nat.Prime 469789142849483 := prime_of_lucas (a := 5) (fs := [(2,1),(89,1),(1481,1),(1782082949,1)]) rfl ⟨p2,p89,p1481,p1782082949,trivial⟩
private lemma p469789142850257 : Nat.Prime 469789142850257 := prime_of_lucas (a := 3) (fs := [(2,4),(29361821428141,1)]) rfl ⟨p2,p29361821428141,trivial⟩
private lemma p471911699384963 : Nat.Prime 471911699384963 := prime_of_lucas (a := 2) (fs := [(2,1),(132241,1),(1784286641,1)]) rfl ⟨p2,p132241,p1784286641,trivial⟩
private lemma p471911699385743 : Nat.Prime 471911699385743 := prime_of_lucas (a := 5) (fs := [(2,1),(7,1),(11,1),(29,1),(98963,1),(1067749,1)]) rfl ⟨p2,p7,p11,p29,p98963,p1067749,trivial⟩
private lemma p518557948410967 : Nat.Prime 518557948410967 := prime_of_lucas (a := 5) (fs := [(2,1),(3,1),(87181,1),(991343581,1)]) rfl ⟨p2,p3,p87181,p991343581,trivial⟩
private lemma p518557948411777 : Nat.Prime 518557948411777 := prime_of_lucas (a := 10) (fs := [(2,7),(3,1),(7,1),(13,1),(1549,1),(2137,1),(4483,1)]) rfl ⟨p2,p3,p7,p13,p1549,p2137,p4483,trivial⟩
private lemma p554544106989673 : Nat.Prime 554544106989673 := prime_of_lucas (a := 7) (fs := [(2,3),(3,1),(31,1),(251,1),(9791,1),(303293,1)]) rfl ⟨p2,p3,p31,p251,p9791,p303293,trivial⟩
private lemma p554544106990459 : Nat.Prime 554544106990459 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(13,1),(17,1),(12163,1),(34383641,1)]) rfl ⟨p2,p3,p13,p17,p12163,p34383641,trivial⟩
private lemma p632213931500513 : Nat.Prime 632213931500513 := prime_of_lucas (a := 3) (fs := [(2,5),(7489,1),(2638093919,1)]) rfl ⟨p2,p7489,p2638093919,trivial⟩
private lemma p632213931501329 : Nat.Prime 632213931501329 := prime_of_lucas (a := 3) (fs := [(2,4),(11,1),(90631,1),(39634613,1)]) rfl ⟨p2,p11,p90631,p39634613,trivial⟩
private lemma p636311233394657 : Nat.Prime 636311233394657 := prime_of_lucas (a := 3) (fs := [(2,5),(409,1),(48617912087,1)]) rfl ⟨p2,p409,p48617912087,trivial⟩
private lemma p670250273356109 : Nat.Prime 670250273356109 := prime_of_lucas (a := 2) (fs := [(2,2),(683,1),(245333189369,1)]) rfl ⟨p2,p683,p245333189369,trivial⟩
private lemma p670250273356949 : Nat.Prime 670250273356949 := prime_of_lucas (a := 2) (fs := [(2,2),(167562568339237,1)]) rfl ⟨p2,p167562568339237,trivial⟩
private lemma p743844653663833 : Nat.Prime 743844653663833 := prime_of_lucas (a := 5) (fs := [(2,3),(3,2),(7,1),(1475882249333,1)]) rfl ⟨p2,p3,p7,p1475882249333,trivial⟩
private lemma p743844653664667 : Nat.Prime 743844653664667 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(227,1),(300823,1),(1815491,1)]) rfl ⟨p2,p3,p227,p300823,p1815491,trivial⟩
private lemma p799615339016671 : Nat.Prime 799615339016671 := prime_of_lucas (a := 3) (fs := [(2,1),(3,2),(5,1),(11,1),(307,1),(2630919419,1)]) rfl ⟨p2,p3,p5,p11,p307,p2630919419,trivial⟩
private lemma p799615339017493 : Nat.Prime 799615339017493 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(3079093,1),(21640987,1)]) rfl ⟨p2,p3,p3079093,p21640987,trivial⟩
private lemma p807201813046091 : Nat.Prime 807201813046091 := prime_of_lucas (a := 2) (fs := [(2,1),(5,1),(7,1),(11,1),(281,1),(3730654957,1)]) rfl ⟨p2,p5,p7,p11,p281,p3730654957,trivial⟩
private lemma p807201813046919 : Nat.Prime 807201813046919 := prime_of_lucas (a := 11) (fs := [(2,1),(89,1),(2069,1),(2191803599,1)]) rfl ⟨p2,p89,p2069,p2191803599,trivial⟩
private lemma p1045130023589621 : Nat.Prime 1045130023589621 := prime_of_lucas (a := 3) (fs := [(2,2),(5,1),(52256501179481,1)]) rfl ⟨p2,p5,p52256501179481,trivial⟩
private lemma p1045130023590467 : Nat.Prime 1045130023590467 := prime_of_lucas (a := 2) (fs := [(2,1),(11,1),(2347,1),(57991,1),(349039,1)]) rfl ⟨p2,p11,p2347,p57991,p349039,trivial⟩
private lemma p1125406185245561 : Nat.Prime 1125406185245561 := prime_of_lucas (a := 6) (fs := [(2,3),(5,1),(286733,1),(98123183,1)]) rfl ⟨p2,p5,p286733,p98123183,trivial⟩
private lemma p1125406185246437 : Nat.Prime 1125406185246437 := prime_of_lucas (a := 2) (fs := [(2,2),(29,1),(4093,1),(2370334097,1)]) rfl ⟨p2,p29,p4093,p2370334097,trivial⟩
private lemma p1277148116979167 : Nat.Prime 1277148116979167 := prime_of_lucas (a := 5) (fs := [(2,1),(9463,1),(67481143241,1)]) rfl ⟨p2,p9463,p67481143241,trivial⟩
private lemma p1285676417072231 : Nat.Prime 1285676417072231 := prime_of_lucas (a := 7) (fs := [(2,1),(5,1),(643,1),(199949676061,1)]) rfl ⟨p2,p5,p643,p199949676061,trivial⟩
private lemma p1432204101894959 : Nat.Prime 1432204101894959 := prime_of_lucas (a := 7) (fs := [(2,1),(7,1),(37,1),(2764872783581,1)]) rfl ⟨p2,p7,p37,p2764872783581,trivial⟩
private lemma p1432204101895811 : Nat.Prime 1432204101895811 := prime_of_lucas (a := 2) (fs := [(2,1),(5,1),(1297,1),(110424371773,1)]) rfl ⟨p2,p5,p1297,p110424371773,trivial⟩
private lemma p1443830091609401 : Nat.Prime 1443830091609401 := prime_of_lucas (a := 7) (fs := [(2,3),(5,2),(11,1),(277,1),(439,1),(5396959,1)]) rfl ⟨p2,p5,p11,p277,p439,p5396959,trivial⟩
private lemma p1464551007952943 : Nat.Prime 1464551007952943 := prime_of_lucas (a := 7) (fs := [(2,1),(7,1),(13,1),(5189,1),(1550777329,1)]) rfl ⟨p2,p7,p13,p5189,p1550777329,trivial⟩
private lemma p1464551007953801 : Nat.Prime 1464551007953801 := prime_of_lucas (a := 6) (fs := [(2,3),(5,2),(13,1),(17,1),(23,1),(443,1),(509,1),(6389,1)]) rfl ⟨p2,p5,p13,p17,p23,p443,p509,p6389,trivial⟩
private lemma p1598729274799313 : Nat.Prime 1598729274799313 := prime_of_lucas (a := 3) (fs := [(2,4),(5352419,1),(18668303,1)]) rfl ⟨p2,p5352419,p18668303,trivial⟩
private lemma p1598729274800183 : Nat.Prime 1598729274800183 := prime_of_lucas (a := 5) (fs := [(2,1),(7,1),(3911,1),(29198401483,1)]) rfl ⟨p2,p7,p3911,p29198401483,trivial⟩
private lemma p1686994940955803 : Nat.Prime 1686994940955803 := prime_of_lucas (a := 2) (fs := [(2,1),(751,1),(1123165739651,1)]) rfl ⟨p2,p751,p1123165739651,trivial⟩
private lemma p1686994940956727 : Nat.Prime 1686994940956727 := prime_of_lucas (a := 5) (fs := [(2,1),(47,1),(7591,1),(2364214819,1)]) rfl ⟨p2,p47,p7591,p2364214819,trivial⟩
private lemma p2053649128145117 : Nat.Prime 2053649128145117 := prime_of_lucas (a := 2) (fs := [(2,2),(19,1),(804511,1),(33587731,1)]) rfl ⟨p2,p19,p804511,p33587731,trivial⟩
private lemma p2053649128146053 : Nat.Prime 2053649128146053 := prime_of_lucas (a := 2) (fs := [(2,2),(163,1),(3149768601451,1)]) rfl ⟨p2,p163,p3149768601451,trivial⟩
private lemma p2069461000669981 : Nat.Prime 2069461000669981 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(5,1),(67,1),(167,1),(50129,1),(61493,1)]) rfl ⟨p2,p3,p5,p67,p167,p50129,p61493,trivial⟩
private lemma p2069461000670881 : Nat.Prime 2069461000670881 := prime_of_lucas (a := 7) (fs := [(2,5),(3,1),(5,1),(23,1),(139,1),(1348569623,1)]) rfl ⟨p2,p3,p5,p23,p139,p1348569623,trivial⟩
private lemma p2298355839009413 : Nat.Prime 2298355839009413 := prime_of_lucas (a := 2) (fs := [(2,2),(7,1),(13,1),(1451,1),(46477,1),(93629,1)]) rfl ⟨p2,p7,p13,p1451,p46477,p93629,trivial⟩
private lemma p2298355839010277 : Nat.Prime 2298355839010277 := prime_of_lucas (a := 2) (fs := [(2,2),(29,1),(307,1),(11317,1),(5702819,1)]) rfl ⟨p2,p29,p307,p11317,p5702819,trivial⟩
private lemma p2389167248757889 : Nat.Prime 2389167248757889 := prime_of_lucas (a := 11) (fs := [(2,7),(3,1),(509,1),(1129,1),(10826887,1)]) rfl ⟨p2,p3,p509,p1129,p10826887,trivial⟩
private lemma p2389167248758777 : Nat.Prime 2389167248758777 := prime_of_lucas (a := 5) (fs := [(2,3),(3,2),(33182878454983,1)]) rfl ⟨p2,p3,p33182878454983,trivial⟩
private lemma p2406868929767921 : Nat.Prime 2406868929767921 := prime_of_lucas (a := 6) (fs := [(2,4),(5,1),(31,1),(139,1),(6982098311,1)]) rfl ⟨p2,p5,p31,p139,p6982098311,trivial⟩
private lemma p2406868929768839 : Nat.Prime 2406868929768839 := prime_of_lucas (a := 7) (fs := [(2,1),(37,1),(1732631,1),(18772177,1)]) rfl ⟨p2,p37,p1732631,p18772177,trivial⟩
private lemma p2508853349189969 : Nat.Prime 2508853349189969 := prime_of_lucas (a := 6) (fs := [(2,4),(11,1),(14254848574943,1)]) rfl ⟨p2,p11,p14254848574943,trivial⟩
private lemma p2508853349190863 : Nat.Prime 2508853349190863 := prime_of_lucas (a := 5) (fs := [(2,1),(30509,1),(41116610659,1)]) rfl ⟨p2,p30509,p41116610659,trivial⟩
private lemma p2764496039544377 : Nat.Prime 2764496039544377 := prime_of_lucas (a := 3) (fs := [(2,3),(2179,1),(132019,1),(1201247,1)]) rfl ⟨p2,p2179,p132019,p1201247,trivial⟩
private lemma p2764496039545367 : Nat.Prime 2764496039545367 := prime_of_lucas (a := 5) (fs := [(2,1),(7,2),(47,1),(600194537461,1)]) rfl ⟨p2,p7,p47,p600194537461,trivial⟩
private lemma p2819939997576017 : Nat.Prime 2819939997576017 := prime_of_lucas (a := 5) (fs := [(2,4),(7,1),(19,1),(190129,1),(6969793,1)]) rfl ⟨p2,p7,p19,p190129,p6969793,trivial⟩
private lemma p2819939997576929 : Nat.Prime 2819939997576929 := prime_of_lucas (a := 3) (fs := [(2,5),(19,1),(131,1),(35405032111,1)]) rfl ⟨p2,p19,p131,p35405032111,trivial⟩
private lemma p3371055452381147 : Nat.Prime 3371055452381147 := prime_of_lucas (a := 2) (fs := [(2,1),(1031,1),(66047,1),(24752789,1)]) rfl ⟨p2,p1031,p66047,p24752789,trivial⟩
private lemma p3371055452382029 : Nat.Prime 3371055452382029 := prime_of_lucas (a := 2) (fs := [(2,2),(17,1),(23,1),(31,1),(521,1),(133453427,1)]) rfl ⟨p2,p17,p23,p31,p521,p133453427,trivial⟩
private lemma p3877048405466683 : Nat.Prime 3877048405466683 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(6491,1),(99549335117,1)]) rfl ⟨p2,p3,p6491,p99549335117,trivial⟩
private lemma p3877048405467613 : Nat.Prime 3877048405467613 := prime_of_lucas (a := 2) (fs := [(2,2),(3,2),(827,1),(12109,1),(10754369,1)]) rfl ⟨p2,p3,p827,p12109,p10754369,trivial⟩
private lemma p4452510040366189 : Nat.Prime 4452510040366189 := prime_of_lucas (a := 6) (fs := [(2,2),(3,1),(47,1),(719,1),(12041,1),(911873,1)]) rfl ⟨p2,p3,p47,p719,p12041,p911873,trivial⟩
private lemma p4452510040367161 : Nat.Prime 4452510040367161 := prime_of_lucas (a := 7) (fs := [(2,3),(3,1),(5,1),(2099,1),(17677108307,1)]) rfl ⟨p2,p3,p5,p2099,p17677108307,trivial⟩
private lemma p5146835719824811 : Nat.Prime 5146835719824811 := prime_of_lucas (a := 10) (fs := [(2,1),(3,2),(5,1),(11,1),(2153,1),(10979,1),(219937,1)]) rfl ⟨p2,p3,p5,p11,p2153,p10979,p219937,trivial⟩
private lemma p5146835719825771 : Nat.Prime 5146835719825771 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(5,1),(1420577,1),(120768667,1)]) rfl ⟨p2,p3,p5,p1420577,p120768667,trivial⟩
private lemma p5158509484643071 : Nat.Prime 5158509484643071 := prime_of_lucas (a := 12) (fs := [(2,1),(3,1),(5,1),(5581,1),(30809947349,1)]) rfl ⟨p2,p3,p5,p5581,p30809947349,trivial⟩
private lemma p5158509484644037 : Nat.Prime 5158509484644037 := prime_of_lucas (a := 2) (fs := [(2,2),(3,4),(15921325569889,1)]) rfl ⟨p2,p3,p15921325569889,trivial⟩
private lemma p5356763933625179 : Nat.Prime 5356763933625179 := prime_of_lucas (a := 2) (fs := [(2,1),(45833,1),(58437849733,1)]) rfl ⟨p2,p45833,p58437849733,trivial⟩
private lemma p5356763933626187 : Nat.Prime 5356763933626187 := prime_of_lucas (a := 2) (fs := [(2,1),(421,1),(6361952415233,1)]) rfl ⟨p2,p421,p6361952415233,trivial⟩
private lemma p5666291069929367 : Nat.Prime 5666291069929367 := prime_of_lucas (a := 5) (fs := [(2,1),(26394469,1),(107338607,1)]) rfl ⟨p2,p26394469,p107338607,trivial⟩
private lemma p5806170698601659 : Nat.Prime 5806170698601659 := prime_of_lucas (a := 6) (fs := [(2,1),(7,1),(11,1),(29,1),(1300083004613,1)]) rfl ⟨p2,p7,p11,p29,p1300083004613,trivial⟩
private lemma p5806170698602607 : Nat.Prime 5806170698602607 := prime_of_lucas (a := 5) (fs := [(2,1),(719,1),(2017,1),(37369,1),(53569,1)]) rfl ⟨p2,p719,p2017,p37369,p53569,trivial⟩
private lemma p5882993817801071 : Nat.Prime 5882993817801071 := prime_of_lucas (a := 11) (fs := [(2,1),(5,1),(47,1),(5839,1),(2143690379,1)]) rfl ⟨p2,p5,p47,p5839,p2143690379,trivial⟩
private lemma p7123663452896833 : Nat.Prime 7123663452896833 := prime_of_lucas (a := 7) (fs := [(2,6),(3,1),(881,1),(7643,1),(5510137,1)]) rfl ⟨p2,p3,p881,p7643,p5510137,trivial⟩
private lemma p7123663452897877 : Nat.Prime 7123663452897877 := prime_of_lucas (a := 5) (fs := [(2,2),(3,1),(419,1),(12923,1),(109633879,1)]) rfl ⟨p2,p3,p419,p12923,p109633879,trivial⟩
private lemma p8398999713605933 : Nat.Prime 8398999713605933 := prime_of_lucas (a := 2) (fs := [(2,2),(15647,1),(134195048789,1)]) rfl ⟨p2,p15647,p134195048789,trivial⟩
private lemma p8909512917643439 : Nat.Prime 8909512917643439 := prime_of_lucas (a := 17) (fs := [(2,1),(109,1),(40869325310291,1)]) rfl ⟨p2,p109,p40869325310291,trivial⟩
private lemma p8909512917644393 : Nat.Prime 8909512917644393 := prime_of_lucas (a := 3) (fs := [(2,3),(23,1),(29,1),(151,1),(11057608097,1)]) rfl ⟨p2,p23,p29,p151,p11057608097,trivial⟩
private lemma p10369943471405191 : Nat.Prime 10369943471405191 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(5,1),(19,1),(53,1),(343261948739,1)]) rfl ⟨p2,p3,p5,p19,p53,p343261948739,trivial⟩
private lemma p10369943471406133 : Nat.Prime 10369943471406133 := prime_of_lucas (a := 5) (fs := [(2,2),(3,2),(17,1),(37,1),(457955461553,1)]) rfl ⟨p2,p3,p17,p37,p457955461553,trivial⟩
private lemma p11666708491143997 : Nat.Prime 11666708491143997 := prime_of_lucas (a := 2) (fs := [(2,2),(3,2),(373,1),(868834412507,1)]) rfl ⟨p2,p3,p373,p868834412507,trivial⟩
private lemma p11666708491144981 : Nat.Prime 11666708491144981 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(5,1),(7,2),(13,1),(607,1),(2617,1),(192161,1)]) rfl ⟨p2,p3,p5,p7,p13,p607,p2617,p192161,trivial⟩
private lemma p11765987635602143 : Nat.Prime 11765987635602143 := prime_of_lucas (a := 5) (fs := [(2,1),(5882993817801071,1)]) rfl ⟨p2,p5882993817801071,trivial⟩
private lemma p11765987635603199 : Nat.Prime 11765987635603199 := prime_of_lucas (a := 11) (fs := [(2,1),(120647,1),(48762039817,1)]) rfl ⟨p2,p120647,p48762039817,trivial⟩
private lemma p11950087676103119 : Nat.Prime 11950087676103119 := prime_of_lucas (a := 7) (fs := [(2,1),(29,1),(59,1),(163,1),(100103,1),(214021,1)]) rfl ⟨p2,p29,p59,p163,p100103,p214021,trivial⟩
private lemma p12040807275386881 : Nat.Prime 12040807275386881 := prime_of_lucas (a := 11) (fs := [(2,11),(3,1),(5,1),(391953361829,1)]) rfl ⟨p2,p3,p5,p391953361829,trivial⟩
private lemma p12040807275387859 : Nat.Prime 12040807275387859 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(11,1),(59,1),(3092143624907,1)]) rfl ⟨p2,p3,p11,p59,p3092143624907,trivial⟩
private lemma p13206732046682519 : Nat.Prime 13206732046682519 := prime_of_lucas (a := 7) (fs := [(2,1),(9465317,1),(697638127,1)]) rfl ⟨p2,p9465317,p697638127,trivial⟩
private lemma p13206732046683533 : Nat.Prime 13206732046683533 := prime_of_lucas (a := 2) (fs := [(2,2),(7,2),(67381285952467,1)]) rfl ⟨p2,p7,p67381285952467,trivial⟩
private lemma p13893290219203981 : Nat.Prime 13893290219203981 := prime_of_lucas (a := 6) (fs := [(2,2),(3,1),(5,1),(13,1),(739,1),(24102720619,1)]) rfl ⟨p2,p3,p5,p13,p739,p24102720619,trivial⟩
private lemma p13893290219205031 : Nat.Prime 13893290219205031 := prime_of_lucas (a := 13) (fs := [(2,1),(3,1),(5,1),(17,1),(2729569,1),(9980237,1)]) rfl ⟨p2,p3,p5,p17,p2729569,p9980237,trivial⟩
private lemma p14337646064564951 : Nat.Prime 14337646064564951 := prime_of_lucas (a := 13) (fs := [(2,1),(5,2),(23,1),(12467518317013,1)]) rfl ⟨p2,p5,p23,p12467518317013,trivial⟩
private lemma p14337646064565977 : Nat.Prime 14337646064565977 := prime_of_lucas (a := 3) (fs := [(2,3),(101,1),(137,1),(577,1),(1069,1),(209987,1)]) rfl ⟨p2,p101,p137,p577,p1069,p209987,trivial⟩
private lemma p14595374896200821 : Nat.Prime 14595374896200821 := prime_of_lucas (a := 2) (fs := [(2,2),(5,1),(97,1),(7523389121753,1)]) rfl ⟨p2,p5,p97,p7523389121753,trivial⟩
private lemma p14595374896201823 : Nat.Prime 14595374896201823 := prime_of_lucas (a := 5) (fs := [(2,1),(1877,1),(3887952822643,1)]) rfl ⟨p2,p1877,p3887952822643,trivial⟩
private lemma p14693181579822451 : Nat.Prime 14693181579822451 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(5,2),(113,1),(2903,1),(298606397,1)]) rfl ⟨p2,p3,p5,p113,p2903,p298606397,trivial⟩
private lemma p14693181579823447 : Nat.Prime 14693181579823447 := prime_of_lucas (a := 3) (fs := [(2,1),(3,2),(7,1),(239,1),(1033,1),(12541,1),(37663,1)]) rfl ⟨p2,p3,p7,p239,p1033,p12541,p37663,trivial⟩
private lemma p15500910867678727 : Nat.Prime 15500910867678727 := prime_of_lucas (a := 5) (fs := [(2,1),(3,1),(7,1),(19,1),(31,1),(61,1),(10272184207,1)]) rfl ⟨p2,p3,p7,p19,p31,p61,p10272184207,trivial⟩
private lemma p15500910867679789 : Nat.Prime 15500910867679789 := prime_of_lucas (a := 2) (fs := [(2,2),(3,1),(229,1),(30391,1),(185607491,1)]) rfl ⟨p2,p3,p229,p30391,p185607491,trivial⟩
private lemma p19449190302424919 : Nat.Prime 19449190302424919 := prime_of_lucas (a := 7) (fs := [(2,1),(7,1),(443,1),(26393,1),(118817663,1)]) rfl ⟨p2,p7,p443,p26393,p118817663,trivial⟩
private lemma p19449190302425951 : Nat.Prime 19449190302425951 := prime_of_lucas (a := 7) (fs := [(2,1),(5,2),(11,1),(4733,1),(7471405913,1)]) rfl ⟨p2,p5,p11,p4733,p7471405913,trivial⟩
private lemma p23900175352205171 : Nat.Prime 23900175352205171 := prime_of_lucas (a := 2) (fs := [(2,1),(5,1),(10837283,1),(220536599,1)]) rfl ⟨p2,p5,p10837283,p220536599,trivial⟩
private lemma p23900175352206239 : Nat.Prime 23900175352206239 := prime_of_lucas (a := 7) (fs := [(2,1),(11950087676103119,1)]) rfl ⟨p2,p11950087676103119,trivial⟩
private lemma p24873160697653789 : Nat.Prime 24873160697653789 := prime_of_lucas (a := 17) (fs := [(2,2),(3,2),(13,1),(127,1),(2753,1),(152011061,1)]) rfl ⟨p2,p3,p13,p127,p2753,p152011061,trivial⟩
private lemma p24873160697654809 : Nat.Prime 24873160697654809 := prime_of_lucas (a := 17) (fs := [(2,3),(3,1),(7,1),(11,1),(79,1),(170373449899,1)]) rfl ⟨p2,p3,p7,p11,p79,p170373449899,trivial⟩
private lemma p25016149672697549 : Nat.Prime 25016149672697549 := prime_of_lucas (a := 2) (fs := [(2,2),(1493,1),(285049,1),(14695391,1)]) rfl ⟨p2,p1493,p285049,p14695391,trivial⟩
private lemma p25016149672698647 : Nat.Prime 25016149672698647 := prime_of_lucas (a := 5) (fs := [(2,1),(7,1),(11,1),(53,1),(3064953402683,1)]) rfl ⟨p2,p7,p11,p53,p3064953402683,trivial⟩
private lemma p28269785077311409 : Nat.Prime 28269785077311409 := prime_of_lucas (a := 13) (fs := [(2,4),(3,1),(43,1),(13696601297147,1)]) rfl ⟨p2,p3,p43,p13696601297147,trivial⟩
private lemma p28269785077312447 : Nat.Prime 28269785077312447 := prime_of_lucas (a := 3) (fs := [(2,1),(3,3),(79,1),(6626766309731,1)]) rfl ⟨p2,p3,p79,p6626766309731,trivial⟩
private lemma p31068473876462989 : Nat.Prime 31068473876462989 := prime_of_lucas (a := 6) (fs := [(2,2),(3,2),(7,1),(17,1),(503,1),(106279,1),(135661,1)]) rfl ⟨p2,p3,p7,p17,p503,p106279,p135661,trivial⟩
private lemma p31068473876464111 : Nat.Prime 31068473876464111 := prime_of_lucas (a := 19) (fs := [(2,1),(3,1),(5,1),(17,1),(137,1),(167,1),(197,1),(13515947,1)]) rfl ⟨p2,p3,p5,p17,p137,p167,p197,p13515947,trivial⟩
private lemma p33288359939765017 : Nat.Prime 33288359939765017 := prime_of_lucas (a := 19) (fs := [(2,3),(3,1),(1297,1),(1597,1),(669632101,1)]) rfl ⟨p2,p3,p1297,p1597,p669632101,trivial⟩
private lemma p33288359939766091 : Nat.Prime 33288359939766091 := prime_of_lucas (a := 3) (fs := [(2,1),(3,2),(5,1),(59,1),(61,1),(102770398999,1)]) rfl ⟨p2,p3,p5,p59,p61,p102770398999,trivial⟩
private lemma p43191567031623889 : Nat.Prime 43191567031623889 := prime_of_lucas (a := 17) (fs := [(2,4),(3,1),(23,1),(10169,1),(3847260913,1)]) rfl ⟨p2,p3,p23,p10169,p3847260913,trivial⟩
private lemma p50393998281635599 : Nat.Prime 50393998281635599 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(8398999713605933,1)]) rfl ⟨p2,p3,p8398999713605933,trivial⟩
private lemma p50393998281636679 : Nat.Prime 50393998281636679 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(139,1),(1262231,1),(47871157,1)]) rfl ⟨p2,p3,p139,p1262231,p47871157,trivial⟩
private lemma p57701567767397551 : Nat.Prime 57701567767397551 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(5,2),(211,1),(1823114305447,1)]) rfl ⟨p2,p3,p5,p211,p1823114305447,trivial⟩
private lemma p57701567767398679 : Nat.Prime 57701567767398679 := prime_of_lucas (a := 6) (fs := [(2,1),(3,2),(31,1),(197,1),(307,1),(821,1),(2082599,1)]) rfl ⟨p2,p3,p31,p197,p307,p821,p2082599,trivial⟩
private lemma p59847994456941689 : Nat.Prime 59847994456941689 := prime_of_lucas (a := 3) (fs := [(2,3),(167,1),(1123,1),(39889940371,1)]) rfl ⟨p2,p167,p1123,p39889940371,trivial⟩
private lemma p59847994456942823 : Nat.Prime 59847994456942823 := prime_of_lucas (a := 5) (fs := [(2,1),(13,2),(83,1),(1399,1),(1524885007,1)]) rfl ⟨p2,p13,p83,p1399,p1524885007,trivial⟩
private lemma p60592199607166471 : Nat.Prime 60592199607166471 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(5,1),(157,1),(239,1),(53826719263,1)]) rfl ⟨p2,p3,p5,p157,p239,p53826719263,trivial⟩
private lemma p60592199607167617 : Nat.Prime 60592199607167617 := prime_of_lucas (a := 10) (fs := [(2,7),(3,3),(17532465164111,1)]) rfl ⟨p2,p3,p17532465164111,trivial⟩
private lemma p62998144436538743 : Nat.Prime 62998144436538743 := prime_of_lucas (a := 5) (fs := [(2,1),(31,1),(41,1),(239,1),(103694163059,1)]) rfl ⟨p2,p31,p41,p239,p103694163059,trivial⟩
private lemma p74224828152967109 : Nat.Prime 74224828152967109 := prime_of_lucas (a := 2) (fs := [(2,2),(151,1),(122888788332727,1)]) rfl ⟨p2,p151,p122888788332727,trivial⟩
private lemma p74224828152968267 : Nat.Prime 74224828152968267 := prime_of_lucas (a := 2) (fs := [(2,1),(2549,1),(927373,1),(15699829,1)]) rfl ⟨p2,p2549,p927373,p15699829,trivial⟩
private lemma p78120687162386527 : Nat.Prime 78120687162386527 := prime_of_lucas (a := 6) (fs := [(2,1),(3,1),(7,1),(10487,1),(177364008869,1)]) rfl ⟨p2,p3,p7,p10487,p177364008869,trivial⟩
private lemma p78120687162387619 : Nat.Prime 78120687162387619 := prime_of_lucas (a := 3) (fs := [(2,1),(3,3),(7,1),(79,1),(97,1),(1327,1),(20323781,1)]) rfl ⟨p2,p3,p7,p79,p97,p1327,p20323781,trivial⟩
private lemma p79017505670475503 : Nat.Prime 79017505670475503 := prime_of_lucas (a := 5) (fs := [(2,1),(13,1),(97,1),(31331286943091,1)]) rfl ⟨p2,p13,p97,p31331286943091,trivial⟩
private lemma p79017505670476643 : Nat.Prime 79017505670476643 := prime_of_lucas (a := 2) (fs := [(2,1),(113,1),(420799,1),(830883583,1)]) rfl ⟨p2,p113,p420799,p830883583,trivial⟩
private lemma p91279735474288321 : Nat.Prime 91279735474288321 := prime_of_lucas (a := 19) (fs := [(2,6),(3,3),(5,1),(11633,1),(14033,1),(64717,1)]) rfl ⟨p2,p3,p5,p11633,p14033,p64717,trivial⟩
private lemma p91279735474289407 : Nat.Prime 91279735474289407 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(11,1),(283,1),(4887018710477,1)]) rfl ⟨p2,p3,p11,p283,p4887018710477,trivial⟩
private lemma p98478363965750941 : Nat.Prime 98478363965750941 := prime_of_lucas (a := 10) (fs := [(2,2),(3,1),(5,1),(17,1),(96547415652697,1)]) rfl ⟨p2,p3,p5,p17,p96547415652697,trivial⟩
private lemma p98478363965752051 : Nat.Prime 98478363965752051 := prime_of_lucas (a := 12) (fs := [(2,1),(3,1),(5,2),(7,1),(29,1),(3234100622849,1)]) rfl ⟨p2,p3,p5,p7,p29,p3234100622849,trivial⟩
private lemma p100782668521266887 : Nat.Prime 100782668521266887 := prime_of_lucas (a := 5) (fs := [(2,1),(7,1),(11,1),(59,1),(11092083262301,1)]) rfl ⟨p2,p7,p11,p59,p11092083262301,trivial⟩
private lemma p100782668521267991 : Nat.Prime 100782668521267991 := prime_of_lucas (a := 11) (fs := [(2,1),(5,1),(41,2),(83,1),(72233731013,1)]) rfl ⟨p2,p5,p41,p83,p72233731013,trivial⟩
private lemma p108172909677091691 : Nat.Prime 108172909677091691 := prime_of_lucas (a := 2) (fs := [(2,1),(5,1),(17,1),(636311233394657,1)]) rfl ⟨p2,p5,p17,p636311233394657,trivial⟩
private lemma p125160515463958367 : Nat.Prime 125160515463958367 := prime_of_lucas (a := 5) (fs := [(2,1),(7,2),(1277148116979167,1)]) rfl ⟨p2,p7,p1277148116979167,trivial⟩
private lemma p125160515463959537 : Nat.Prime 125160515463959537 := prime_of_lucas (a := 3) (fs := [(2,4),(11,1),(271,1),(2624130230291,1)]) rfl ⟨p2,p11,p271,p2624130230291,trivial⟩
private lemma p125996288873077487 : Nat.Prime 125996288873077487 := prime_of_lucas (a := 5) (fs := [(2,1),(62998144436538743,1)]) rfl ⟨p2,p62998144436538743,trivial⟩
private lemma p125996288873078639 : Nat.Prime 125996288873078639 := prime_of_lucas (a := 7) (fs := [(2,1),(7,2),(1285676417072231,1)]) rfl ⟨p2,p7,p1285676417072231,trivial⟩
private lemma p140935513411946599 : Nat.Prime 140935513411946599 := prime_of_lucas (a := 13) (fs := [(2,1),(3,1),(47,1),(59,1),(2417,1),(19379,1),(180847,1)]) rfl ⟨p2,p3,p47,p59,p2417,p19379,p180847,trivial⟩
private lemma p140935513411947817 : Nat.Prime 140935513411947817 := prime_of_lucas (a := 11) (fs := [(2,3),(3,2),(509,1),(593,1),(6485081969,1)]) rfl ⟨p2,p3,p509,p593,p6485081969,trivial⟩
private lemma p172766268126495557 : Nat.Prime 172766268126495557 := prime_of_lucas (a := 2) (fs := [(2,2),(43191567031623889,1)]) rfl ⟨p2,p43191567031623889,trivial⟩
private lemma p172766268126496739 : Nat.Prime 172766268126496739 := prime_of_lucas (a := 2) (fs := [(2,1),(401,1),(215419286940769,1)]) rfl ⟨p2,p401,p215419286940769,trivial⟩
private lemma p183670944093871963 : Nat.Prime 183670944093871963 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(7,1),(13,1),(23,1),(14625811760939,1)]) rfl ⟨p2,p3,p7,p13,p23,p14625811760939,trivial⟩
private lemma p183670944093873079 : Nat.Prime 183670944093873079 := prime_of_lucas (a := 6) (fs := [(2,1),(3,1),(17,1),(19699,1),(91410504611,1)]) rfl ⟨p2,p3,p17,p19699,p91410504611,trivial⟩
private lemma p200984626360730041 : Nat.Prime 200984626360730041 := prime_of_lucas (a := 26) (fs := [(2,3),(3,1),(5,1),(21193463,1),(79027759,1)]) rfl ⟨p2,p3,p5,p21193463,p79027759,trivial⟩
private lemma p200984626360731217 : Nat.Prime 200984626360731217 := prime_of_lucas (a := 10) (fs := [(2,4),(3,1),(61,1),(3947,1),(17391003401,1)]) rfl ⟨p2,p3,p61,p3947,p17391003401,trivial⟩
private lemma p203986478517455989 : Nat.Prime 203986478517455989 := prime_of_lucas (a := 6) (fs := [(2,2),(3,2),(79,1),(71725203416827,1)]) rfl ⟨p2,p3,p79,p71725203416827,trivial⟩
private lemma p203986478517457213 : Nat.Prime 203986478517457213 := prime_of_lucas (a := 2) (fs := [(2,2),(3,2),(5666291069929367,1)]) rfl ⟨p2,p3,p5666291069929367,trivial⟩
private lemma p216345819354183383 : Nat.Prime 216345819354183383 := prime_of_lucas (a := 5) (fs := [(2,1),(108172909677091691,1)]) rfl ⟨p2,p108172909677091691,trivial⟩
private lemma p216345819354184547 : Nat.Prime 216345819354184547 := prime_of_lucas (a := 5) (fs := [(2,1),(13,1),(29,1),(1013,1),(152017,1),(1863269,1)]) rfl ⟨p2,p13,p29,p1013,p152017,p1863269,trivial⟩
private lemma p272671045607764619 : Nat.Prime 272671045607764619 := prime_of_lucas (a := 2) (fs := [(2,1),(391283,1),(348432011623,1)]) rfl ⟨p2,p391283,p348432011623,trivial⟩
private lemma p272671045607765813 : Nat.Prime 272671045607765813 := prime_of_lucas (a := 2) (fs := [(2,2),(7,1),(21943,1),(443797640653,1)]) rfl ⟨p2,p7,p21943,p443797640653,trivial⟩
private lemma p349406882169475043 : Nat.Prime 349406882169475043 := prime_of_lucas (a := 2) (fs := [(2,1),(11,2),(1443830091609401,1)]) rfl ⟨p2,p11,p1443830091609401,trivial⟩
private lemma p349406882169476231 : Nat.Prime 349406882169476231 := prime_of_lucas (a := 7) (fs := [(2,1),(5,1),(11,1),(17,1),(109,1),(1714207340281,1)]) rfl ⟨p2,p5,p11,p17,p109,p1714207340281,trivial⟩
private lemma p399081457010391689 : Nat.Prime 399081457010391689 := prime_of_lucas (a := 3) (fs := [(2,3),(13,1),(29,1),(373,1),(354749163541,1)]) rfl ⟨p2,p13,p29,p373,p354749163541,trivial⟩
private lemma p399081457010392889 : Nat.Prime 399081457010392889 := prime_of_lucas (a := 3) (fs := [(2,3),(107,1),(466216655385973,1)]) rfl ⟨p2,p107,p466216655385973,trivial⟩
private lemma p460909189461777919 : Nat.Prime 460909189461777919 := prime_of_lucas (a := 6) (fs := [(2,1),(3,1),(1607,1),(3744953,1),(12764443,1)]) rfl ⟨p2,p3,p1607,p3744953,p12764443,trivial⟩
private lemma p460909189461779131 : Nat.Prime 460909189461779131 := prime_of_lucas (a := 2) (fs := [(2,1),(3,1),(5,1),(47,1),(10253,1),(42677,1),(747053,1)]) rfl ⟨p2,p3,p5,p47,p10253,p42677,p747053,trivial⟩
private lemma p475086744253214827 : Nat.Prime 475086744253214827 := prime_of_lucas (a := 3) (fs := [(2,1),(3,1),(2767,1),(976483,1),(29305411,1)]) rfl ⟨p2,p3,p2767,p976483,p29305411,trivial⟩
private lemma p475086744253216033 : Nat.Prime 475086744253216033 := prime_of_lucas (a := 5) (fs := [(2,5),(3,1),(7,2),(47,1),(2148858120989,1)]) rfl ⟨p2,p3,p7,p47,p2148858120989,trivial⟩

private lemma g103 : Span 103 103 :=
  pair 103 p4165633395149 p4165633395767 rfl rfl rfl rfl
    (odd_range_append (cur := 4165633395151) (a := 154) (b := 154)
      (odd_range_append (cur := 4165633395151) (a := 77) (b := 77)
      (odd_range_append (cur := 4165633395151) (a := 38) (b := 39)
      (checkOddChunk_sound [109,3,5,13,3,7,17,3,487183,97,3,5477,5,3,857,1061,3,5,11,3,43,1669,3,17,57107,3,7,5,3,11,113,3,5,7,3,1901,1223,3] 4165633395151 rfl)
      (checkOddChunk_sound [1657,171529,3,19,5,3,1123,149,3,5,307,3,953,11,3,823,7,3,1423,5,3,173,19,3,5,43,3,23,37,3,7,107,3,1051,5,3,17,7,3] 4165633395227 rfl))
      (odd_range_append (cur := 4165633395305) (a := 38) (b := 39)
      (checkOddChunk_sound [5,523,3,164201,13,3,29,11,3,156353,5,3,7,47,3,5,73,3,11,7,3,19,167,3,599,5,3,483619,41,3,5,17,3,7,23,3,37591,89] 4165633395305 rfl)
      (checkOddChunk_sound [3,87293,5,3,31,13,3,5,22051,3,17,71,3,11,223,3,7,5,3,23,8179,3,5,7,3,37,29,3,113,191,3,13,5,3,43,11,3,5,911] 4165633395381 rfl)))
      (odd_range_append (cur := 4165633395459) (a := 77) (b := 77)
      (odd_range_append (cur := 4165633395459) (a := 38) (b := 39)
      (checkOddChunk_sound [3,19,163,3,199,7,3,11,5,3,151,139,3,5,239,3,29,5189,3,7,19,3,17,5,3,313,7,3,5,11,3,13,67,3,613,83,3,521] 4165633395459 rfl)
      (checkOddChunk_sound [5,3,7,1109,3,5,13,3,1042099,7,3,23,157,3,59,5,3,3137,17,3,5,1031,3,7,11,3,79,1613,3,12433,5,3,13,3877,3,5,29,3,195197] 4165633395535 rfl))
      (odd_range_append (cur := 4165633395613) (a := 38) (b := 39)
      (checkOddChunk_sound [19,3,4229,65063,3,7,5,3,73,1213,3,5,7,3,131,331,3,419,11,3,37,5,3,32083,233,3,5,152039,3,11,17,3,13,7,3,167,5,3] 4165633395613 rfl)
      (checkOddChunk_sound [19,2297,3,5,1117,3,152239,13,3,7,1283,3,14759,5,3,53,7,3,5,19,3,103,65293,3,11,6047,3,89671,5,3,7,97,3,5,827,3,31,7,3] 4165633395689 rfl))))

private lemma g104 : Span 104 104 :=
  pair 104 p24923033918059 p24923033918683 rfl rfl rfl rfl
    (odd_range_append (cur := 24923033918061) (a := 155) (b := 156)
      (odd_range_append (cur := 24923033918061) (a := 77) (b := 78)
      (odd_range_append (cur := 24923033918061) (a := 38) (b := 39)
      (checkOddChunk_sound [3,37,5,3,7,587,3,5,31,3,13,7,3,17,67,3,991,5,3,53,11,3,5,13,3,7,98221,3,271,23,3,11,5,3,47,643,3,5] 24923033918061 rfl)
      (checkOddChunk_sound [37,3,816317,6803,3,61,19,3,7,5,3,13,101,3,5,7,3,139,41,3,7481,647,3,1937723,5,3,11,419,3,5,1847,3,31,1489,3,109,7,3,29] 24923033918137 rfl))
      (odd_range_append (cur := 24923033918215) (a := 39) (b := 39)
      (checkOddChunk_sound [5,3,32911,83,3,5,14717,3,540577,11,3,7,809,3,2039,5,3,709,7,3,5,17,3,179,13,3,65089,61,3,421973,5,3,7,2579,3,5,641167,3,17] 24923033918215 rfl)
      (checkOddChunk_sound [7,3,8783,11,3,23,5,3,2904001,53,3,5,47,3,7,43,3,71,29,3,1947923,5,3,19,13,3,5,73,3,4752949,8807,3,67,17,3,7,5,3,77719] 24923033918293 rfl)))
      (odd_range_append (cur := 24923033918371) (a := 78) (b := 78)
      (odd_range_append (cur := 24923033918371) (a := 39) (b := 39)
      (checkOddChunk_sound [181,3,5,7,3,9157,2152219,3,11,2750983,3,13,5,3,513083,2767,3,5,277,3,47,3511,3,53,7,3,853,5,3,479,11,3,5,4253,3,23,5869,3,7] 24923033918371 rfl)
      (checkOddChunk_sound [31,3,11,5,3,3079,7,3,5,39233,3,13,123269,3,59,229,3,57251,5,3,7,19,3,5,11,3,41,7,3,37,599,3,61,5,3,11,167,3,5] 24923033918449 rfl))
      (odd_range_append (cur := 24923033918527) (a := 39) (b := 39)
      (checkOddChunk_sound [131,3,7,23,3,313,835951,3,435419,5,3,13,303299,3,5,9133,3,29,11,3,19,36529,3,7,5,3,23,37,3,5,7,3,4665263,797,3,17,47,3,2281] 24923033918527 rfl)
      (checkOddChunk_sound [5,3,151,71,3,5,1459,3,457,324763,3,13,7,3,239,5,3,73,1373,3,5,56897,3,11,13,3,7,271,3,1030957,5,3,1223,7,3,5,29,3,19] 24923033918605 rfl))))

private lemma g105 : Span 105 105 :=
  pair 105 p12644461143649 p12644461144279 rfl rfl rfl rfl
    (odd_range_append (cur := 12644461143651) (a := 157) (b := 157)
      (odd_range_append (cur := 12644461143651) (a := 78) (b := 79)
      (odd_range_append (cur := 12644461143651) (a := 39) (b := 39)
      (checkOddChunk_sound [3,199,5,3,1459,47,3,5,79,3,7,20101,3,11,1123,3,229,5,3,19,13,3,5,73,3,37,23,3,983,269,3,7,5,3,59,11,3,5,7] 12644461143651 rfl)
      (checkOddChunk_sound [3,97,53,3,2729,461,3,11,5,3,23,41,3,5,31,3,29,383,3,8719,7,3,227,5,3,17,131,3,5,11,3,51197,109,3,7,61,3,19,5] 12644461143729 rfl))
      (odd_range_append (cur := 12644461143807) (a := 39) (b := 40)
      (checkOddChunk_sound [3,11,7,3,5,223,3,13,659,3,991,43,3,41,5,3,7,19,3,5,13,3,27107,7,3,118037,3821,3,1297,5,3,379,409,3,5,29,3,7,2297] 12644461143807 rfl)
      (checkOddChunk_sound [3,23,389,3,101,5,3,13,139,3,5,233,3,146023,163,3,19,11,3,7,5,3,137,2501923,3,5,7,3,11,31,3,89,17,3,197,5,3,5087,1291,3] 12644461143885 rfl)))
      (odd_range_append (cur := 12644461143965) (a := 78) (b := 79)
      (odd_range_append (cur := 12644461143965) (a := 39) (b := 39)
      (checkOddChunk_sound [5,83,3,127,1399,3,13,7,3,17,5,3,73,241,3,5,37,3,43,13,3,7,499,3,2791493,5,3,67,7,3,5,6679,3,19,839,3,47,320041,3] 12644461143965 rfl)
      (checkOddChunk_sound [61,5,3,7,11,3,5,2917,3,5419,7,3,31,19,3,11,5,3,41,13,3,5,43,3,7,911,3,271,107,3,113,5,3,29,2971,3,5,11,3] 12644461144043 rfl))
      (odd_range_append (cur := 12644461144121) (a := 39) (b := 40)
      (checkOddChunk_sound [1907,581549,3,177761,31,3,7,5,3,11,79,3,5,7,3,907,17,3,53,13,3,23,5,3,181,1049,3,5,191,3,214033,11,3,17,7,3,2032783,5,3] 12644461144121 rfl)
      (checkOddChunk_sound [547,71,3,5,179,3,13,1733,3,7,37,3,151,5,3,109,7,3,5,13,3,743,41,3,269,11,3,31,5,3,7,3524503,3,5,563,3,11,7,3,293] 12644461144199 rfl))))

private lemma g106 : Span 106 106 :=
  pair 106 p9483480841753 p9483480842389 rfl rfl rfl rfl
    (odd_range_append (cur := 9483480841755) (a := 158) (b := 159)
      (odd_range_append (cur := 9483480841755) (a := 79) (b := 79)
      (odd_range_append (cur := 9483480841755) (a := 39) (b := 40)
      (checkOddChunk_sound [3,13,401,3,211,5,3,11,71,3,5,37,3,47,13,3,3251,419189,3,7,5,3,19,2141,3,5,7,3,107,11,3,53,101,3,31,5,3,8123,79] 9483480841755 rfl)
      (checkOddChunk_sound [3,5,19,3,1747,3613,3,191747,7,3,853,5,3,17,13,3,5,61,3,1459,499,3,7,11,3,2939,5,3,137,7,3,5,3074023,3,11,139,3,97,541,3] 9483480841833 rfl))
      (odd_range_append (cur := 9483480841913) (a := 39) (b := 40)
      (checkOddChunk_sound [13,5,3,7,149,3,5,17,3,23,7,3,151,13,3,163,5,3,251,19,3,5,59,3,7,1733,3,11,47,3,113,5,3,518737,313,3,5,191,3] 9483480841913 rfl)
      (checkOddChunk_sound [13,67,3,557,37,3,7,5,3,31,11,3,5,7,3,41,23,3,19,17,3,11,5,3,163061,701,3,5,661,3,35291,2143,3,104053,7,3,17,5,3,13] 9483480841991 rfl)))
      (odd_range_append (cur := 9483480842071) (a := 79) (b := 80)
      (odd_range_append (cur := 9483480842071) (a := 39) (b := 40)
      (checkOddChunk_sound [31,3,5,11,3,3583,46639,3,7,161923,3,29587,5,3,11,7,3,5,2847893,3,61,283,3,1607831,127,3,107309,5,3,7,17,3,5,1049,3,19,7,3,13] 9483480842071 rfl)
      (checkOddChunk_sound [3571,3,36241,5,3,802913,23,3,5,1223683,3,7,13,3,461,19,3,281,5,3,953,89,3,5,71,3,1319,3463,3,23,11,3,7,5,3,149,37,3,5,7] 9483480842149 rfl))
      (odd_range_append (cur := 9483480842229) (a := 40) (b := 40)
      (checkOddChunk_sound [3,11,17,3,73,107,3,29,5,3,18839,13,3,5,31,3,67,1847,3,17,7,3,109,5,3,179,627799,3,5,3701,3,1361,19,3,7,23,3,13,5,3] 9483480842229 rfl)
      (checkOddChunk_sound [27767,7,3,5,1514791,3,997,433,3,919,13,3,479,5,3,7,11,3,5,53,3,419,7,3,523,29,3,11,5,3,17,449,3,5,104773,3,7,73,3,641] 9483480842309 rfl))))

private lemma g107 : Span 107 107 :=
  pair 107 p14141685364577 p14141685365219 rfl rfl rfl rfl
    (odd_range_append (cur := 14141685364579) (a := 160) (b := 160)
      (odd_range_append (cur := 14141685364579) (a := 80) (b := 80)
      (odd_range_append (cur := 14141685364579) (a := 40) (b := 40)
      (checkOddChunk_sound [73,3,7,5,3,239,23,3,5,7,3,191,1722031,3,2153,11,3,125117,5,3,149,2069,3,5,109,3,11,12899,3,23,7,3,17,5,3,199,13,3,5,1129] 14141685364579 rfl)
      (checkOddChunk_sound [3,19,307,3,7,499,3,61283,5,3,101,7,3,5,131,3,31,32717,3,11,19,3,13,5,3,7,17,3,5,41,3,2833,7,3,59,13,3,43,5,3] 14141685364659 rfl))
      (odd_range_append (cur := 14141685364739) (a := 40) (b := 40)
      (checkOddChunk_sound [67,11,3,5,173,3,7,31,3,37,61,3,11,5,3,5741,14851,3,5,1321,3,13,4591,3,97,83,3,7,5,3,41,359,3,5,7,3,12583,17,3,491] 14141685364739 rfl)
      (checkOddChunk_sound [43,3,1079107,5,3,11,37,3,5,3467,3,27197,367,3,17,7,3,871337,5,3,13,443,3,5,23,3,73,11,3,7,47,3,29,5,3,19,7,3,5,223] 14141685364819 rfl)))
      (odd_range_append (cur := 14141685364899) (a := 80) (b := 80)
      (odd_range_append (cur := 14141685364899) (a := 40) (b := 40)
      (checkOddChunk_sound [3,257,343199,3,1229,127,3,23,5,3,7,5147,3,5,19,3,89,7,3,13,11,3,389579,5,3,17,541,3,5,53,3,7,13,3,1799407,1152149,3,47,5,3] 14141685364899 rfl)
      (checkOddChunk_sound [37,97,3,5,139,3,43,113933,3,4909,29,3,7,5,3,8719,6719,3,5,7,3,1459,71,3,11,761,3,509,5,3,2111,13,3,5,199,3,17,37,3,29] 14141685364979 rfl))
      (odd_range_append (cur := 14141685365059) (a := 40) (b := 40)
      (checkOddChunk_sound [7,3,31,5,3,983,11,3,5,43,3,59,101,3,7,157,3,11,5,3,117671,7,3,5,1711153,3,601,727,3,19,13,3,163,5,3,7,1523,3,5,11] 14141685365059 rfl)
      (checkOddChunk_sound [3,67,7,3,479,26479,3,17,5,3,11,47,3,5,838153,3,7,29,3,10007,647,3,653,5,3,23,643,3,5,13,3,37,11,3,251,41,3,7,5,3] 14141685365139 rfl))))

private lemma g108 : Span 108 108 :=
  pair 108 p9787731507761 p9787731508409 rfl rfl rfl rfl
    (odd_range_append (cur := 9787731507763) (a := 161) (b := 162)
      (odd_range_append (cur := 9787731507763) (a := 80) (b := 81)
      (odd_range_append (cur := 9787731507763) (a := 40) (b := 40)
      (checkOddChunk_sound [11,3,421,163,3,19,5,3,71,433,3,5,107,3,17,442633,3,696107,7,3,47,5,3,151,19,3,5,41257,3,18077,307,3,7,11,3,5209,5,3,43,7] 9787731507763 rfl)
      (checkOddChunk_sound [3,5,9817,3,11,13,3,31,17,3,61,5,3,7,139,3,5,652759,3,5711,7,3,19,37,3,17,5,3,29,3967,3,5,3343,3,7,302989,3,11,31,3] 9787731507843 rfl))
      (odd_range_append (cur := 9787731507923) (a := 40) (b := 41)
      (checkOddChunk_sound [739,5,3,23,13,3,5,127,3,6143,1286149,3,1201,283,3,7,5,3,3039469,11,3,5,7,3,41,1471,3,18979,113021,3,11,5,3,1117,47,3,5,251,3,19] 9787731507923 rfl)
      (checkOddChunk_sound [1723417,3,59,7,3,206527,5,3,290663,23,3,5,11,3,3089,146093,3,7,19,3,31,5,3,11,7,3,5,73,3,13,17,3,23,167,3,29,5,3,7,109,3] 9787731508003 rfl)))
      (odd_range_append (cur := 9787731508085) (a := 81) (b := 81)
      (odd_range_append (cur := 9787731508085) (a := 40) (b := 41)
      (checkOddChunk_sound [5,13,3,1171,7,3,17,67,3,89,5,3,211,37,3,5,2393,3,7,8923,3,275129,1027261,3,173729,5,3,13,149,3,5,53,3,4127,19,3,199,11,3,7] 9787731508085 rfl)
      (checkOddChunk_sound [5,3,2039,2399,3,5,7,3,11,43,3,211873,29,3,569,5,3,17,418073,3,5,3221,3,983,79,3,13,7,3,1697,5,3,19,15649,3,5,10193,3,2594611,13,3] 9787731508165 rfl))
      (odd_range_append (cur := 9787731508247) (a := 40) (b := 41)
      (checkOddChunk_sound [7,83,3,53,5,3,37,7,3,5,17,3,2053,47,3,94207,2853913,3,97,5,3,7,11,3,5,23,3,17,7,3,131,223,3,11,5,3,225077,13,3,5] 9787731508247 rfl)
      (checkOddChunk_sound [1163,3,7,37,3,6571,484111,3,19,5,3,73,61,3,5,11,3,59,29,3,47,17,3,7,5,3,11,19,3,5,7,3,3671,273643,3,103,13,3,17,5,3] 9787731508327 rfl))))

private lemma g109 : Span 109 109 :=
  pair 109 p54916086007427 p54916086008081 rfl rfl rfl rfl
    (odd_range_append (cur := 54916086007429) (a := 163) (b := 163)
      (odd_range_append (cur := 54916086007429) (a := 81) (b := 82)
      (odd_range_append (cur := 54916086007429) (a := 40) (b := 41)
      (checkOddChunk_sound [17,3,7,5,3,19,23,3,5,7,3,73,11,3,3919,383,3,17,5,3,113,13,3,5,19,3,29,248783,3,23,7,3,31,5,3,421,61,3,5,494873] 54916086007429 rfl)
      (checkOddChunk_sound [3,79,67,3,7,11,3,13,5,3,149,7,3,5,101,3,11,451337,3,74453,13,3,19,5,3,7,47,3,5,389,3,1860821,7,3,137,23,3,107,5,3,229] 54916086007509 rfl))
      (odd_range_append (cur := 54916086007591) (a := 41) (b := 41)
      (checkOddChunk_sound [19,3,5,29,3,7,33581,3,11,2473,3,41,5,3,191,43,3,5,13,3,2143,17,3,19259,37,3,7,5,3,23761,11,3,5,7,3,751,7121,3,17,79,3] 54916086007591 rfl)
      (checkOddChunk_sound [11,5,3,13,36061,3,5,409,3,353,211,3,863,7,3,12227,5,3,2029,89227,3,5,11,3,6421,1123,3,7,6637727,3,223,5,3,11,7,3,5,697261,3,8039,977] 54916086007673 rfl)))
      (odd_range_append (cur := 54916086007755) (a := 81) (b := 82)
      (odd_range_append (cur := 54916086007755) (a := 40) (b := 41)
      (checkOddChunk_sound [3,13,576509,3,23,5,3,7,29,3,5,41,3,19,7,3,37,3830317,3,43,5,3,487,1279,3,5,2617,3,7,103,3,6599,19,3,4129,5,3,29,22709,3] 54916086007755 rfl)
      (checkOddChunk_sound [5,17,3,257,47,3,1117,11,3,7,5,3,41,13,3,5,7,3,11,24517,3,239,43,3,277,5,3,73,173,3,5,2602939,3,23,271,3,898181,7,3,13,5] 54916086007835 rfl))
      (odd_range_append (cur := 54916086007917) (a := 41) (b := 41)
      (checkOddChunk_sound [3,181,113,3,5,31,3,83,19,3,7,13,3,433,5,3,4021,7,3,5,167,3,59,5507,3,139,97,3,17,5,3,7,11,3,5,823,3,13,7,3,5323] 54916086007917 rfl)
      (checkOddChunk_sound [179,3,11,5,3,19,107,3,5,13,3,7,41,3,2585549,392827,3,251,5,3,23,17,3,5,11,3,31,719063,3,19841,430267,3,7,5,3,11,163,3,5,7,3] 54916086007999 rfl))))

private lemma g110 : Span 110 110 :=
  pair 110 p10653514291843 p10653514292503 rfl rfl rfl rfl
    (odd_range_append (cur := 10653514291845) (a := 164) (b := 165)
      (odd_range_append (cur := 10653514291845) (a := 82) (b := 82)
      (odd_range_append (cur := 10653514291845) (a := 41) (b := 41)
      (checkOddChunk_sound [3,7,11,3,157,5,3,229,7,3,5,1619383,3,11,103,3,41,17,3,659,5,3,7,137,3,5,61,3,13,7,3,113,1825679,3,17,5,3,743,69233,3,5] 10653514291845 rfl)
      (checkOddChunk_sound [13,3,7,67,3,11,29,3,31,5,3,23,42767,3,5,83,3,109,11287,3,1559,281,3,7,5,3,13,11,3,5,7,3,37813,769,3,29,367,3,11,5,3] 10653514291927 rfl))
      (odd_range_append (cur := 10653514292009) (a := 41) (b := 41)
      (checkOddChunk_sound [2417,37,3,5,107,3,421,2083,3,449,7,3,349,5,3,797,23,3,5,11,3,19,2264113,3,7,2498653,3,1201,5,3,11,7,3,5,1187,3,163,13,3,23,19] 10653514292009 rfl)
      (checkOddChunk_sound [3,223,5,3,7,199,3,5,139,3,131,7,3,17,89003,3,41,5,3,31,73,3,5,173,3,7,1999,3,43,191,3,89,5,3,37,13,3,5,157,3,29] 10653514292091 rfl)))
      (odd_range_append (cur := 10653514292173) (a := 82) (b := 83)
      (odd_range_append (cur := 10653514292173) (a := 41) (b := 41)
      (checkOddChunk_sound [331,3,8053,11,3,7,5,3,379,31,3,5,7,3,11,19,3,677,59,3,13,5,3,17,227,3,5,101,3,53,37,3,78569,7,3,127,5,3,2347,5273,3] 10653514292173 rfl)
      (checkOddChunk_sound [5,2549009,3,523,61,3,7,17443,3,262139,5,3,19,7,3,5,17,3,13,211,3,1929601,251,3,1601,5,3,7,11,3,5,13,3,17,7,3,59,919,3,11,5] 10653514292255 rfl))
      (odd_range_append (cur := 10653514292337) (a := 41) (b := 42)
      (checkOddChunk_sound [3,1889,197,3,5,97,3,7,647,3,269791,113,3,23,5,3,13,971,3,5,11,3,37,6343,3,226283,17,3,7,5,3,11,1753,3,5,7,3,4639,2203,3,883] 10653514292337 rfl)
      (checkOddChunk_sound [167,3,17,5,3,101,19,3,5,618337,3,583147,11,3,13,7,3,2729,5,3,499,29,3,5,47,3,577,13,3,7,431,3,173,5,3,858427,7,3,5,127,3,23] 10653514292419 rfl))))

private lemma g111 : Span 111 111 :=
  pair 111 p18691113008663 p18691113009329 rfl rfl rfl rfl
    (odd_range_append (cur := 18691113008665) (a := 166) (b := 166)
      (odd_range_append (cur := 18691113008665) (a := 83) (b := 83)
      (odd_range_append (cur := 18691113008665) (a := 41) (b := 42)
      (checkOddChunk_sound [5,3,1571,761,3,5,2199917,3,271,92857,3,7,11,3,523,5,3,29,7,3,5,1867,3,11,179,3,67,17,3,137437,5,3,7,41,3,5,13,3,307,7,3] 18691113008665 rfl)
      (checkOddChunk_sound [53,363691,3,17,5,3,661,37,3,5,13799,3,7,450413,3,11,463,3,52121,5,3,13,1499,3,5,23,3,199,19,3,59,61,3,7,5,3,311,11,3,5,7,3] 18691113008747 rfl))
      (odd_range_append (cur := 18691113008831) (a := 41) (b := 42)
      (checkOddChunk_sound [43,97,3,17509,1409773,3,11,5,3,769273,67,3,5,1957831,3,73,3200287,3,13,7,3,29,5,3,19,149,3,5,11,3,109,13,3,7,449,3,148639,5,3,11,7] 18691113008831 rfl)
      (checkOddChunk_sound [3,5,19,3,233,17,3,269,137,3,2127959,5,3,7,101,3,5,4159,3,31,7,3,17,53,3,167,5,3,163,13,3,5,41,3,7,37,3,127,29,3,19,5] 18691113008913 rfl)))
      (odd_range_append (cur := 18691113008997) (a := 83) (b := 83)
      (odd_range_append (cur := 18691113008997) (a := 41) (b := 42)
      (checkOddChunk_sound [3,431,79699,3,5,73,3,1031,31,3,47,11,3,7,5,3,809,19,3,5,7,3,11,59,3,29,13,3,61,5,3,17,877,3,5,277,3,179,23,3,53813] 18691113008997 rfl)
      (checkOddChunk_sound [7,3,197,5,3,43,263,3,5,3313,3,13,2269,3,7,109,3,2523173,5,3,23,7,3,5,13,3,37,11369,3,31,98717,3,101,5,3,7,11,3,5,107,3,17] 18691113009079 rfl))
      (odd_range_append (cur := 18691113009163) (a := 41) (b := 42)
      (checkOddChunk_sound [7,3,1259,89,3,11,5,3,13,1087,3,5,401,3,7,20849,3,509,31,3,83,5,3,151,23,3,5,11,3,19,41,3,443,17,3,7,5,3,11,127,3] 18691113009163 rfl)
      (checkOddChunk_sound [5,7,3,747521,67,3,13,19,3,17,5,3,383,787,3,5,53,3,156217,11,3,337,7,3,683,5,3,47,1069,3,5,327433,3,181,10789,3,7,5813,3,31,5,3] 18691113009245 rfl))))

private lemma g112 : Span 112 112 :=
  pair 112 p26456514142099 p26456514142771 rfl rfl rfl rfl
    (odd_range_append (cur := 26456514142101) (a := 167) (b := 168)
      (odd_range_append (cur := 26456514142101) (a := 83) (b := 84)
      (odd_range_append (cur := 26456514142101) (a := 41) (b := 42)
      (checkOddChunk_sound [3,29,5,3,103,127,3,5,19,3,7,13,3,4813,397,3,23,5,3,31,17,3,5,231547,3,21283,199,3,11,191,3,7,5,3,9473,337,3,5,7,3,1567] 26456514142101 rfl)
      (checkOddChunk_sound [2731,3,533821,116533,3,19,5,3,47,11,3,5,43,3,329207,131,3,41,7,3,11,5,3,653,19,3,5,1201,3,79,17,3,7,739,3,13,5,3,404849,7,3,5] 26456514142183 rfl))
      (odd_range_append (cur := 26456514142267) (a := 42) (b := 42)
      (checkOddChunk_sound [11,3,23,78139,3,17,13,3,59,5,3,7,167,3,5,2131,3,193,7,3,19,673,3,16231,5,3,107,71,3,5,46237,3,7,11,3,1039,255247,3,14407,5,3,619] 26456514142267 rfl)
      (checkOddChunk_sound [17891,3,5,13,3,15661,23,3,35251,449,3,7,5,3,17,41,3,5,7,3,521,29,3,109,11,3,67,5,3,13,454297,3,5,61,3,11,73,3,239,7,3,10289] 26456514142351 rfl)))
      (odd_range_append (cur := 26456514142435) (a := 84) (b := 84)
      (odd_range_append (cur := 26456514142435) (a := 42) (b := 42)
      (checkOddChunk_sound [5,3,26293,409,3,5,17,3,29,37,3,7,19,3,41,5,3,501451,7,3,5,311,3,17,67589,3,11,2557,3,158749,5,3,7,23,3,5,113,3,31,7,3,453659] 26456514142435 rfl)
      (checkOddChunk_sound [53,3,293,5,3,399691,11,3,5,67,3,7,379,3,23,17,3,11,5,3,2098541,89,3,5,29,3,5669,19,3,571,307,3,7,5,3,967,13,3,5,7,3,37] 26456514142519 rfl))
      (odd_range_append (cur := 26456514142603) (a := 42) (b := 42)
      (checkOddChunk_sound [83,3,116381,19273,3,880681,5,3,11,3623,3,5,41,3,213253,60859,3,43,7,3,13,5,3,19,17,3,5,97,3,61,11,3,7,13,3,179,5,3,223,7,3,5] 26456514142603 rfl)
      (checkOddChunk_sound [19,3,2411,4513,3,31,3391,3,6917,5,3,7,1481,3,5,1511,3,13,7,3,103,11,3,113,5,3,89,29,3,5,13,3,7,17,3,185161,31,3,19,5,3,83] 26456514142687 rfl))))

private lemma g113 : Span 113 113 :=
  pair 113 p37970994487033 p37970994487711 rfl rfl rfl rfl
    (odd_range_append (cur := 37970994487035) (a := 169) (b := 169)
      (odd_range_append (cur := 37970994487035) (a := 84) (b := 85)
      (odd_range_append (cur := 37970994487035) (a := 42) (b := 42)
      (checkOddChunk_sound [3,41,103,3,6131,5,3,13,17,3,5,673,3,97,11,3,67,7,3,59,5,3,3209,16253,3,5,191,3,53,1115131,3,7,271571,3,43,5,3,115877,7,3,5,31] 37970994487035 rfl)
      (checkOddChunk_sound [3,19,29,3,13,11,3,1979,5,3,7,2019071,3,5,23,3,11,7,3,9601,19,3,1459,5,3,47,499,3,5,1153,3,7,9719,3,17,43,3,23,5,3,107,41] 37970994487119 rfl))
      (odd_range_append (cur := 37970994487203) (a := 42) (b := 43)
      (checkOddChunk_sound [3,5,1779677,3,8179,37,3,11,2629903,3,7,5,3,229,13,3,5,7,3,31,61,3,71,251,3,140123,5,3,1999,11,3,5,613,3,2281,19,3,313,7,3,11,5] 37970994487203 rfl)
      (checkOddChunk_sound [3,17,7573,3,5,29,3,151,31,3,7,13,3,379,5,3,83,7,3,5,11,3,23,487,3,7537,358829,3,908617,5,3,7,283,3,5,17,3,13,7,3,213391,101,3] 37970994487287 rfl)))
      (odd_range_append (cur := 37970994487373) (a := 84) (b := 85)
      (odd_range_append (cur := 37970994487373) (a := 42) (b := 42)
      (checkOddChunk_sound [149,5,3,2729,131,3,5,13,3,7,11,3,449,454759,3,6553,5,3,53,89,3,5,9187,3,308491,23,3,31,254407,3,7,5,3,13,73,3,5,7,3,47,13721,3] 37970994487373 rfl)
      (checkOddChunk_sound [113,11,3,19,5,3,23,29,3,5,9941,3,11,724961,3,61,7,3,17,5,3,312331,19,3,5,79559,3,181,647,3,7,4368761,3,791933,5,3,29,7,3,5,173,3] 37970994487457 rfl))
      (odd_range_append (cur := 37970994487541) (a := 42) (b := 43)
      (checkOddChunk_sound [761,13,3,11,3600419,3,73517,5,3,7,17,3,5,1657,3,101,7,3,19,1343569,3,37,5,3,89,11,3,5,79,3,7,67,3,23,61,3,11,5,3,43,13,3] 37970994487541 rfl)
      (checkOddChunk_sound [5,107,3,28657,193,3,109,47,3,7,5,3,339127,83,3,5,7,3,331,17,3,1760327,5171,3,13,5,3,11,332273,3,5,229,3,19,41,3,17,7,3,29,5,3,96079] 37970994487625 rfl))))

private lemma g114 : Span 114 114 :=
  pair 114 p30236507704253 p30236507704937 rfl rfl rfl rfl
    (odd_range_append (cur := 30236507704255) (a := 170) (b := 171)
      (odd_range_append (cur := 30236507704255) (a := 85) (b := 85)
      (odd_range_append (cur := 30236507704255) (a := 42) (b := 43)
      (checkOddChunk_sound [5,3,16553,113,3,5,17,3,11,13,3,7,10181,3,127,5,3,19,7,3,5,30643,3,17,739,3,3499,61,3,173,5,3,7,5953,3,5,19,3,1153,7,3,11] 30236507704255 rfl)
      (checkOddChunk_sound [31,3,239,5,3,4261,13,3,5,178301,3,7,6427,3,449,17,3,37,5,3,47,11,3,5,29,3,211,1373,3,2726989,368129,3,7,5,3,3001,23,3,5,7,3,73,353] 30236507704339 rfl))
      (odd_range_append (cur := 30236507704425) (a := 42) (b := 43)
      (checkOddChunk_sound [3,151,13,3,463,5,3,1453,19,3,5,11,3,53,67493,3,23,7,3,31,5,3,11,17,3,5,1254469,3,13,619,3,7,263,3,213887,5,3,1254257,7,3,5,13] 30236507704425 rfl)
      (checkOddChunk_sound [3,41,11,3,19,5016059,3,67,5,3,7,10859,3,5,127,3,863,7,3,59,23,3,61,5,3,13,29,3,5,47,3,7,17,3,109,11,3,43,5,3,233,10303,3] 30236507704509 rfl)))
      (odd_range_append (cur := 30236507704595) (a := 85) (b := 86)
      (odd_range_append (cur := 30236507704595) (a := 42) (b := 43)
      (checkOddChunk_sound [5,193,3,11,131,3,17,5569,3,7,5,3,29,167,3,5,7,3,19,719689,3,13,4253,3,330653,5,3,31,191,3,5,67,3,47,13,3,11,7,3,10993,5,3] 30236507704595 rfl)
      (checkOddChunk_sound [1451,266333,3,5,23,3,1163,157,3,7,1429,3,79,5,3,17,7,3,5,491,3,229,269,3,223,151,3,11,5,3,7,13,3,5,283,3,2081,7,3,41,65929,3,22381] 30236507704679 rfl))
      (odd_range_append (cur := 30236507704765) (a := 43) (b := 43)
      (checkOddChunk_sound [5,3,53,71,3,5,11,3,7,19,3,21911,883,3,13,5,3,11,4327,3,5,22543,3,17,211,3,37,13,3,7,5,3,930817,2311,3,5,7,3,43,11,3,163,47] 30236507704765 rfl)
      (checkOddChunk_sound [3,13591,5,3,19,79,3,5,24421,3,13,251,3,254741,7,3,8221,5,3,1861,37,3,5,13,3,59,19447,3,7,11,3,17,5,3,61,7,3,5,43,3,11,424121,3] 30236507704851 rfl))))

private lemma g115 : Span 115 115 :=
  pair 115 p15712145060693 p15712145061383 rfl rfl rfl rfl
    (odd_range_append (cur := 15712145060695) (a := 172) (b := 172)
      (odd_range_append (cur := 15712145060695) (a := 86) (b := 86)
      (odd_range_append (cur := 15712145060695) (a := 43) (b := 43)
      (checkOddChunk_sound [5,3,53,41,3,5,109,3,11,257,3,7,79,3,887,5,3,13,7,3,5,83,3,60509,19,3,29,43,3,935861,5,3,7,587,3,5,31,3,89,7,3,11,23] 15712145060695 rfl)
      (checkOddChunk_sound [3,41,5,3,213649,67,3,5,239,3,7,2311,3,13,853,3,40277,5,3,17,11,3,5,47,3,73,13,3,169777,631,3,7,5,3,499,6029,3,5,7,3,11821,29,3] 15712145060781 rfl))
      (odd_range_append (cur := 15712145060867) (a := 43) (b := 43)
      (checkOddChunk_sound [2447,14177,3,1744361,5,3,61,37,3,5,11,3,31,657413,3,2315063,7,3,83,5,3,11,13,3,5,23,3,17,131,3,7,4441,3,19,5,3,2343889,7,3,5,41,3,151] 15712145060867 rfl)
      (checkOddChunk_sound [11,3,149,211,3,13,5,3,7,19,3,5,73,3,199,7,3,461,13,3,442237,5,3,4219,61,3,5,43,3,7,59,3,53,11,3,17,5,3,37,71,3,5,29] 15712145060953 rfl)))
      (odd_range_append (cur := 15712145061039) (a := 86) (b := 86)
      (odd_range_append (cur := 15712145061039) (a := 43) (b := 43)
      (checkOddChunk_sound [3,11,439,3,19,15451,3,7,5,3,67,1609,3,5,7,3,727,313,3,31,523,3,67453,5,3,157,17,3,5,359,3,23,37,3,11,7,3,337,5,3,13,937,3] 15712145061039 rfl)
      (checkOddChunk_sound [5,89,3,59,379,3,7,31,3,97,5,3,107,7,3,5,1149917,3,19,2339,3,3271,127,3,11,5,3,7,1433,3,5,86579,3,1933,7,3,13,19,3,47,5,3,227] 15712145061125 rfl))
      (odd_range_append (cur := 15712145061211) (a := 43) (b := 43)
      (checkOddChunk_sound [29,3,5,11,3,7,13,3,17,53,3,41641,5,3,11,143419,3,5,298013,3,37,151,3,53819,49459,3,7,5,3,29,12037,3,5,7,3,2711,11,3,1759,331301,3,4339,5] 15712145061211 rfl)
      (checkOddChunk_sound [3,787,13,3,5,475721,3,877,19,3,919,7,3,3083959,5,3,17,23,3,5,97,3,5801,6043,3,7,11,3,13,5,3,25537,7,3,5,59,3,11,137,3,23,13,3] 15712145061297 rfl))))

private lemma g116 : Span 116 116 :=
  pair 116 p23333096984797 p23333096985493 rfl rfl rfl rfl
    (odd_range_append (cur := 23333096984799) (a := 173) (b := 174)
      (odd_range_append (cur := 23333096984799) (a := 86) (b := 87)
      (odd_range_append (cur := 23333096984799) (a := 43) (b := 43)
      (checkOddChunk_sound [3,17,1399,3,31,149,3,7,5,3,41,13,3,5,7,3,311,778663,3,477821,233777,3,127,5,3,103,547,3,5,11,3,229,599,3,161453,7,3,13,5,3,11,113,3] 23333096984799 rfl)
      (checkOddChunk_sound [5,29,3,911,19,3,7,13,3,17,5,3,97,7,3,5,1459,3,307871,11,3,101,38119,3,241,5,3,7,142237,3,5,686099,3,13,7,3,199,12689,3,43,5,3,19] 23333096984885 rfl))
      (odd_range_append (cur := 23333096984971) (a := 43) (b := 44)
      (checkOddChunk_sound [17,3,5,13,3,7,41,3,47,11,3,31,5,3,81919,53093,3,5,19,3,11,71,3,179,1487,3,7,5,3,13,42373,3,5,7,3,107,37,3,839,43,3,23,5] 23333096984971 rfl)
      (checkOddChunk_sound [3,181,29,3,5,1327,3,397,17,3,11,7,3,19,5,3,761,131,3,5,127,3,61,97,3,7,83,3,25763,5,3,29,7,3,5,5683,3,53,13,3,8461,4447,3,11] 23333096985057 rfl)))
      (odd_range_append (cur := 23333096985145) (a := 87) (b := 87)
      (odd_range_append (cur := 23333096985145) (a := 43) (b := 44)
      (checkOddChunk_sound [5,3,7,12073,3,5,359,3,67,7,3,70241,1033,3,759313,5,3,31,227,3,5,11,3,7,33893,3,19,421,3,193,5,3,11,13,3,5,710299,3,43,61,3,127747,41] 23333096985145 rfl)
      (checkOddChunk_sound [3,7,5,3,79,31,3,5,7,3,59,11,3,182111,277,3,13,5,3,47,2633,3,5,17,3,5261,23,3,33053,7,3,29,5,3,27253,239,3,5,43,3,17,109,3,7] 23333096985231 rfl))
      (odd_range_append (cur := 23333096985319) (a := 43) (b := 44)
      (checkOddChunk_sound [11,3,3191,5,3,23,7,3,5,15073,3,11,53,3,331,19,3,131,5,3,7,89,3,5,13,3,139,7,3,317,17,3,4639,5,3,2143,2267,3,5,79,3,7,2309] 23333096985319 rfl)
      (checkOddChunk_sound [3,11,29,3,17,5,3,13,23,3,5,31,3,3833,523,3,563,71,3,7,5,3,53,11,3,5,7,3,1087,19,3,23,107,3,11,5,3,43,17,3,5,37,3,97] 23333096985405 rfl))))

private lemma g117 : Span 117 117 :=
  pair 117 p19786638118631 p19786638119333 rfl rfl rfl rfl
    (odd_range_append (cur := 19786638118633) (a := 175) (b := 175)
      (odd_range_append (cur := 19786638118633) (a := 87) (b := 88)
      (odd_range_append (cur := 19786638118633) (a := 43) (b := 44)
      (checkOddChunk_sound [908213,3,13,7,3,11,5,3,157,3191,3,5,1777,3,17,13,3,7,29,3,2617,5,3,43,7,3,5,11,3,1574737,19,3,139,127663,3,821,5,3,7,23,3,5,853] 19786638118633 rfl)
      (checkOddChunk_sound [3,31,7,3,29,17,3,37,5,3,73,13,3,5,25301,3,7,11,3,23,839,3,17,5,3,19,769,3,5,311,3,1193,31,3,4861,283,3,7,5,3,67,83,3,5] 19786638118719 rfl))
      (odd_range_append (cur := 19786638118807) (a := 44) (b := 44)
      (checkOddChunk_sound [7,3,488827,7529,3,71,11,3,433,5,3,109,17,3,5,7219,3,11,29,3,47,7,3,1597,5,3,557,179,3,5,293,3,13,263,3,7,1545217,3,19,5,3,41,7,3] 19786638118807 rfl)
      (checkOddChunk_sound [5,13,3,29,79,3,11,17327,3,89,5,3,7,19,3,5,7547,3,6841,7,3,43,113,3,317,5,3,13,11,3,5,42017,3,7,157,3,17,31,3,11,5,3,137,667657] 19786638118895 rfl)))
      (odd_range_append (cur := 19786638118983) (a := 87) (b := 88)
      (odd_range_append (cur := 19786638118983) (a := 43) (b := 44)
      (checkOddChunk_sound [3,5,23,3,467,460091,3,19,211,3,7,5,3,101,587,3,5,7,3,1049,43,3,13,37,3,23,5,3,11,239587,3,5,53,3,313,13,3,689903,7,3,149,5,3] 19786638118983 rfl)
      (checkOddChunk_sound [17,2803,3,5,2837,3,858709,11,3,7,71327,3,31,5,3,499,7,3,5,181,3,19,21139,3,15287,1487,3,1733,5,3,7,13,3,5,17,3,9689,7,3,635519,11,3,53,5] 19786638119069 rfl))
      (odd_range_append (cur := 19786638119157) (a := 44) (b := 44)
      (checkOddChunk_sound [3,4269919,66791,3,5,107,3,7,509,3,37,197,3,13,5,3,683,29,3,5,59,3,67,653,3,773,13,3,7,5,3,79,359,3,5,7,3,173,103,3,11,17,3,71] 19786638119157 rfl)
      (checkOddChunk_sound [5,3,29,37,3,5,3001,3,13,19,3,1031,7,3,17,5,3,31,11,3,5,13,3,911,5563,3,7,41,3,11,5,3,23,7,3,5,47,3,97,73,3,8317,3677,3] 19786638119245 rfl))))

private lemma g118 : Span 118 118 :=
  pair 118 p143679495784681 p143679495785389 rfl rfl rfl rfl
    (odd_range_append (cur := 143679495784683) (a := 176) (b := 177)
      (odd_range_append (cur := 143679495784683) (a := 88) (b := 88)
      (odd_range_append (cur := 143679495784683) (a := 44) (b := 44)
      (checkOddChunk_sound [3,5,287341,3,769,11,3,71,7,3,17,5,3,19,37,3,5,47,3,13,29,3,7,41,3,233,5,3,31,7,3,5,13,3,23,59,3,3463,11,3,10987,5,3,7] 143679495784683 rfl)
      (checkOddChunk_sound [17,3,5,81527,3,11,7,3,353,4027493,3,1667,5,3,13,31,3,5,401,3,7,39719,3,229,4078073,3,19,5,3,43,149,3,5,89,3,2967803,23,3,11,53,3,7,5,3] 143679495784771 rfl))
      (odd_range_append (cur := 143679495784859) (a := 44) (b := 44)
      (checkOddChunk_sound [37,19,3,5,7,3,59,17,3,13,1871,3,509147,5,3,23,11,3,5,29,3,14759,13,3,17,7,3,11,5,3,373,191,3,5,83,3,647909,37,3,7,281,3,3727,5] 143679495784859 rfl)
      (checkOddChunk_sound [3,941,7,3,5,11,3,11677,4359233,3,557,4952023,3,97,5,3,7,13,3,5,31,3,2087,7,3,337,47,3,6271,5,3,17,1319,3,5,283211,3,7,11,3,23,2861,3,13] 143679495784947 rfl)))
      (odd_range_append (cur := 143679495785035) (a := 88) (b := 89)
      (odd_range_append (cur := 143679495785035) (a := 44) (b := 44)
      (checkOddChunk_sound [5,3,5683,317,3,5,34591,3,19,227,3,41,13,3,7,5,3,659,29,3,5,7,3,37,919,3,43,11,3,47,5,3,101,95413,3,5,59,3,11,157,3,73,7,3] 143679495785035 rfl)
      (checkOddChunk_sound [71,5,3,29,1753,3,5,13,3,193,1051,3,7,1493,3,160841,5,3,12043,7,3,5,53,3,79,31,3,11,17,3,4271,5,3,7,2731,3,5,3373,3,953,7,3,499,773] 143679495785123 rfl))
      (odd_range_append (cur := 143679495785211) (a := 44) (b := 45)
      (checkOddChunk_sound [3,17,5,3,109,11,3,5,2459,3,7,1907,3,689921,21067,3,11,5,3,67,937,3,5,23,3,9318461,73,3,13,10667,3,7,5,3,19,17,3,5,7,3,199,13,3,31] 143679495785211 rfl)
      (checkOddChunk_sound [727,3,23,5,3,11,61,3,5,19,3,827,847549,3,797,7,3,421,5,3,19379,127,3,5,379,3,487,11,3,7,31,3,20047,5,3,103,7,3,5,37,3,313,17,3,853] 143679495785299 rfl))))

private lemma g119 : Span 119 119 :=
  pair 119 p49639993268989 p49639993269703 rfl rfl rfl rfl
    (odd_range_append (cur := 49639993268991) (a := 178) (b := 178)
      (odd_range_append (cur := 49639993268991) (a := 89) (b := 89)
      (odd_range_append (cur := 49639993268991) (a := 44) (b := 45)
      (checkOddChunk_sound [3,8297,5,3,7,1063,3,5,1994053,3,37,7,3,2297,10433,3,571,5,3,179,11,3,5,17,3,7,31,3,269,743,3,11,5,3,167,13,3,5,337,3,17,107,3,211] 49639993268991 rfl)
      (checkOddChunk_sound [181,3,7,5,3,157,19,3,5,7,3,1640131,1249,3,1301,41,3,13,5,3,11,61,3,5,1021,3,617,467,3,23,7,3,1201,5,3,2522629,829,3,5,29,3,313,11,3,7] 49639993269079 rfl))
      (odd_range_append (cur := 49639993269169) (a := 44) (b := 45)
      (checkOddChunk_sound [2719,3,17,5,3,47,7,3,5,5520007,3,13,691,3,52673,4643,3,43,5,3,7,709,3,5,13,3,105449,7,3,73079,11,3,37,5,3,2925157,17,3,5,127163,3,7,5077,3] 49639993269169 rfl)
      (checkOddChunk_sound [59,521669,3,146933,5,3,13,1016263,3,5,1129,3,19,109,3,107,43,3,7,5,3,79,17293,3,5,7,3,2089,3167,3,11,19,3,53,5,3,191,29,3,5,16493,3,20879,17,3] 49639993269257 rfl)))
      (odd_range_append (cur := 49639993269347) (a := 89) (b := 89)
      (odd_range_append (cur := 49639993269347) (a := 44) (b := 45)
      (checkOddChunk_sound [13,7,3,31,5,3,30431,11,3,5,23,3,99551,13,3,7,547,3,11,5,3,29,7,3,5,443,3,76519,157,3,701,4759,3,23,5,3,7,4691,3,5,11,3,151,7] 49639993269347 rfl)
      (checkOddChunk_sound [3,41,1283,3,139,5,3,11,13,3,5,79,3,7,727,3,163,227,3,73,5,3,17,6079,3,5,61,3,263,11,3,2287,211,3,7,5,3,19,67,3,5,7,3,911,3803] 49639993269435 rfl))
      (odd_range_append (cur := 49639993269525) (a := 44) (b := 45)
      (checkOddChunk_sound [3,857,13,3,5693,5,3,31,22901,3,5,17,3,23,1327,3,266417,7,3,29,5,3,659221,2377,3,5,101,3,11,69073,3,7,8179,3,71,5,3,127,7,3,5,13,3,59] 49639993269525 rfl)
      (checkOddChunk_sound [173,3,736993,73,3,19,5,3,7,120349,3,5,433,3,53,7,3,11,17,3,2731,5,3,13,19,3,5,17851,3,7,2083,3,37,29,3,17,5,3,23,11,3,5,4215517,3,647] 49639993269613 rfl))))

private lemma g120 : Span 120 120 :=
  pair 120 p111113196467011 p111113196467731 rfl rfl rfl rfl
    (odd_range_append (cur := 111113196467013) (a := 179) (b := 180)
      (odd_range_append (cur := 111113196467013) (a := 89) (b := 90)
      (odd_range_append (cur := 111113196467013) (a := 44) (b := 45)
      (checkOddChunk_sound [3,5,71,3,7,37717,3,241,93683,3,131,5,3,13,349,3,5,419,3,41,11,3,1471,109,3,7,5,3,19,32441,3,5,7,3,23,2417,3,883,17,3,73,5,3,31] 111113196467013 rfl)
      (checkOddChunk_sound [83,3,5,19,3,191,167,3,13,7,3,17,5,3,617,43,3,5,293,3,11,13,3,7,37,3,431,5,3,71,7,3,5,411013,3,6728009,23,3,173,29,3,19,5,3,7] 111113196467101 rfl))
      (odd_range_append (cur := 111113196467191) (a := 45) (b := 45)
      (checkOddChunk_sound [17,3,5,641633,3,1753,7,3,11,677,3,1708951,5,3,23,13,3,5,79,3,7,56873,3,29,73,3,29327,5,3,211,11,3,5,337,3,9181,149,3,83,593,3,7,5,3,53] 111113196467191 rfl)
      (checkOddChunk_sound [1597,3,5,7,3,353,17,3,19,13,3,43,5,3,97,23,3,5,11,3,1667,103,3,17,7,3,1553,5,3,11,67,3,5,31,3,13,29,3,7,3001,3,983,5,3,2411] 111113196467281 rfl)))
      (odd_range_append (cur := 111113196467371) (a := 90) (b := 90)
      (odd_range_append (cur := 111113196467371) (a := 45) (b := 45)
      (checkOddChunk_sound [7,3,5,13,3,24103,11,3,439,43,3,101,5,3,7,61,3,5,199,3,19,7,3,49939,2551,3,59,5,3,13,1112779,3,5,104161,3,7,71,3,167,11,3,223,5,3,2699] 111113196467371 rfl)
      (checkOddChunk_sound [41,3,5,107,3,11,89,3,4261,2224283,3,7,5,3,193,53,3,5,7,3,11903,97,3,13,241,3,818453,5,3,37,911,3,5,29,3,17,13,3,11,7,3,41,5,3,995669] 111113196467461 rfl))
      (odd_range_append (cur := 111113196467551) (a := 45) (b := 45)
      (checkOddChunk_sound [10613,3,5,131,3,43,19,3,7,8670239,3,613,5,3,151,7,3,5,23,3,113,37,3,53,17,3,11,5,3,7,13,3,5,181,3,556789,7,3,47,743,3,17,5,3,19] 111113196467551 rfl)
      (checkOddChunk_sound [10303,3,5,11,3,7,288583,3,31,59,3,13,5,3,11,211,3,5,19,3,107,4421,3,163,13,3,7,5,3,91813,17,3,5,7,3,2801,11,3,27941,31,3,293,5,3,1194343] 111113196467641 rfl))))

private lemma g121 : Span 121 121 :=
  pair 121 p156100489308167 p156100489308893 rfl rfl rfl rfl
    (odd_range_append (cur := 156100489308169) (a := 181) (b := 181)
      (odd_range_append (cur := 156100489308169) (a := 90) (b := 91)
      (odd_range_append (cur := 156100489308169) (a := 45) (b := 45)
      (checkOddChunk_sound [7,3,8312119,5,3,13,11,3,5,17,3,101,19,3,7,692297,3,11,5,3,27763,7,3,5,206183,3,17,29,3,20369,61,3,877,5,3,7,1481,3,5,11,3,811,7,3,13] 156100489308169 rfl)
      (checkOddChunk_sound [67,3,619,5,3,11,1447,3,5,3347,3,7,13,3,227,17,3,2927,5,3,23,73,3,5,19,3,2393,11,3,31,768931,3,7,5,3,43,239,3,5,7,3,503,263,3,103] 156100489308259 rfl))
      (odd_range_append (cur := 156100489308349) (a := 45) (b := 46)
      (checkOddChunk_sound [109063,3,37,5,3,2411,13,3,5,47,3,260753,71,3,4527521,7,3,19,5,3,24023,17,3,5,29,3,11,593,3,7,241,3,13,5,3,32839,7,3,5,37,3,194371,6473,3,23] 156100489308349 rfl)
      (checkOddChunk_sound [13,3,41,5,3,7,732653,3,5,1657,3,47,7,3,11,166783,3,61,5,3,118429,257,3,5,163,3,7,17,3,19,983,3,31,5,3,4583,11,3,5,13,3,139,115879,3,17,23] 156100489308439 rfl)))
      (odd_range_append (cur := 156100489308531) (a := 90) (b := 91)
      (odd_range_append (cur := 156100489308531) (a := 45) (b := 45)
      (checkOddChunk_sound [3,7,5,3,1912283,151,3,5,7,3,809917,103,3,127,60601,3,2383,5,3,13,29,3,5,11,3,3340747,1453,3,43,7,3,73,5,3,11,401,3,5,41,3,19,7351783,3,7,499] 156100489308531 rfl)
      (checkOddChunk_sound [3,157,5,3,17,7,3,5,1061,3,5921791,11,3,13,19,3,461,5,3,7,67,3,5,23,3,53,7,3,823,283,3,827,5,3,31,2055089,3,5,17,3,7,479,3,281,11] 156100489308621 rfl))
      (odd_range_append (cur := 156100489308711) (a := 45) (b := 46)
      (checkOddChunk_sound [3,23,5,3,114577,1213,3,5,14627,3,11,30391,3,21589,73,3,7,5,3,57587,13,3,5,7,3,42379,19,3,137,89,3,521,5,3,2687,2203,3,5,149,3,197,6709,3,11,7] 156100489308711 rfl)
      (checkOddChunk_sound [3,13,5,3,79,127,3,5,22343,3,829,389,3,7,13,3,17,5,3,19,7,3,5,557,3,23,41,3,5005981,3259,3,11,5,3,7,37,3,5,19,3,13,7,3,22441,97,3] 156100489308801 rfl))))

private lemma g122 : Span 122 122 :=
  pair 122 p140085225001801 p140085225002533 rfl rfl rfl rfl
    (odd_range_append (cur := 140085225001803) (a := 182) (b := 183)
      (odd_range_append (cur := 140085225001803) (a := 91) (b := 91)
      (odd_range_append (cur := 140085225001803) (a := 45) (b := 46)
      (checkOddChunk_sound [3,5,37,3,9679,7,3,19,103,3,23,5,3,2531,2501507,3,5,127,3,7,11,3,461,47,3,67,5,3,557,73,3,5,17,3,281,3373,3,31,328849,3,7,5,3,250919,13] 140085225001803 rfl)
      (checkOddChunk_sound [3,5,7,3,17,179,3,383,11,3,938843,5,3,199,11813,3,5,3659,3,11,79,3,397,7,3,13,5,3,661,53,3,5,1015871,3,23,44179,3,7,13,3,61,5,3,419,7,3] 140085225001893 rfl))
      (odd_range_append (cur := 140085225001985) (a := 45) (b := 46)
      (checkOddChunk_sound [5,67,3,563,107,3,11,2844481,3,17,5,3,7,487,3,5,2141,3,13,7,3,457,37,3,683,5,3,1451,11,3,5,13,3,7,23,3,53,29,3,11,5,3,353,17,3] 140085225001985 rfl)
      (checkOddChunk_sound [5,97,3,1069,19,3,59,41,3,7,5,3,13,22787,3,5,7,3,641,727,3,29,183499,3,319817,5,3,11,47,3,5,4561,3,108827,1723,3,36097,7,3,73,5,3,19,8224877,3,5] 140085225002075 rfl)))
      (odd_range_append (cur := 140085225002167) (a := 91) (b := 92)
      (odd_range_append (cur := 140085225002167) (a := 45) (b := 46)
      (checkOddChunk_sound [479,3,41,11,3,7,5569,3,1429,5,3,71,7,3,5,19,3,1279,13,3,17,3257,3,447907,5,3,7,26209,3,5,433151,3,103,7,3,23,11,3,11187503,5,3,31,37,3,5] 140085225002167 rfl)
      (checkOddChunk_sound [1733,3,7,139,3,1126703,53,3,19,5,3,990397,13,3,5,193,3,29,1049,3,2548879,73,3,7,5,3,17,19,3,5,7,3,863,59,3,11,23,3,13,5,3,61,43,3,5,83] 140085225002257 rfl))
      (odd_range_append (cur := 140085225002349) (a := 46) (b := 46)
      (checkOddChunk_sound [3,4468159,233,3,151153,7,3,3691,5,3,16987,11,3,5,17,3,157,167,3,7,67,3,11,5,3,37,7,3,5,29,3,13,47,3,41,3297841,3,401,5,3,7,167087,3,5,11,3] 140085225002349 rfl)
      (checkOddChunk_sound [59,7,3,561907,569,3,677,5,3,11,61,3,5,23,3,7,37,3,112163,17,3,918959,5,3,13,197,3,5,31,3,19,11,3,47,631,3,7,5,3,201757,151,3,5,7,3,149] 140085225002441 rfl))))

private lemma g123 : Span 123 123 :=
  pair 123 p143282994823909 p143282994824647 rfl rfl rfl rfl
    (odd_range_append (cur := 143282994823911) (a := 184) (b := 184)
      (odd_range_append (cur := 143282994823911) (a := 92) (b := 92)
      (odd_range_append (cur := 143282994823911) (a := 46) (b := 46)
      (checkOddChunk_sound [3,7,5,3,137,23,3,5,7,3,53,431,3,109,491,3,13,5,3,73,61,3,5,2053,3,17,127,3,19,7,3,89,5,3,47,113,3,5,65647,3,11,88607,3,7,439,3] 143282994823911 rfl)
      (checkOddChunk_sound [3793,5,3,101,7,3,5,139,3,13,937,3,347,17,3,199,5,3,7,563,3,5,13,3,37,7,3,11,23,3,17,5,3,31,41,3,5,729493,3,7,659,3,1951,97,3,3637] 143282994824003 rfl))
      (odd_range_append (cur := 143282994824095) (a := 46) (b := 46)
      (checkOddChunk_sound [5,3,13,11,3,5,1531,3,745609,809,3,157,19,3,7,5,3,43093,17,3,5,7,3,223,53,3,43,2744099,3,41,5,3,29,2768041,3,5,11,3,503,2411,3,13,7,3,5867,5] 143282994824095 rfl)
      (checkOddChunk_sound [3,11,211,3,5,23,3,1213,13,3,7,193,3,5181133,5,3,1012447,7,3,5,71,3,5669,11,3,593,131,3,23,5,3,7,7883,3,5,661,3,47,7,3,17,163,3,37,5,3] 143282994824187 rfl)))
      (odd_range_append (cur := 143282994824279) (a := 92) (b := 92)
      (odd_range_append (cur := 143282994824279) (a := 46) (b := 46)
      (checkOddChunk_sound [1163,13,3,5,103,3,7,23021,3,3109,11,3,149,5,3,19,107,3,5,31,3,11,6701,3,692821,89,3,7,5,3,967,15511,3,5,7,3,3197461,233,3,173,13,3,100343,5,3,17] 143282994824279 rfl)
      (checkOddChunk_sound [241333,3,5,1181,3,23,317,3,11,7,3,3679999,5,3,41,6733,3,5,673,3,13,59,3,7,425281,3,19,5,3,83,7,3,5,13,3,31,132833,3,653,29,3,11,5,3,7,19] 143282994824371 rfl))
      (odd_range_append (cur := 143282994824463) (a := 46) (b := 46)
      (checkOddChunk_sound [3,5,137,3,17,7,3,97,167,3,7576873,5,3,13,43,3,5,11,3,7,31,3,29,15629,3,79,5,3,11,769,3,5,283,3,59,73,3,19,17,3,7,5,3,1117,7741,3] 143282994824463 rfl)
      (checkOddChunk_sound [5,7,3,61,11,3,13,37,3,17,5,3,230933,21377,3,5,67,3,109,13,3,181,7,3,1933,5,3,691,23,3,5,5471,3,81223,29,3,7,11,3,331,5,3,647,7,3,5] 143282994824555 rfl))))

private lemma g124 : Span 124 124 :=
  pair 124 p42610475373269 p42610475374013 rfl rfl rfl rfl
    (odd_range_append (cur := 42610475373271) (a := 185) (b := 186)
      (odd_range_append (cur := 42610475373271) (a := 92) (b := 93)
      (odd_range_append (cur := 42610475373271) (a := 46) (b := 46)
      (checkOddChunk_sound [13,3,5,7,3,151,6356377,3,97,79,3,43,5,3,71,11,3,5,17,3,23,37,3,41467,7,3,11,5,3,47,1021,3,5,157,3,17,19,3,7,13,3,181,5,3,557,7] 42610475373271 rfl)
      (checkOddChunk_sound [3,5,11,3,193,73,3,29,43,3,92051,5,3,7,337,3,5,491,3,13,7,3,118373,17,3,59,5,3,19,881,3,5,13,3,7,11,3,41,45757,3,17,5,3,23,119039,3] 42610475373363 rfl))
      (odd_range_append (cur := 42610475373455) (a := 46) (b := 47)
      (checkOddChunk_sound [5,19,3,37,5449,3,606527,16073,3,7,5,3,13,97,3,5,7,3,31,29,3,4967,11,3,37273,5,3,433,17,3,5,47,3,11,2609,3,67,7,3,19,5,3,53,23,3,5] 42610475373455 rfl)
      (checkOddChunk_sound [479,3,29,31,3,7,10501,3,107,5,3,2233901,7,3,5,419,3,4099,13,3,11,373,3,18979,5,3,7,41,3,5,173,3,47,7,3,3546883,34841,3,6911,5,3,205559,11,3,5,43,3] 42610475373547 rfl)))
      (odd_range_append (cur := 42610475373641) (a := 93) (b := 93)
      (odd_range_append (cur := 42610475373641) (a := 46) (b := 47)
      (checkOddChunk_sound [7,27653,3,17,59,3,11,5,3,571,13,3,5,29,3,109,191,3,31,23,3,7,5,3,101,192811,3,5,7,3,103,641,3,739,683,3,13,5,3,11,577,3,5,98807,3,2614193] 42610475373641 rfl)
      (checkOddChunk_sound [523,3,4615141,7,3,741827,5,3,17,53,3,5,37,3,19,11,3,7,24181,3,94483,5,3,6653,7,3,5,22153,3,13,83,3,61,19,3,179,5,3,7,73,3,5,13,3,3469577,7,3] 42610475373733 rfl))
      (odd_range_append (cur := 42610475373827) (a := 46) (b := 47)
      (checkOddChunk_sound [751,11,3,8821,5,3,157393,29,3,5,41,3,7,283,3,53,149,3,23,5,3,13,13229,3,5,367,3,1229,167,3,163,109,3,7,5,3,29,1449509,3,5,7,3,131,19,3,11] 42610475373827 rfl)
      (checkOddChunk_sound [17,3,863,5,3,41,27809,3,5,443,3,137,829,3,13,7,3,17,5,3,83,11,3,5,2817481,3,113,13,3,7,37,3,11,5,3,19,7,3,5,857,3,23,59,3,7027,71,3] 42610475373919 rfl))))

private lemma g125 : Span 125 125 :=
  pair 125 p145508250945419 p145508250946169 rfl rfl rfl rfl
    (odd_range_append (cur := 145508250945421) (a := 187) (b := 187)
      (odd_range_append (cur := 145508250945421) (a := 93) (b := 94)
      (odd_range_append (cur := 145508250945421) (a := 46) (b := 47)
      (checkOddChunk_sound [7,3,5,131,3,11,3833,3,31,44851,3,251,5,3,7,19,3,5,41,3,883,7,3,503,181,3,13,5,3,5861,143569,3,5,271,3,7,487,3,11,13,3,89,5,3,23,1289] 145508250945421 rfl)
      (checkOddChunk_sound [3,5,29,3,109,10211,3,19,431833,3,7,5,3,41,11,3,5,7,3,13,211,3,37,73,3,11,5,3,388109,107,3,5,13,3,5869,3024689,3,223,7,3,331,5,3,8227007,17,3,5] 145508250945513 rfl))
      (odd_range_append (cur := 145508250945607) (a := 47) (b := 47)
      (checkOddChunk_sound [11,3,53,25343,3,7,2593,3,31,5,3,11,7,3,5,101,3,19,241,3,23,4433729,3,619,5,3,7,269,3,5,199,3,79,7,3,4493407,19,3,17959,5,3,47,29,3,5,4549,3] 145508250945607 rfl)
      (checkOddChunk_sound [7,17,3,13,5743,3,43,5,3,1072429,71,3,5,59,3,572419,13,3,17,11,3,7,5,3,29,383,3,5,7,3,11,67,3,163,443,3,577,5,3,37,467,3,5,10163,3,8487313,19] 145508250945701 rfl)))
      (odd_range_append (cur := 145508250945795) (a := 93) (b := 94)
      (odd_range_append (cur := 145508250945795) (a := 46) (b := 47)
      (checkOddChunk_sound [3,167,7,3,263,5,3,31,13,3,5,563,3,397,53,3,7,79,3,9391,5,3,17,7,3,5,61717,3,73,37,3,83,89,3,13,5,3,7,11,3,5,23,3,26339,7,3] 145508250945795 rfl)
      (checkOddChunk_sound [277,13,3,11,5,3,179,4671479,3,5,17,3,7,2389,3,821,601,3,23,5,3,53,14177,3,5,11,3,13,281,3,1217,41,3,7,5,3,11,173,3,5,7,3,43,5479,3,347,5281] 145508250945887 rfl))
      (odd_range_append (cur := 145508250945981) (a := 47) (b := 47)
      (checkOddChunk_sound [3,19,5,3,61,491783,3,5,73,3,37,11,3,311,7,3,260809,5,3,13,19,3,5,463,3,41,223,3,7,29,3,17,5,3,2347,7,3,5,31,3,23,2069,3,233,11,3,1381] 145508250945981 rfl)
      (checkOddChunk_sound [5,3,7,59,3,5,3037,3,11,7,3,13,23369,3,7993,5,3,1489,17,3,5,14633,3,7,13,3,2011,461,3,4337,5,3,2957,53,3,5,71,3,2939,23,3,11,47,3,7,5,3] 145508250946075 rfl))))

private lemma g126 : Span 126 126 :=
  pair 126 p70099348325843 p70099348326599 rfl rfl rfl rfl
    (odd_range_append (cur := 70099348325845) (a := 188) (b := 189)
      (odd_range_append (cur := 70099348325845) (a := 94) (b := 94)
      (odd_range_append (cur := 70099348325845) (a := 47) (b := 47)
      (checkOddChunk_sound [5,3,19,13,3,5,97,3,43,71,3,7,4363,3,89,5,3,67,7,3,5,19,3,31513,337031,3,11,5732627,3,13,5,3,7,41,3,5,103,3,347,7,3,79,13,3,373,5,3] 70099348325845 rfl)
      (checkOddChunk_sound [29,11,3,5,31,3,7,73,3,349,47,3,11,5,3,23,37,3,5,439,3,13,17,3,106367,2897107,3,7,5,3,646453,19,3,5,7,3,199,67,3,17,14983,3,101,5,3,11,1180303] 70099348325939 rfl))
      (odd_range_append (cur := 70099348326033) (a := 47) (b := 47)
      (checkOddChunk_sound [3,5,3817193,3,59,149,3,53,7,3,47,5,3,13,23,3,5,56533,3,31,11,3,7,139,3,641,5,3,15061,7,3,5,2269769,3,137,1181,3,23,81563,3,29,5,3,7,158959,3,5] 70099348326033 rfl)
      (checkOddChunk_sound [5581,3,95461,7,3,13,11,3,2221,5,3,29027,61,3,5,41,3,7,13,3,65761,127,3,397,5,3,2909,4079,3,5,17,3,19,37,3,389,23,3,7,5,3,43789,197,3,5,7,3] 70099348326127 rfl)))
      (odd_range_append (cur := 70099348326221) (a := 94) (b := 95)
      (odd_range_append (cur := 70099348326221) (a := 47) (b := 47)
      (checkOddChunk_sound [17,37339,3,11,19,3,1999,5,3,41,13,3,5,7573,3,3313,8263,3,31,7,3,223,5,3,739,11,3,5,59,3,67,257,3,7,17,3,11,5,3,1613,7,3,5,431,3,64279,15017] 70099348326221 rfl)
      (checkOddChunk_sound [3,1509523,13,3,17,5,3,7,582767,3,5,11,3,37,7,3,173,3347,3,132257,5,3,11,211,3,5,1787,3,7,6959,3,43,131,3,23,5,3,8169157,17,3,5,13,3,79,11,3,89] 70099348326315 rfl))
      (odd_range_append (cur := 70099348326409) (a := 47) (b := 48)
      (checkOddChunk_sound [199,3,7,5,3,19,3251,3,5,7,3,71,743,3,4733,97,3,31,5,3,13,136607,3,5,19,3,29,43,3,251,7,3,191,5,3,279619,2379431,3,5,95549,3,11,17,3,7,20743,3] 70099348326409 rfl)
      (checkOddChunk_sound [709,5,3,269,7,3,5,61,3,23,47,3,13,839,3,19,5,3,7,761,3,5,3359,3,52121,7,3,11,79,3,37,5,3,3547,19,3,5,29,3,7,1367,3,1761847,6079,3,601,5,3] 70099348326503 rfl))))

private lemma g127 : Span 127 127 :=
  pair 127 p144895907074481 p144895907075243 rfl rfl rfl rfl
    (odd_range_append (cur := 144895907074483) (a := 190) (b := 190)
      (odd_range_append (cur := 144895907074483) (a := 95) (b := 95)
      (odd_range_append (cur := 144895907074483) (a := 47) (b := 48)
      (checkOddChunk_sound [479,3,105817,59,3,174347,5,3,7,11,3,5,761,3,3001,7,3,19,130729,3,11,5,3,13,17,3,5,23,3,7,5059,3,61,26557,3,79,5,3,107,7237,3,5,11,3,977,1549,3] 144895907074483 rfl)
      (checkOddChunk_sound [3253,53,3,7,5,3,11,29,3,5,7,3,113,2719,3,13,163,3,1451,5,3,109,179,3,5,914467,3,19,11,3,127,7,3,5813,5,3,29,97,3,5,191,3,17189,239,3,7,19,3] 144895907074577 rfl))
      (odd_range_append (cur := 144895907074673) (a := 47) (b := 48)
      (checkOddChunk_sound [61751,5,3,2850629,7,3,5,67169,3,83,43,3,41,11,3,436531,5,3,7,13,3,5,726043,3,11,7,3,7711667,24851,3,1361,5,3,281,11887,3,5,20809,3,7,35111,3,7481,11846971,3,13,5] 144895907074673 rfl)
      (checkOddChunk_sound [3,17,31,3,5,599,3,1873,19,3,11,13,3,7,5,3,9769,103,3,5,7,3,349,23,3,157933,71,3,29,5,3,37,11,3,5,17,3,13,59,3,337,7,3,11,5,3,19,41] 144895907074767 rfl)))
      (odd_range_append (cur := 144895907074863) (a := 95) (b := 95)
      (odd_range_append (cur := 144895907074863) (a := 47) (b := 48)
      (checkOddChunk_sound [3,5,13,3,17,827,3,7,139,3,157,5,3,809,7,3,5,11,3,36007,37,3,137,8322533,3,61,5,3,7,2861,3,5,491,3,9137,7,3,619,17,3,41,5,3,271,23,3,5] 144895907074863 rfl)
      (checkOddChunk_sound [31,3,7,11,3,1091,149,3,17,5,3,179,211,3,5,107,3,89,151,3,13,79229,3,7,5,3,15193,19,3,5,7,3,401,13,3,79,11,3,110917,5,3,97,17,3,5,572041,3,11] 144895907074957 rfl))
      (odd_range_append (cur := 144895907075053) (a := 47) (b := 48)
      (checkOddChunk_sound [113,3,1531,7,3,25693,5,3,5179,317,3,5,8371739,3,31,181,3,7,23,3,4397,5,3,1103,7,3,5,41,3,67,29,3,11,35837,3,43,5,3,7,149563,3,5,1009,3,239,7,3] 144895907075053 rfl)
      (checkOddChunk_sound [503,10601,3,13,5,3,47,11,3,5,487603,3,7,7582649,3,17,13,3,11,5,3,41,1493,3,5,59,3,19,277,3,2089,43,3,7,5,3,1453,1388287,3,5,7,3,13,97,3,4129,19,3] 144895907075147 rfl))))

private lemma g128 : Span 128 128 :=
  pair 128 p423683030575549 p423683030576317 rfl rfl rfl rfl
    (odd_range_append (cur := 423683030575551) (a := 191) (b := 192)
      (odd_range_append (cur := 423683030575551) (a := 95) (b := 96)
      (odd_range_append (cur := 423683030575551) (a := 47) (b := 48)
      (checkOddChunk_sound [3,7,5,3,17,167,3,5,7,3,13,19946579,3,97187,23,3,37,5,3,132499,302171,3,5,13,3,139,947,3,11,7,3,631,5,3,19,449,3,5,17,3,43,47,3,7,2633,3,196549] 423683030575551 rfl)
      (checkOddChunk_sound [5,3,13,7,3,5,19,3,17,557,3,29,31,3,11,5,3,7,15061,3,5,173,3,15795473,7,3,10321,109,3,887,5,3,6833,113969,3,5,11,3,7,845951,3,13,17,3,19,5,3,11] 423683030575645 rfl))
      (odd_range_append (cur := 423683030575741) (a := 48) (b := 48)
      (checkOddChunk_sound [6501637,3,5,41,3,917513,13,3,135367,137029,3,7,5,3,4523,19,3,5,7,3,1619,11,3,228023,5774017,3,31,5,3,3967,457,3,5,191,3,15557183,3457,3,683,7,3,7699,5,3,41,13,3,5] 423683030575741 rfl)
      (checkOddChunk_sound [79,3,29,61,3,7,11,3,3677,5,3,71,7,3,5,197,3,11,163,3,113,37,3,13,5,3,7,10709,3,5,211,3,23,7,3,61381,13,3,89,5,3,241,73,3,5,5981,3,7] 423683030575837 rfl)))
      (odd_range_append (cur := 423683030575933) (a := 96) (b := 96)
      (odd_range_append (cur := 423683030575933) (a := 48) (b := 48)
      (checkOddChunk_sound [17,3,11,229981,3,67,5,3,1399,101,3,5,29,3,13,125423,3,17,499,3,7,5,3,31,11,3,5,7,3,543971,23,3,1153,19,3,11,5,3,47,83,3,5,1279,3,83983,439,3,37] 423683030575933 rfl)
      (checkOddChunk_sound [7,3,173,5,3,13,31,3,5,11,3,1069,2240669,3,7,227,3,103,5,3,11,7,3,5,67,3,131,7229,3,61,331,3,977,5,3,7,37,3,5,117329,3,147853,7,3,13,78779,3,3500477] 423683030576029 rfl))
      (odd_range_append (cur := 423683030576125) (a := 48) (b := 48)
      (checkOddChunk_sound [5,3,582433,23,3,5,17,3,7,13,3,43,53,3,79,5,3,1769909,4243,3,5,223,3,17,239,3,23,11,3,7,5,3,19,59779,3,5,7,3,11,2657,3,448187,59,3,73,5,3,1979] 423683030576125 rfl)
      (checkOddChunk_sound [13,3,5,19,3,333769,43,3,127,7,3,199,5,3,37,1217,3,5,161881,3,151,953,3,7,23,3,13,5,3,1429,7,3,5,155539,3,47,2837773,3,97,13,3,19,5,3,7,11,3,5] 423683030576221 rfl))))

private lemma g129 : Span 129 129 :=
  pair 129 p469789142849483 p469789142850257 rfl rfl rfl rfl
    (odd_range_append (cur := 469789142849485) (a := 193) (b := 193)
      (odd_range_append (cur := 469789142849485) (a := 96) (b := 97)
      (odd_range_append (cur := 469789142849485) (a := 48) (b := 48)
      (checkOddChunk_sound [5,3,37,73,3,5,41,3,30389,47,3,13,7,3,59,5,3,19,11,3,5,31,3,401,13,3,7,1294339,3,11,5,3,802661,7,3,5,19,3,9973,17,3,439,23,3,739,5,3,7] 469789142849485 rfl)
      (checkOddChunk_sound [211,3,5,11,3,121763,7,3,17,6379,3,137,5,3,11,13,3,5,257,3,7,41681,3,557,67,3,19,5,3,97,991883,3,5,389687,3,31,11,3,353,53,3,7,5,3,27739,19,3,5] 469789142849581 rfl))
      (odd_range_append (cur := 469789142849677) (a := 48) (b := 49)
      (checkOddChunk_sound [7,3,953,43,3,24469,13,3,5239987,5,3,17,1844747,3,5,23,3,37,31,3,20297,7,3,15629,5,3,29803,127,3,5,1741,3,11,41,3,7,59,3,23,5,3,293,7,3,5,13,3,569] 469789142849677 rfl)
      (checkOddChunk_sound [61,3,733,30497,3,73,5,3,7,1331921,3,5,521,3,17,7,3,11,53503,3,15101,5,3,13,223,3,5,5869,3,7,97,3,31,151,3,199,5,3,313,11,3,5,103,3,19,43591,3,59,17] 469789142849773 rfl)))
      (odd_range_append (cur := 469789142849871) (a := 96) (b := 97)
      (odd_range_append (cur := 469789142849871) (a := 48) (b := 48)
      (checkOddChunk_sound [3,7,5,3,47,9109,3,5,7,3,23,924523,3,13,19,3,17,5,3,10588397,4152289,3,5,11,3,691,13,3,89,7,3,37,5,3,11,43,3,5,201923,3,1087,137363,3,7,480553,3,1061,5] 469789142849871 rfl)
      (checkOddChunk_sound [3,17911,7,3,5,53,3,10305569,11,3,131,41,3,29,5,3,7,13,3,5,37,3,14356357,7,3,61,41911,3,31,5,3,23,67,3,5,63241,3,7,431,3,449,11,3,13,5,3,347,1225501] 469789142849967 rfl))
      (odd_range_append (cur := 469789142850063) (a := 48) (b := 49)
      (checkOddChunk_sound [3,5,47,3,11,17,3,956861,13,3,7,5,3,19,174457,3,5,7,3,29927,59,3,17,29,3,43,5,3,79,23,3,5,19,3,13,1657,3,11,7,3,83,5,3,4200587,137,3,5,13] 469789142850063 rfl)
      (checkOddChunk_sound [3,47,2137,3,7,397,3,41627,5,3,1873,7,3,5,6089,3,11974537,7949,3,1863049,43,3,11,5,3,7,3881,3,5,1063,3,59,7,3,241,37,3,1997,5,3,127,19,3,5,11,3,7,1933,3] 469789142850159 rfl))))

private lemma g130 : Span 130 130 :=
  pair 130 p471911699384963 p471911699385743 rfl rfl rfl rfl
    (odd_range_append (cur := 471911699384965) (a := 194) (b := 195)
      (odd_range_append (cur := 471911699384965) (a := 97) (b := 97)
      (odd_range_append (cur := 471911699384965) (a := 48) (b := 49)
      (checkOddChunk_sound [5,3,877,9397,3,5,4147147,3,661,11,3,31,47309,3,7,5,3,27827,199,3,5,7,3,19,37,3,29,106367,3,113,5,3,9923,434461,3,5,2731,3,569,83,3,47,7,3,107,5,3,67] 471911699384965 rfl)
      (checkOddChunk_sound [13,3,5,271853,3,11,499,3,7,79,3,311,5,3,73,7,3,5,41,3,6323,114859,3,2183789,61,3,13,5,3,7,157,3,5,149,3,59,7,3,11,13,3,2203,5,3,181,212791,3,5,3848447] 471911699385061 rfl))
      (odd_range_append (cur := 471911699385159) (a := 48) (b := 49)
      (checkOddChunk_sound [3,7,17,3,163,251533,3,31,5,3,41,11,3,5,23,3,13,67,3,17,55009,3,7,5,3,83,43,3,5,7,3,3329,71,3,277,259009,3,23,5,3,19,313,3,5,11,3,577331,10213799] 471911699385159 rfl)
      (checkOddChunk_sound [3,223637,7,3,13747933,5,3,11,829,3,5,19,3,86353,461,3,7,2473,3,3547,5,3,17,7,3,5,29,3,227,11,3,3600917,159233,3,2129819,5,3,7,89,3,5,151,3,449,7,3,13,14220197,3] 471911699385255 rfl)))
      (odd_range_append (cur := 471911699385353) (a := 97) (b := 98)
      (odd_range_append (cur := 471911699385353) (a := 48) (b := 49)
      (checkOddChunk_sound [19,5,3,31,7128749,3,5,17,3,7,13,3,2777,11,3,37,5,3,239,19,3,5,359,3,11,137,3,127,191,3,7,5,3,47869,31,3,5,7,3,53,1459,3,39703,10601,3,7129,5,3] 471911699385353 rfl)
      (checkOddChunk_sound [563,13,3,5,37,3,67,23,3,11,7,3,491,5,3,2321017,29,3,5,13337,3,11329,109,3,7,42709,3,13,5,3,23,7,3,5,47,3,59011,101,3,73,13,3,11,5,3,7,83,3,5] 471911699385449 rfl))
      (odd_range_append (cur := 471911699385547) (a := 49) (b := 49)
      (checkOddChunk_sound [1399,3,10622099,7,3,90511,54493,3,316777,5,3,1289,17,3,5,11,3,7,1361,3,347,41,3,997,5,3,11,23,3,5,13,3,47,131,3,739,19,3,7,5,3,283,1193,3,5,7,3,43,11] 471911699385547 rfl)
      (checkOddChunk_sound [3,23,71,3,1181,5,3,13,127,3,5,941,3,41,17,3,137,7,3,6827,5,3,263,13360511,3,5,8443,3,113,2381,3,7,11,3,29,5,3,61,7,3,5,43,3,11,19,3,13,23,3] 471911699385645 rfl))))

private lemma g131 : Span 131 131 :=
  pair 131 p554544106989673 p554544106990459 rfl rfl rfl rfl
    (odd_range_append (cur := 554544106989675) (a := 196) (b := 196)
      (odd_range_append (cur := 554544106989675) (a := 98) (b := 98)
      (odd_range_append (cur := 554544106989675) (a := 49) (b := 49)
      (checkOddChunk_sound [3,7,29,3,151,5,3,10909,7,3,5,11,3,9507287,31,3,1499,420263,3,19,5,3,7,6871,3,5,17,3,5881,7,3,29,337,3,13,5,3,2609,19,3,5,8981437,3,7,11,3,37,13,3] 554544106989675 rfl)
      (checkOddChunk_sound [1489,5,3,1601,41,3,5,243917,3,870823,113,3,1187,47,3,7,5,3,23,263,3,5,7,3,13,89,3,19,11,3,11423,5,3,863,37,3,5,13,3,11,29,3,3911,7,3,17,5,3,71] 554544106989773 rfl))
      (odd_range_append (cur := 554544106989871) (a := 49) (b := 49)
      (checkOddChunk_sound [101,3,5,9337,3,14407,167,3,7,31,3,47,5,3,13,7,3,5,491,3,29,928307,3,11,257,3,43,5,3,7,17,3,5,1433353,3,19,7,3,23,602201,3,53,5,3,127,11,3,5,5309] 554544106989871 rfl)
      (checkOddChunk_sound [3,7,59,3,13,19,3,11,5,3,37,131,3,5,1987,3,89,13,3,5527,43,3,7,5,3,113,419,3,5,7,3,244303,17,3,643,23,3,977,5,3,11,43051,3,5,61,3,15859741,37,3] 554544106989969 rfl)))
      (odd_range_append (cur := 554544106990067) (a := 98) (b := 98)
      (odd_range_append (cur := 554544106990067) (a := 49) (b := 49)
      (checkOddChunk_sound [17,7,3,101,5,3,5347,13,3,5,13093,3,59,11,3,7,17077,3,97,5,3,41,7,3,5,313,3,3463,17767307,3,163,317,3,13,5,3,7,4441,3,5,173,3,277,7,3,67,11,3,6833] 554544106990067 rfl)
      (checkOddChunk_sound [5,3,17,739,3,5,23,3,7,5425909,3,33413,397,3,34939,5,3,31,29,3,5,19,3,13,127,3,167,1423,3,7,5,3,199,1096451,3,5,7,3,1033,757,3,11,19577,3,131,5,3,29,31] 554544106990165 rfl))
      (odd_range_append (cur := 554544106990263) (a := 49) (b := 49)
      (checkOddChunk_sound [3,5,43,3,17,41,3,10489627,7,3,19,5,3,13,11,3,5,97,3,61,3804629,3,7,9151,3,11,5,3,107,7,3,5,59,3,1195669,137,3,263,17,3,3863,5,3,7,401,3,5,11,3] 554544106990263 rfl)
      (checkOddChunk_sound [23,7,3,13,139,3,17,5,3,11,18981107,3,5,83,3,7,13,3,19,2591,3,5507,5,3,463,73,3,5,103,3,283,11,3,4049,433,3,7,5,3,43,17,3,5,7,3,146807,23,3,47] 554544106990361 rfl))))

private lemma g132 : Span 132 132 :=
  pair 132 p244668132223727 p244668132224519 rfl rfl rfl rfl
    (odd_range_append (cur := 244668132223729) (a := 197) (b := 198)
      (odd_range_append (cur := 244668132223729) (a := 98) (b := 99)
      (odd_range_append (cur := 244668132223729) (a := 49) (b := 49)
      (checkOddChunk_sound [5852939,3,13229,5,3,7,19,3,5,2017,3,239,7,3,11,83,3,29,5,3,173,7187,3,5,5449,3,7,619,3,53,109,3,73,5,3,151,11,3,5,2113,3,347,17,3,19,241,3,7,5] 244668132223729 rfl)
      (checkOddChunk_sound [3,2920279,23,3,5,7,3,4757339,3917,3,17,2237,3,13,5,3,8623,79,3,5,11,3,6319897,140677,3,23,7,3,89,5,3,11,9791,3,5,61,3,261251,14149,3,7,97,3,47869,5,3,439,7,3] 244668132223827 rfl))
      (odd_range_append (cur := 244668132223925) (a := 49) (b := 50)
      (checkOddChunk_sound [5,967,3,13,11,3,29,59,3,1333597,5,3,7,31,3,5,13,3,293,7,3,460039,19,3,400963,5,3,2345807,2396333,3,5,379,3,7,101,3,6942721,11,3,317,5,3,13,113,3,5,17,3,11] 244668132223925 rfl)
      (checkOddChunk_sound [3739,3,37,69491,3,7,5,3,47,67,3,5,7,3,17,29,3,59,41,3,3329,5,3,23831,103,3,5,8255509,3,1427617,19,3,11,7,3,43,5,3,6143,37,3,5,23,3,29,13,3,7,17,3] 244668132224023 rfl)))
      (odd_range_append (cur := 244668132224123) (a := 99) (b := 99)
      (odd_range_append (cur := 244668132224123) (a := 49) (b := 50)
      (checkOddChunk_sound [131,5,3,269,7,3,5,31,3,41,643,3,2689,911,3,11,5,3,7,209299,3,5,563,3,199,7,3,79,43,3,137,5,3,19181,13,3,5,11,3,7,503,3,157,101603,3,7993,5,3,11] 244668132224123 rfl)
      (checkOddChunk_sound [17,3,5,29,3,73,5544653,3,113,89,3,7,5,3,37,15256823,3,5,7,3,31,11,3,10429,13,3,19,5,3,5779,5653,3,5,757,3,23,59,3,97,7,3,1399,5,3,67,19,3,5,53,3] 244668132224221 rfl))
      (odd_range_append (cur := 244668132224321) (a := 49) (b := 50)
      (checkOddChunk_sound [13,17,3,7,11,3,318467,5,3,1669,7,3,5,13,3,11,335173,3,17,71,3,263,5,3,7,26497,3,5,73,3,1709,7,3,19,197,3,2579,5,3,13,29,3,5,251,3,7,7021321,3,11] 244668132224321 rfl)
      (checkOddChunk_sound [181,3,53,5,3,23,9109,3,5,43,3,26251,67,3,31,17929,3,7,5,3,17,11,3,5,7,3,37,547639,3,13,127,3,11,5,3,211,97,3,5,4111,3,19,13,3,61,7,3,313,5,3] 244668132224419 rfl))))

private lemma g133 : Span 133 133 :=
  pair 133 p309715100117419 p309715100118217 rfl rfl rfl rfl
    (odd_range_append (cur := 309715100117421) (a := 199) (b := 199)
      (odd_range_append (cur := 309715100117421) (a := 99) (b := 100)
      (odd_range_append (cur := 309715100117421) (a := 49) (b := 50)
      (checkOddChunk_sound [3,7,5,3,1033189,43,3,5,7,3,337,167,3,149,13,3,41,5,3,17,37,3,5,11,3,6397,23,3,73,7,3,379,5,3,11,26833,3,5,3100301,3,13,10243,3,7,1049,3,19,5,3] 309715100117421 rfl)
      (checkOddChunk_sound [23,7,3,5,13,3,3881,11,3,30509,3122863,3,3821,5,3,7,19,3,5,45767,3,17,7,3,135617,1583,3,29,5,3,13,4583,3,5,229,3,7,113,3,67,11,3,31,5,3,37,23,3,5,41] 309715100117519 rfl))
      (odd_range_append (cur := 309715100117619) (a := 50) (b := 50)
      (checkOddChunk_sound [3,11,73,3,19,17,3,7,5,3,83,10729,3,5,7,3,1811,1693,3,13,40933,3,17,5,3,47,579773,3,5,1873,3,733,13,3,11,7,3,227,5,3,41,61,3,5,353,3,482179,151,3,7] 309715100117619 rfl)
      (checkOddChunk_sound [135101,3,6079,5,3,12681217,7,3,5,419,3,19,5246713,3,29,23,3,11,5,3,7,13,3,5,2531,3,71,7,3,167,19,3,2801,5,3,31,102301,3,5,11,3,7,359,3,59,6173,3,13,5,3] 309715100117719 rfl)))
      (odd_range_append (cur := 309715100117819) (a := 99) (b := 100)
      (odd_range_append (cur := 309715100117819) (a := 49) (b := 50)
      (checkOddChunk_sound [11,9234041,3,5,107,3,37,17,3,127,13,3,7,5,3,109,31,3,5,7,3,43,11,3,17,491,3,103,5,3,173,97,3,5,23,3,13,19,3,24953,7,3,13397,5,3,8761,2937283,3,5] 309715100117819 rfl)
      (checkOddChunk_sound [13,3,29,263,3,7,11,3,23,5,3,4349,7,3,5,43,3,11,53,3,50329,1940683,3,181,5,3,7,83,3,5,1259,3,569,7,3,495797,79,3,349,5,3,67,15901,3,5,19,3,7,1494137,3] 309715100117917 rfl))
      (odd_range_append (cur := 309715100118017) (a := 50) (b := 50)
      (checkOddChunk_sound [11,17327,3,170189,5,3,34267,53353,3,5,17,3,107,59,3,13,1187,3,7,5,3,53,11,3,5,7,3,17,13,3,193,103,3,11,5,3,1697,127,3,5,28571,3,577,4177,3,12511,7,3,60917,5] 309715100118017 rfl)
      (checkOddChunk_sound [3,43,19,3,5,11,3,3297509,67,3,7,17,3,86587,5,3,11,7,3,5,172427,3,31,23,3,11489,9257,3,17,5,3,7,22937,3,5,653,3,41,7,3,19,6483839,3,13,5,3,23,29,3,5] 309715100118117 rfl))))

private lemma g134 : Span 134 134 :=
  pair 134 p90874329411493 p90874329412297 rfl rfl rfl rfl
    (odd_range_append (cur := 90874329411495) (a := 200) (b := 201)
      (odd_range_append (cur := 90874329411495) (a := 100) (b := 100)
      (odd_range_append (cur := 90874329411495) (a := 50) (b := 50)
      (checkOddChunk_sound [3,41,1009,3,11,5,3,7,173,3,5,211,3,17,7,3,31,150239,3,67,5,3,24071,13,3,5,11,3,7,37,3,1531,157,3,463,5,3,11,769,3,5,829,3,89,252409,3,109,17,3,7] 90874329411495 rfl)
      (checkOddChunk_sound [5,3,25171,2729,3,5,7,3,131,11,3,6135523,13,3,17,5,3,5099,5939,3,5,97,3,859,8174783,3,53,7,3,55411,5,3,101,19,3,5,47,3,13,269,3,7,11,3,23561,5,3,71,7,3] 90874329411595 rfl))
      (odd_range_append (cur := 90874329411695) (a := 50) (b := 50)
      (checkOddChunk_sound [5,13,3,11,1543,3,23,29,3,31,5,3,7,43,3,5,1821191,3,1153,7,3,19,2131,3,41,5,3,13,5867,3,5,181,3,7,23063,3,11,7191403,3,757,5,3,128983,2707,3,5,107,3,1567,17] 90874329411695 rfl)
      (checkOddChunk_sound [3,179,23,3,7,5,3,797,11,3,5,7,3,383,137,3,13,1931,3,11,5,3,2609657,3299,3,5,439,3,19,13,3,173,7,3,653,5,3,397,197,3,5,11,3,79,29,3,7,19,3,43] 90874329411795 rfl)))
      (odd_range_append (cur := 90874329411895) (a := 100) (b := 101)
      (odd_range_append (cur := 90874329411895) (a := 50) (b := 50)
      (checkOddChunk_sound [5,3,11,7,3,5,41,3,233,251,3,5557,1019,3,37,5,3,7,13,3,5,23,3,29,7,3,1091,47,3,73,5,3,4066901,31,3,5,208129,3,7,71,3,139,43,3,13,5,3,41,5179,3] 90874329411895 rfl)
      (checkOddChunk_sound [5,17,3,107,19,3,144941,11,3,7,5,3,331,1451,3,5,7,3,11,347,3,8039,79,3,47,5,3,1393039,18289,3,5,29,3,13,101,3,13451,7,3,1291,5,3,19,149,3,5,13,3,431,34511] 90874329411995 rfl))
      (odd_range_append (cur := 90874329412095) (a := 50) (b := 51)
      (checkOddChunk_sound [3,7,17,3,421,5,3,1663,7,3,5,19,3,23,691,3,4001,433,3,17,5,3,7,11,3,5,31,3,43,7,3,19751,27043,3,11,5,3,1013827,1063,3,5,53,3,7,83,3,59,34649,3,19] 90874329412095 rfl)
      (checkOddChunk_sound [5,3,281,17,3,5,11,3,103,23,3,13,37,3,7,5,3,11,19,3,5,7,3,109,13,3,1327,7309,3,2001397,5,3,23,2719,3,5,6871,3,31,11,3,359,7,3,53,5,3,29,9187,3,5] 90874329412195 rfl))))

private lemma g135 : Span 135 135 :=
  pair 135 p518557948410967 p518557948411777 rfl rfl rfl rfl
    (odd_range_append (cur := 518557948410969) (a := 202) (b := 202)
      (odd_range_append (cur := 518557948410969) (a := 101) (b := 101)
      (odd_range_append (cur := 518557948410969) (a := 50) (b := 51)
      (checkOddChunk_sound [3,7,311,3,23,116269,3,13,5,3,13309,8842123,3,5,11,3,19,17,3,43,13,3,7,5,3,11,73,3,5,7,3,613,335719,3,17,19,3,8093,5,3,79,47,3,5,2099,3,13,11,3,7907] 518557948410969 rfl)
      (checkOddChunk_sound [7,3,421,5,3,7859039,101,3,5,13,3,1481,43,3,7,151,3,1087,5,3,89101,7,3,5,1103,3,281,71,3,149,11,3,61,5,3,7,3527,3,5,113,3,11,7,3,1954177,4131031,3,199,5,3,31] 518557948411069 rfl))
      (odd_range_append (cur := 518557948411171) (a := 50) (b := 51)
      (checkOddChunk_sound [97,3,5,41,3,7,739,3,29,92251,3,37,5,3,10889,3079,3,5,17,3,307,152381,3,11,1558813,3,7,5,3,19,31,3,5,7,3,17,13,3,10103,417293,3,23,5,3,41,11,3,5,19,3] 518557948411171 rfl)
      (checkOddChunk_sound [83,389,3,103,7,3,11,5,3,2741,115849,3,5,59,3,229,29,3,7,17,3,73,5,3,3019,7,3,5,11,3,761,47,3,67,1777,3,17,5,3,7,43,3,5,31513,3,29,7,3,859,379,3] 518557948411271 rfl)))
      (odd_range_append (cur := 518557948411373) (a := 101) (b := 101)
      (odd_range_append (cur := 518557948411373) (a := 50) (b := 51)
      (checkOddChunk_sound [13,5,3,167,19,3,5,1877,3,7,11,3,691,13,3,24251,5,3,29327,17,3,5,31,3,347,41,3,47,3803,3,7,5,3,2749919,2521,3,5,7,3,13,593,3,19,11,3,337,5,3,317,67] 518557948411373 rfl)
      (checkOddChunk_sound [3,5,13,3,11,23,3,53,7,3,127,5,3,61,1051,3,5,185821,3,1384861,17,3,7,1307,3,43,5,3,13,7,3,5,6165251,3,31,227,3,11,71,3,89,5,3,7,137,3,5,3313,3,19,7] 518557948411473 rfl))
      (odd_range_append (cur := 518557948411575) (a := 50) (b := 51)
      (checkOddChunk_sound [3,383,6315371,3,452731,5,3,787,11,3,5,3511,3,7,31,3,13,19,3,11,5,3,857,23,3,5,12478483,3,2621,13,3,37,11783,3,7,5,3,17,29,3,5,7,3,7549,367,3,23,41,3,12272257] 518557948411575 rfl)
      (checkOddChunk_sound [5,3,11,79,3,5,101,3,71,71479,3,419,7,3,151,5,3,29,13,3,5,17,3,5779,11,3,7,277,3,7213,5,3,67,7,3,5,127,3,17,97,3,1255337,23,3,13,5,3,7,265757,3,5] 518557948411675 rfl))))

private lemma g136 : Span 136 136 :=
  pair 136 p632213931500513 p632213931501329 rfl rfl rfl rfl
    (odd_range_append (cur := 632213931500515) (a := 203) (b := 204)
      (odd_range_append (cur := 632213931500515) (a := 101) (b := 102)
      (odd_range_append (cur := 632213931500515) (a := 50) (b := 51)
      (checkOddChunk_sound [5,3,23,278459,3,5,310169,3,787,17,3,7559,241,3,7,5,3,179,107,3,5,7,3,97,2979239,3,13,11,3,37,5,3,41,19,3,5,227,3,11,13,3,24329,7,3,59,5,3,2129,23,3] 632213931500515 rfl)
      (checkOddChunk_sound [5,29,3,73,18120797,3,7,653,3,31,5,3,113,7,3,5,37,3,223229,18061,3,11,2549,3,75941,5,3,7,13,3,5,3529,3,21495329,7,3,389,419,3,7369,5,3,4651,11,3,5,61,3,7,15271,3] 632213931500615 rfl))
      (odd_range_append (cur := 632213931500717) (a := 51) (b := 51)
      (checkOddChunk_sound [131,433,3,11,5,3,673,67369,3,5,17,3,53,41,3,139,13,3,7,5,3,47,439,3,5,7,3,17,853,3,103,223,3,225157,5,3,11,29,3,5,9640517,3,13,587,3,233,7,3,10181,5,3] 632213931500717 rfl)
      (checkOddChunk_sound [31,83,3,5,13,3,4481,11,3,7,17,3,534019,5,3,29,7,3,5,67,3,90787,2439323,3,157,37,3,17,5,3,7,31,3,5,23,3,257,7,3,20123287,11,3,631,5,3,539863,5261,3,5,3312679,3] 632213931500819 rfl)))
      (odd_range_append (cur := 632213931500921) (a := 102) (b := 102)
      (odd_range_append (cur := 632213931500921) (a := 51) (b := 51)
      (checkOddChunk_sound [7,19,3,43,761,3,23,5,3,1915993,17,3,5,47,3,61,53,3,13,163,3,7,5,3,2543,9551,3,5,7,3,2141,13,3,11,41,3,36451,5,3,19,187963,3,5,617,3,583997,43,3,37,7,3] 632213931500921 rfl)
      (checkOddChunk_sound [29,5,3,641,11,3,5,19,3,47,17,3,7,197,3,11,5,3,53,7,3,5,31,3,23,61,3,17,4159,3,541271,5,3,7,37,3,5,11,3,677,7,3,85121,12007,3,13,5,3,11,289733,3] 632213931501023 rfl))
      (odd_range_append (cur := 632213931501125) (a := 51) (b := 51)
      (checkOddChunk_sound [5,1068713,3,7,109,3,269,13,3,97,5,3,101,19,3,5,331,3,1013,11,3,12571057,71,3,7,5,3,17,157,3,5,7,3,13,59,3,29,24169,3,2098673,5,3,23,27943,3,5,13,3,2678497,2034239,3] 632213931501125 rfl)
      (checkOddChunk_sound [19,7,3,4463,5,3,37,131,3,5,17,3,11,31,3,7,67,3,173053,5,3,13,7,3,5,9949,3,17,467,3,44383,929,3,457,5,3,7,23,3,5,149,3,59,7,3,11,83,3,47,5,3] 632213931501227 rfl))))

private lemma g137 : Span 137 137 :=
  pair 137 p799615339016671 p799615339017493 rfl rfl rfl rfl
    (odd_range_append (cur := 799615339016673) (a := 205) (b := 205)
      (odd_range_append (cur := 799615339016673) (a := 102) (b := 103)
      (odd_range_append (cur := 799615339016673) (a := 51) (b := 51)
      (checkOddChunk_sound [3,5,19,3,11,7,3,83,13,3,689581,5,3,17,938921,3,5,5387,3,7,113,3,222731,67,3,73,5,3,176129,6599,3,5,3251,3,13,29537,3,11,2508073,3,7,5,3,31,2546683,3,5,7,3,23,53] 799615339016673 rfl)
      (checkOddChunk_sound [3,2879,73259,3,61,5,3,1697,11,3,5,32027,3,17,59,3,743,7,3,11,5,3,13,31,3,5,211283,3,257,43,3,7,313,3,75079,5,3,2293,7,3,5,11,3,12671,23,3,19,17,3,41,5] 799615339016775 rfl))
      (odd_range_append (cur := 799615339016877) (a := 51) (b := 52)
      (checkOddChunk_sound [3,7,397,3,5,2999,3,19489,7,3,13,97,3,17,5,3,23,33601,3,5,197,3,7,11,3,79,983,3,103,5,3,113,181,3,5,6588391,3,10365491,3701,3,32353,1871,3,7,5,3,37,17,3,5,7] 799615339016877 rfl)
      (checkOddChunk_sound [3,19,14281,3,67,11,3,124193,5,3,167,13,3,5,31,3,11,1438253,3,47,7,3,3779,5,3,17903,17713,3,5,41,3,137,37,3,7,659,3,13,5,3,337,7,3,5,1583,3,15838357,17,3,11,13,3] 799615339016979 rfl)))
      (odd_range_append (cur := 799615339017083) (a := 102) (b := 103)
      (odd_range_append (cur := 799615339017083) (a := 51) (b := 51)
      (checkOddChunk_sound [29,5,3,7,43,3,5,2207,3,911,7,3,17,1171,3,281,5,3,41,11,3,5,587,3,7,19,3,131,23,3,11,5,3,61,71,3,5,13,3,73,25703,3,139,71777,3,7,5,3,31883,89,3] 799615339017083 rfl)
      (checkOddChunk_sound [5,7,3,37,31,3,53,29,3,127,5,3,11,239,3,5,1416473,3,6899117,5059,3,821,7,3,727,5,3,3019,107,3,5,19,3,887,11,3,7,163,3,43,5,3,1109,7,3,5,17,3,971,41,3] 799615339017185 rfl))
      (odd_range_append (cur := 799615339017287) (a := 51) (b := 52)
      (checkOddChunk_sound [13,3461,3,71,5,3,7,349,3,5,73,3,17,7,3,31,11,3,19,5,3,739,367,3,5,2447,3,7,5801,3,3678053,43,3,193,5,3,89,19,3,5,499,3,230561,29,3,3041,17,3,7,5,3] 799615339017287 rfl)
      (checkOddChunk_sound [67,13,3,5,7,3,79,58831,3,11,53,3,17,5,3,21701,509,3,5,124847,3,29,14923,3,19,7,3,13,5,3,199,11,3,5,127,3,23,1884677,3,7,13,3,11,5,3,4737779,7,3,5,37,3,211] 799615339017389 rfl))))

private lemma g138 : Span 138 138 :=
  pair 138 p807201813046091 p807201813046919 rfl rfl rfl rfl
    (odd_range_append (cur := 807201813046093) (a := 206) (b := 207)
      (odd_range_append (cur := 807201813046093) (a := 103) (b := 103)
      (odd_range_append (cur := 807201813046093) (a := 51) (b := 52)
      (checkOddChunk_sound [61,3,7,17,3,1619,5,3,13,7,3,5,43,3,137,11,3,42443,1129,3,17,5,3,7,59,3,5,379,3,1039,7,3,1193,334049,3,109,5,3,2963,3631811,3,5,181,3,7,9827473,3,13,11,3,68899] 807201813046093 rfl)
      (checkOddChunk_sound [5,3,71,17,3,5,23,3,11,13,3,151,19,3,7,5,3,491,257,3,5,7,3,1373,1669,3,493013,41,3,23,5,3,59,163,3,5,349,3,701,31,3,11,7,3,229,5,3,43,13,3,5,10258447] 807201813046195 rfl))
      (odd_range_append (cur := 807201813046299) (a := 51) (b := 52)
      (checkOddChunk_sound [3,27527,17,3,7,267899,3,347,5,3,1453,7,3,5,131,3,41,19,3,17,79,3,11,5,3,7,53,3,5,509,3,30977,7,3,47,13,3,4889,5,3,199,109,3,5,11,3,7,15013,3,31,167] 807201813046299 rfl)
      (checkOddChunk_sound [3,5439527,5,3,11,223,3,5,280499,3,13,337,3,29,317,3,7,5,3,17,6270301,3,5,7,3,191,11,3,53,31,3,45587,5,3,5189,1069,3,5,1321,3,87751,23,3,1854599,7,3,883,5,3,13,37,3] 807201813046401 rfl)))
      (odd_range_append (cur := 807201813046505) (a := 103) (b := 104)
      (odd_range_append (cur := 807201813046505) (a := 51) (b := 52)
      (checkOddChunk_sound [5,17,3,5557,2011,3,7,11,3,19,5,3,23,7,3,5,1153,3,11,29,3,43,8660291,3,4464497,5,3,7,19,3,5,1061,3,1978441,7,3,13,283,3,31,5,3,131,204983,3,5,439,3,7,13,3] 807201813046505 rfl)
      (checkOddChunk_sound [11,17,3,59,5,3,3571,23,3,5,1063,3,36563,43,3,19,118411,3,7,5,3,37,11,3,5,7,3,165653,73,3,23,53,3,11,5,3,3253,13,3,5,571,3,4257469,1213,3,8707,7,3,61,5,3,607] 807201813046607 rfl))
      (odd_range_append (cur := 807201813046711) (a := 52) (b := 52)
      (checkOddChunk_sound [17,3,5,11,3,11159,37,3,7,563,3,13,5,3,11,7,3,5,17351,3,19,8087,3,614827,13,3,1361,5,3,7,709,3,5,199,3,6599,7,3,27733,19,3,12637,5,3,1708363,641,3,5,1423,3,7,17] 807201813046711 rfl)
      (checkOddChunk_sound [3,109,1291,3,41,5,3,89,31,3,5,13,3,5857,421,3,17,11,3,7,5,3,34589,8291,3,5,7,3,11,113,3,67,839,3,21467,5,3,13,29,3,5,23,3,181,19,3,14077013,7,3,163,5,3] 807201813046815 rfl))))

private lemma g139 : Span 139 139 :=
  pair 139 p743844653663833 p743844653664667 rfl rfl rfl rfl
    (odd_range_append (cur := 743844653663835) (a := 208) (b := 208)
      (odd_range_append (cur := 743844653663835) (a := 104) (b := 104)
      (odd_range_append (cur := 743844653663835) (a := 52) (b := 52)
      (checkOddChunk_sound [3,11,7,3,17,5,3,29,79,3,5,575623,3,211,401,3,7,139,3,131,5,3,26627507,7,3,5,997,3,13,13799,3,17191,113,3,11,5,3,7,17,3,5,13,3,193,7,3,6983,19,3,46919,5,3] 743844653663835 rfl)
      (checkOddChunk_sound [31,73,3,5,11,3,7,127,3,103,23,3,12226849,5,3,11,56957,3,5,409,3,5443,71,3,94777,53,3,7,5,3,8273,31,3,5,7,3,59069,11,3,4447853,37,3,29,5,3,101,41,3,5,67,3,617] 743844653663939 rfl))
      (odd_range_append (cur := 743844653664043) (a := 52) (b := 52)
      (checkOddChunk_sound [19,3,13,7,3,461,5,3,173,89,3,5,2181463,3,25357,13,3,7,11,3,974837,5,3,157,7,3,5,23,3,11,184687,3,19571,1142777,3,41,5,3,7,733,3,5,1553,3,397,7,3,16783511,29,3,23,5] 743844653664043 rfl)
      (checkOddChunk_sound [3,17,13,3,5,19,3,7,103,3,11,391757,3,43,5,3,641143,19219,3,5,31,3,32203,647,3,29,97,3,7,5,3,18094619,11,3,5,7,3,83,9941,3,1663,13,3,11,5,3,89,37,3,5,1930483,3] 743844653664147 rfl)))
      (odd_range_append (cur := 743844653664251) (a := 104) (b := 104)
      (odd_range_append (cur := 743844653664251) (a := 52) (b := 52)
      (checkOddChunk_sound [17,15254753,3,4019,7,3,25409,5,3,1511,19,3,5,11,3,13,211,3,7,30881,3,2211623,5,3,11,7,3,5,13,3,31,29,3,277,17,3,821,5,3,7,239,3,5,2789,3,251,7,3,19,307,3,17] 743844653664251 rfl)
      (checkOddChunk_sound [5,3,13,7723,3,5,311,3,7,23,3,1109561,73,3,463,5,3,37,48869,3,5,131,3,4397,157,3,24793,11,3,7,5,3,23,17,3,5,7,3,11,59,3,13,67,3,1613,5,3,977,941,3,5,61] 743844653664355 rfl))
      (odd_range_append (cur := 743844653664459) (a := 52) (b := 52)
      (checkOddChunk_sound [3,19,13,3,47,7,3,226609,5,3,332147,3177497,3,5,29,3,1187,163,3,7,19,3,24517,5,3,6016097,7,3,5,43,3,1087,17,3,16487,4999,3,313,5,3,7,11,3,5,269761,3,59,7,3,17,31,3] 743844653664459 rfl)
      (checkOddChunk_sound [11,5,3,16609759,811,3,5,113,3,7,1128539,3,97,107,3,13,5,3,21961,149,3,5,11,3,37,19,3,410359,13,3,7,5,3,11,317,3,5,7,3,79,1741,3,751,23,3,151,5,3,17,29,3,5] 743844653664563 rfl))))

private lemma g140 : Span 140 140 :=
  pair 140 p670250273356109 p670250273356949 rfl rfl rfl rfl
    (odd_range_append (cur := 670250273356111) (a := 209) (b := 210)
      (odd_range_append (cur := 670250273356111) (a := 104) (b := 105)
      (odd_range_append (cur := 670250273356111) (a := 52) (b := 52)
      (checkOddChunk_sound [7,3,5,466073,3,53,103,3,953,2729777,3,107,5,3,7,19,3,5,11,3,30871,7,3,13,191,3,564103,5,3,11,23,3,5,1307,3,7,13,3,17,157,3,173,5,3,131,7602743,3,5,172009,3,12497,11] 670250273356111 rfl)
      (checkOddChunk_sound [3,19,5011,3,7,5,3,179,109013,3,5,7,3,283,1939381,3,89,31,3,541271,5,3,101,13,3,5,109,3,4931,2851,3,349,7,3,97,5,3,17,1171,3,5,59,3,11,38821,3,7,23,3,13,5,3] 670250273356215 rfl))
      (odd_range_append (cur := 670250273356319) (a := 52) (b := 53)
      (checkOddChunk_sound [331,7,3,5,83,3,19,53,3,1493,13,3,67,5,3,7,4421,3,5,17,3,5413,7,3,11,19,3,31,5,3,73,971,3,5,421,3,7,43,3,1995061,41,3,1277021,5,3,13789,11,3,5,13,3,17669] 670250273356319 rfl)
      (checkOddChunk_sound [277,3,2647,29,3,7,5,3,53,883,3,5,7,3,1070021,3499,3,49927,17,3,997333,5,3,13,10663,3,5,11,3,41,19,3,29,7,3,17,5,3,11,16616023,3,5,61,3,1853749,1039,3,7,34159,3,37,5,3] 670250273356423 rfl)))
      (odd_range_append (cur := 670250273356529) (a := 105) (b := 105)
      (odd_range_append (cur := 670250273356529) (a := 52) (b := 53)
      (checkOddChunk_sound [46853,7,3,5,2971,3,191,11,3,13,141023,3,263,5,3,7,17,3,5,273061,3,797,7,3,12433,211,3,9431,5,3,1872547,149,3,5,19,3,7,29,3,35839,11,3,151,5,3,461,31,3,5,2357,3,11] 670250273356529 rfl)
      (checkOddChunk_sound [5101,3,47,2188231,3,7,5,3,239,13,3,5,7,3,29,17,3,7955543,9547,3,19,5,3,79,193,3,5,199,3,127,313,3,11,7,3,13,5,3,204437,19,3,5,12893,3,431,23,3,7,13,3,443,5,3] 670250273356633 rfl))
      (odd_range_append (cur := 670250273356739) (a := 52) (b := 53)
      (checkOddChunk_sound [347,7,3,5,1907,3,61,167,3,53,317,3,11,5,3,7,1163,3,5,29,3,13,7,3,19,1193,3,2017079,5,3,17,571,3,5,11,3,7,479,3,73,37,3,43,5,3,11,6642487,3,5,79,3,20873] 670250273356739 rfl)
      (checkOddChunk_sound [523,3,509,467,3,7,5,3,13,23,3,5,7,3,1613,11,3,15661,67,3,113,5,3,149,41,3,5,5927,3,17,394739,3,23,7,3,743,5,3,47,109,3,5,1049339,3,31,337,3,7,11,3,3707813,5,3] 670250273356843 rfl))))

private lemma g141 : Span 141 141 :=
  pair 141 p1045130023589621 p1045130023590467 rfl rfl rfl rfl
    (odd_range_append (cur := 1045130023589623) (a := 211) (b := 211)
      (odd_range_append (cur := 1045130023589623) (a := 105) (b := 106)
      (odd_range_append (cur := 1045130023589623) (a := 52) (b := 53)
      (checkOddChunk_sound [991,3,103,569,3,29,5,3,13,11,3,5,349,3,1901969,32341,3,23813,7,3,11,5,3,31,10013933,3,5,3359,3,23,1808993,3,7,5939,3,32077,5,3,17,7,3,5,11,3,2712161,19,3,13,317,3,547,5] 1045130023589623 rfl)
      (checkOddChunk_sound [3,7,31,3,5,877,3,521,7,3,254083,29,3,863,5,3,257,107,3,5,17,3,7,11,3,197,1523,3,59,5,3,19,71,3,5,41,3,17,37,3,29,14447,3,7,5,3,23,13,3,5,7,3,130199] 1045130023589727 rfl))
      (odd_range_append (cur := 1045130023589833) (a := 53) (b := 53)
      (checkOddChunk_sound [103,3,1427,11,3,2350679,5,3,127,151,3,5,743,3,11,637463,3,212297,7,3,13,5,3,41,203309,3,5,1621,3,823,97,3,7,13,3,17,5,3,359,7,3,5,31,3,53,29,3,11,157277,3,71,5,3] 1045130023589833 rfl)
      (checkOddChunk_sound [7,19,3,5,79,3,13,7,3,23,43,3,449,5,3,89,11,3,5,13,3,7,2225863,3,73,166973,3,11,5,3,74861,7477,3,5,701,3,421,27487,3,19,59,3,7,5,3,13,3496561,3,5,7,3,31,41] 1045130023589939 rfl)))
      (odd_range_append (cur := 1045130023590045) (a := 105) (b := 106)
      (odd_range_append (cur := 1045130023590045) (a := 52) (b := 53)
      (checkOddChunk_sound [3,15643,23,3,22271,5,3,11,1175467,3,5,61,3,1937729,17,3,3863,7,3,280817,5,3,2141,683,3,5,29,3,271,11,3,7,214283,3,821,5,3,230221,7,3,5,281,3,19,13,3,59,6379,3,48383,5,3] 1045130023590045 rfl)
      (checkOddChunk_sound [7,1031,3,5,1451,3,131,7,3,227,11,3,37,5,3,47,12686213,3,5,23,3,7,109,3,139,7788619,3,2343767,5,3,17,13,3,5,43,3,4596577,1583,3,31,83,3,7,5,3,53,21107,3,5,7,3,3741743,659] 1045130023590149 rfl))
      (odd_range_append (cur := 1045130023590255) (a := 53) (b := 53)
      (checkOddChunk_sound [3,11,263,3,13,5,3,36779,29,3,5,17,3,97,19,3,5657,7,3,113,5,3,1091,11,3,5,2068201,3,17,119417,3,7,2155883,3,11,5,3,29,7,3,5,27079267,3,13,739,3,101399,56687,3,317,5,3,7] 1045130023590255 rfl)
      (checkOddChunk_sound [8053,3,5,11,3,23,7,3,853,17,3,21727493,5,3,11,23269,3,5,19,3,7,107,3,2029,28192823,3,17,5,3,13,79,3,5,24668471,3,179,11,3,84719,13034579,3,7,5,3,1307,53,3,5,7,3,47,23,3] 1045130023590361 rfl))))

private lemma g142 : Span 142 142 :=
  pair 142 p1432204101894959 p1432204101895811 rfl rfl rfl rfl
    (odd_range_append (cur := 1432204101894961) (a := 212) (b := 213)
      (odd_range_append (cur := 1432204101894961) (a := 106) (b := 106)
      (odd_range_append (cur := 1432204101894961) (a := 53) (b := 53)
      (checkOddChunk_sound [2143,3,5,953,3,47,11,3,24509,7,3,31,5,3,19,54851,3,5,4999,3,18127,29,3,7,229,3,41,5,3,23,7,3,5,19,3,61,67,3,1187,11,3,241,5,3,7,521,3,5,6597163,3,11,7,3] 1432204101894961 rfl)
      (checkOddChunk_sound [79,37,3,13,5,3,251,62701,3,5,619,3,7,53,3,1543,13,3,19,5,3,17,23,3,5,557,3,139,277,3,11,179,3,7,5,3,97,19,3,5,7,3,13,61,3,23,47,3,271,5,3,31,11] 1432204101895067 rfl))
      (odd_range_append (cur := 1432204101895173) (a := 53) (b := 53)
      (checkOddChunk_sound [3,5,13,3,467,1399,3,107,7,3,11,5,3,53,73,3,5,5801,3,17,12983,3,7,89,3,503,5,3,13,7,3,5,11,3,7559,293,3,5683,23,3,47,5,3,7,509,3,5,124823,3,7993,7,3,281] 1432204101895173 rfl)
      (checkOddChunk_sound [17,3,839,5,3,307,37,3,5,7951,3,7,11,3,13,523,3,17,5,3,71,397,3,5,101,3,19,13,3,1091,773,3,7,5,3,61339,29,3,5,7,3,13711,4508341,3,787,11,3,233,5,3,69877,17,3] 1432204101895279 rfl)))
      (odd_range_append (cur := 1432204101895385) (a := 106) (b := 107)
      (odd_range_append (cur := 1432204101895385) (a := 53) (b := 53)
      (checkOddChunk_sound [5,23,3,11,173,3,61,7,3,70621,5,3,29,13,3,5,31,3,157,41,3,7,43,3,23,5,3,37,7,3,5,2725231,3,4021,757751,3,11,1373227,3,13,5,3,7,137,3,5,109,3,26990683,7,3,179,13] 1432204101895385 rfl)
      (checkOddChunk_sound [3,73,5,3,1283,11,3,5,601,3,7,37,3,17,61,3,11,5,3,101,3761,3,5,149,3,13,409,3,3089,3467,3,7,5,3,19,661,3,5,7,3,23,13782281,3,19073,258127,3,29,5,3,11,131,3,5] 1432204101895491 rfl))
      (odd_range_append (cur := 1432204101895597) (a := 53) (b := 54)
      (checkOddChunk_sound [19,3,43,31,3,6961,7,3,317,5,3,13,194323,3,5,3943259,3,479749,11,3,7,73,3,7196209,5,3,463,7,3,5,15683,3,37,23,3,5883599,41,3,19,5,3,7,1151,3,5,17,3,83,7,3,13,11,3] 1432204101895597 rfl)
      (checkOddChunk_sound [67,5,3,23,19,3,5,282229,3,7,13,3,31,53,3,347,5,3,173,5407,3,5,719,3,41,89,3,29,6081199,3,7,5,3,227,193,3,5,7,3,12073,12289,3,11,17,3,108193,5,3,1033,13,3,5,2269,3] 1432204101895703 rfl))))

private lemma g143 : Span 143 143 :=
  pair 143 p1464551007952943 p1464551007953801 rfl rfl rfl rfl
    (odd_range_append (cur := 1464551007952945) (a := 214) (b := 214)
      (odd_range_append (cur := 1464551007952945) (a := 107) (b := 107)
      (odd_range_append (cur := 1464551007952945) (a := 53) (b := 54)
      (checkOddChunk_sound [5,3,7,191,3,5,717463,3,1039,7,3,11,659,3,87881,5,3,31,13,3,5,229,3,7,227,3,13166507,29,3,24906923,5,3,14452747,11,3,5,41,3,709,757,3,73,1493,3,7,5,3,821,23,3,5,7,3] 1464551007952945 rfl)
      (checkOddChunk_sound [19,8929051,3,29,13,3,167,5,3,17,53,3,5,11,3,4561,3463,3,23,7,3,43,5,3,11,47,3,5,139,3,13,859,3,7,67,3,79,5,3,719,7,3,5,13,3,11329,11,3,116101,97,3,151,5,3] 1464551007953051 rfl))
      (odd_range_append (cur := 1464551007953159) (a := 53) (b := 54)
      (checkOddChunk_sound [7,223,3,5,281,3,17,7,3,53,23,3,109,5,3,13,149,3,5,694087,3,7,19,3,37,11,3,127,5,3,8011,47119,3,5,31,3,11,44483,3,37619,17,3,7,5,3,77171,433,3,5,7,3,457,41] 1464551007953159 rfl)
      (checkOddChunk_sound [3,13,251,3,17,5,3,19,37,3,5,61,3,509,13,3,11,7,3,17401,5,3,4011467,419,3,5,19,3,10391,688133,3,7,3701,3,59,5,3,1032961,7,3,5,29,3,31,2711,3,443,653,3,11,5,3,7,13] 1464551007953265 rfl)))
      (odd_range_append (cur := 1464551007953373) (a := 107) (b := 107)
      (odd_range_append (cur := 1464551007953373) (a := 53) (b := 54)
      (checkOddChunk_sound [3,5,131,3,521173,7,3,67,53,3,19,5,3,3191,109,3,5,11,3,7,31,3,528413,4477573,3,13,5,3,11,19,3,5,43,3,233,17,3,83,13,3,7,5,3,1699,15901,3,5,7,3,163,11,3,17] 1464551007953373 rfl)
      (checkOddChunk_sound [239,3,389,5,3,149,271,3,5,113,3,13,37,3,19,7,3,5920151,5,3,20752477,29,3,5,13,3,61,2851,3,7,11,3,101,5,3,4831,7,3,5,1760917,3,11,1435243,3,157,59,3,332837,5,3,7,2963,3,5] 1464551007953479 rfl))
      (odd_range_append (cur := 1464551007953587) (a := 53) (b := 54)
      (checkOddChunk_sound [7837919,3,41,7,3,79,31,3,2011,5,3,43,73,3,5,241,3,7,16229,3,11,1453,3,181,5,3,23,1984561,3,5,17,3,37,61,3,13,19,3,7,5,3,3067,11,3,5,7,3,17,13,3,59,20179787,3] 1464551007953587 rfl)
      (checkOddChunk_sound [11,5,3,58169,353,3,5,53,3,2837777,16573,3,311,7,3,31,5,3,281,23,3,5,11,3,88651,1217,3,7,17,3,29,5,3,11,7,3,5,487,3,251,19,3,23,83,3,17,5,3,7,9349091,3,5,163,3] 1464551007953693 rfl))))

private lemma g144 : Span 144 144 :=
  pair 144 p2298355839009413 p2298355839010277 rfl rfl rfl rfl
    (odd_range_append (cur := 2298355839009415) (a := 215) (b := 216)
      (odd_range_append (cur := 2298355839009415) (a := 107) (b := 108)
      (odd_range_append (cur := 2298355839009415) (a := 53) (b := 54)
      (checkOddChunk_sound [5,3,7,37,3,5,139,3,43,7,3,2473,11,3,23,5,3,19,13,3,5,47,3,7,3119,3,2360021,193,3,6619,5,3,4561,1867,3,5,19,3,89,29,3,179,347,3,7,5,3,17,173,3,5,7,3] 2298355839009415 rfl)
      (checkOddChunk_sound [31,661,3,11,13,3,23819,5,3,191,673,3,5,61,3,29,836299,3,313,7,3,19,5,3,37,11,3,5,17,3,13,31,3,7,613,3,11,5,3,41,7,3,5,13,3,17,3929,3,372059,359,3,2777,5,3] 2298355839009521 rfl))
      (odd_range_append (cur := 2298355839009629) (a := 54) (b := 54)
      (checkOddChunk_sound [7,149,3,5,11,3,1107383,7,3,293,1733,3,16453,5,3,11,9659509,3,5,29,3,7,23,3,19,17,3,2081,5,3,43,10333,3,5,1231,3,53,11,3,31,5261,3,7,5,3,23,73,3,5,7,3,1259,131,3] 2298355839009629 rfl)
      (checkOddChunk_sound [13,47,3,96979,5,3,797,45053,3,5,4253609,3,67,13,3,683,7,3,337,5,3,5233,17,3,5,107,3,11,40531,3,7,109,3,349,5,3,487,7,3,5,1019,3,2552449,10993,3,11909,19,3,47,5,3,7,13,3] 2298355839009737 rfl)))
      (odd_range_append (cur := 2298355839009845) (a := 108) (b := 108)
      (odd_range_append (cur := 2298355839009845) (a := 54) (b := 54)
      (checkOddChunk_sound [5,89,3,113,7,3,11,611873,3,1889,5,3,71,1063,3,5,557,3,7,17,3,3234919,34691519,3,13,5,3,29,11,3,5,263,3,101399,53,3,17,13,3,7,5,3,149,1951,3,5,7,3,14740721,19,3,43,23,3] 2298355839009845 rfl)
      (checkOddChunk_sound [161503,5,3,211,28625497,3,5,11,3,13,2999,3,167,7,3,139,5,3,11,383,3,5,13,3,107,120823,3,7,41,3,37,5,3,17,7,3,5,428221,3,32692757,11,3,79,97,3,151,5,3,7,5431,3,5,19,3] 2298355839009953 rfl))
      (odd_range_append (cur := 2298355839010061) (a := 54) (b := 54)
      (checkOddChunk_sound [733,7,3,311,8475547,3,29,5,3,31,257,3,5,17,3,7,20029,3,1697,11,3,83,5,3,1187,1974277,3,5,14929,3,11,269,3,13,1607,3,7,5,3,587,31,3,5,7,3,5059,13,3,61,73,3,67,5,3] 2298355839010061 rfl)
      (checkOddChunk_sound [9213163,19,3,5,389,3,811,59,3,11,7,3,347,5,3,1314941,929,3,5,22554769,3,5861279,179,3,7,2137,3,17,5,3,11401487,7,3,5,595733,3,193,1997,3,19,457,3,11,5,3,7,139,3,5,701,3,23,7,3] 2298355839010169 rfl))))

private lemma g145 : Span 145 145 :=
  pair 145 p1598729274799313 p1598729274800183 rfl rfl rfl rfl
    (odd_range_append (cur := 1598729274799315) (a := 217) (b := 217)
      (odd_range_append (cur := 1598729274799315) (a := 108) (b := 109)
      (odd_range_append (cur := 1598729274799315) (a := 54) (b := 54)
      (checkOddChunk_sound [5,3,13,7,3,5,11,3,31,173,3,37,67121,3,127,5,3,7,23,3,5,281,3,463,7,3,5533709,4513,3,29,5,3,3217,107,3,5,17,3,7,11,3,13,71,3,831631,5,3,683,37,3,5,263,3,17] 1598729274799315 rfl)
      (checkOddChunk_sound [13,3,37123,11158333,3,7,5,3,79,827,3,5,7,3,98909,409,3,137,11,3,19,5,3,22541,139,3,5,61,3,11,197,3,101,7,3,179,5,3,33773,13,3,5,239,3,116681,557087,3,7,43,3,17,5,3,3559] 1598729274799423 rfl))
      (odd_range_append (cur := 1598729274799531) (a := 54) (b := 55)
      (checkOddChunk_sound [7,3,5,511409,3,71,149,3,11,672323,3,13,5,3,7,1215779,3,5,181,3,41,7,3,19,13,3,89,5,3,4073,11,3,5,79,3,7,26048821,3,18181,1499,3,11,5,3,97,211,3,5,23,3,13,37,3,5824843] 1598729274799531 rfl)
      (checkOddChunk_sound [167,3,7,5,3,2897,19237,3,5,7,3,1061,29,3,193,73,3,23,5,3,11,271,3,5,608519,3,19,17,3,317,7,3,31,5,3,13,1626901,3,5,967,3,29,11,3,7,19,3,229,5,3,151,7,3,5,47] 1598729274799639 rfl)))
      (odd_range_append (cur := 1598729274799749) (a := 108) (b := 109)
      (odd_range_append (cur := 1598729274799749) (a := 54) (b := 54)
      (checkOddChunk_sound [3,1109,1973,3,131,6163,3,937,5,3,7,6991,3,5,43,3,37,7,3,13,11,3,1729307,5,3,36343,59,3,5,2846323,3,7,13,3,41,1319,3,99709,5,3,17,419,3,5,29,3,47,19,3,17489,9433,3,7,5] 1598729274799749 rfl)
      (checkOddChunk_sound [3,43517,11173,3,5,7,3,1193,3001,3,11,907,3,53,5,3,31,13,3,5,17,3,1811,23,3,2791,7,3,79,5,3,19,11,3,5,4106279,3,17,39528631,3,7,89,3,11,5,3,23,7,3,5,19,3,73,30181] 1598729274799857 rfl))
      (odd_range_append (cur := 1598729274799965) (a := 54) (b := 55)
      (checkOddChunk_sound [3,71,13,3,167,5,3,7,41,3,5,11,3,1759,7,3,191,17,3,37,5,3,11,29,3,5,2306063,3,7,107,3,139,47,3,17,5,3,31756253,23,3,5,13,3,283,11,3,10949,2197189,3,7,5,3,29,19] 1598729274799965 rfl)
      (checkOddChunk_sound [3,5,7,3,63577,103,3,23,1531843,3,101,5,3,13,17,3,5,73,3,113,619,3,89,7,3,47,5,3,487,1063,3,5,31,3,11,199,3,7,14731,3,7741,5,3,1723,7,3,5,1153,3,8867,2459,3,13,23,3] 1598729274800073 rfl))))

private lemma g146 : Span 146 146 :=
  pair 146 p1125406185245561 p1125406185246437 rfl rfl rfl rfl
    (odd_range_append (cur := 1125406185245563) (a := 218) (b := 219)
      (odd_range_append (cur := 1125406185245563) (a := 109) (b := 109)
      (odd_range_append (cur := 1125406185245563) (a := 54) (b := 55)
      (checkOddChunk_sound [13,3,23,1052899,3,7,5,3,79,101,3,5,7,3,277,31,3,27281,433,3,6917803,5,3,17,43,3,5,11,3,461,21304721,3,157,7,3,97,5,3,11,13,3,5,19,3,6263,29,3,7,23,3,89,5,3,569] 1125406185245563 rfl)
      (checkOddChunk_sound [7,3,5,17,3,59,11,3,3727,73637,3,13,5,3,7,4547,3,5,1301,3,17,7,3,31,13,3,19,5,3,293,24851,3,5,41,3,7,12225709,3,12036631,11,3,53,5,3,359,19,3,5,107,3,11,6521,3,37,17] 1125406185245671 rfl))
      (odd_range_append (cur := 1125406185245781) (a := 54) (b := 55)
      (checkOddChunk_sound [3,7,5,3,103,139,3,5,7,3,61,6915319,3,73,251,3,17,5,3,41,4933,3,5,29,3,113,47,3,11,7,3,23,5,3,13,37,3,5,4994903,3,71,167,3,7,43,3,2251981,5,3,83,7,3,5,150407] 1125406185245781 rfl)
      (checkOddChunk_sound [3,3691147,109,3,984491,18860903,3,11,5,3,7,1487,3,5,59,3,257,7,3,13,35419,3,1066327,5,3,76757,157,3,5,11,3,7,13,3,9688361,67,3,490249,5,3,11,263,3,5,9433,3,23,17,3,227,19,3,7,5,3] 1125406185245889 rfl)))
      (odd_range_append (cur := 1125406185245999) (a := 109) (b := 110)
      (odd_range_append (cur := 1125406185245999) (a := 54) (b := 55)
      (checkOddChunk_sound [37,29,3,5,7,3,4657,11,3,17,89,3,3529,5,3,491,13,3,5,463,3,43,9586429,3,313,7,3,79,5,3,29,3669511,3,5,8597,3,53,23,3,7,11,3,13,5,3,31,7,3,5,197203,3,11,19,3] 1125406185245999 rfl)
      (checkOddChunk_sound [176789,13,3,953,5,3,7,563,3,5,43,3,7907,7,3,193,3433,3,11040163,5,3,163,31,3,5,462589,3,7,19190357,3,11,50593,3,3539,5,3,19,347,3,5,13,3,5754059,10663,3,89,157733,3,7,5,3,47,11,3,5] 1125406185246107 rfl))
      (odd_range_append (cur := 1125406185246217) (a := 55) (b := 55)
      (checkOddChunk_sound [7,3,17,179,3,67,41,3,11,5,3,13,9883,3,5,127,3,199,279977,3,23,7,3,22699511,5,3,47933,59,3,5,11,3,1163,53,3,7,17,3,19,5,3,11,7,3,5,1097,3,41,223,3,13,2927,3,17,5] 1125406185246217 rfl)
      (checkOddChunk_sound [3,7,19,3,5,31,3,524287,7,3,139,23,3,4092007,5,3,21419,67,3,5,6421,3,7,579497,3,83,2593,3,181,5,3,53,17,3,5,47,3,149,3457,3,19,11,3,7,5,3,1534517,13,3,5,7,3,11,121271,3] 1125406185246327 rfl))))

private lemma g147 : Span 147 147 :=
  pair 147 p3371055452381147 p3371055452382029 rfl rfl rfl rfl
    (odd_range_append (cur := 3371055452381149) (a := 220) (b := 220)
      (odd_range_append (cur := 3371055452381149) (a := 110) (b := 110)
      (odd_range_append (cur := 3371055452381149) (a := 55) (b := 55)
      (checkOddChunk_sound [13,3,56883353,5,3,165443,17,3,5,43,3,18059,271013,3,11,37607,3,7,5,3,1621,31,3,5,7,3,13,2649923,3,859,29,3,59,5,3,41911,11,3,5,13,3,131,2053211,3,97,7,3,11,5,3,2251517,1399,3,5,19387] 3371055452381149 rfl)
      (checkOddChunk_sound [3,71,17,3,7,23,3,193,5,3,13,7,3,5,11,3,1487,47,3,17,2113,3,53,5,3,7,3776719,3,5,577,3,16349,7,3,76757,37,3,79,5,3,43,101,3,5,104681,3,7,11,3,13,1339087,3,7219,5,3] 3371055452381259 rfl))
      (odd_range_append (cur := 3371055452381369) (a := 55) (b := 55)
      (checkOddChunk_sound [11923,709,3,5,31,3,197,13,3,47,41,3,7,5,3,17,167,3,5,7,3,19,163,3,269,11,3,103,5,3,3011,97,3,5,5113,3,11,317,3,113,7,3,23,5,3,1493,13,3,5,17,3,41,25525781,3,7] 3371055452381369 rfl)
      (checkOddChunk_sound [137,3,919,5,3,9661,7,3,5,223,3,17,42491,3,11,659,3,13,5,3,7,908857,3,5,239,3,457,7,3,656707,13,3,101,5,3,11527,11,3,5,29,3,7,19,3,59,17,3,11,5,3,61169,191,3,5,587] 3371055452381479 rfl)))
      (odd_range_append (cur := 3371055452381589) (a := 110) (b := 110)
      (odd_range_append (cur := 3371055452381589) (a := 55) (b := 55)
      (checkOddChunk_sound [3,13,4519,3,43,17167,3,7,5,3,61909,25453,3,5,7,3,53,1607,3,3253,103,3,3449,5,3,11,2498183,3,5,83,3,503,757,3,157,7,3,307,5,3,13,17,3,5,19,3,1129,11,3,7,149,3,809,5,3] 3371055452381589 rfl)
      (checkOddChunk_sound [37,7,3,5,127,3,139,2272453,3,41,569,3,6852799,5,3,7,29,3,5,2026789,3,179,7,3,13,11,3,19,5,3,74311,2411,3,5,1571,3,7,13,3,73,5479,3,15601,5,3,29,19,3,5,2251,3,883,59,3,17] 3371055452381699 rfl))
      (odd_range_append (cur := 3371055452381809) (a := 55) (b := 55)
      (checkOddChunk_sound [271,3,7,5,3,97,23,3,5,7,3,173,53,3,11,3637,3,14144477,5,3,6311,13,3,5,47,3,878309,45987853,3,19,7,3,31,5,3,64303,11,3,5,10949,3,1653997,293,3,7,113,3,11,5,3,17,7,3,5,89] 3371055452381809 rfl)
      (checkOddChunk_sound [3,37,73,3,483017,13,3,571,5,3,7,43,3,5,11,3,47,7,3,37785431,23,3,29,5,3,11,67,3,5,17,3,7,65371,3,149,139,3,857,5,3,107,4121321,3,5,13,3,17,11,3,131,19,3,7,5,3] 3371055452381919 rfl))))

private lemma g148 : Span 148 148 :=
  pair 148 p2389167248757889 p2389167248758777 rfl rfl rfl rfl
    (odd_range_append (cur := 2389167248757891) (a := 221) (b := 222)
      (odd_range_append (cur := 2389167248757891) (a := 110) (b := 111)
      (odd_range_append (cur := 2389167248757891) (a := 55) (b := 55)
      (checkOddChunk_sound [3,227,5,3,25651559,59,3,5,3659083,3,19,13,3,21011,7,3,5749,5,3,17,101,3,5,23,3,42349,67,3,7,11,3,37,5,3,4591,7,3,5,31,3,11,179,3,331,73483,3,23,5,3,7,13,3,5,17,3] 2389167248757891 rfl)
      (checkOddChunk_sound [73,7,3,41,907,3,9397,5,3,59,53,3,5,37,3,7,53597,3,11,971,3,13,5,3,29,17891,3,5,569,3,601,19,3,113,13,3,7,5,3,47,11,3,5,7,3,31,3407,3,5407,17,3,11,5,3,7297] 2389167248758001 rfl))
      (odd_range_append (cur := 2389167248758111) (a := 55) (b := 56)
      (checkOddChunk_sound [195869,3,5,83,3,13,11270803,3,53,7,3,17,5,3,19,43,3,5,11,3,97,31,3,7,13265039,3,2029,5,3,11,7,3,5,19,3,127,149,3,18287,389,3,173,5,3,7,17,3,5,2145173,3,61,7,3,182813,9467] 2389167248758111 rfl)
      (checkOddChunk_sound [3,29,5,3,47017,1123,3,5,79,3,7,743,3,71,37,3,19,5,3,23,277,3,5,47,3,139,176161,3,13,11,3,7,5,3,919,19,3,5,7,3,11,13,3,54799,1571,3,43,5,3,4132559,15217,3,5,503,3,179] 2389167248758221 rfl)))
      (odd_range_append (cur := 2389167248758333) (a := 111) (b := 111)
      (odd_range_append (cur := 2389167248758333) (a := 55) (b := 56)
      (checkOddChunk_sound [61,3,17,7,3,131,5,3,1429,23,3,5,26321,3,47,70451,3,7,6269,3,59,5,3,1699,7,3,5,388651,3,491,1431733,3,23,43,3,6710621,5,3,7,11,3,5,41,3,2447,7,3,4661429,107,3,11,5,3,17,5018591] 2389167248758333 rfl)
      (checkOddChunk_sound [3,5,21401,3,7,571,3,761,13,3,31,5,3,137,37,3,5,11,3,19,89,3,1579,23,3,7,5,3,11,183919,3,5,7,3,13,29,3,7219,19,3,1777,5,3,443,71,3,5,13,3,17,11,3,157,7,3,79] 2389167248758443 rfl))
      (odd_range_append (cur := 2389167248758555) (a := 55) (b := 56)
      (checkOddChunk_sound [5,3,24551,1339153,3,5,40160383,3,29,547,3,7,617,3,233,5,3,13,7,3,5,383,3,709,151,3,2273,11,3,67,5,3,7,283,3,5,23,3,11,7,3,4937,263,3,17,5,3,31,4597,3,5,43,3,7,41] 2389167248758555 rfl)
      (checkOddChunk_sound [3,13,727,3,23,5,3,22386757,1338871,3,5,29,3,313,13,3,11,61,3,7,5,3,19,17,3,5,7,3,2957,557,3,59,1381,3,97,5,3,101,11,3,5,19,3,947,3583,3,62791,7,3,11,5,3,8719,13,3,5] 2389167248758665 rfl))))

private lemma g149 : Span 149 149 :=
  pair 149 p2508853349189969 p2508853349190863 rfl rfl rfl rfl
    (odd_range_append (cur := 2508853349189971) (a := 223) (b := 223)
      (odd_range_append (cur := 2508853349189971) (a := 111) (b := 112)
      (odd_range_append (cur := 2508853349189971) (a := 55) (b := 56)
      (checkOddChunk_sound [7,3,5,17,3,105367,29,3,31,73,3,13,5,3,7,11,3,5,43,3,17,7,3,30508339,13,3,11,5,3,12422747,97,3,5,439,3,7,677,3,1229,31,3,2129,5,3,37,365251,3,5,11,3,13,19,3,41,17] 2508853349189971 rfl)
      (checkOddChunk_sound [3,7,5,3,11,12157,3,5,7,3,8291,113,3,35869,83,3,17,5,3,359,11974453,3,5,137,3,367,11,3,967,7,3,887,5,3,13,179,3,5,29,3,5237,53783,3,7,151,3,31,5,3,23,7,3,5,19,3,67] 2508853349190081 rfl))
      (odd_range_append (cur := 2508853349190193) (a := 56) (b := 56)
      (checkOddChunk_sound [1249,3,32423,11,3,103,5,3,7,5323,3,5,419,3,11,7,3,13,3533,3,9323,5,3,1627,41,3,5,53,3,7,13,3,38399003,3061,3,19,5,3,593111,23,3,5,49043803,3,37,17,3,11,61,3,7,5,3,9817,19,3] 2508853349190193 rfl)
      (checkOddChunk_sound [5,7,3,1543,503,3,17,241,3,41,5,3,109,11,3,5,173,3,853,10707973,3,577,7,3,11,5,3,31,89,3,5,11813,3,1051,253919,3,7,10369,3,13,5,3,29,7,3,5,11,3,137,239,3,2281,13,3,247343,5] 2508853349190305 rfl)))
      (odd_range_append (cur := 2508853349190417) (a := 111) (b := 112)
      (odd_range_append (cur := 2508853349190417) (a := 55) (b := 56)
      (checkOddChunk_sound [3,7,31,3,5,73,3,8179,7,3,43,1559,3,45076903,5,3,229,619,3,5,1483,3,7,11,3,28591,238141,3,47119,5,3,22259,3769,3,5,13,3,19,3391,3,679451,823,3,7,5,3,179,1069,3,5,7,3,17,43,3] 2508853349190417 rfl)
      (checkOddChunk_sound [661,11,3,61,5,3,13,313,3,5,23,3,11,3319,3,859,7,3,29,5,3,41,521,3,5,37,3,983,167,3,7,17,3,23,5,3,47,7,3,5,31,3,1049,97,3,11,19121,3,17,5,3,7,12979,3,5,1369607] 2508853349190527 rfl))
      (odd_range_append (cur := 2508853349190639) (a := 56) (b := 56)
      (checkOddChunk_sound [3,211,7,3,71,157,3,2729,5,3,163,11,3,5,1729747,3,7,149,3,6091,29,3,11,5,3,3709,17,3,5,5399,3,28403,418657,3,78173,4643,3,7,5,3,19,13,3,5,7,3,23,41,3,29,881,3,59,5,3,11] 2508853349190639 rfl)
      (checkOddChunk_sound [547,3,5,19,3,1009,43229191,3,647,7,3,13,5,3,263,43,3,5,47,3,79,11,3,7,13,3,773,5,3,641,7,3,5,107,3,103,23,3,17,991,3,19,5,3,7,29344957,3,5,461,3,13,7,3,337,11,3] 2508853349190751 rfl))))

private lemma g150 : Span 150 150 :=
  pair 150 p2069461000669981 p2069461000670881 rfl rfl rfl rfl
    (odd_range_append (cur := 2069461000669983) (a := 224) (b := 225)
      (odd_range_append (cur := 2069461000669983) (a := 112) (b := 112)
      (odd_range_append (cur := 2069461000669983) (a := 56) (b := 56)
      (checkOddChunk_sound [3,5,17,3,229,7,3,11,2749,3,1568173,5,3,1033,13,3,5,23011,3,7,9871,3,4220297,23,3,47,5,3,79,11,3,5,67,3,127,149,3,1091,61,3,7,5,3,43,53,3,5,7,3,73,7817,3,151,13,3,37] 2069461000669983 rfl)
      (checkOddChunk_sound [5,3,31,8369,3,5,11,3,19,2069,3,13831459,7,3,17,5,3,11,29,3,5,109,3,13,32503,3,7,19,3,1447,5,3,359,7,3,5,13,3,41,11,3,53,1951,3,89,5,3,7,17,3,5,79,3,211,7,3] 2069461000670095 rfl))
      (odd_range_append (cur := 2069461000670207) (a := 56) (b := 56)
      (checkOddChunk_sound [223,59,3,23,5,3,13,47,3,5,73,3,7,2441,3,940183,11,3,787,5,3,173,367,3,5,227,3,11,19,3,131,191,3,7,5,3,61871,11953,3,5,7,3,499,17,3,13,49211,3,61,5,3,2521,83,3,5,15350551] 2069461000670207 rfl)
      (checkOddChunk_sound [3,607,13,3,11,7,3,1639811,5,3,19,2857,3,5,31,3,23,8609,3,7,97,3,29,5,3,181,7,3,5,19,3,71,65213,3,2797,37,3,11,5,3,7,13,3,5,14449,3,2839049,7,3,41,4861,3,103,5,3,17] 2069461000670319 rfl)))
      (odd_range_append (cur := 2069461000670431) (a := 112) (b := 113)
      (odd_range_append (cur := 2069461000670431) (a := 56) (b := 56)
      (checkOddChunk_sound [461,3,5,11,3,7,23,3,797,67,3,13,5,3,11,877,3,5,383,3,31,15749,3,83,13,3,7,5,3,23,19,3,5,7,3,541,11,3,4603723,203659,3,79,5,3,73,40039,3,5,8689169,3,13,31,3,29,7,3] 2069461000670431 rfl)
      (checkOddChunk_sound [1594597,5,3,24167147,72679,3,5,13,3,1323533,59,3,7,11,3,109,5,3,271,7,3,5,673,3,11,593,3,47,17,3,59183,5,3,7,37,3,5,15257603,3,193,7,3,23,103,3,17,5,3,129127,22189,3,5,4127,3,7,29] 2069461000670543 rfl))
      (odd_range_append (cur := 2069461000670655) (a := 56) (b := 57)
      (checkOddChunk_sound [3,11,18493,3,41,5,3,61,43,3,5,137,3,19,38351,3,13,317,3,7,5,3,3853,11,3,5,7,3,29,13,3,67,19,3,11,5,3,5647,181,3,5,4288937,3,139,2402837,3,97,7,3,1229,5,3,37,7671101,3,5] 2069461000670655 rfl)
      (checkOddChunk_sound [11,3,544727,467,3,7,22031,3,18692689,5,3,11,7,3,5,6977,3,179,17,3,71,83,3,53,5,3,7,32869,3,5,29,3,2851,7,3,17,263,3,13,5,3,491,67,3,5,23,3,7,12821,3,32009,13,3,859,5,3,47] 2069461000670767 rfl))))

private lemma g151 : Span 151 151 :=
  pair 151 p218209405436543 p218209405437449 rfl rfl rfl rfl
    (odd_range_append (cur := 218209405436545) (a := 226) (b := 226)
      (odd_range_append (cur := 218209405436545) (a := 113) (b := 113)
      (odd_range_append (cur := 218209405436545) (a := 56) (b := 57)
      (checkOddChunk_sound [5,3,23,73,3,5,17,3,7,10033867,3,19,31,3,823,5,3,53,13,3,5,67,3,17,61,3,7643,903479,3,7,5,3,157,44269,3,5,7,3,7417,5009,3,11,9803,3,13,5,3,101,23,3,5,6343,3,134363,599,3] 218209405436545 rfl)
      (checkOddChunk_sound [7369,7,3,68219,5,3,317,11,3,5,181,3,19,103,3,7,71,3,11,5,3,271,7,3,5,5701,3,13,179,3,11971,19,3,347,5,3,7,29,3,5,11,3,1439,7,3,89,8677,3,113,5,3,11,17,3,5,37,3] 218209405436657 rfl))
      (odd_range_append (cur := 218209405436771) (a := 56) (b := 57)
      (checkOddChunk_sound [7,251,3,43,23,3,12943781,5,3,13,53,3,5,76649,3,701377,11,3,1979,607,3,7,5,3,3516427,7331,3,5,7,3,71,19,3,61,839,3,73,5,3,47,41,3,5,3209,3,83,17,3,13,7,3,109,5,3,31,563] 218209405436771 rfl)
      (checkOddChunk_sound [3,5,137,3,11,13,3,7,1523,3,842791,5,3,19,7,3,5,23,3,1693,157,3,2027,59,3,41,5,3,7,31,3,5,19,3,10499,7,3,11,61,3,23,5,3,1511,13,3,5,7013,3,7,182489,3,258061,37,3,827,5] 218209405436883 rfl)))
      (odd_range_append (cur := 218209405436997) (a := 113) (b := 113)
      (odd_range_append (cur := 218209405436997) (a := 56) (b := 57)
      (checkOddChunk_sound [3,17,11,3,5,41761,3,848681,5281891,3,677,11719,3,7,5,3,7243,929,3,5,7,3,1049,101,3,59,13,3,193,5,3,79,19,3,5,11,3,179,409,3,1487,7,3,269,5,3,11,109,3,5,41,3,13,89,3,7] 218209405436997 rfl)
      (checkOddChunk_sound [53,3,11497,5,3,1997,7,3,5,13,3,47,11,3,19,3833,3,290657,5,3,7,1889,3,5,706099,3,137,7,3,313,17,3,809,5,3,13,5557,3,5,127,3,7,23,3,307,11,3,17,5,3,149,37,3,5,79,3,11] 218209405437109 rfl))
      (odd_range_append (cur := 218209405437223) (a := 56) (b := 57)
      (checkOddChunk_sound [6379,3,24889,443,3,7,5,3,23,97,3,5,7,3,19,29,3,13,15017,3,281,5,3,283,17,3,5,167,3,73,13,3,11,7,3,43,5,3,331,103,3,5,233,3,29,31,3,7,47,3,50459,5,3,449,7,3] 218209405437223 rfl)
      (checkOddChunk_sound [5,7270451,3,471703,41,3,4993,521,3,11,5,3,7,13,3,5,227,3,9887,7,3,23,43,3,491,5,3,971,67,3,5,11,3,7,19,3,17,308999,3,13,5,3,11,8113387,3,5,29,3,107,37,3,31,13,3,7,5,3] 218209405437335 rfl))))

private lemma g152 : Span 152 152 :=
  pair 152 p2819939997576017 p2819939997576929 rfl rfl rfl rfl
    (odd_range_append (cur := 2819939997576019) (a := 227) (b := 228)
      (odd_range_append (cur := 2819939997576019) (a := 113) (b := 114)
      (odd_range_append (cur := 2819939997576019) (a := 56) (b := 57)
      (checkOddChunk_sound [22639,3,7,5,3,1559,11,3,5,7,3,38543,41,3,29,403681,3,11,5,3,17,176489,3,5,2111,3,37,19,3,172373,7,3,4259,5,3,77323,13,3,5,11,3,47,71,3,7,49943,3,31,5,3,11,7,3,5,17,3] 2819939997576019 rfl)
      (checkOddChunk_sound [1453,43,3,149,1329313,3,13,5,3,7,23,3,5,571,3,17,7,3,8161,13,3,2243,5,3,157,382777,3,5,19,3,7,15287,3,23,193,3,747811,5,3,577,541,3,5,853,3,13,1087,3,223,11,3,7,5,3,401,479,3] 2819939997576131 rfl))
      (odd_range_append (cur := 2819939997576245) (a := 57) (b := 57)
      (checkOddChunk_sound [5,7,3,11,32819651,3,113,8741,3,17,5,3,201437,26783,3,5,53,3,59,227,3,1759,7,3,37,5,3,13,19,3,5,107,3,2764561,7727017,3,7,443,3,467,5,3,1237,7,3,5,29,3,8429,68141,3,647,34457,3,83,5,3] 2819939997576245 rfl)
      (checkOddChunk_sound [7,11,3,5,37,3,41,7,3,13,43891,3,11,5,3,73,43,3,5,653,3,7,13,3,74687,439,3,61,5,3,383,6653,3,5,11,3,4210069,17,3,56401,313,3,7,5,3,11,6419879,3,5,7,3,1834513,79,3,17,24775631,3] 2819939997576359 rfl)))
      (odd_range_append (cur := 2819939997576473) (a := 114) (b := 114)
      (odd_range_append (cur := 2819939997576473) (a := 57) (b := 57)
      (checkOddChunk_sound [23,5,3,139,13,3,5,167,3,19,11,3,1637,7,3,1429,5,3,643,29,3,5,59,3,107,3896219,3,7,19,3,13,5,3,28451063,7,3,5,31,3,569,539629,3,229,11,3,43,5,3,7,47,3,5,337,3,11,7,3] 2819939997576473 rfl)
      (checkOddChunk_sound [2749,37,3,97,5,3,418987,10753,3,5,359,3,7,1210411,3,41,449,3,54779,5,3,1009291,50264089,3,5,13,3,941,19,3,11,43,3,7,5,3,251071,40739,3,5,7,3,17,223,3,1878563,491,3,67,5,3,13,11,3,5,379,3] 2819939997576587 rfl))
      (odd_range_append (cur := 2819939997576701) (a := 57) (b := 57)
      (checkOddChunk_sound [53,23,3,5072603,7,3,11,5,3,19,127,3,5,251,3,283,31,3,7,17,3,29,5,3,23,7,3,5,11,3,2207,14694131,3,13,24329,3,17,5,3,7,41,3,5,97,3,13147,7,3,131,1597,3,103,5,3,311,37,3] 2819939997576701 rfl)
      (checkOddChunk_sound [5,67,3,7,11,3,73,109,3,19,5,3,78707,17,3,5,2903,3,83,47,3,31,29,3,7,5,3,211,13,3,5,7,3,8353,523403,3,23,11,3,659,5,3,1483,61,3,5,43,3,11,53,3,29,7,3,13,5,3] 2819939997576815 rfl))))

private lemma g153 : Span 153 153 :=
  pair 153 p2406868929767921 p2406868929768839 rfl rfl rfl rfl
    (odd_range_append (cur := 2406868929767923) (a := 229) (b := 229)
      (odd_range_append (cur := 2406868929767923) (a := 114) (b := 115)
      (odd_range_append (cur := 2406868929767923) (a := 57) (b := 57)
      (checkOddChunk_sound [23,3,137,11,3,163,5,3,7,563,3,5,101,3,11,7,3,133253,1180087,3,41,5,3,19,321569,3,5,257,3,7,29,3,37,631471,3,31748531,5,3,716173,79,3,5,17,3,11831,31,3,11,17909,3,7,5,3,47,43,3,5] 2406868929767923 rfl)
      (checkOddChunk_sound [7,3,17,13,3,199,23715941,3,491,5,3,139,11,3,5,643,3,870577,185131,3,4132043,7,3,11,5,3,248597,154333,3,5,23227,3,9439,293,3,7,17,3,6203,5,3,467,7,3,5,11,3,2663,2027,3,31,97,3,17,5,3,7] 2406868929768037 rfl))
      (odd_range_append (cur := 2406868929768151) (a := 57) (b := 58)
      (checkOddChunk_sound [607,3,5,29,3,223,7,3,23581,167,3,13,5,3,4721,2287,3,5,523,3,7,11,3,19,13,3,43,5,3,37,17,3,5,47,3,20327,83,3,73,405011,3,7,5,3,103,109,3,5,7,3,13,32909,3,367,11,3,395107] 2406868929768151 rfl)
      (checkOddChunk_sound [5,3,107,67,3,5,13,3,11,37,3,1559,7,3,233,5,3,53,63913,3,5,3659,3,19,17,3,7,59,3,31,5,3,13,7,3,5,23,3,29231,173,3,11,19,3,277,5,3,7,552707,3,5,1609,3,1511,7,3,89,389] 2406868929768265 rfl)))
      (odd_range_append (cur := 2406868929768381) (a := 114) (b := 115)
      (odd_range_append (cur := 2406868929768381) (a := 57) (b := 57)
      (checkOddChunk_sound [3,23,5,3,29,11,3,5,1571,3,7,18539,3,13,179,3,11,5,3,2687,2521,3,5,211,3,37,13,3,59,13043,3,7,5,3,17,14327,3,5,7,3,43,19,3,27230573,191,3,2621,5,3,11,373,3,5,113,3,181,213919] 2406868929768381 rfl)
      (checkOddChunk_sound [3,35291,7,3,61,5,3,31,13,3,5,17,3,23,11,3,7,354169,3,1553,5,3,19,7,3,5,43,3,17,101,3,4995931,13763,3,13,5,3,7,31,3,5,19,3,1442321,7,3,1483,11,3,47,5,3,317,691,3,5,223] 2406868929768495 rfl))
      (odd_range_append (cur := 2406868929768609) (a := 57) (b := 58)
      (checkOddChunk_sound [3,7,23,3,53,17,3,5939,5,3,283,503,3,5,1567,3,13,11321,3,8737,577,3,7,5,3,23,1123,3,5,7,3,4729,59,3,11,29,3,12011,5,3,173,19,3,5,107,3,41,1523,3,17093,7,3,113,5,3,13,11] 2406868929768609 rfl)
      (checkOddChunk_sound [3,5,37,3,409,89,3,7,71,3,11,5,3,137,7,3,5,31,3,5720063,71551,3,19,127,3,906293,5,3,7,47,3,5,11,3,59,7,3,13,9649,3,421,5,3,11,73,3,5,4633501,3,7,13,3,439,53,3,3169,5,3] 2406868929768723 rfl))))

private lemma g154 : Span 154 154 :=
  pair 154 p1686994940955803 p1686994940956727 rfl rfl rfl rfl
    (odd_range_append (cur := 1686994940955805) (a := 230) (b := 231)
      (odd_range_append (cur := 1686994940955805) (a := 115) (b := 115)
      (odd_range_append (cur := 1686994940955805) (a := 57) (b := 58)
      (checkOddChunk_sound [5,3,988147,313,3,5,1093,3,7,11381033,3,37,3313,3,47,5,3,163,11,3,5,31,3,19,443,3,13,139,3,7,5,3,71,877,3,5,7,3,359,13,3,89,17,3,405439,5,3,53,37,3,5,11,3,5653,383,3,8377] 1686994940955805 rfl)
      (checkOddChunk_sound [7,3,17,5,3,11,197,3,5,23,3,5573,10867099,3,7,885721,3,131,5,3,149,7,3,5,883,3,31,11,3,41,73,3,23,5,3,7,17,3,5,1381,3,103,7,3,43,179,3,13,5,3,29,47,3,5,283,3,7,31] 1686994940955919 rfl))
      (odd_range_append (cur := 1686994940956035) (a := 57) (b := 58)
      (checkOddChunk_sound [3,337,11,3,311,5,3,37,36599,3,5,419,3,11,6258401,3,223,563,3,7,5,3,19,457,3,5,7,3,13,17,3,2087,113,3,1433,5,3,373,53,3,5,13,3,23,37,3,11,7,3,109,5,3,157,41,3,5,10738181] 1686994940956035 rfl)
      (checkOddChunk_sound [3,11731,61,3,7,3989,3,1087,5,3,13,7,3,5,824773,3,47303,24181877,3,101,15341369,3,11,5,3,7,1409,3,5,103,3,439,7,3,53,31,3,41,5,3,17,19,3,5,11,3,7,89,3,13,541,3,127,5,3,11,59,3] 1686994940956149 rfl)))
      (odd_range_append (cur := 1686994940956265) (a := 115) (b := 116)
      (odd_range_append (cur := 1686994940956265) (a := 57) (b := 58)
      (checkOddChunk_sound [5,641,3,37,13,3,29961961,12325069,3,7,5,3,2270483,66629,3,5,7,3,79,11,3,19,29,3,151,5,3,32743147,198673,3,5,947,3,17,19513691,3,167,7,3,31,5,3,900929,13,3,5,308887,3,11087,4457,3,7,11,3,181,5,3] 1686994940956265 rfl)
      (checkOddChunk_sound [59,7,3,5,41,3,11,487,3,23,17,3,13,5,3,7,293,3,5,73,3,19,7,3,327473,13,3,17,5,3,983,680749,3,5,2161,3,7,157,3,11,19,3,4649,5,3,41,33311,3,5,131,3,13,29,3,937,23,3,7] 1686994940956379 rfl))
      (odd_range_append (cur := 1686994940956495) (a := 58) (b := 58)
      (checkOddChunk_sound [5,3,479,11,3,5,7,3,3209,223,3,5044547,61,3,11,5,3,31,3096061,3,5,5431,3,29,1549,3,251,7,3,227,5,3,13,41543,3,5,11,3,331,19,3,7,71,3,19028221,5,3,11,7,3,5,648199,3,97,17,3,5281,43] 1686994940956495 rfl)
      (checkOddChunk_sound [3,12043,5,3,7,5333,3,5,23,3,233,7,3,13,50893,3,1018559,5,3,19,1637,3,5,29,3,7,13,3,2767,218627,3,23,5,3,47,677,3,5,19,3,5356783,139,3,837467,11,3,7,5,3,73,337,3,5,7,3,11,10143659,3] 1686994940956611 rfl))))

private lemma g155 : Span 155 155 :=
  pair 155 p3877048405466683 p3877048405467613 rfl rfl rfl rfl
    (odd_range_append (cur := 3877048405466685) (a := 232) (b := 232)
      (odd_range_append (cur := 3877048405466685) (a := 116) (b := 116)
      (odd_range_append (cur := 3877048405466685) (a := 58) (b := 58)
      (checkOddChunk_sound [3,11,1753,3,67477,5,3,23,1499243,3,5,53,3,405679,73,3,13,7,3,8999,5,3,19,11,3,5,485137,3,51637,13,3,7,937,3,11,5,3,1249,7,3,5,19,3,107,601,3,41,229,3,99761,5,3,7,23,3,5,11,3] 3877048405466685 rfl)
      (checkOddChunk_sound [18457,7,3,29963573,101,3,53,5,3,11,13,3,5,1063,3,7,209977,3,23,59,3,19,5,3,5591,89,3,5,149,3,181,11,3,5633807,2713817,3,7,5,3,131,19,3,5,7,3,521,1239533,3,1163,13,3,19181,5,3,347,443,3,5] 3877048405466801 rfl))
      (odd_range_append (cur := 3877048405466917) (a := 58) (b := 58)
      (checkOddChunk_sound [31,3,15101,17,3,44371,7,3,12113,5,3,37,41,3,5,71,3,11,83,3,7,178261,3,29,5,3,25626137,7,3,5,13,3,3537103,409,3,43,38206387,3,106453,5,3,7,79,3,5,47,3,101,7,3,11,193,3,41,5,3,13,1747] 3877048405466917 rfl)
      (checkOddChunk_sound [3,5,739,3,7,2691443,3,61,983,3,25449251,5,3,17,11,3,5,23,3,19,43,3,12184589,29,3,7,5,3,71,487,3,5,7,3,47,31,3,13,19,3,23,5,3,83,179,3,5,11,3,53,13,3,29,7,3,53527,5,3] 3877048405467033 rfl)))
      (odd_range_append (cur := 3877048405467149) (a := 116) (b := 116)
      (odd_range_append (cur := 3877048405467149) (a := 58) (b := 58)
      (checkOddChunk_sound [11,73,3,5,157,3,17,103,3,7,61,3,557,5,3,23884961,7,3,5,41,3,233,11,3,2034343,107,3,279593,5,3,7,13,3,5,67,3,811,7,3,31,17,3,113,5,3,1823,577,3,5,4723,3,7,29,3,3491,11,3,13] 3877048405467149 rfl)
      (checkOddChunk_sound [5,3,41,5399,3,5,1103,3,11,227,3,33479533,13,3,7,5,3,19,7481,3,5,7,3,29,1009531,3,79,317,3,10321,5,3,31121,17,3,5,19,3,13,23,3,11,7,3,2215013,5,3,691,370493,3,5,13,3,113909,71,3,7,121309] 3877048405467265 rfl))
      (odd_range_append (cur := 3877048405467381) (a := 58) (b := 58)
      (checkOddChunk_sound [3,37,5,3,23,7,3,5,2362909,3,151,131,3,47384189,8244329,3,11,5,3,7,547,3,5,29,3,673,7,3,127,23203,3,73,5,3,53,19,3,5,11,3,7,109,3,17,5953,3,1451,5,3,11,23,3,5,839,3,257,50292383,3] 3877048405467381 rfl)
      (checkOddChunk_sound [13,23063,3,7,5,3,331,103889,3,5,7,3,379,11,3,19,277,3,74929,5,3,97,102859,3,5,59,3,139,254623,3,389,7,3,89,5,3,17,47,3,5,967,3,6972863,20017997,3,7,11,3,2633,5,3,31,7,3,5,239,3,11] 3877048405467497 rfl))))

private lemma g156 : Span 156 156 :=
  pair 156 p2053649128145117 p2053649128146053 rfl rfl rfl rfl
    (odd_range_append (cur := 2053649128145119) (a := 233) (b := 234)
      (odd_range_append (cur := 2053649128145119) (a := 116) (b := 117)
      (odd_range_append (cur := 2053649128145119) (a := 58) (b := 58)
      (checkOddChunk_sound [1039,3,4561,5,3,257,11,3,5,59,3,43,487,3,13,199,3,7,5,3,103,25537,3,5,7,3,193,13,3,3109,12451,3,2969,5,3,36607,241,3,5,11,3,228881,1033,3,37,7,3,41,5,3,11,53,3,5,43,3,31,4327] 2053649128145119 rfl)
      (checkOddChunk_sound [3,7,9209,3,79,5,3,17,7,3,5,29543681,3,47,11,3,29,127,3,14437,5,3,7,37,3,5,19,3,4451,7,3,2531,552649,3,13,5,3,263,23,3,5,17,3,7,1672603,3,53,11,3,2039957,5,3,208961,139,3,5,1607,3] 2053649128145235 rfl))
      (odd_range_append (cur := 2053649128145351) (a := 58) (b := 59)
      (checkOddChunk_sound [11,3463,3,23,2316823,3,7,5,3,467,3739,3,5,7,3,13,29,3,371233,197767,3,953,5,3,43,19,3,5,13,3,733,919,3,11,7,3,179,5,3,37,1980103,3,5,233,3,29,126079,3,7,23,3,17,5,3,13,7,3,5] 2053649128145351 rfl)
      (checkOddChunk_sound [311,3,727,27751,3,19,31,3,11,5,3,7,59,3,5,34297,3,13831,7,3,151,101,3,10651,5,3,8831,17,3,5,11,3,7,3121,3,13,53,3,47,5,3,11,197,3,5,29,3,83,13,3,811,1957853,3,7,5,3,499,109,3] 2053649128145467 rfl)))
      (odd_range_append (cur := 2053649128145585) (a := 117) (b := 117)
      (odd_range_append (cur := 2053649128145585) (a := 58) (b := 59)
      (checkOddChunk_sound [5,7,3,19,11,3,59387,5266319,3,31,5,3,59,12739,3,5,3083,3,27215633,17,3,1091,7,3,23,5,3,1348133,13,3,5,397,3,37,1493,3,7,11,3,541,5,3,61,7,3,5,100213,3,11,277,3,251,5929633,3,13,5,3,7] 2053649128145585 rfl)
      (checkOddChunk_sound [1889,3,5,1699,3,101,7,3,79,13,3,433,5,3,3778651,29,3,5,1919149,3,7,19,3,11,73,3,3889,5,3,17,1730917,3,5,21963649,3,13,419,3,71,1307,3,7,5,3,29,11,3,5,7,3,89,96059,3,1831,151,3,11,5,3] 2053649128145701 rfl))
      (odd_range_append (cur := 2053649128145819) (a := 58) (b := 59)
      (checkOddChunk_sound [19,1013,3,5,17,3,2833,232091,3,563,7,3,1202081,5,3,13,31,3,5,11,3,17,23,3,7,41,3,37,5,3,11,7,3,5,131,3,8219,83,3,139,271,3,233,5,3,7,137,3,5,3547,3,14947,7,3,13,17,3,19] 2053649128145819 rfl)
      (checkOddChunk_sound [5,3,23586817,113083,3,5,37,3,7,13,3,4199189,107,3,17,5,3,36583,19,3,5,239,3,1249,103,3,191,11,3,7,5,3,9068533,23,3,5,7,3,11,47,3,109,223,3,13163,5,3,1741,13,3,5,31,3,73,9756133,3,19,7,3] 2053649128145935 rfl))))

private lemma g157 : Span 157 157 :=
  pair 157 p10369943471405191 p10369943471406133 rfl rfl rfl rfl
    (odd_range_append (cur := 10369943471405193) (a := 235) (b := 235)
      (odd_range_append (cur := 10369943471405193) (a := 117) (b := 118)
      (odd_range_append (cur := 10369943471405193) (a := 58) (b := 59)
      (checkOddChunk_sound [3,5,17,3,107,7,3,37,19,3,43,5,3,13,11,3,5,29,3,7,157,3,151,41,3,11,5,3,3583,131,3,5,173,3,4450679,479,3,11113,23,3,7,5,3,53544901,37,3,5,7,3,7618549,31,3,13,17,3,556789,5,3] 10369943471405193 rfl)
      (checkOddChunk_sound [11,521,3,5,21407,3,41,13,3,105983,7,3,17,5,3,67,79,3,5,59,3,109,11,3,7,191,3,887,5,3,331,7,3,5,101,3,2582383,251761,3,1117,1051,3,467,5,3,7,13,3,5,23,3,2657,7,3,31,11,3,337,5] 10369943471405309 rfl))
      (odd_range_append (cur := 10369943471405427) (a := 59) (b := 59)
      (checkOddChunk_sound [3,37,53269,3,5,19,3,7,33479,3,73,149,3,13,5,3,29,127,3,5,1571,3,43,67,3,7937,13,3,7,5,3,47,18919,3,5,7,3,727,17,3,11,577,3,19,5,3,14627,259099,3,5,427369,3,13,1595513,3,17,7,3,563] 10369943471405427 rfl)
      (checkOddChunk_sound [5,3,12713,11,3,5,13,3,53,6665689,3,7,109,3,11,5,3,101,7,3,5,919,3,23,71,3,397,17981,3,31,5,3,7,1049,3,5,11,3,343601,7,3,19,107,3,29,5,3,11,2419679,3,5,2803,3,7,4673,3,79,449,3] 10369943471405545 rfl)))
      (odd_range_append (cur := 10369943471405663) (a := 117) (b := 118)
      (odd_range_append (cur := 10369943471405663) (a := 58) (b := 59)
      (checkOddChunk_sound [2539,5,3,83,89,3,5,47,3,1553,11,3,13,349,3,7,5,3,283,59,3,5,7,3,241,13,3,610567,167,3,91079,5,3,23,41,3,5,1373,3,17,1447,3,149,7,3,293,5,3,359,1873,3,5,421,3,11,53,3,7] 10369943471405663 rfl)
      (checkOddChunk_sound [19,3,539447,5,3,31,7,3,5,2441,3,97,7187,3,29,17,3,41,5,3,7,23,3,5,113,3,139,7,3,11,8101,3,13,5,3,89,31,3,5,40330079,3,7,40260313,3,23,13,3,37,5,3,53,11,3,5,179,3,2383,19,3] 10369943471405779 rfl))
      (odd_range_append (cur := 10369943471405897) (a := 59) (b := 59)
      (checkOddChunk_sound [713267,223,3,7,5,3,23029,17,3,5,7,3,13,29,3,108799,14688043,3,2301227,5,3,2683,1934837,3,5,11,3,2137,624737,3,61,7,3,17890237,5,3,11,1165873,3,5,41,3,29,101,3,7,2857,3,1619,5,3,13,7,3,5,19,3,4447,11] 10369943471405897 rfl)
      (checkOddChunk_sound [3,233,71,3,12963931,5,3,7,73,3,5,31,3,7754237,7,3,17,131639,3,47,5,3,41,491,3,5,199,3,7,43,3,13,11,3,19,5,3,345479,53,3,5,23,3,11,13,3,7949,139,3,7,5,3,277,19,3,5,7,3,79] 10369943471406015 rfl))))

private lemma g158 : Span 158 158 :=
  pair 158 p5806170698601659 p5806170698602607 rfl rfl rfl rfl
    (odd_range_append (cur := 5806170698601661) (a := 236) (b := 237)
      (odd_range_append (cur := 5806170698601661) (a := 118) (b := 118)
      (odd_range_append (cur := 5806170698601661) (a := 59) (b := 59)
      (checkOddChunk_sound [269,3,5,23,3,2101447,47,3,823,7,3,463,5,3,13,11,3,5,199,3,109,6090299,3,7,288317,3,11,5,3,41956129,7,3,5,26959,3,41,89,3,1801,103,3,31,5,3,7,233,3,5,11,3,2029,7,3,13,73,3,877,5,3] 5806170698601661 rfl)
      (checkOddChunk_sound [11,5381,3,5,292717,3,7,13,3,43,50147,3,29,5,3,79,113,3,5,618643,3,19,11,3,17,65537,3,7,5,3,281,419,3,5,7,3,23,3126679,3,9884159,19,3,347,5,3,1013,13,3,5,839,3,59,43,3,719,7,3,3181,5] 5806170698601779 rfl))
      (odd_range_append (cur := 5806170698601897) (a := 59) (b := 59)
      (checkOddChunk_sound [3,6659,163,3,5,189433,3,11,3677,3,7,29,3,13,5,3,17,7,3,5,479,3,487,23,3,251,13,3,8951,5,3,7,1030759,3,5,79,3,1907,7,3,11,10303,3,356141,5,3,23,31,3,5,17,3,7,77521,3,43149221,508097,3,37] 5806170698601897 rfl)
      (checkOddChunk_sound [5,3,36683,11,3,5,13,3,17,53,3,113,2239,3,7,5,3,19,61,3,5,7,3,73,119591,3,5987,283,3,61283,5,3,13,23,3,5,11,3,4297,29,3,131,7,3,107,5,3,11,191,3,5,59,3,101,3917,3,7,25387237,3] 5806170698602015 rfl)))
      (odd_range_append (cur := 5806170698602133) (a := 118) (b := 119)
      (odd_range_append (cur := 5806170698602133) (a := 59) (b := 59)
      (checkOddChunk_sound [17,5,3,53,7,3,5,67,3,29,11,3,13,653,3,19,5,3,7,20389,3,5,31,3,13784623,7,3,32107463,757,3,173,5,3,269,17,3,5,73,3,7,1511,3,233,11,3,41,5,3,167,127,3,5,47,3,11,2961577,3,2099,6659027] 5806170698602133 rfl)
      (checkOddChunk_sound [3,7,5,3,2557,13,3,5,7,3,15901,157,3,19,1594111,3,79,5,3,569,1152313,3,5,691,3,31,17,3,11,7,3,13,5,3,181,6337,3,5,6206341,3,47,1485889,3,7,13,3,3083,5,3,16067,7,3,5,23,3,71,31,3,563] 5806170698602251 rfl))
      (odd_range_append (cur := 5806170698602369) (a := 59) (b := 60)
      (checkOddChunk_sound [379,3,11,5,3,7,788779,3,5,41,3,13,7,3,643,43,3,23,5,3,409,2819,3,5,11,3,7,1153,3,683,19,3,3391,5,3,11,29,3,5,331,3,211,10465087,3,37,743,3,7,5,3,13,59,3,5,7,3,223,11,3] 5806170698602369 rfl)
      (checkOddChunk_sound [31,113,3,191,5,3,29,9109,3,5,17,3,63499,122219,3,8731,7,3,23663,5,3,887,37,3,5,239,3,17,19,3,7,11,3,163,5,3,6577,7,3,5,52667,3,11,13,3,89833,2969,3,24907,5,3,7,1193,3,5,97,3,75254609,7,3] 5806170698602487 rfl))))

private lemma g159 : Span 159 159 :=
  pair 159 p8909512917643439 p8909512917644393 rfl rfl rfl rfl
    (odd_range_append (cur := 8909512917643441) (a := 238) (b := 238)
      (odd_range_append (cur := 8909512917643441) (a := 119) (b := 119)
      (odd_range_append (cur := 8909512917643441) (a := 59) (b := 60)
      (checkOddChunk_sound [1861,3,5,61,3,95231,3041,3,7,11,3,44987,5,3,19,7,3,5,53939023,3,11,17,3,652957,37,3,29,5,3,7,5560433,3,5,13,3,47,7,3,17,491,3,607,5,3,71,509,3,5,41,3,7,449,3,11,271,3,401,5,3] 8909512917643441 rfl)
      (checkOddChunk_sound [13,31,3,5,2473,3,52837,73,3,1087,221303,3,7,5,3,15683,11,3,5,7,3,499,43,3,25563829,29,3,11,5,3,17,19,3,5,263,3,971,23,3,13,7,3,53,5,3,22921693,317,3,5,11,3,110819,13,3,7,2339,3,1367,5,3] 8909512917643559 rfl))
      (odd_range_append (cur := 8909512917643679) (a := 59) (b := 60)
      (checkOddChunk_sound [11,7,3,5,17,3,61,179,3,19,47,3,107,5,3,7,37,3,5,67,3,17,7,3,331,2539,3,139,5,3,14879,13,3,5,31,3,7,173,3,131,127,3,137,5,3,1753,23,3,5,239,3,529271,29,3,487,11,3,7,5] 8909512917643679 rfl)
      (checkOddChunk_sound [3,248371,1039,3,5,7,3,11,61,3,23,13,3,17,5,3,3599083,149,3,5,83,3,29,269,3,229,7,3,281,5,3,37,43,3,5,359,3,13,6679,3,7,1103,3,419,5,3,163,7,3,5,13,3,1429,12757421,3,34543,23,3,3286697,5] 8909512917643797 rfl)))
      (odd_range_append (cur := 8909512917643917) (a := 119) (b := 119)
      (odd_range_append (cur := 8909512917643917) (a := 59) (b := 60)
      (checkOddChunk_sound [3,7,11,3,5,6451,3,11399,7,3,773,151,3,11,5,3,13,59,3,5,29,3,7,19,3,15937,27729851,3,787,5,3,228211,47,3,5,11,3,587,17,3,75743,1399,3,7,5,3,11,73,3,5,7,3,13076831,21493,3,13,41,3,43] 8909512917643917 rfl)
      (checkOddChunk_sound [5,3,19,619,3,5,23,3,179,11,3,31,7,3,14292029,5,3,59,307,3,5,19,3,37,62697709,3,7,12373,3,23,5,3,173,7,3,5,1777,3,41,244199,3,2677,11,3,17047,5,3,7,13,3,5,181,3,11,7,3,673,100403,3,19] 8909512917644035 rfl))
      (odd_range_append (cur := 8909512917644155) (a := 59) (b := 60)
      (checkOddChunk_sound [5,3,653,431,3,5,89,3,7,53,3,36269,61,3,13,5,3,29,19,3,5,17,3,109,39290819,3,11,13,3,7,5,3,185077,94007,3,5,7,3,17,4574183,3,5003,71,3,31,5,3,35729,11,3,5,157,3,13,47,3,19,7,3] 8909512917644155 rfl)
      (checkOddChunk_sound [11,5,3,53,131,3,5,13,3,43,313,3,7,17,3,37,5,3,2267,7,3,5,11,3,532453,23,3,35149871,9941,3,17,5,3,7,87851149,3,5,9739,3,2753,7,3,41,36277,3,29,5,3,23,56333,3,5,37,3,7,11,3,67,331,3] 8909512917644273 rfl))))

private lemma g160 : Span 160 160 :=
  pair 160 p5146835719824811 p5146835719825771 rfl rfl rfl rfl
    (odd_range_append (cur := 5146835719824813) (a := 239) (b := 240)
      (odd_range_append (cur := 5146835719824813) (a := 119) (b := 120)
      (odd_range_append (cur := 5146835719824813) (a := 59) (b := 60)
      (checkOddChunk_sound [3,5,967,3,11,839,3,7,17,3,41,5,3,347,7,3,5,9463,3,13,103,3,197,47,3,17,5,3,7,86269,3,5,13,3,19,7,3,11,23,3,103291,5,3,31,181,3,5,1301,3,7,2791,3,101,19,3,277,5,3,13] 5146835719824813 rfl)
      (checkOddChunk_sound [11,3,5,4007,3,10074409,29,3,97,37,3,7,5,3,67,31,3,5,7,3,3271,59,3,6703,5237,3,17167,5,3,79,127,3,5,11,3,29,151,3,13,7,3,7988579,5,3,11,15182603,3,5,23,3,53,13,3,7,1230181,3,641,5,3,73] 5146835719824931 rfl))
      (odd_range_append (cur := 5146835719825051) (a := 60) (b := 60)
      (checkOddChunk_sound [7,3,5,59599069,3,7541921,11,3,17,293,3,23,5,3,7,9187,3,5,3449,3,59,7,3,37,1373,3,43,5,3,19,13,3,5,29,3,7,4001,3,61,11,3,14207,5,3,109,47,3,5,19,3,11,163,3,509,773,3,7,5,3,17] 5146835719825051 rfl)
      (checkOddChunk_sound [37,3,5,7,3,607,6514817,3,173,13,3,223,5,3,317,197479,3,5,497771,3,23,1213,3,11,7,3,19,5,3,11744273,83,3,5,17,3,13,41,3,7,61,3,367,5,3,42667,7,3,5,13,3,17,241,3,8963,68279,3,11,5,3,7] 5146835719825171 rfl)))
      (odd_range_append (cur := 5146835719825291) (a := 120) (b := 120)
      (odd_range_append (cur := 5146835719825291) (a := 60) (b := 60)
      (checkOddChunk_sound [29,3,5,15919,3,331,7,3,1014989,9684707,3,211,5,3,13,101,3,5,11,3,7,31,3,19,17,3,1527371,5,3,11,239,3,5,109,3,43,2677,3,5009,102043,3,7,5,3,17599,107,3,5,7,3,1307,11,3,13,157,3,271,5,3,3558223] 5146835719825291 rfl)
      (checkOddChunk_sound [89,3,5,193,3,113,13,3,2129,7,3,140411,5,3,167,17,3,5,43,3,19,2861,3,7,11,3,79,5,3,2875871,7,3,5,277,3,11,149,3,23,19,3,61,5,3,7,13,3,5,1459,3,4055833,7,3,47,31,3,29,5,3,97] 5146835719825411 rfl))
      (odd_range_append (cur := 5146835719825531) (a := 60) (b := 60)
      (checkOddChunk_sound [51287,3,5,45292711,3,7,17,3,11,53411,3,13,5,3,713281,53,3,5,1049,3,41,701,3,17,13,3,7,5,3,89,11,3,5,7,3,139,19,3,151,124493,3,11,5,3,43,79,3,5,3343,3,13,73,3,2593,7,3,31,5,3,4289] 5146835719825531 rfl)
      (checkOddChunk_sound [263,3,5,11,3,23455759,179,3,7,419,3,13109,5,3,11,7,3,5,233,3,7640749,2382701,3,29,7577,3,191,5,3,7,995623,3,5,19,3,1481,7,3,2179,83,3,281,5,3,1249,2459,3,5,17,3,7,127,3,20186461,829,3,23,5,3,499] 5146835719825651 rfl))))

private lemma g161 : Span 161 161 :=
  pair 161 p5158509484643071 p5158509484644037 rfl rfl rfl rfl
    (odd_range_append (cur := 5158509484643073) (a := 241) (b := 241)
      (odd_range_append (cur := 5158509484643073) (a := 120) (b := 121)
      (odd_range_append (cur := 5158509484643073) (a := 60) (b := 60)
      (checkOddChunk_sound [3,5,71,3,7,173,3,59,3323,3,719,5,3,13,83,3,5,17,3,31,199,3,19,11,3,7,5,3,6902657,41,3,5,7,3,11,23,3,367,31817,3,157,5,3,34072771,19333,3,5,14485879,3,1999,31,3,13,7,3,839,5,3,23,5821687] 5158509484643073 rfl)
      (checkOddChunk_sound [3,5,457,3,101,13,3,7,17,3,41,5,3,71,7,3,5,271,3,19,3167,3,163,29,3,17,5,3,7,11,3,5,3583,3,263,7,3,43,19,3,11,5,3,47,13,3,5,53,3,7,1738129,3,29,1319,3,128113,5,3,1229,17] 5158509484643193 rfl))
      (odd_range_append (cur := 5158509484643313) (a := 60) (b := 61)
      (checkOddChunk_sound [3,5,11,3,283,59,3,23,139,3,7,5,3,11,6985403,3,5,7,3,229,43,3,1027421,13,3,16803169,5,3,209857,15541,3,5,41,3,20101,11,3,151,7,3,53,5,3,34284527,3557,3,5,503,3,13,17,3,7,23,3,1193,5,3,173,7] 5158509484643313 rfl)
      (checkOddChunk_sound [3,5,13,3,59,8790919,3,17,11,3,2099,5,3,7,32987,3,5,47,3,11,7,3,5737,1123,3,31,5,3,13,73,3,5,19,3,7,71,3,3319,18380759,3,1423,5,3,383,27743,3,5,926617,3,127,1619,3,11,2297,3,7,5,3,17,191,3] 5158509484643433 rfl)))
      (odd_range_append (cur := 5158509484643555) (a := 120) (b := 121)
      (odd_range_append (cur := 5158509484643555) (a := 60) (b := 60)
      (checkOddChunk_sound [5,7,3,47,163,3,13,37,3,19,5,3,1459,11,3,5,29,3,48732389,13,3,877,7,3,11,5,3,25606051,19,3,5,17,3,113489,41,3,7,18694399,3,61,5,3,401,7,3,5,11,3,17,5059,3,349,72977,3,353,5,3,7,13,3] 5158509484643555 rfl)
      (checkOddChunk_sound [5,59,3,269,7,3,19,151,3,67,5,3,193,52289,3,5,3880771,3,7,11,3,37,17,3,13,5,3,20123,31,3,5,2837,3,23,128321,3,81967,13,3,7,5,3,2036473,29,3,5,7,3,8101,117193,3,823,11,3,43,5,3,150617,37,3] 5158509484643675 rfl))
      (odd_range_append (cur := 5158509484643795) (a := 60) (b := 61)
      (checkOddChunk_sound [5,3527,3,11,7219,3,101,7,3,7459,5,3,29,17,3,5,13,3,1489321,23,3,7,19,3,47,5,3,3347,7,3,5,491,3,251,563,3,11,41,3,223,5,3,7,367,3,5,167,3,64319867,7,3,2767,13054913,3,419,5,3,199,11,3] 5158509484643795 rfl)
      (checkOddChunk_sound [5,31,3,7,17,3,64592449,71,3,11,5,3,37,317,3,5,1523,3,41,19,3,13,2100893,3,7,5,3,239,23,3,5,7,3,28163,13,3,1171,599,3,29,5,3,11,103,3,5,137,3,1092389,37,3,23,7,3,557,5,3,19,47,3,5] 5158509484643915 rfl))))

private lemma g162 : Span 162 162 :=
  pair 162 p4452510040366189 p4452510040367161 rfl rfl rfl rfl
    (odd_range_append (cur := 4452510040366191) (a := 242) (b := 243)
      (odd_range_append (cur := 4452510040366191) (a := 121) (b := 121)
      (odd_range_append (cur := 4452510040366191) (a := 60) (b := 61)
      (checkOddChunk_sound [3,13,5,3,7,11,3,5,283,3,179,7,3,3943,13,3,11,5,3,151,41,3,5,17,3,7,83,3,587,1021,3,19,5,3,32561,53,3,5,11,3,13,10613353,3,61,11311,3,7,5,3,11,19,3,5,7,3,16657,128833,3,77587,101] 4452510040366191 rfl)
      (checkOddChunk_sound [3,41,5,3,31,29,3,5,10169,3,653,11,3,67,7,3,331,5,3,13,127,3,5,43,3,23,21253093,3,7,139,3,17,5,3,29,7,3,5,167,3,991,6221,3,2671,11,3,59,5,3,7,251,3,5,659,3,11,7,3,13,95813,3] 4452510040366311 rfl))
      (odd_range_append (cur := 4452510040366433) (a := 60) (b := 61)
      (checkOddChunk_sound [1979,5,3,661,17,3,5,229,3,7,13,3,881,1091,3,269057,5,3,307,67,3,5,41,3,19,89,3,11,16193,3,7,5,3,23,1009,3,5,7,3,101,3052451,3,47,19,3,2477,5,3,43,11,3,5,71,3,401,17,3,577,7,3] 4452510040366433 rfl)
      (checkOddChunk_sound [11,5,3,41,3671,3,5,31,3,4851173,45077,3,7,53,3,13,5,3,37,7,3,5,11,3,79,211,3,4797263,13,3,23719,5,3,7,353,3,5,133051,3,181,7,3,23,59,3,61,5,3,59915951,10282427,3,5,26428007,3,7,11,3,113,29,3,73] 4452510040366553 rfl)))
      (odd_range_append (cur := 4452510040366675) (a := 121) (b := 122)
      (odd_range_append (cur := 4452510040366675) (a := 60) (b := 61)
      (checkOddChunk_sound [5,3,17,163,3,5,13,3,31,1861,3,1043351,9887,3,7,5,3,19,18013,3,5,7,3,167,41,3,29,11,3,6841,5,3,13,83,3,5,17,3,11,31,3,59,7,3,9199,5,3,12670963,1693,3,5,2557351,3,17,919,3,7,449,3,64081] 4452510040366675 rfl)
      (checkOddChunk_sound [5,3,47,7,3,5,271,3,37,137,3,11,73,3,19,5,3,7,15269,3,5,233,3,647,7,3,2273,17,3,4074443,5,3,127,11,3,5,23,3,7,43,3,31,97,3,11,5,3,2333,39838787,3,5,53,3,29,1867,3,83,5492567,3,7,5] 4452510040366795 rfl))
      (odd_range_append (cur := 4452510040366917) (a := 61) (b := 61)
      (checkOddChunk_sound [3,313,13,3,5,7,3,1489,131,3,19,31,3,4157,5,3,11,17,3,5,21139,3,431,71,3,1129,7,3,13,5,3,157,12899897,3,5,47,3,103,11,3,7,13,3,53,5,3,61,7,3,5,29,3,1063,13751,3,379,491,3,37,5,3] 4452510040366917 rfl)
      (checkOddChunk_sound [7,3719,3,5,50651,3,13,7,3,373,11,3,31,5,3,4139,821,3,5,13,3,7,307,3,17,19,3,1804391,5,3,407119,17989,3,5,37,3,59,127,3,101,107,3,7,5,3,13,43,3,5,7,3,67,23,3,11,294131,3,389,5,3,1819387] 4452510040367039 rfl))))

private lemma g163 : Span 163 163 :=
  pair 163 p12040807275386881 p12040807275387859 rfl rfl rfl rfl
    (odd_range_append (cur := 12040807275386883) (a := 244) (b := 244)
      (odd_range_append (cur := 12040807275386883) (a := 122) (b := 122)
      (odd_range_append (cur := 12040807275386883) (a := 61) (b := 61)
      (checkOddChunk_sound [3,5,17,3,251,47,3,7,239,3,13,5,3,41,7,3,5,31,3,17,11,3,593,13,3,103,5,3,7,383,3,5,64179757,3,3803,7,3,2287,23,3,19,5,3,109,83,3,5,29,3,7,22846661,3,43,11,3,101,5,3,211,19,3] 12040807275386883 rfl)
      (checkOddChunk_sound [5,13,3,11,631,3,18587,89,3,7,5,3,67,43867,3,5,7,3,31,53,3,248243,1063,3,73,5,3,13,4205371,3,5,1289,3,805967,41,3,11,7,3,107801227,5,3,19447,17,3,5,23,3,4035523,31,3,7,467,3,719,5,3,509,7,3,5] 12040807275387005 rfl))
      (odd_range_append (cur := 12040807275387127) (a := 61) (b := 61)
      (checkOddChunk_sound [421,3,1103,3203,3,13,103,3,11,5,3,7,29,3,5,8893,3,4519,7,3,775681,307,3,578401,5,3,283,37,3,5,11,3,7,17,3,89,73,3,5209,5,3,11,113,3,5,6569,3,84407,9479,3,17,19,3,7,5,3,71,13,3,5,7] 12040807275387127 rfl)
      (checkOddChunk_sound [3,403661,11,3,2389,137,3,97,5,3,47,46817,3,5,197,3,23,107,3,1182023,7,3,13,5,3,263,409,3,5,479,3,2647,59870257,3,7,11,3,997,5,3,17,7,3,5,77906351,3,11,19,3,32563,373,3,2207,5,3,7,53,3,5,53699,3] 12040807275387249 rfl)))
      (odd_range_append (cur := 12040807275387371) (a := 122) (b := 122)
      (odd_range_append (cur := 12040807275387371) (a := 61) (b := 61)
      (checkOddChunk_sound [13,7,3,239,1613,3,29,5,3,16763,79,3,5,13,3,7,37,3,11,589349,3,31,5,3,19,211,3,5,1667,3,17,38629807,3,113,38817271,3,7,5,3,13,11,3,5,7,3,66463,956273,3,53,83,3,11,5,3,191,839,3,5,45817,3,73] 12040807275387371 rfl)
      (checkOddChunk_sound [131,3,107,7,3,43,5,3,41017,23,3,5,11,3,661,71,3,7,60366679,3,17,5,3,11,7,3,5,199,3,37,13,3,23,81551,3,59,5,3,7,19,3,5,823,3,2729,7,3,6547,43,3,670919,5,3,31,17,3,5,160907,3,7,2467] 12040807275387493 rfl))
      (odd_range_append (cur := 12040807275387615) (a := 61) (b := 61)
      (checkOddChunk_sound [3,811,1003097,3,109,5,3,287681,13,3,5,73,3,1259,6323,3,19,11,3,7,5,3,347,31,3,5,7,3,11,29,3,463,53,3,13,5,3,310547,5716157,3,5,61,3,1699,17,3,79,7,3,349,5,3,151,439,3,5,67003,3,29,52807063,3] 12040807275387615 rfl)
      (checkOddChunk_sound [7,47,3,26251,5,3,7746181,7,3,5,103,3,13,7417,3,74401361,13014193,3,37,5,3,7,11,3,5,13,3,5323,7,3,2753,19,3,11,5,3,52666123,41,3,5,3198659,3,7,1429,3,4051,7823,3,23,5,3,13,109,3,5,11,3,673,6361,3,8387] 12040807275387737 rfl))))

private lemma g164 : Span 164 164 :=
  pair 164 p11666708491143997 p11666708491144981 rfl rfl rfl rfl
    (odd_range_append (cur := 11666708491143999) (a := 245) (b := 246)
      (odd_range_append (cur := 11666708491143999) (a := 122) (b := 123)
      (odd_range_append (cur := 11666708491143999) (a := 61) (b := 61)
      (checkOddChunk_sound [3,19,11,3,7,35742227,3,23,5,3,41,7,3,5,71,3,13,139,3,337,19,3,61,5,3,7,797,3,5,13,3,227,7,3,9156071,11,3,107,5,3,563,103,3,5,4903,3,7,233,3,109,983,3,113,5,3,13,157,3,5,17,3] 11666708491143999 rfl)
      (checkOddChunk_sound [67,47,3,1123,421,3,7,5,3,829267,59,3,5,7,3,17,19,3,11,2393,3,37,5,3,31,53,3,5,2389,3,7951,41,3,13,7,3,54559,5,3,79,11,3,5,181,3,211,13,3,7,17,3,11,5,3,19,7,3,5,37,3,643] 11666708491144121 rfl))
      (odd_range_append (cur := 11666708491144243) (a := 61) (b := 62)
      (checkOddChunk_sound [23,3,66097589,94635419,3,17,5,3,7,263,3,5,11,3,168631,7,3,53,73,3,7681,5,3,11,13,3,5,30557,3,7,16177883,3,1279,3095791,3,97,5,3,47863649,17,3,5,2287,3,197,11,3,491,1511,3,7,5,3,29,163,3,5,7,3,89,81806341] 11666708491144243 rfl)
      (checkOddChunk_sound [3,278671,13,3,607,5,3,151,19,3,5,27361,3,43,439381,3,8693,7,3,191,5,3,61,17089601,3,5,31,3,11,17,3,7,41,3,169111,5,3,405827,7,3,5,13,3,457,71,3,17,37,3,8293,5,3,7,10631,3,5,43,3,131,7,3,11] 11666708491144365 rfl)))
      (odd_range_append (cur := 11666708491144489) (a := 123) (b := 123)
      (odd_range_append (cur := 11666708491144489) (a := 61) (b := 62)
      (checkOddChunk_sound [53,3,103,5,3,13,107,3,5,97,3,7,3144469,3,137,23,3,29,5,3,1014113,11,3,5,499,3,31,206237,3,27600493,3334411,3,7,5,3,17,283,3,5,7,3,19,1759,3,13,60767981,3,13974677,5,3,139,179,3,5,11,3,27209219,13,3,37,7] 11666708491144489 rfl)
      (checkOddChunk_sound [3,59,5,3,11,39744781,3,5,17,3,83,211,3,7,29,3,2053,5,3,43,7,3,5,23,3,17,11,3,128861,29231,3,79,5,3,7,13,3,5,47,3,1303,7,3,29,103,3,23,5,3,1917667,337,3,5,73,3,7,19,3,31,11,3,13] 11666708491144611 rfl))
      (odd_range_append (cur := 11666708491144735) (a := 61) (b := 62)
      (checkOddChunk_sound [5,3,157,23269,3,5,46061063,3,11,613,3,41,13,3,7,5,3,11257,1543,3,5,7,3,47,313,3,263,31,3,1399,5,3,19,149,3,5,53,3,13,29,3,11,7,3,2473,5,3,37,17,3,5,13,3,23,11491,3,7,59,3,61231,5] 11666708491144735 rfl)
      (checkOddChunk_sound [3,409,7,3,5,139,3,29,821,3,99082391,71,3,11,5,3,7,24239,3,5,61,3,199,7,3,43,1657,3,19,5,3,587,41,3,5,11,3,7,17,3,2731,32579,3,3373,5,3,11,19,3,5,583189,3,101,83,3,13,47,3,7,5,3,23] 11666708491144857 rfl))))

private lemma g165 : Span 165 165 :=
  pair 165 p2764496039544377 p2764496039545367 rfl rfl rfl rfl
    (odd_range_append (cur := 2764496039544379) (a := 247) (b := 247)
      (odd_range_append (cur := 2764496039544379) (a := 123) (b := 124)
      (odd_range_append (cur := 2764496039544379) (a := 61) (b := 62)
      (checkOddChunk_sound [7,3,12641,5,3,53,67,3,5,2357,3,2798933,1171,3,7,23666369,3,3769,5,3,163,7,3,5,29,3,331,17,3,11,23,3,43,5,3,7,2791,3,5,16237489,3,241,7,3,17,765131,3,13,5,3,31,11,3,5,19,3,7,9851,3,41,13] 2764496039544379 rfl)
      (checkOddChunk_sound [3,11,5,3,24977,223,3,5,1973,3,2801,37,3,1747,43,3,7,5,3,1847,31,3,5,7,3,13,307,3,103,3499,3,19,5,3,11,246473,3,5,13,3,283,101,3,8387,7,3,59,5,3,1301,19,3,5,23696719,3,97,11,3,7,4349,3,23] 2764496039544501 rfl))
      (odd_range_append (cur := 2764496039544625) (a := 62) (b := 62)
      (checkOddChunk_sound [5,3,13,7,3,5,17,3,84481,80309,3,1381,10591297,3,1266079,5,3,7,41,3,5,3539,3,17,7,3,19,11,3,263,5,3,811,1013,3,5,156511,3,7,5260337,3,13,659,3,593,5,3,149,1297,3,5,31,3,3607,13,3,151,17,3,7,5,3] 2764496039544625 rfl)
      (checkOddChunk_sound [79,73,3,5,7,3,23,103,3,11,6449,3,17,5,3,227,137341,3,5,43,3,19,67,3,4129,7,3,233,5,3,16264051,11,3,5,107,3,71,2671,3,7,19,3,11,5,3,20448853,7,3,5,48334703,3,31,23,3,89,83267,3,13,5,3,7,2677] 2764496039544749 rfl)))
      (odd_range_append (cur := 2764496039544873) (a := 123) (b := 124)
      (odd_range_append (cur := 2764496039544873) (a := 61) (b := 62)
      (checkOddChunk_sound [3,5,11,3,1230367,7,3,78893,13,3,37,5,3,11,7455499,3,5,41,3,7,31,3,1295611,53,3,131,5,3,1913,653,3,5,18859,3,13,11,3,59,29,3,7,5,3,43,1811,3,5,7,3,83,20515361,3,17,19441,3,769,5,3,41,23,3] 2764496039544873 rfl)
      (checkOddChunk_sound [5,11856659,3,389,509,3,29,7,3,4651,5,3,13,22651,3,5,523,3,11,569,3,7,151,3,73,5,3,75731,7,3,5,19,3,67,349,3,28513,563,3,503,5,3,7,26209319,3,5,257,3,439,7,3,11,31,3,51413,5,3,443,5669,3,5,31521229] 2764496039544995 rfl))
      (odd_range_append (cur := 2764496039545119) (a := 62) (b := 62)
      (checkOddChunk_sound [3,7,13,3,2767,23,3,19,5,3,24517,11,3,5,17,3,293,41,3,1593299,211,3,7,5,3,7189669,19,3,5,7,3,17,59,3,5890459,37,3,97,5,3,61,13,3,5,11,3,5701,89,3,43,7,3,31,5,3,11,3313,3,5,53,3,27286213] 2764496039545119 rfl)
      (checkOddChunk_sound [1009,3,7,17,3,13,5,3,6529,7,3,5,23,3,34253,11,3,3077839,13,3,17,5,3,7,1523429,3,5,29,3,59,7,3,157,1091,3,23,5,3,47,61,3,5,16605803,3,7,599,3,37,11,3,53,5,3,727,17,3,5,13,3,11,359,3] 2764496039545243 rfl))))

private lemma g166 : Span 166 166 :=
  pair 166 p14693181579822451 p14693181579823447 rfl rfl rfl rfl
    (odd_range_append (cur := 14693181579822453) (a := 248) (b := 249)
      (odd_range_append (cur := 14693181579822453) (a := 124) (b := 124)
      (odd_range_append (cur := 14693181579822453) (a := 62) (b := 62)
      (checkOddChunk_sound [3,5,271,3,9337,1171,3,1559,4967,3,7,5,3,17,97729,3,5,7,3,10453,11,3,67,13,3,31,5,3,199,367,3,5,613,3,499,37,3,69223229,7,3,12911,5,3,229,32160367,3,5,17,3,13,102407,3,7,11,3,113,5,3,19,7,3,5] 14693181579822453 rfl)
      (checkOddChunk_sound [13,3,11,228737,3,141529,149,3,5273,5,3,7,79,3,5,19,3,43,7,3,13241,47,3,29,5,3,13,67,3,5,23,3,7,227,3,11,17,3,19571,5,3,41,3607,3,5,83,3,37,173,3,1567,101,3,7,5,3,31,11,3,5,7,3] 14693181579822577 rfl))
      (odd_range_append (cur := 14693181579822701) (a := 62) (b := 62)
      (checkOddChunk_sound [661,18672133,3,13,534241,3,11,5,3,1021,19,3,5,77687,3,181,13,3,139,7,3,53,5,3,5237,17,3,5,11,3,1289,1627,3,7,27581549,3,1429,5,3,11,7,3,5,307,3,804283,6007,3,19,131,3,61,5,3,7,13,3,5,313,3,23,7] 14693181579822701 rfl)
      (checkOddChunk_sound [3,26636653,73,3,83,5,3,36902039,109,3,5,509,3,7,17,3,1233539,59,3,13,5,3,43,223,3,5,16183487,3,101,51941,3,17,11,3,7,5,3,67,47,3,5,7,3,11,23,3,79,55597943,3,151,5,3,1191739,89,3,5,31,3,13,6876319,3,263] 14693181579822825 rfl)))
      (odd_range_append (cur := 14693181579822949) (a := 124) (b := 125)
      (odd_range_append (cur := 14693181579822949) (a := 62) (b := 62)
      (checkOddChunk_sound [7,3,19717,5,3,23,643,3,5,13,3,29,349,3,7,797,3,947,5,3,17,7,3,5,229,3,433,3307,3,26759,463,3,3361,5,3,7,11,3,5,20581367,3,54311,7,3,383,1873,3,11,5,3,163,23,3,5,17,3,7,19,3,21649,41,3] 14693181579822949 rfl)
      (checkOddChunk_sound [1697321,5,3,179,5279,3,5,11,3,17,181,3,13,94483,3,7,5,3,11,97,3,5,7,3,73,13,3,43,388699,3,529393,5,3,19,8831,3,5,1013,3,41,11,3,8233,7,3,27061,5,3,61,31966469,3,5,19,3,8753,47,3,7,23,3,17,5] 14693181579823073 rfl))
      (odd_range_append (cur := 14693181579823197) (a := 62) (b := 63)
      (checkOddChunk_sound [3,461,7,3,5,239,3,389,43,3,2437,11,3,241,5,3,7,8209,3,5,957773,3,11,7,3,31,928399,3,13,5,3,1699,17,3,5,73,3,7,53,3,47,13,3,4373,5,3,2422531,19,3,5,103,3,67,2797,3,11,31,3,7,5,3,29] 14693181579823197 rfl)
      (checkOddChunk_sound [1223,3,5,7,3,13,18127,3,37,431533,3,547,5,3,36637,11,3,5,13,3,2857,17,3,19,7,3,11,5,3,53,36048839,3,5,107,3,79,269,3,7,599,3,26943139,5,3,13,7,3,5,11,3,1277,353,3,2593,467,3,31,5,3,7,211,3,5] 14693181579823321 rfl))))

private lemma g167 : Span 167 167 :=
  pair 167 p14595374896200821 p14595374896201823 rfl rfl rfl rfl
    (odd_range_append (cur := 14595374896200823) (a := 250) (b := 250)
      (odd_range_append (cur := 14595374896200823) (a := 125) (b := 125)
      (odd_range_append (cur := 14595374896200823) (a := 62) (b := 63)
      (checkOddChunk_sound [43,3,19,23,3,7,5,3,13,71,3,5,7,3,17,1569301,3,11,83,3,47,5,3,67,1187,3,5,35573,3,37,113179621,3,41357,7,3,6353863,5,3,521,11,3,5,971,3,59,311,3,7,17,3,11,5,3,2044561,7,3,5,107,3,19,13,3] 14595374896200823 rfl)
      (checkOddChunk_sound [61,81119,3,17,5,3,7,486839,3,5,11,3,31,7,3,110821,19,3,71,5,3,11,3299,3,5,5791,3,7,67,3,800143,561367,3,23,5,3,53121071,13,3,5,229,3,313,11,3,4219,41,3,7,5,3,73,47,3,5,7,3,5407,7898791,3,389,61,3] 14595374896200947 rfl))
      (odd_range_append (cur := 14595374896201073) (a := 62) (b := 63)
      (checkOddChunk_sound [13,5,3,15649,43,3,5,1105063,3,31822481,19,3,127,7,3,37,5,3,79,97,3,5,457,3,11,17,3,7,12019531,3,29,5,3,571,7,3,5,59,3,13,347,3,17,4701841,3,127979,5,3,7,103,3,5,13,3,147289,7,3,11,414269,3,20693891,5] 14595374896201073 rfl)
      (checkOddChunk_sound [3,6607,38783,3,5,19,3,7,53335991,3,563,31,3,1451,5,3,13,11,3,5,128351,3,53,23,3,139,29,3,7,5,3,17,653,3,5,7,3,67,153113,3,2897,9817,3,19,5,3,23,42173539,3,5,11,3,52157057,10091947,3,13,7,3,61,5,3,11,19] 14595374896201197 rfl)))
      (odd_range_append (cur := 14595374896201323) (a := 125) (b := 125)
      (odd_range_append (cur := 14595374896201323) (a := 62) (b := 63)
      (checkOddChunk_sound [3,5,17,3,1279,13,3,7,43,3,31,5,3,116306587,7,3,5,83,3,17,11,3,41,359,3,1109,5,3,7,23,3,5,10687,3,109,7,3,19,37,3,2281,5,3,71,13,3,5,8753,3,7,29,3,23,11,3,149,5,3,4283,1976081,3,5] 14595374896201323 rfl)
      (checkOddChunk_sound [2017,3,11,53,3,223,197,3,7,5,3,8230253,179,3,5,7,3,29,17807,3,73,13,3,13600193,5,3,97,59,3,5,263,3,19,131,3,11,7,3,83,5,3,31,17,3,5,1031,3,13,419,3,7,19,3,191,5,3,53,7,3,5,13,3,337] 14595374896201447 rfl))
      (odd_range_append (cur := 14595374896201573) (a := 62) (b := 63)
      (checkOddChunk_sound [443777,3,839,107,3,11,5,3,7,31,3,5,29,3,5287277,7,3,1019,109,3,41,5,3,13,37,3,5,11,3,7,17,3,17240359,46643,3,3359,5,3,11,1129,3,5,23,3,1093,19,3,17,557,3,7,5,3,61,251,3,5,7,3,28579,11,3] 14595374896201573 rfl)
      (checkOddChunk_sound [13,2141,3,23,5,3,47,239,3,5,87796217,3,2383,13,3,15227,7,3,135661,5,3,19,79,3,5,2593,3,79873,1091,3,7,11,3,5772983,5,3,17,7,3,5,19,3,11,29670911,3,61231,103,3,107,5,3,7,13,3,5,67,3,317,7,3,2477,7321,3] 14595374896201697 rfl))))

private lemma g168 : Span 168 168 :=
  pair 168 p5356763933625179 p5356763933626187 rfl rfl rfl rfl
    (odd_range_append (cur := 5356763933625181) (a := 251) (b := 252)
      (odd_range_append (cur := 5356763933625181) (a := 125) (b := 126)
      (odd_range_append (cur := 5356763933625181) (a := 62) (b := 63)
      (checkOddChunk_sound [7,3,5,41,3,1601,359,3,61,853,3,11,5,3,7,17,3,5,7489,3,13,7,3,179,3162059,3,3109,5,3,103,37,3,5,11,3,7,271,3,47,139,3,53,5,3,11,870517,3,5,163,3,283,30529,3,1493,10433,3,7,5,3,13,367,3] 5356763933625181 rfl)
      (checkOddChunk_sound [5,7,3,17513533,11,3,337,61,3,19,5,3,31,89,3,5,251,3,1483,23,3,17,7,3,7639,5,3,79,19,3,5,1489,3,569,11239,3,7,11,3,20063,5,3,23,7,3,5,2015011,3,11,13,3,43,29,3,83,5,3,7,22067,3,5,71,3] 5356763933625305 rfl))
      (odd_range_append (cur := 5356763933625431) (a := 63) (b := 63)
      (checkOddChunk_sound [233,7,3,19,199,3,157,5,3,17,47798021,3,5,3767,3,7,37,3,11,131,3,8523143,5,3,3834251,13,3,5,414949,3,67,43,3,1901,1543,3,7,5,3,89,11,3,5,7,3,15193,499,3,23,601,3,11,5,3,47,643,3,5,47017,3,17,19477,3] 5356763933625431 rfl)
      (checkOddChunk_sound [1279,7,3,61,5,3,71,431,3,5,11,3,53,29,3,7,19,3,15104861,5,3,11,7,3,5,32909,3,13,419,3,787,17,3,15064849,5,3,7,269,3,5,13,3,29,7,3,7297,347,3,17,5,3,2053,101,3,5,113,3,7,239,3,59,41,3] 5356763933625557 rfl)))
      (odd_range_append (cur := 5356763933625683) (a := 126) (b := 126)
      (odd_range_append (cur := 5356763933625683) (a := 63) (b := 63)
      (checkOddChunk_sound [281,5,3,13,7211,3,5,1319,3,31,19,3,173,11,3,7,5,3,1101929,17,3,5,7,3,11,1213,3,137,14699,3,3420427,5,3,307,43,3,5,23,3,41,31,3,13,7,3,599,5,3,19,883,3,5,461,3,733289,13,3,7,619,3,23,5,3] 5356763933625683 rfl)
      (checkOddChunk_sound [3413,7,3,5,19,3,47,17,3,4133,2795593,3,37,5,3,7,11,3,5,97,3,186707,7,3,17,6353,3,11,5,3,1887283,13,3,5,509,3,7,379,3,31,168527,3,19,5,3,53,547,3,5,11,3,83,59,3,1103,331,3,7,5,3,11,19,3] 5356763933625809 rfl))
      (odd_range_append (cur := 5356763933625935) (a := 63) (b := 63)
      (checkOddChunk_sound [5,7,3,23,179,3,6039749,13,3,487,5,3,17,573497,3,5,44053,3,107,11,3,641,7,3,12102403,5,3,29,79,3,5,929,3,13,64055671,3,7,43,3,1039,5,3,159673,7,3,5,13,3,59,23,3,8461,11,3,73,5,3,7,61,3,5,6779,3] 5356763933625935 rfl)
      (checkOddChunk_sound [11,7,3,4967,58111,3,31,5,3,13,1049,3,5,433,3,7,127,3,293,9397,3,47,5,3,100153,53,3,5,733,3,19,977,3,11,17,3,7,5,3,291743,577,3,5,7,3,239,197,3,13,19,3,17,5,3,269,11,3,5,191,3,43,13,3] 5356763933626061 rfl))))

private lemma g169 : Span 169 169 :=
  pair 169 p13206732046682519 p13206732046683533 rfl rfl rfl rfl
    (odd_range_append (cur := 13206732046682521) (a := 253) (b := 253)
      (odd_range_append (cur := 13206732046682521) (a := 126) (b := 127)
      (odd_range_append (cur := 13206732046682521) (a := 63) (b := 63)
      (checkOddChunk_sound [683,3,5,143467,3,7,173,3,11,977,3,67,5,3,29,13,3,5,809,3,23771897,619,3,109,87886417,3,7,5,3,12199669,11,3,5,7,3,79,17,3,61,23,3,11,5,3,379,874957,3,5,1619,3,1117,19,3,17,7,3,607363,5,3,139,181,3,5] 13206732046682521 rfl)
      (checkOddChunk_sound [11,3,2187919,769,3,7,179,3,229,5,3,11,7,3,5,67,3,13,47,3,233,31,3,171233,5,3,7,7365119,3,5,13,3,431,7,3,31883,61,3,29,5,3,17,307,3,5,19,3,7,73,3,23023271,79,3,83,5,3,13,43,3,5,372523,3,103] 13206732046682647 rfl))
      (odd_range_append (cur := 13206732046682773) (a := 63) (b := 64)
      (checkOddChunk_sound [227,3,47,11,3,7,5,3,59,41,3,5,7,3,11,8297,3,349,63627589,3,19,5,3,631,2879563,3,5,199,3,17,7041631,3,13,7,3,149,5,3,19665647,19,3,5,445183,3,113,13,3,7,1417561,3,41,5,3,173,7,3,5,659,3,131,107307331,3,29] 13206732046682773 rfl)
      (checkOddChunk_sound [17,3,1424261,5,3,7,11,3,5,139,3,23,7,3,19,523,3,11,5,3,34511,13,3,5,2687,3,7,1179583,3,1601,22691,3,61,5,3,569,89,3,5,11,3,191,167,3,2269,241,3,7,5,3,11,17,3,5,7,3,571,23,3,179,13,3,5644679,5] 13206732046682899 rfl)))
      (odd_range_append (cur := 13206732046683027) (a := 126) (b := 127)
      (odd_range_append (cur := 13206732046683027) (a := 63) (b := 63)
      (checkOddChunk_sound [3,709,1613,3,5,41,3,19,11,3,3203,7,3,1471,5,3,23,31,3,5,877,3,13,71,3,7,19,3,21799,5,3,902191,7,3,5,13,3,5644421,17,3,36973,11,3,97,5,3,7,229,3,5,353,3,11,7,3,17,2179,3,59,5,3,13,23] 13206732046683027 rfl)
      (checkOddChunk_sound [3,5,11633,3,7,30957373,3,1429,83922977,3,929,5,3,25471,73,3,5,29,3,43,19,3,11,503,3,7,5,3,277,17207,3,5,7,3,109,79,3,13,40471,3,66531107,5,3,17,11,3,5,31,3,83,13,3,107,7,3,11,5,3,19,22989301,3,5,43] 13206732046683153 rfl))
      (odd_range_append (cur := 13206732046683279) (a := 63) (b := 64)
      (checkOddChunk_sound [3,37,41,3,7,23,3,137,5,3,1447,7,3,5,11,3,223,113,3,167,1097,3,239,5,3,7,13,3,5,2029,3,17,7,3,67,157,3,601,5,3,127,29,3,5,379,3,7,11,3,2161,59,3,13,5,3,101,17669909,3,5,467,3,563663,1491797] 13206732046683279 rfl)
      (checkOddChunk_sound [3,751,13,3,7,5,3,29,19,3,5,7,3,491,31,3,53,11,3,17,5,3,43,61,3,5,1103,3,11,283,3,1013,7,3,23,5,3,2113,67,3,5,13,3,3075167,81013,3,7,71,3,37,5,3,854593,7,3,5,12319981,3,25111,105411379,3,11,41,3] 13206732046683405 rfl))))

private lemma g170 : Span 170 170 :=
  pair 170 p24873160697653789 p24873160697654809 rfl rfl rfl rfl
    (odd_range_append (cur := 24873160697653791) (a := 254) (b := 255)
      (odd_range_append (cur := 24873160697653791) (a := 127) (b := 127)
      (odd_range_append (cur := 24873160697653791) (a := 63) (b := 64)
      (checkOddChunk_sound [3,7,5,3,40759,13,3,5,7,3,131,17,3,41,7351,3,34283,5,3,11,19,3,5,36708167,3,839,9231791,3,17,7,3,13,5,3,151,2413777,3,5,29,3,163,11,3,7,13,3,4412041,5,3,103177,7,3,5,31547,3,1499,103,3,19,359,3,421,5] 24873160697653791 rfl)
      (checkOddChunk_sound [3,7,271,3,5,53,3,13,7,3,43,11,3,2633447,5,3,17,443,3,5,13,3,7,599,3,971,59,3,1213,5,3,3022309,41,3,5,511787,3,23,13482137,3,37,67,3,7,5,3,13,197,3,5,7,3,19,43,3,11,82223,3,53,5,3,31,29,3] 24873160697653917 rfl))
      (odd_range_append (cur := 24873160697654045) (a := 63) (b := 64)
      (checkOddChunk_sound [5,61,3,17,223,3,1723,7,3,41,5,3,1483,11,3,5,3105269,3,439,23,3,7,31769887,3,11,5,3,29,7,3,5,349,3,389,13,3,25301,17,3,71,5,3,7,89,3,5,11,3,313,7,3,101389369,29371649,3,17,5,3,11,151,3,5,104851,3] 24873160697654045 rfl)
      (checkOddChunk_sound [7,19,3,227,419,3,107,5,3,1283,13,3,5,73,3,1511,11,3,433,2969,3,7,5,3,37,17,3,5,7,3,47,91463,3,5743,6521,3,13,5,3,19,83,3,5,101,3,1279,149,3,23,7,3,29,5,3,2760913,43,3,5,19,3,11,37,3,7] 24873160697654171 rfl)))
      (odd_range_append (cur := 24873160697654299) (a := 127) (b := 128)
      (odd_range_append (cur := 24873160697654299) (a := 63) (b := 64)
      (checkOddChunk_sound [113,3,373,5,3,41,7,3,5,44097811,3,13,17,3,277,251,3,331,5,3,7,233,3,5,13,3,53,7,3,11,23,3,19,5,3,257,1453,3,5,1153,3,7,2437,3,2971,29,3,24989,5,3,13,11,3,5,71,3,31,61,3,83,47,3,7] 24873160697654299 rfl)
      (checkOddChunk_sound [5,3,5153,1760117,3,5,7,3,37,6173,3,29,811,3,43,5,3,17,139,3,5,11,3,1759,31,3,13,7,3,12263,5,3,11,42443,3,5,23,3,661,13,3,7,1301,3,47,5,3,977,7,3,5,17,3,17929,11,3,2087,43,3,23,5,3,7,11279] 24873160697654425 rfl))
      (odd_range_append (cur := 24873160697654553) (a := 64) (b := 64)
      (checkOddChunk_sound [3,5,32803,3,17,7,3,31387,991,3,2707,5,3,5699627,13,3,5,3911,3,7,2879,3,31,11,3,268003,5,3,392963,107,3,5,47811487,3,11,10590131,3,359,17,3,7,5,3,33347,445633,3,5,7,3,1216147,673,3,61,13,3,17,5,3,53,10787951,3,5,59,3] 24873160697654553 rfl)
      (checkOddChunk_sound [23,587,3,11,7,3,15963551,5,3,479,47,3,5,211,3,13,26293,3,7,41,3,34841,5,3,79,7,3,5,13,3,311,19,3,3210661,83,3,11,5,3,7,487,3,5,313,3,3919,7,3,1699,61,3,31,5,3,13,5507,3,5,11,3,7,67,3,233] 24873160697654681 rfl))))

private lemma g171 : Span 171 171 :=
  pair 171 p14337646064564951 p14337646064565977 rfl rfl rfl rfl
    (odd_range_append (cur := 14337646064564953) (a := 256) (b := 256)
      (odd_range_append (cur := 14337646064564953) (a := 128) (b := 128)
      (odd_range_append (cur := 14337646064564953) (a := 64) (b := 64)
      (checkOddChunk_sound [13,3,1289,3150131,3,7,5,3,578047,157,3,5,7,3,97,109,3,17,67,3,10883,5,3,11,19,3,5,20947,3,251,461,3,137,7,3,8039,5,3,2477,13,3,5,3803,3,277,11,3,7,127,3,31,5,3,1221937,7,3,5,41,3,346201,11447,3,19,107] 14337646064564953 rfl)
      (checkOddChunk_sound [3,13,5,3,7,29,3,5,83,3,5503,7,3,53,11,3,37,5,3,163,5399,3,5,241,3,7,7177,3,2803,63211,3,199,5,3,29,2766059,3,5,17,3,13,89,3,16479773,3011,3,7,5,3,151,17389,3,5,7,3,17,4068343,3,11,43,3,23,5,3] 14337646064565081 rfl))
      (odd_range_append (cur := 14337646064565209) (a := 64) (b := 64)
      (checkOddChunk_sound [864811,283,3,5,7349,3,79,349,3,1063,7,3,643,5,3,13,11,3,5,61,3,22441,331,3,7,17,3,11,5,3,101,7,3,5,345227,3,73,40018981,3,83786753,149,3,17,5,3,7,31,3,5,11,3,9421,7,3,13,53,3,29,5,3,11,2395213,3,5] 14337646064565209 rfl)
      (checkOddChunk_sound [47,3,7,13,3,3023,379927,3,503,5,3,979691,17,3,5,463,3,43,11,3,313,79,3,7,5,3,59,67,3,5,7,3,40507,229,3,3153407,37,3,263,5,3,19,13,3,5,73,3,47,23,3,12163,7,3,2011,5,3,131,5563087,3,5,19,3,11,17] 14337646064565337 rfl)))
      (odd_range_append (cur := 14337646064565465) (a := 128) (b := 128)
      (odd_range_append (cur := 14337646064565465) (a := 64) (b := 64)
      (checkOddChunk_sound [3,7,8167,3,13,5,3,23,7,3,5,31,3,61,191,3,17,13,3,1051,5,3,7,5521,3,5,2029,3,25449013,7,3,11,26161,3,19,5,3,139,199,3,5,110597933,3,7,4551199,3,37,41,3,97,5,3,115123,11,3,5,13,3,79139,3257,3,149,743,3] 14337646064565465 rfl)
      (checkOddChunk_sound [7,5,3,17,16249,3,5,7,3,31,29,3,23,47,3,71,5,3,13,37,3,5,11,3,41,659,3,19,7,3,1453,5,3,11,211,3,5,17,3,29,31,3,7,103,3,548189,5,3,3461,7,3,5,89,3,17,11,3,13,23,3,47,5,3,7] 14337646064565593 rfl))
      (odd_range_append (cur := 14337646064565721) (a := 64) (b := 64)
      (checkOddChunk_sound [107,3,5,22571,3,179,7,3,3469,26044019,3,53,5,3,1949,66457,3,5,97,3,7,269,3,63839,11,3,173,5,3,37,223,3,5,29,3,11,67,3,31,19,3,7,5,3,5153,13,3,5,7,3,109398403,701,3,16699,14327,3,227,5,3,137,302513,3,5,23] 14337646064565721 rfl)
      (checkOddChunk_sound [3,30926107,37,3,11,7,3,13,5,3,106249723,17,3,5,113,3,677,618857,3,7,13,3,23,5,3,3344833,7,3,5,71,3,1543,19,3,2242217,317,3,11,5,3,7,167,3,5,16493,3,13,7,3,22749611,316423,3,409,5,3,1619,29,3,5,11,3,7,17,3] 14337646064565849 rfl))))

private lemma g172 : Span 172 172 :=
  pair 172 p19449190302424919 p19449190302425951 rfl rfl rfl rfl
    (odd_range_append (cur := 19449190302424921) (a := 257) (b := 258)
      (odd_range_append (cur := 19449190302424921) (a := 128) (b := 129)
      (odd_range_append (cur := 19449190302424921) (a := 64) (b := 64)
      (checkOddChunk_sound [151,3,5,11,3,6841,29,3,271,7,3,71,5,3,11,17,3,5,17198243,3,13,16061,3,7,101,3,23,5,3,34457,7,3,5,13,3,29,11,3,30427,131,3,31547,5,3,7,8941,3,5,601,3,37,7,3,347,617,3,139,5,3,13,43,3,5,137] 19449190302424921 rfl)
      (checkOddChunk_sound [3,7,17,3,1451,11,3,19,5,3,31,138397381,3,5,61,3,11,2399,3,17,157,3,7,5,3,264403,19,3,5,7,3,23,1399,3,13,1699,3,182471,5,3,479,31,3,5,59,3,41,13,3,11,7,3,6300793,5,3,73,26407,3,5,53,3,101,263,3] 19449190302425049 rfl))
      (odd_range_append (cur := 19449190302425177) (a := 64) (b := 65)
      (checkOddChunk_sound [7,286733,3,257,5,3,17,7,3,5,723391,3,164911,23,3,563,83,3,11,5,3,7,13,3,5,71,3,108506273,7,3,4848163,24592933,3,37,5,3,23,11969,3,5,11,3,7,18313843,3,14797,1709,3,13,5,3,11,29,3,5,19231,3,17,2687,3,199,13,3,7] 19449190302425177 rfl)
      (odd_range_append (cur := 19449190302425305) (a := 32) (b := 33)
      (checkOddChunk_sound [5,3,17197321,113,3,5,7,3,61,11,3,103,19,3,17609,5,3,29,23,3,5,337,3,13,67,3,109731913,7,3,35141,5,3] 19449190302425305 rfl)
      (checkOddChunk_sound [71,89,3,5,13,3,45263,49639,3,7,11,3,17,5,3,751,7,3,5,28686881,3,11,15377,3,14751497,349,3,2647,5,3,7,47,3] 19449190302425369 rfl))))
      (odd_range_append (cur := 19449190302425435) (a := 129) (b := 129)
      (odd_range_append (cur := 19449190302425435) (a := 64) (b := 65)
      (checkOddChunk_sound [5,135533,3,31,7,3,173,421,3,226819,5,3,397,17,3,5,233,3,7,89956771,3,11,23,3,114279527,5,3,547,59,3,5,2477,3,197,31,3,13,56552201,3,7,5,3,19,11,3,5,7,3,1873,13,3,113,37,3,11,5,3,89,41,3,5,19,3,114161] 19449190302425435 rfl)
      (odd_range_append (cur := 19449190302425563) (a := 32) (b := 33)
      (checkOddChunk_sound [17,3,109,7,3,7741,5,3,1447,149,3,5,11,3,53,269,3,7,2591,3,107,5,3,11,7,3,5,23,3,67,1303,3] 19449190302425563 rfl)
      (checkOddChunk_sound [31,29,3,19,5,3,7,9679,3,5,127,3,59467,7,3,9533,241,3,13,5,3,379,19,3,5,58466953,3,7,1195477,3,29,13,3] 19449190302425627 rfl)))
      (odd_range_append (cur := 19449190302425693) (a := 64) (b := 65)
      (checkOddChunk_sound [1049,5,3,17,124847,3,5,83,3,745973,47,3,157,11,3,7,5,3,43,2239,3,5,7,3,11,73,3,19,607,3,541,5,3,315247,37,3,5,13,3,307,79,3,101,7,3,93923,5,3,2386057,162277,3,5,41,3,17,29,3,7,61,3,31,5,3,13] 19449190302425693 rfl)
      (odd_range_append (cur := 19449190302425821) (a := 32) (b := 33)
      (checkOddChunk_sound [7,3,5,151,3,181,317,3,539237,163,3,19823761,5,3,7,11,3,5,829,3,19,7,3,139,17,3,11,5,3,41,8377,3] 19449190302425821 rfl)
      (checkOddChunk_sound [5,7013,3,7,23,3,13,19,3,17,5,3,37,80759551,3,5,11,3,703249,13,3,200231,4391,3,7,5,3,11,64019,3,5,7,3] 19449190302425885 rfl)))))

private lemma g173 : Span 173 173 :=
  pair 173 p28269785077311409 p28269785077312447 rfl rfl rfl rfl
    (odd_range_append (cur := 28269785077311411) (a := 259) (b := 259)
      (odd_range_append (cur := 28269785077311411) (a := 129) (b := 130)
      (odd_range_append (cur := 28269785077311411) (a := 64) (b := 65)
      (checkOddChunk_sound [3,3463,5,3,79,7,3,5,13,3,53,121524791,3,11,283,3,8609,5,3,7,43,3,5,131,3,66733,7,3,823,46747,3,23371,5,3,13,11,3,5,3307,3,7,23,3,1783,101,3,11,5,3,29833,9527057,3,5,17,3,19,7321,3,31,839,3,7,5,3] 28269785077311411 rfl)
      (odd_range_append (cur := 28269785077311539) (a := 32) (b := 33)
      (checkOddChunk_sound [23,97,3,5,7,3,17,107,3,13,19,3,11136079,5,3,11,33503,3,5,79,3,67,13,3,394643,7,3,1511,5,3,61,41] 28269785077311539 rfl)
      (checkOddChunk_sound [3,5,1063,3,757,11,3,7,17,3,43,5,3,3947,7,3,5,47,3,95899439,53,3,33420913,2179,3,17,5,3,7,13,3,5,593] 28269785077311603 rfl)))
      (odd_range_append (cur := 28269785077311669) (a := 65) (b := 65)
      (odd_range_append (cur := 28269785077311669) (a := 32) (b := 33)
      (checkOddChunk_sound [3,1487,7,3,23,11,3,41,5,3,233,67808837,3,5,3906797,3,7,325541,3,33155477,43,3,13,5,3,131,17,3,5,59,3,47] 28269785077311669 rfl)
      (checkOddChunk_sound [452077,3,1597,13,3,7,5,3,19,4831,3,5,7,3,71,337,3,11,23,3,251,5,3,211,163751453,3,5,19,3,13,29,3,73] 28269785077311733 rfl))
      (odd_range_append (cur := 28269785077311799) (a := 32) (b := 33)
      (checkOddChunk_sound [7,3,10601,5,3,252919,11,3,5,13,3,139,17,3,7,1847,3,11,5,3,1667,7,3,5,41,3,29,2273,3,17,1180087,3] 28269785077311799 rfl)
      (checkOddChunk_sound [19,5,3,7,659,3,5,11,3,43,7,3,29838899,241,3,79,5,3,11,19,3,5,23,3,7,109,3,1049,47,3,1709,5,3] 28269785077311863 rfl))))
      (odd_range_append (cur := 28269785077311929) (a := 129) (b := 130)
      (odd_range_append (cur := 28269785077311929) (a := 64) (b := 65)
      (checkOddChunk_sound [41,4999,3,5,149,3,40583,11,3,13,6113,3,7,5,3,17,31,3,5,7,3,89,13,3,19,48973,3,67,5,3,4637,24077,3,5,419,3,1721,13883,3,9403,7,3,47,5,3,7993,3957983,3,5,17,3,11,733,3,7,503,3,229,5,3,293,7,3,5] 28269785077311929 rfl)
      (odd_range_append (cur := 28269785077312057) (a := 32) (b := 33)
      (checkOddChunk_sound [83,3,17,499,3,53,2699,3,1123,5,3,7,59,3,5,61,3,19,7,3,11,139,3,13,5,3,6037,4271,3,5,67,3] 28269785077312057 rfl)
      (checkOddChunk_sound [7,97,3,4217,13,3,46301,5,3,43,11,3,5,31,3,2141,227,3,37,10391,3,7,5,3,199,199037,3,5,7,3,13,23,3] 28269785077312121 rfl)))
      (odd_range_append (cur := 28269785077312187) (a := 65) (b := 65)
      (odd_range_append (cur := 28269785077312187) (a := 32) (b := 33)
      (checkOddChunk_sound [71,236813,3,271,5,3,29,47,3,5,11,3,5653,389,3,103,7,3,83,5,3,11,17,3,5,4649,3,479,19,3,7,719] 28269785077312187 rfl)
      (checkOddChunk_sound [3,821,5,3,13,7,3,5,9721,3,31,11,3,41387,53,3,4368173,5,3,7,2073823,3,5,11422769,3,62273,7,3,101,187073,3,20380457,5] 28269785077312251 rfl))
      (odd_range_append (cur := 28269785077312317) (a := 32) (b := 33)
      (checkOddChunk_sound [3,19,23,3,5,89,3,7,17,3,13,11,3,557,5,3,109,38307091,3,5,19,3,11,13,3,17,808439,3,7,5,3,37] 28269785077312317 rfl)
      (checkOddChunk_sound [73,3,5,7,3,4027,461,3,43,3574861,3,457,5,3,107,4519,3,5,193,3,41,103,3,11,7,3,19,5,3,280463,13,3,5] 28269785077312381 rfl)))))

private lemma g174 : Span 174 174 :=
  pair 174 p7123663452896833 p7123663452897877 rfl rfl rfl rfl
    (odd_range_append (cur := 7123663452896835) (a := 260) (b := 261)
      (odd_range_append (cur := 7123663452896835) (a := 130) (b := 130)
      (odd_range_append (cur := 7123663452896835) (a := 65) (b := 65)
      (odd_range_append (cur := 7123663452896835) (a := 32) (b := 33)
      (checkOddChunk_sound [3,7,805933,3,4951,5,3,107,7,3,5,31254409,3,13,10789,3,131,1061,3,73,5,3,7,11,3,5,13,3,63317,7,3,23] 7123663452896835 rfl)
      (checkOddChunk_sound [227,3,11,5,3,31,101,3,5,29,3,7,65547961,3,41,401,3,3851,5,3,13,71,3,5,11,3,19,45069449,3,163,509513,3,7] 7123663452896899 rfl))
      (odd_range_append (cur := 7123663452896965) (a := 32) (b := 33)
      (checkOddChunk_sound [5,3,11,31,3,5,7,3,6121,17,3,46241893,19,3,90917,5,3,53,283,3,5,859,3,137,11,3,13,7,3,337,5,3] 7123663452896965 rfl)
      (checkOddChunk_sound [179,4919,3,5,1961411,3,37,13,3,7,1471,3,937,5,3,1303,7,3,5,383,3,3343,7489,3,43,11,3,71,5,3,7,29,3] 7123663452897029 rfl)))
      (odd_range_append (cur := 7123663452897095) (a := 65) (b := 65)
      (odd_range_append (cur := 7123663452897095) (a := 32) (b := 33)
      (checkOddChunk_sound [5,281,3,11,7,3,1033,151,3,101,5,3,17,13,3,5,23,3,7,1499,3,173,83,3,331,5,3,29,8861,3,5,31] 7123663452897095 rfl)
      (checkOddChunk_sound [3,251,43,3,11,1259,3,7,5,3,19,1069,3,5,7,3,473497,252919,3,47,13,3,127,5,3,431,11,3,5,19,3,17,67] 7123663452897159 rfl))
      (odd_range_append (cur := 7123663452897225) (a := 32) (b := 33)
      (checkOddChunk_sound [3,48974447,7,3,11,5,3,36629,1511119,3,5,139,3,13,9811,3,7,701,3,37,5,3,947,7,3,5,11,3,31,163,3,599] 7123663452897225 rfl)
      (checkOddChunk_sound [17,3,19,5,3,7,305219,3,5,18671,3,23,7,3,53,373,3,17,5,3,13,19,3,5,37,3,7,11,3,3677,646273,3,227] 7123663452897289 rfl))))
      (odd_range_append (cur := 7123663452897355) (a := 130) (b := 131)
      (odd_range_append (cur := 7123663452897355) (a := 65) (b := 65)
      (odd_range_append (cur := 7123663452897355) (a := 32) (b := 33)
      (checkOddChunk_sound [5,3,3163,97,3,5,71,3,113,103,3,241,499,3,7,5,3,277,17,3,5,7,3,4643,23,3,13,11,3,2281,5,3] 7123663452897355 rfl)
      (checkOddChunk_sound [41,43,3,5,2711,3,11,13,3,22642159,7,3,4793,5,3,23,3636289,3,5,73,3,5693899,9847213,3,7,109,3,2243,5,3,47,7,3] 7123663452897419 rfl))
      (odd_range_append (cur := 7123663452897485) (a := 32) (b := 33)
      (checkOddChunk_sound [5,191,3,67,17,3,11,573479,3,47591,5,3,7,13,3,5,101,3,19,7,3,17,31,3,59,5,3,521,11,3,5,421] 7123663452897485 rfl)
      (checkOddChunk_sound [3,7,797,3,307,19,3,11,5,3,3317021,3191,3,5,1534513,3,21467,41,3,23,13,3,7,5,3,6599,541,3,5,7,3,72053,29] 7123663452897549 rfl)))
      (odd_range_append (cur := 7123663452897615) (a := 65) (b := 66)
      (odd_range_append (cur := 7123663452897615) (a := 32) (b := 33)
      (checkOddChunk_sound [3,72706211,5479,3,153343,5,3,11,1123,3,5,83,3,13,3301,3,51787429,7,3,31,5,3,281,104243,3,5,13,3,29,11,3,7] 7123663452897615 rfl)
      (checkOddChunk_sound [23,3,503,5,3,1831,7,3,5,17,3,89,439409,3,37,79,3,151,5,3,7,443,3,5,293,3,17,7,3,4877527,11,3,13171] 7123663452897679 rfl))
      (odd_range_append (cur := 7123663452897745) (a := 33) (b := 33)
      (checkOddChunk_sound [5,3,19,61,3,5,991,3,7,6229,3,1811,59,3,547,5,3,20002201,37,3,5,19,3,74797,71,3,13,17,3,7,5,3,1013] 7123663452897745 rfl)
      (checkOddChunk_sound [2803,3,5,7,3,149,13,3,11,41,3,17,5,3,31,28843,3,5,53,3,43,12828983,3,4603,7,3,19,5,3,191,11,3,5] 7123663452897811 rfl)))))

private lemma g175 : Span 175 175 :=
  pair 175 p13893290219203981 p13893290219205031 rfl rfl rfl rfl
    (odd_range_append (cur := 13893290219203983) (a := 262) (b := 262)
      (odd_range_append (cur := 13893290219203983) (a := 131) (b := 131)
      (odd_range_append (cur := 13893290219203983) (a := 65) (b := 66)
      (odd_range_append (cur := 13893290219203983) (a := 32) (b := 33)
      (checkOddChunk_sound [3,5,39541,3,113,13,3,7,79,3,19,5,3,37,7,3,5,596279,3,71,311,3,17,29,3,11,5,3,7,19,3,5] 13893290219203983 rfl)
      (checkOddChunk_sound [43,3,47,7,3,26249,23,3,1123961,5,3,16237301,13,3,5,11,3,7,37,3,29,313,3,97,5,3,11,373,3,5,139,3,101] 13893290219204047 rfl))
      (odd_range_append (cur := 13893290219204113) (a := 33) (b := 33)
      (checkOddChunk_sound [14947,3,19,41,3,7,5,3,17,2447,3,5,7,3,263,11,3,61,13,3,146347,5,3,971,173,3,5,53,3,167,163,3,293] 13893290219204113 rfl)
      (checkOddChunk_sound [7,3,31,5,3,6959,59,3,5,17,3,13,29,3,7,11,3,2039,5,3,43,7,3,5,13,3,11,109,3,21481177,47,3,23] 13893290219204179 rfl)))
      (odd_range_append (cur := 13893290219204245) (a := 65) (b := 66)
      (odd_range_append (cur := 13893290219204245) (a := 32) (b := 33)
      (checkOddChunk_sound [5,3,7,2917,3,5,362561,3,29,7,3,63039373,19,3,53,5,3,13,2357,3,5,97,3,7,20089,3,11,17,3,4871,5,3] 13893290219204245 rfl)
      (checkOddChunk_sound [59,1171,3,5,16903,3,10781,277,3,103,1867,3,7,5,3,15880939,11,3,5,7,3,463,829,3,13,1931,3,11,5,3,31,3049,3] 13893290219204309 rfl))
      (odd_range_append (cur := 13893290219204375) (a := 33) (b := 33)
      (checkOddChunk_sound [5,29,3,23,13,3,727,7,3,295949,5,3,389,17,3,5,11,3,211,431,3,7,4661959,3,15149,5,3,11,7,3,5,677,3] 13893290219204375 rfl)
      (checkOddChunk_sound [228523,73,3,41,4261,3,37,5,3,7,13,3,5,112249,3,4903,7,3,43,199,3,40823,5,3,3833,460637,3,5,19,3,7,17,3] 13893290219204441 rfl))))
      (odd_range_append (cur := 13893290219204507) (a := 131) (b := 131)
      (odd_range_append (cur := 13893290219204507) (a := 65) (b := 66)
      (odd_range_append (cur := 13893290219204507) (a := 32) (b := 33)
      (checkOddChunk_sound [173,414833,3,13,5,3,23,47,3,5,37,3,13446611,103,3,17,11,3,7,5,3,131,29,3,5,7,3,11,43,3,1289,3583] 13893290219204507 rfl)
      (checkOddChunk_sound [3,19,5,3,8885689,67,3,5,39209,3,13,12973,3,3169,7,3,127,5,3,29,19,3,5,13,3,1019,251,3,7,68521,3,2087,5] 13893290219204571 rfl))
      (odd_range_append (cur := 13893290219204637) (a := 33) (b := 33)
      (checkOddChunk_sound [3,17,7,3,5,14821,3,1409,661,3,23,619,3,59,5,3,7,11,3,5,8663,3,491,7,3,19,563,3,11,5,3,397,107] 13893290219204637 rfl)
      (checkOddChunk_sound [3,5,17,3,7,29881,3,83,739,3,157,5,3,17027,71,3,5,11,3,17,17237039,3,13,23,3,7,5,3,11,24169,3,5,7] 13893290219204703 rfl)))
      (odd_range_append (cur := 13893290219204769) (a := 65) (b := 66)
      (odd_range_append (cur := 13893290219204769) (a := 32) (b := 33)
      (checkOddChunk_sound [3,631,13,3,257,3719,3,29,5,3,79,283,3,5,149,3,19,11,3,193,7,3,239,5,3,197,43,3,5,6053933,3,24859] 13893290219204769 rfl)
      (checkOddChunk_sound [211,3,7,19,3,17,5,3,67,7,3,5,41,3,349,930991,3,1051,11,3,71,5,3,7,73,3,5,23,3,11,7,3,37] 13893290219204833 rfl))
      (odd_range_append (cur := 13893290219204899) (a := 33) (b := 33)
      (checkOddChunk_sound [29,3,13,5,3,53,17,3,5,7839427,3,7,839,3,31,13,3,23,5,3,41,139,3,5,79,3,233,19,3,11,1699,3,7] 13893290219204899 rfl)
      (checkOddChunk_sound [5,3,809,37,3,5,7,3,13,67,3,48107131,31,3,43,5,3,56391767,11,3,5,13,3,24878137,17,3,59,7,3,11,5,3,19] 13893290219204965 rfl)))))

private lemma g176 : Span 176 176 :=
  pair 176 p11765987635602143 p11765987635603199 rfl rfl rfl rfl
    (odd_range_append (cur := 11765987635602145) (a := 263) (b := 264)
      (odd_range_append (cur := 11765987635602145) (a := 131) (b := 132)
      (odd_range_append (cur := 11765987635602145) (a := 65) (b := 66)
      (odd_range_append (cur := 11765987635602145) (a := 32) (b := 33)
      (checkOddChunk_sound [5,3,199,7,3,5,107057,3,13,5845471,3,11,5563,3,61,5,3,7,29,3,5,13,3,1987,7,3,71,526027,3,2069,5,3] 11765987635602145 rfl)
      (checkOddChunk_sound [179,11,3,5,641,3,7,31,3,2227889,631,3,11,5,3,13,2731,3,5,1489,3,14756831,17,3,344863,19,3,7,5,3,1321,101,3] 11765987635602209 rfl))
      (odd_range_append (cur := 11765987635602275) (a := 33) (b := 33)
      (checkOddChunk_sound [5,7,3,47,4603,3,17,1291,3,37,5,3,11,197,3,5,2011,3,10909,349,3,13,7,3,59,5,3,20021,23,3,5,148931,3] 11765987635602275 rfl)
      (checkOddChunk_sound [3677,11,3,7,146669,3,67,5,3,43,7,3,5,37,3,241,19,3,23,127,3,73,5,3,7,1446359,3,5,12685019,3,449,7,3] 11765987635602341 rfl)))
      (odd_range_append (cur := 11765987635602407) (a := 66) (b := 66)
      (odd_range_append (cur := 11765987635602407) (a := 33) (b := 33)
      (checkOddChunk_sound [117779,11,3,29,5,3,144629,13,3,5,157,3,7,340591,3,227,83,3,1013,5,3,19,32297,3,5,17,3,15795673,12323,3,72253,23,3] 11765987635602407 rfl)
      (checkOddChunk_sound [7,5,3,263,71,3,5,7,3,17,53,3,11,13,3,11275367,5,3,109,4099,3,5,167,3,79,7607,3,653,7,3,31,5,3] 11765987635602473 rfl))
      (odd_range_append (cur := 11765987635602539) (a := 33) (b := 33)
      (checkOddChunk_sound [61,11,3,5,199,3,13,1997,3,7,17,3,11,5,3,21757,7,3,5,13,3,550717,3988069,3,29,37,3,17,5,3,7,19,3] 11765987635602539 rfl)
      (checkOddChunk_sound [5,11,3,4093,7,3,43,19857017,3,71,5,3,11,2872327,3,5,144223,3,7,191,3,97,1931,3,23,5,3,41583181,17,3,5,487,3] 11765987635602605 rfl))))
      (odd_range_append (cur := 11765987635602671) (a := 132) (b := 132)
      (odd_range_append (cur := 11765987635602671) (a := 66) (b := 66)
      (odd_range_append (cur := 11765987635602671) (a := 33) (b := 33)
      (checkOddChunk_sound [41,11,3,19,79,3,7,5,3,2969,307,3,5,7,3,173,29,3,13,137,3,1171,5,3,31,409,3,5,109,3,66037,13,3] 11765987635602671 rfl)
      (checkOddChunk_sound [37,7,3,3307,5,3,151,47,3,5,1815977,3,11,17,3,7,21601,3,12377,5,3,94033,7,3,5,239,3,19,80989,3,17,269,3] 11765987635602737 rfl))
      (odd_range_append (cur := 11765987635602803) (a := 33) (b := 33)
      (checkOddChunk_sound [14639,5,3,7,13,3,5,6529973,3,73,7,3,11,19,3,4931,5,3,293,97,3,5,3211189,3,7,241,3,11271713,516623,3,13,5,3] 11765987635602803 rfl)
      (checkOddChunk_sound [1297,11,3,5,29,3,11261,23,3,127,13,3,7,5,3,17,683,3,5,7,3,400823,59,3,41,107,3,1163,5,3,23,685537,3] 11765987635602869 rfl)))
      (odd_range_append (cur := 11765987635602935) (a := 66) (b := 66)
      (odd_range_append (cur := 11765987635602935) (a := 33) (b := 33)
      (checkOddChunk_sound [5,11,3,13,19,3,21487,7,3,17083081,5,3,11,43,3,5,13,3,113,347,3,7,401,3,137,5,3,34591,7,3,5,257,3] 11765987635602935 rfl)
      (checkOddChunk_sound [17,11,3,6176671,17213747,3,601,5,3,7,23,3,5,61,3,59,7,3,599,383,3,3907249,5,3,71,29,3,5,19,3,7,1789,3] 11765987635603001 rfl))
      (odd_range_append (cur := 11765987635603067) (a := 33) (b := 33)
      (checkOddChunk_sound [23,11,3,6053,5,3,101,41,3,5,826753,3,11,907,3,13,74941,3,7,5,3,29,3457,3,5,7,3,13339,13,3,47,53,3] 11765987635603067 rfl)
      (checkOddChunk_sound [19,5,3,3115157,127,3,5,593,3,131,31,3,11,7,3,41,5,3,157867,17,3,5,64577,3,37,97367,3,7,58369,3,1151,5,3] 11765987635603133 rfl)))))

private lemma g177 : Span 177 177 :=
  pair 177 p15500910867678727 p15500910867679789 rfl rfl rfl rfl
    (odd_range_append (cur := 15500910867678729) (a := 265) (b := 265)
      (odd_range_append (cur := 15500910867678729) (a := 132) (b := 133)
      (odd_range_append (cur := 15500910867678729) (a := 66) (b := 66)
      (odd_range_append (cur := 15500910867678729) (a := 33) (b := 33)
      (checkOddChunk_sound [3,11,7,3,55079,29,3,13,5,3,43,349,3,5,31,3,7,5417,3,37,13,3,41,5,3,73,233,3,5,61,3,23,1153] 15500910867678729 rfl)
      (checkOddChunk_sound [3,11,17,3,7,5,3,20736319,30060971,3,5,7,3,13,101,3,4273,5613589,3,17,5,3,1103,11,3,5,13,3,47,83,3,71,7] 15500910867678795 rfl))
      (odd_range_append (cur := 15500910867678861) (a := 33) (b := 33)
      (checkOddChunk_sound [3,11,5,3,641,16007,3,5,1478767,3,31,23,3,7,2638469,3,33828601,5,3,13,7,3,5,11,3,457,29,3,307,353,3,331,5] 15500910867678861 rfl)
      (checkOddChunk_sound [3,7,79,3,5,41,3,10515277,7,3,1913,139,3,53,5,3,313,163,3,5,149,3,7,11,3,13,179,3,1951,5,3,37,3170119] 15500910867678927 rfl)))
      (odd_range_append (cur := 15500910867678993) (a := 66) (b := 67)
      (odd_range_append (cur := 15500910867678993) (a := 33) (b := 33)
      (checkOddChunk_sound [3,5,67338443,3,97,13,3,43,179357,3,7,5,3,41,23,3,5,7,3,61,113,3,17,11,3,599,5,3,19,191,3,5,2411] 15500910867678993 rfl)
      (checkOddChunk_sound [3,11,37,3,23,7,3,109,5,3,1193,13,3,5,19,3,25343,43,3,7,89,3,131,5,3,1187,7,3,5,193,3,59,1343257] 15500910867679059 rfl))
      (odd_range_append (cur := 15500910867679125) (a := 33) (b := 34)
      (checkOddChunk_sound [3,11,31,3,13,5,3,7,71,3,5,461,3,2273,7,3,271,13,3,19,5,3,9075761,11,3,5,10151,3,7,41,3,14305189,6398237] 15500910867679125 rfl)
      (checkOddChunk_sound [3,11,5,3,268781,19,3,5,17,3,13,401,3,73,5333,3,7,5,3,4051,43669,3,5,7,3,17,1019,3,79,5693,3,31,5,3] 15500910867679191 rfl))))
      (odd_range_append (cur := 15500910867679259) (a := 132) (b := 133)
      (odd_range_append (cur := 15500910867679259) (a := 66) (b := 66)
      (odd_range_append (cur := 15500910867679259) (a := 33) (b := 33)
      (checkOddChunk_sound [11,29,3,5,18147487,3,53,211,3,19,7,3,71,5,3,13,109,3,5,23,3,3663577,11,3,7,17,3,84067,5,3,29,7,3] 15500910867679259 rfl)
      (checkOddChunk_sound [5,467,3,1597,197,3,179,383,3,17,5,3,7,43,3,5,59,3,4021,7,3,13,11,3,2137,5,3,7321,31508359,3,5,6619,3] 15500910867679325 rfl))
      (odd_range_append (cur := 15500910867679391) (a := 33) (b := 33)
      (checkOddChunk_sound [7,13,3,61,10254983,3,1511,5,3,26209,17,3,5,1667,3,223,5277221,3,67,19,3,7,5,3,31,107,3,5,7,3,1759,607,3] 15500910867679391 rfl)
      (checkOddChunk_sound [11,87587,3,359,5,3,164363,13,3,5,1873,3,23,53,3,2539,7,3,29,5,3,103,11,3,5,37,3,41,17,3,7,61,3] 15500910867679457 rfl)))
      (odd_range_append (cur := 15500910867679523) (a := 66) (b := 67)
      (odd_range_append (cur := 15500910867679523) (a := 33) (b := 33)
      (checkOddChunk_sound [11,5,3,1009,7,3,5,5087,3,1069,19,3,17,13,3,13451,5,3,7,67,3,5,11,3,824933,7,3,661,157,3,97,5,3] 15500910867679523 rfl)
      (checkOddChunk_sound [11,3119,3,5,137,3,7,47,3,227,29,3,163,5,3,19,21559,3,5,13,3,101,11,3,2851,27211,3,7,5,3,17,378101,3] 15500910867679589 rfl))
      (odd_range_append (cur := 15500910867679655) (a := 33) (b := 34)
      (checkOddChunk_sound [5,7,3,6004139,88698991,3,29,593,3,11887,5,3,13,79103,3,5,31,3,10247087,5571989,3,47,7,3,1021,5,3,71,23,3,5,17,3] 15500910867679655 rfl)
      (checkOddChunk_sound [11,16901,3,7,37,3,19,5,3,3881,7,3,5,32341,3,17,1496927,3,13,877,3,61,5,3,7,19,3,5,97,3,43,7,3,11] 15500910867679721 rfl)))))

private lemma g178 : Span 178 178 :=
  pair 178 p23900175352205171 p23900175352206239 rfl rfl rfl rfl
    (odd_range_append (cur := 23900175352205173) (a := 266) (b := 267)
      (odd_range_append (cur := 23900175352205173) (a := 133) (b := 133)
      (odd_range_append (cur := 23900175352205173) (a := 66) (b := 67)
      (odd_range_append (cur := 23900175352205173) (a := 33) (b := 33)
      (checkOddChunk_sound [7,3,89,61,3,178501,5,3,2296117,13,3,5,233,3,7,19,3,11,17,3,23,5,3,43,29,3,5,41,3,409,59,3,359] 23900175352205173 rfl)
      (checkOddChunk_sound [191,3,7,5,3,2111,11,3,5,7,3,97,8539,3,19541,13,3,11,5,3,19,4093,3,5,2212183,3,18223,25261,3,151,7,3,387463] 23900175352205239 rfl))
      (odd_range_append (cur := 23900175352205305) (a := 33) (b := 34)
      (checkOddChunk_sound [5,3,41,17,3,5,11,3,13,53,3,7,4597,3,127,5,3,11,7,3,5,13,3,23,149,3,113,984563,3,863,5,3,7] 23900175352205305 rfl)
      (checkOddChunk_sound [479,3,5,977,3,67,7,3,83,22277,3,19,5,3,13,71,3,5,3931,3,7,17,3,37,3329,3,61,5,3,53,19,3,5,17875621] 23900175352205371 rfl)))
      (odd_range_append (cur := 23900175352205439) (a := 66) (b := 67)
      (odd_range_append (cur := 23900175352205439) (a := 33) (b := 33)
      (checkOddChunk_sound [3,229,23,3,17,11,3,7,5,3,103,1693,3,5,7,3,11,41,3,13,14822021,3,181,5,3,23,37,3,5,227,3,197,13] 23900175352205439 rfl)
      (checkOddChunk_sound [3,19,7,3,2287,5,3,311,70181,3,5,51481,3,827,31,3,7,263,3,71,5,3,17,7,3,5,1279,3,47,43,3,505031,29] 23900175352205505 rfl))
      (odd_range_append (cur := 23900175352205571) (a := 33) (b := 34)
      (checkOddChunk_sound [3,1249,5,3,7,11,3,5,59,3,251,7,3,1489,151,3,11,5,3,2777,247781,3,5,17,3,7,877,3,23,31891,3,13,5] 23900175352205571 rfl)
      (checkOddChunk_sound [3,37,53,3,5,11,3,17,1367,3,31,13,3,7,5,3,11,12289,3,5,7,3,241,107,3,1648951,101,3,419,5,3,193,3613,3] 23900175352205637 rfl))))
      (odd_range_append (cur := 23900175352205705) (a := 133) (b := 134)
      (odd_range_append (cur := 23900175352205705) (a := 66) (b := 67)
      (odd_range_append (cur := 23900175352205705) (a := 33) (b := 33)
      (checkOddChunk_sound [5,293,3,13,11,3,1035563,7,3,6607,5,3,131,113141843,3,5,13,3,17099,29,3,7,47,3,17,5,3,73,7,3,5,6323,3] 23900175352205705 rfl)
      (checkOddChunk_sound [2671,19,3,251621,11,3,67,5,3,7,431,3,5,122387,3,11,7,3,353,113,3,373,5,3,449,17,3,5,71,3,7,211,3] 23900175352205771 rfl))
      (odd_range_append (cur := 23900175352205837) (a := 33) (b := 34)
      (checkOddChunk_sound [126751,3491,3,31,5,3,19,757,3,5,23,3,37,21689683,3,11,3343,3,7,5,3,14250017,21102391,3,5,7,3,101,13,3,107,229,3] 23900175352205837 rfl)
      (checkOddChunk_sound [23,5,3,27689,11,3,5,29,3,433,17,3,23039,7,3,11,5,3,8509339,59,3,5,367,3,227,139,3,7,53,3,19,5,3,71] 23900175352205903 rfl)))
      (odd_range_append (cur := 23900175352205971) (a := 67) (b := 67)
      (odd_range_append (cur := 23900175352205971) (a := 33) (b := 34)
      (checkOddChunk_sound [7,3,5,11,3,49157,3769,3,90233893,34939,3,43,5,3,7,19,3,5,117562553,3,1576357,7,3,103055333,650669,3,13,5,3,31,47,3,5] 23900175352205971 rfl)
      (checkOddChunk_sound [97,3,7,11,3,41,13,3,6977,5,3,17,2936711,3,5,89,3,19346851,163,3,19,43,3,7,5,3,887,29,3,5,7,3,13,61244327] 23900175352206037 rfl))
      (odd_range_append (cur := 23900175352206105) (a := 33) (b := 34)
      (checkOddChunk_sound [3,499,11,3,659,5,3,397,79,3,5,13,3,11,23,3,4051,7,3,4553069,5,3,29,1238177,3,5,37,3,17,241,3,7,5449] 23900175352206105 rfl)
      (checkOddChunk_sound [3,511523,5,3,13,7,3,5,5351,3,19,277,3,11,971,3,151,5,3,7,41,3,5,83,3,6035417,7,3,1193,17,3,1103,5,3] 23900175352206171 rfl)))))

private lemma g179 : Span 179 179 :=
  pair 179 p33288359939765017 p33288359939766091 rfl rfl rfl rfl
    (odd_range_append (cur := 33288359939765019) (a := 268) (b := 268)
      (odd_range_append (cur := 33288359939765019) (a := 134) (b := 134)
      (odd_range_append (cur := 33288359939765019) (a := 67) (b := 67)
      (odd_range_append (cur := 33288359939765019) (a := 33) (b := 34)
      (checkOddChunk_sound [3,7,47,3,3938197,11,3,43,5,3,123621283,3967,3,5,13,3,11,61,3,92377171,19,3,7,5,3,367,2221,3,5,7,3,1811,39841] 33288359939765019 rfl)
      (checkOddChunk_sound [3,59,27653,3,23,5,3,13,937,3,5,191,3,17,389,3,11,7,3,12021991,5,3,487,397,3,5,82153,3,67,1039,3,7,1019,3] 33288359939765085 rfl))
      (odd_range_append (cur := 33288359939765153) (a := 33) (b := 34)
      (checkOddChunk_sound [29,5,3,197,7,3,5,593,3,991,19,3,13,17,3,11,5,3,7,17832019,3,5,85669,3,31,7,3,277,1549,3,17,5,3] 33288359939765153 rfl)
      (checkOddChunk_sound [1499,113,3,5,11,3,7,100727849,3,17431,83,3,37,5,3,11,122869,3,5,39191,3,454247,31,3,53,29,3,7,5,3,121369,13,3,5] 33288359939765219 rfl)))
      (odd_range_append (cur := 33288359939765287) (a := 67) (b := 67)
      (odd_range_append (cur := 33288359939765287) (a := 33) (b := 34)
      (checkOddChunk_sound [7,3,43,11,3,61,311,3,107419063,5,3,281,457,3,5,37,3,10903,23,3,29,7,3,13,5,3,46501729,73,3,5,77039099,3,27091] 33288359939765287 rfl)
      (checkOddChunk_sound [24481,3,7,11,3,19,5,3,23,7,3,5,43,3,11,17,3,31,157,3,1259,5,3,7,19,3,5,541,3,13,7,3,17,41] 33288359939765353 rfl))
      (odd_range_append (cur := 33288359939765421) (a := 33) (b := 34)
      (checkOddChunk_sound [3,20333,5,3,1901,211,3,5,13,3,7,29,3,11,31,3,1636997,5,3,11117,23,3,5,57223,3,739,643,3,19,53,3,7,5] 33288359939765421 rfl)
      (checkOddChunk_sound [3,13,11,3,5,7,3,29,23741,3,23,2111801,3,11,5,3,17,34295309,3,5,97,3,73417,101443757,3,140551,7,3,67,5,3,43,1733,3] 33288359939765487 rfl))))
      (odd_range_append (cur := 33288359939765555) (a := 134) (b := 134)
      (odd_range_append (cur := 33288359939765555) (a := 67) (b := 67)
      (odd_range_append (cur := 33288359939765555) (a := 33) (b := 34)
      (checkOddChunk_sound [5,11,3,79,419,3,7,2293,3,31,5,3,11,7,3,5,17,3,19,13,3,101,23,3,953,5,3,7,2341,3,5,29,3] 33288359939765555 rfl)
      (checkOddChunk_sound [17,7,3,107,19,3,73,5,3,631,2887,3,5,103,3,7,179,3,12301,82241,3,61,5,3,607,13,3,5,59,3,47,577,3,37] 33288359939765621 rfl))
      (odd_range_append (cur := 33288359939765689) (a := 33) (b := 34)
      (checkOddChunk_sound [11,3,7,5,3,80107,163,3,5,7,3,11,233,3,131,79,3,13,5,3,2003,401,3,5,23,3,123714751,19,3,41,7,3,15241] 33288359939765689 rfl)
      (checkOddChunk_sound [5,3,31,37,3,5,173,3,71,139,3,7,73,3,23,5,3,11926693,7,3,5,53,3,13,293,3,43,6203,3,671921,5,3,7,11] 33288359939765755 rfl)))
      (odd_range_append (cur := 33288359939765823) (a := 67) (b := 67)
      (odd_range_append (cur := 33288359939765823) (a := 33) (b := 34)
      (checkOddChunk_sound [3,5,13,3,3671,7,3,1223,127,3,11,5,3,29,769,3,5,19,3,7,57077,3,7742221,47,3,1307,5,3,13,8963,3,5,11] 33288359939765823 rfl)
      (checkOddChunk_sound [3,389,17,3,3943,113,3,7,5,3,11,41,3,5,7,3,23,15767,3,17,757,3,19,5,3,13615897,146208883,3,5,197,3,1187,11,3] 33288359939765889 rfl))
      (odd_range_append (cur := 33288359939765957) (a := 33) (b := 34)
      (checkOddChunk_sound [13,7,3,47,5,3,691,19,3,5,431,3,227,13,3,7,8647,3,41,5,3,2393,7,3,5,31,3,179,23,3,157,11,3] 33288359939765957 rfl)
      (checkOddChunk_sound [29,5,3,7,59,3,5,15937,3,11,7,3,19,1426811,3,743,5,3,23,13,3,5,56499073,3,7,21937,3,48731,67,3,89,5,3,353] 33288359939766023 rfl)))))

private lemma g180 : Span 180 180 :=
  pair 180 p50393998281635599 p50393998281636679 rfl rfl rfl rfl
    (odd_range_append (cur := 50393998281635601) (a := 269) (b := 270)
      (odd_range_append (cur := 50393998281635601) (a := 134) (b := 135)
      (odd_range_append (cur := 50393998281635601) (a := 67) (b := 67)
      (odd_range_append (cur := 50393998281635601) (a := 33) (b := 34)
      (checkOddChunk_sound [3,7,5,3,193,113,3,5,7,3,17,109,3,82763,977,3,43,5,3,29,47,3,5,11633,3,89,163839911,3,11,7,3,41147279,5] 50393998281635601 rfl)
      (checkOddChunk_sound [3,31,13,3,5,37,3,53,19,3,7,17,3,137,5,3,2711,7,3,5,15057143,3,251,63044153,3,23,43,3,11,5,3,7,31,3] 50393998281635667 rfl))
      (odd_range_append (cur := 50393998281635735) (a := 33) (b := 34)
      (checkOddChunk_sound [5,293,3,599,7,3,1101169,13,3,641,5,3,19,574529,3,5,11,3,7,1386211,3,39579283,5249183,3,587,5,3,11,17,3,5,19,3] 50393998281635735 rfl)
      (checkOddChunk_sound [13,83,3,1009,23,3,7,5,3,61,2341,3,5,7,3,41,11,3,113,67,3,617,5,3,103,3821,3,5,59,3,1104379,475859,3,29153] 50393998281635801 rfl)))
      (odd_range_append (cur := 50393998281635869) (a := 67) (b := 68)
      (odd_range_append (cur := 50393998281635869) (a := 33) (b := 34)
      (checkOddChunk_sound [7,3,19,5,3,13,10427,3,5,607,3,43,17,3,7,11,3,198571,5,3,79,7,3,5,31,3,11,47,3,17,29,3,173] 50393998281635869 rfl)
      (checkOddChunk_sound [5,3,7,61,3,5,23,3,97,7,3,13,787,3,9103,5,3,83,14177,3,5,43,3,7,13,3,11,91481581,3,23,5,3,53,1201] 50393998281635935 rfl))
      (odd_range_append (cur := 50393998281636003) (a := 34) (b := 34)
      (checkOddChunk_sound [3,5,89,3,131,241,3,47,15665953,3,7,5,3,17,11,3,5,7,3,31,3469,3,37,367,3,11,5,3,109,13,3,5,79,3] 50393998281636003 rfl)
      (checkOddChunk_sound [331,191,3,41,7,3,34231,5,3,9979537,14974699,3,5,11,3,19,29,3,7,1193,3,13,5,3,11,7,3,5,45053,3,17,72859,3,631] 50393998281636071 rfl))))
      (odd_range_append (cur := 50393998281636139) (a := 135) (b := 135)
      (odd_range_append (cur := 50393998281636139) (a := 67) (b := 68)
      (odd_range_append (cur := 50393998281636139) (a := 33) (b := 34)
      (checkOddChunk_sound [13,3,937,5,3,7,1433,3,5,15658103,3,29,7,3,2111,3061,3,16519,5,3,6353,2423,3,5,30119,3,7,14881063,3,431,17,3,229] 50393998281636139 rfl)
      (checkOddChunk_sound [5,3,2957,53,3,5,13,3,157,23,3,31,11,3,7,5,3,9068993,41,3,5,7,3,11,19,3,4441,2095601,3,28921,5,3,13,167] 50393998281636205 rfl))
      (odd_range_append (cur := 50393998281636273) (a := 34) (b := 34)
      (checkOddChunk_sound [3,5,29,3,1279,467,3,313,7,3,353,5,3,47,17,3,5,61,3,4093,11071,3,7,6673,3,41,5,3,19,7,3,5,18199,3] 50393998281636273 rfl)
      (checkOddChunk_sound [221831,37,3,13,71,3,1241341,5,3,7,11,3,5,19,3,18617,7,3,8719,127,3,11,5,3,2153,1231,3,5,9001,3,7,17,3,23] 50393998281636341 rfl)))
      (odd_range_append (cur := 50393998281636409) (a := 67) (b := 68)
      (odd_range_append (cur := 50393998281636409) (a := 33) (b := 34)
      (checkOddChunk_sound [439903,3,31,5,3,197,181,3,5,11,3,3853,1523,3,17,59077,3,7,5,3,11,13,3,5,7,3,137713,4229,3,83,223,3,179] 50393998281636409 rfl)
      (checkOddChunk_sound [5,3,82373,19,3,5,41,3,37,11,3,38088887,7,3,13,5,3,29,102054517,3,5,647,3,29135657,359,3,7,13,3,97,5,3,17,7] 50393998281636475 rfl))
      (odd_range_append (cur := 50393998281636543) (a := 34) (b := 34)
      (checkOddChunk_sound [3,5,1153,3,61,1213,3,19,11,3,1187,5,3,7,419,3,5,263,3,11,7,3,1777,277,3,1451,5,3,31,5927,3,5,13,3] 50393998281636543 rfl)
      (checkOddChunk_sound [7,10487,3,8429,149,3,3803,5,3,3727,1051,3,5,23,3,17,67,3,11,463,3,7,5,3,13,31,3,5,7,3,19,61,3,409] 50393998281636611 rfl)))))

private lemma g181 : Span 181 181 :=
  pair 181 p91279735474288321 p91279735474289407 rfl rfl rfl rfl
    (odd_range_append (cur := 91279735474288323) (a := 271) (b := 271)
      (odd_range_append (cur := 91279735474288323) (a := 135) (b := 136)
      (odd_range_append (cur := 91279735474288323) (a := 67) (b := 68)
      (odd_range_append (cur := 91279735474288323) (a := 33) (b := 34)
      (checkOddChunk_sound [3,5,8221,3,109,7,3,607,11,3,34301,5,3,53,17,3,5,8537,3,7,71,3,149,41,3,431,5,3,10597,29,3,5,13] 91279735474288323 rfl)
      (checkOddChunk_sound [3,23,3967,3,31,139,3,7,5,3,197,190639,3,5,7,3,317,19,3,11,1499,3,47,5,3,13,14669,3,5,107,3,41,17,3] 91279735474288389 rfl))
      (odd_range_append (cur := 91279735474288457) (a := 34) (b := 34)
      (checkOddChunk_sound [1907,7,3,70915501,5,3,7180793,11,3,5,1712411,3,51551,23,3,7,673,3,11,5,3,19,7,3,5,641,3,524681,12071,3,13,127,3,125119] 91279735474288457 rfl)
      (checkOddChunk_sound [5,3,7,93097,3,5,11,3,43,7,3,367,109,3,991,5,3,11,53,3,5,281,3,7,1447,3,18401,756887,3,31,5,3,17,72223] 91279735474288525 rfl)))
      (odd_range_append (cur := 91279735474288593) (a := 68) (b := 68)
      (odd_range_append (cur := 91279735474288593) (a := 34) (b := 34)
      (checkOddChunk_sound [3,5,1459,3,7607,11,3,311,2292767,3,7,5,3,61,13,3,5,7,3,239,13693,3,257,28517,3,233594483,5,3,37,19,3,5,17,3] 91279735474288593 rfl)
      (checkOddChunk_sound [107,211,3,23,7,3,13,5,3,3697,48563,3,5,474839,3,11,624859,3,7,13,3,3709,5,3,2273,7,3,5,73,3,39788663,37,3,19] 91279735474288661 rfl))
      (odd_range_append (cur := 91279735474288729) (a := 34) (b := 34)
      (checkOddChunk_sound [29,3,1601,5,3,7,61,3,5,277,3,13,7,3,11,17,3,103,5,3,31,45880753,3,5,13,3,7,67,3,29,71,3,17,5] 91279735474288729 rfl)
      (checkOddChunk_sound [3,43,11,3,5,233,3,83,157,3,57268331,3041,3,7,5,3,13,31,3,5,7,3,19,10405427,3,199,122437687,3,59,5,3,56941,17,3] 91279735474288797 rfl))))
      (odd_range_append (cur := 91279735474288865) (a := 135) (b := 136)
      (odd_range_append (cur := 91279735474288865) (a := 67) (b := 68)
      (odd_range_append (cur := 91279735474288865) (a := 33) (b := 34)
      (checkOddChunk_sound [5,11,3,37,251,3,101,7,3,3319,5,3,11,389,3,5,23,3,3881,29,3,7,254464867,3,1489781,5,3,79,7,3,5,151,3] 91279735474288865 rfl)
      (checkOddChunk_sound [71,11,3,8431,1901,3,23,5,3,7,163,3,5,9308329,3,29,7,3,191,103,3,773,5,3,1875161,1522051,3,5,13259,3,7,19,3,17] 91279735474288931 rfl))
      (odd_range_append (cur := 91279735474288999) (a := 34) (b := 34)
      (checkOddChunk_sound [11,3,3067,5,3,73,13,3,5,31,3,11,236261,3,127,491,3,7,5,3,10529,419,3,5,7,3,67,123493,3,43,249017,3,13,5] 91279735474288999 rfl)
      (checkOddChunk_sound [3,19,4801,3,5,29,3,23,953,3,11,7,3,37,5,3,17,240007,3,5,19,3,27457,563,3,7,100860283,3,283,5,3,281,7,3] 91279735474289067 rfl)))
      (odd_range_append (cur := 91279735474289135) (a := 68) (b := 68)
      (odd_range_append (cur := 91279735474289135) (a := 34) (b := 34)
      (checkOddChunk_sound [5,43138957,3,13,43,3,748091,4903,3,11,5,3,7,436309,3,5,13,3,167,7,3,6192161,337,3,19,5,3,41,1153,3,5,11,3,7] 91279735474289135 rfl)
      (checkOddChunk_sound [31,3,59,827,3,227267,5,3,11,19,3,5,214501159,3,135049,139,3,691,2137,3,7,5,3,809,29,3,5,7,3,149,11,3,809803,17] 91279735474289203 rfl))
      (odd_range_append (cur := 91279735474289271) (a := 34) (b := 34)
      (checkOddChunk_sound [3,233,5,3,47,101,3,5,3571,3,227,97,3,13,7,3,17,5,3,29,23,3,5,132222067,3,130589,13,3,7,11,3,4507,5,3] 91279735474289271 rfl)
      (checkOddChunk_sound [647,7,3,5,131,3,11,41,3,23,1439,3,23879,5,3,7,17,3,5,1553,3,103,7,3,467,31,3,79,5,3,181,13,3,5] 91279735474289339 rfl)))))

private lemma g182 : Span 182 182 :=
  pair 182 p78120687162386527 p78120687162387619 rfl rfl rfl rfl
    (odd_range_append (cur := 78120687162386529) (a := 272) (b := 273)
      (odd_range_append (cur := 78120687162386529) (a := 136) (b := 136)
      (odd_range_append (cur := 78120687162386529) (a := 68) (b := 68)
      (odd_range_append (cur := 78120687162386529) (a := 34) (b := 34)
      (checkOddChunk_sound [3,13,7,3,26053,11,3,1301,5,3,593,23,3,5,13,3,7,1571,3,2729,31,3,1213,5,3,59,83,3,5,103,3,79,431,3] 78120687162386529 rfl)
      (checkOddChunk_sound [23,19,3,7,5,3,13,241,3,5,7,3,165883,17,3,11,53,3,43,5,3,37,24782437,3,5,89358271,3,283,8786597,3,17,7,3,2548771] 78120687162386597 rfl))
      (odd_range_append (cur := 78120687162386665) (a := 34) (b := 34)
      (checkOddChunk_sound [5,3,69775729,11,3,5,73,3,29,82553203,3,7,23,3,11,5,3,7873,7,3,5,47,3,3167,13,3,2777,43,3,5059,5,3,7,113] 78120687162386665 rfl)
      (checkOddChunk_sound [3,5,11,3,101,7,3,83,79,3,907,5,3,11,202277,3,5,74729,3,7,367,3,113709119,26008999,3,2861,5,3,19,13,3,5,29,3] 78120687162386733 rfl)))
      (odd_range_append (cur := 78120687162386801) (a := 68) (b := 68)
      (odd_range_append (cur := 78120687162386801) (a := 34) (b := 34)
      (checkOddChunk_sound [47,11,3,347,193,3,7,5,3,61,37148387,3,5,7,3,211,3557,3,8089,59918563,3,13,5,3,107,89,3,5,32319277,3,17,65027,3,433] 78120687162386801 rfl)
      (checkOddChunk_sound [7,3,23,5,3,31,1289,3,5,181,3,11,16488119,3,7,137239,3,19,5,3,521,7,3,5,139,3,13,1296341,3,149,17,3,59,5] 78120687162386869 rfl))
      (odd_range_append (cur := 78120687162386937) (a := 34) (b := 34)
      (checkOddChunk_sound [3,7,19,3,5,13,3,22247,7,3,11,251,3,17,5,3,73,29,3,5,43,3,7,10211,3,67,47,3,811,5,3,13,11,3] 78120687162386937 rfl)
      (checkOddChunk_sound [5,881,3,23,38393,3,19,167,3,7,5,3,29,17,3,5,7,3,15737,263,3,7397909,661,3,53,5,3,107467,14423,3,5,11,3,75617] 78120687162387005 rfl))))
      (odd_range_append (cur := 78120687162387073) (a := 136) (b := 137)
      (odd_range_append (cur := 78120687162387073) (a := 68) (b := 68)
      (odd_range_append (cur := 78120687162387073) (a := 34) (b := 34)
      (checkOddChunk_sound [1741,3,13,7,3,37,5,3,11,1231,3,5,49177,3,100519,13,3,7,34147,3,6429551,5,3,41,7,3,5,31,3,19,11,3,15349,307] 78120687162387073 rfl)
      (checkOddChunk_sound [3,277,5,3,7,201389921,3,5,37,3,127877,7,3,17,19,3,90155231,5,3,139681,13,3,5,645179,3,7,128660149,3,1920043,11,3,29,5,3] 78120687162387141 rfl))
      (odd_range_append (cur := 78120687162387209) (a := 34) (b := 34)
      (checkOddChunk_sound [31245509,547,3,5,71,3,11,79,3,967,20367637,3,7,5,3,1061,23,3,5,7,3,31,211,3,27851,13,3,109,5,3,17,47,3,5] 78120687162387209 rfl)
      (checkOddChunk_sound [107,3,461,19,3,11,7,3,3671,5,3,11197,42967,3,5,61,3,13,31,3,7,29,3,257,5,3,601,7,3,5,13,3,233,137] 78120687162387277 rfl)))
      (odd_range_append (cur := 78120687162387345) (a := 68) (b := 69)
      (odd_range_append (cur := 78120687162387345) (a := 34) (b := 34)
      (checkOddChunk_sound [3,101,5337811,3,11,5,3,7,293,3,5,7283,3,17,7,3,29,23,3,7057,5,3,13,3875623,3,5,11,3,7,607,3,43,113,3] 78120687162387345 rfl)
      (checkOddChunk_sound [10253,5,3,11,151,3,5,7573,3,4673,1084799,3,31,17,3,7,5,3,2111,1021,3,5,7,3,251,11,3,13,911,3,17,5,3,227] 78120687162387413 rfl))
      (odd_range_append (cur := 78120687162387481) (a := 34) (b := 35)
      (checkOddChunk_sound [109,3,5,127,3,107,13,3,631,7,3,271,5,3,105729557,19,3,5,23,3,97,59,3,7,11,3,13510493,5,3,79,7,3,5,33106439] 78120687162387481 rfl)
      (checkOddChunk_sound [3,11,47,3,3810797,19477,3,23,5,3,7,13,3,5,83,3,193,7,3,19,787,3,173,5,3,683,37,3,5,15180743,3,7,163,3,11] 78120687162387549 rfl)))))

private lemma g183 : Span 183 183 :=
  pair 183 p25016149672697549 p25016149672698647 rfl rfl rfl rfl
    (odd_range_append (cur := 25016149672697551) (a := 274) (b := 274)
      (odd_range_append (cur := 25016149672697551) (a := 137) (b := 137)
      (odd_range_append (cur := 25016149672697551) (a := 68) (b := 69)
      (odd_range_append (cur := 25016149672697551) (a := 34) (b := 34)
      (checkOddChunk_sound [7639637,3,5,11,3,7,32603,3,71,5101,3,13,5,3,11,18958699,3,5,37,3,45077,311,3,59,13,3,7,5,3,167,19,3,5,7] 25016149672697551 rfl)
      (checkOddChunk_sound [3,7853,11,3,307,17,3,29,5,3,53,143111821,3,5,787609,3,13,9413,3,3701,7,3,17,5,3,79,31771,3,5,13,3,10429,157,3] 25016149672697619 rfl))
      (odd_range_append (cur := 25016149672697687) (a := 34) (b := 35)
      (checkOddChunk_sound [7,11,3,47,5,3,977,7,3,5,3733,3,11,31,3,2557,2063,3,199,5,3,7,17,3,5,241,3,4129,7,3,6114209,29,3,337] 25016149672697687 rfl)
      (checkOddChunk_sound [5,3,139,281,3,5,1451,3,7,137,3,11,41,3,303593,5,3,23,173,3,5,43,3,19,179,3,13,37,3,7,5,3,20707,11,3] 25016149672697755 rfl)))
      (odd_range_append (cur := 25016149672697825) (a := 68) (b := 69)
      (odd_range_append (cur := 25016149672697825) (a := 34) (b := 34)
      (checkOddChunk_sound [5,7,3,101,13,3,31,19,3,11,5,3,9157,53,3,5,131,3,41,26548723,3,17,7,3,402403,5,3,288109,23,3,5,11,3,44381] 25016149672697825 rfl)
      (checkOddChunk_sound [36217483,3,7,31,3,61,5,3,11,7,3,5,20411,3,223,29,3,23,83,3,277,5,3,7,67,3,5,547,3,59,7,3,37,225721] 25016149672697893 rfl))
      (odd_range_append (cur := 25016149672697961) (a := 34) (b := 35)
      (checkOddChunk_sound [3,13,5,3,17,103,3,5,76847,3,7,521,3,6217,13,3,71,5,3,127,120569,3,5,1223,3,35251,73,3,1093,11,3,7,5,3] 25016149672697961 rfl)
      (checkOddChunk_sound [19,37,3,5,7,3,11,701,3,137,652957,3,229,5,3,607,3041,3,5,13,3,17,227,3,7580747,7,3,557,5,3,107,187367,3,5,29] 25016149672698029 rfl))))
      (odd_range_append (cur := 25016149672698099) (a := 137) (b := 137)
      (odd_range_append (cur := 25016149672698099) (a := 68) (b := 69)
      (odd_range_append (cur := 25016149672698099) (a := 34) (b := 34)
      (checkOddChunk_sound [3,1697,2345573,3,7,2939,3,6134837,5,3,13,7,3,5,443,3,89203,149,3,173,17,3,19,5,3,7,11,3,5,23,3,179,7,3] 25016149672698099 rfl)
      (checkOddChunk_sound [89,53,3,11,5,3,37,19,3,5,59,3,7,5879,3,13,1274017,3,23,5,3,31,191,3,5,11,3,1873,13,3,43,13681,3,7] 25016149672698167 rfl))
      (odd_range_append (cur := 25016149672698235) (a := 34) (b := 35)
      (checkOddChunk_sound [5,3,11,17,3,5,7,3,123787,37,3,19,1931,3,1603681,5,3,61,29,3,5,71,3,283,11,3,19801,7,3,331,5,3,593,13] 25016149672698235 rfl)
      (checkOddChunk_sound [3,5,54361,3,157,43,3,7,709,3,281,5,3,29,7,3,5,2111597,3,23,17,3,3169,11,3,13,5,3,7,17383,3,5,223,3,11] 25016149672698303 rfl)))
      (odd_range_append (cur := 25016149672698373) (a := 68) (b := 69)
      (odd_range_append (cur := 25016149672698373) (a := 34) (b := 34)
      (checkOddChunk_sound [7,3,17,13,3,103,5,3,8445649,61,3,5,49175957,3,7,1423,3,405827,19,3,2383,5,3,71,829,3,5,83,3,13,23,3,11,727] 25016149672698373 rfl)
      (checkOddChunk_sound [3,7,5,3,2767,73,3,5,7,3,821,281683,3,599,6947,3,211,5,3,17,11,3,5,53,3,12823,877,3,106357,7,3,11,5,3] 25016149672698441 rfl))
      (odd_range_append (cur := 25016149672698509) (a := 34) (b := 35)
      (checkOddChunk_sound [13,229,3,5,41,3,523,19,3,7,3438763,3,571,5,3,47,7,3,5,11,3,175573,15314347,3,21221,61553,3,193,5,3,7,23,3,5] 25016149672698509 rfl)
      (checkOddChunk_sound [44909,3,17,7,3,13,103,3,53,5,3,19,24638473,3,5,5839,3,7,11,3,23,29,3,37,5,3,2927,27871339,3,5,19,3,94693,31,3] 25016149672698577 rfl)))))

private lemma g184 : Span 184 184 :=
  pair 184 p100782668521266887 p100782668521267991 rfl rfl rfl rfl
    (odd_range_append (cur := 100782668521266889) (a := 275) (b := 276)
      (odd_range_append (cur := 100782668521266889) (a := 137) (b := 138)
      (odd_range_append (cur := 100782668521266889) (a := 68) (b := 69)
      (odd_range_append (cur := 100782668521266889) (a := 34) (b := 34)
      (checkOddChunk_sound [769,3,7,5,3,19,13,3,5,7,3,83,186145777,3,25799,11,3,383,5,3,3089,673,3,5,19,3,11,17,3,211,7,3,13,5] 100782668521266889 rfl)
      (checkOddChunk_sound [3,197,101,3,5,937,3,149,7700071,3,7,13,3,29,5,3,367,7,3,5,1553,3,109,193,3,11,26212789,3,19,5,3,7,209770387,3] 100782668521266957 rfl))
      (odd_range_append (cur := 100782668521267025) (a := 34) (b := 35)
      (checkOddChunk_sound [5,12761197,3,13,7,3,47,13171,3,61,5,3,31,11,3,5,13,3,7,59,3,37,89,3,11,5,3,17,293,3,5,23,3,353] 100782668521267025 rfl)
      (checkOddChunk_sound [107,3,13913,29,3,7,5,3,13,31,3,5,7,3,694373,872099,3,19,41,3,23,5,3,11,37,3,5,17,3,4481,42473,3,29,7,3] 100782668521267093 rfl)))
      (odd_range_append (cur := 100782668521267163) (a := 69) (b := 69)
      (odd_range_append (cur := 100782668521267163) (a := 34) (b := 35)
      (checkOddChunk_sound [73,5,3,151,199,3,5,79,3,17,11,3,7,58790779,3,491,5,3,188729,7,3,5,1361,3,41,13,3,4513,109,3,2753,5,3,7] 100782668521267163 rfl)
      (checkOddChunk_sound [40153,3,5,497177,3,19,7,3,89,11,3,6911,5,3,839,53,3,5,29209,3,7,29,3,8681,19,3,17,5,3,37,13,3,5,31,3] 100782668521267231 rfl))
      (odd_range_append (cur := 100782668521267301) (a := 34) (b := 35)
      (checkOddChunk_sound [1559,487,3,107,73,3,7,5,3,47,269,3,5,7,3,29,440399,3,11,181,3,13,5,3,1447,17,3,5,64373,3,1439,23,3,53] 100782668521267301 rfl)
      (checkOddChunk_sound [7,3,11317,5,3,15017,11,3,5,601,3,88661,19,3,7,1021,3,11,5,3,23,7,3,5,59,3,13,859,3,313,19423801,3,277,5,3] 100782668521267369 rfl))))
      (odd_range_append (cur := 100782668521267439) (a := 138) (b := 138)
      (odd_range_append (cur := 100782668521267439) (a := 69) (b := 69)
      (odd_range_append (cur := 100782668521267439) (a := 34) (b := 35)
      (checkOddChunk_sound [7,1997,3,5,11,3,349,7,3,41,617,3,97,5,3,11,151,3,5,283,3,7,31,3,17,491591,3,79,5,3,13,23,3,5] 100782668521267439 rfl)
      (checkOddChunk_sound [19,3,37,11,3,421,7187,3,7,5,3,431,61,3,5,7,3,43,14479,3,23,67,3,12553,5,3,52393207,1171,3,5,101,3,51550333,127,3] 100782668521267507 rfl))
      (odd_range_append (cur := 100782668521267577) (a := 34) (b := 35)
      (checkOddChunk_sound [13,7,3,19,5,3,17,461,3,5,108421,3,11,13,3,7,32579,3,3079,5,3,26387533,7,3,5,43,3,919,331,3,104887313,23,3,31671089] 100782668521267577 rfl)
      (checkOddChunk_sound [5,3,7,79,3,5,17,3,167,7,3,11,31,3,27743,5,3,29,13,3,5,71,3,7,251,3,19,23981,3,41,5,3,30643,11,3] 100782668521267645 rfl)))
      (odd_range_append (cur := 100782668521267715) (a := 69) (b := 69)
      (odd_range_append (cur := 100782668521267715) (a := 34) (b := 35)
      (checkOddChunk_sound [5,136963,3,137,367,3,1117,29179,3,7,5,3,73134953,83,3,5,7,3,2521,112979,3,241,13,3,103,5,3,101,59,3,5,11,3,89] 100782668521267715 rfl)
      (checkOddChunk_sound [98245867,3,2003,7,3,17,5,3,11,103573,3,5,37,3,13,3011,3,7,523,3,23,5,3,71,7,3,5,13,3,337,11,3,925147,19,3] 100782668521267783 rfl))
      (odd_range_append (cur := 100782668521267853) (a := 34) (b := 35)
      (checkOddChunk_sound [29,5,3,7,17,3,5,41,3,256049,7,3,163,2659,3,47,5,3,13,8011,3,5,53,3,7,223,3,83,11,3,10613,5,3,1571] 100782668521267853 rfl)
      (checkOddChunk_sound [631,3,5,2099,3,11,12619,3,6133,65447,3,7,5,3,41,67,3,5,7,3,23,17,3,13,29,3,677,5,3,31,3623,3,5,277,3] 100782668521267921 rfl)))))

private lemma g185 : Span 185 185 :=
  pair 185 p98478363965750941 p98478363965752051 rfl rfl rfl rfl
    (odd_range_append (cur := 98478363965750943) (a := 277) (b := 277)
      (odd_range_append (cur := 98478363965750943) (a := 138) (b := 139)
      (odd_range_append (cur := 98478363965750943) (a := 69) (b := 69)
      (odd_range_append (cur := 98478363965750943) (a := 34) (b := 35)
      (checkOddChunk_sound [3,5,242355739,3,7,23,3,17,79,3,47,5,3,691,157,3,5,13,3,181,109,3,109937,11,3,7,5,3,23,701,3,5,7,3] 98478363965750943 rfl)
      (checkOddChunk_sound [11,419,3,43,1103,3,31,5,3,13,863,3,5,107,3,38047,26274361,3,1039,7,3,9619,5,3,17,3691,3,5,889001,3,19,265100683,3,7,7503553] 98478363965751011 rfl))
      (odd_range_append (cur := 98478363965751081) (a := 34) (b := 35)
      (checkOddChunk_sound [3,37,5,3,1427,7,3,5,503,3,48557317,43,3,13,19,3,7459,5,3,7,11,3,5,17,3,6787637,7,3,23,283,3,11,5,3] 98478363965751081 rfl)
      (checkOddChunk_sound [61,29,3,5,37,3,7,179878393,3,1493,307,3,619,5,3,4289,65843,3,5,11,3,224113,859,3,97,163,3,7,5,3,11,13,3,5,7] 98478363965751149 rfl)))
      (odd_range_append (cur := 98478363965751219) (a := 69) (b := 70)
      (odd_range_append (cur := 98478363965751219) (a := 34) (b := 35)
      (checkOddChunk_sound [3,68501,19,3,151,17,3,103,5,3,5167,1907,3,5,1823281,3,107,11,3,197,7,3,13,5,3,421,31,3,5,2389,3,127,19379,3] 98478363965751219 rfl)
      (checkOddChunk_sound [7,13,3,5521,5,3,19,7,3,5,9860819,3,131,7855403,3,41,11,3,12203,5,3,7,17,3,5,19,3,11,7,3,2083,1117,3,193,5] 98478363965751287 rfl))
      (odd_range_append (cur := 98478363965751357) (a := 35) (b := 35)
      (checkOddChunk_sound [3,131969,43,3,5,13,3,7,53,3,4373531,37,3,29,5,3,431,97,3,5,9577979,3,71,17327,3,11,971,3,7,5,3,13,439,3,5] 98478363965751357 rfl)
      (checkOddChunk_sound [7,3,2411107,17,3,18596881,103,3,239,5,3,224646353,11,3,5,31,3,291043,5647,3,17,7,3,11,5,3,53,41,3,5,50773,3,6173,389,3] 98478363965751427 rfl))))
      (odd_range_append (cur := 98478363965751497) (a := 138) (b := 139)
      (odd_range_append (cur := 98478363965751497) (a := 69) (b := 69)
      (odd_range_append (cur := 98478363965751497) (a := 34) (b := 35)
      (checkOddChunk_sound [7,29,3,593,5,3,383,7,3,5,11,3,1973,13,3,19,151,3,43,5,3,7,137,3,5,128347847,3,23,7,3,29,5857,3,41] 98478363965751497 rfl)
      (checkOddChunk_sound [5,3,17,367,3,5,251,3,7,11,3,1259,221160031,3,3613,5,3,157,13,3,5,4013,3,89,67,3,1571,43,3,7,5,3,11383,51973,3] 98478363965751565 rfl))
      (odd_range_append (cur := 98478363965751635) (a := 34) (b := 35)
      (checkOddChunk_sound [5,7,3,19,23,3,563,11,3,13,5,3,890147,4138307,3,5,2689,3,11,29,3,9021511,7,3,127747,5,3,23,53,3,5,227,3,101] 98478363965751635 rfl)
      (checkOddChunk_sound [271,3,7,140527,3,1049,5,3,277,7,3,5,41,3,13,199,3,11,17,3,523,5,3,7,23288563,3,5,13,3,6829687,7,3,31,73,3] 98478363965751703 rfl)))
      (odd_range_append (cur := 98478363965751773) (a := 69) (b := 70)
      (odd_range_append (cur := 98478363965751773) (a := 34) (b := 35)
      (checkOddChunk_sound [17,5,3,97,11,3,5,5419,3,7,19,3,53,2671,3,11,5,3,13,20219,3,5,30137,3,2043599,37,3,23,31,3,7,5,3,149] 98478363965751773 rfl)
      (checkOddChunk_sound [17,3,5,7,3,103,87649,3,883,301114273,3,643,5,3,11,10867,3,5,43,3,61,26597,3,13,7,3,107,5,3,8387,281,3,5,19,3] 98478363965751841 rfl))
      (odd_range_append (cur := 98478363965751911) (a := 35) (b := 35)
      (checkOddChunk_sound [4309049,11,3,7,23,3,79943,5,3,30713,7,3,5,337,3,264697,17,3,1069,449,3,31,5,3,7,1549,3,5,89,3,37,7,3,17,11] 98478363965751911 rfl)
      (checkOddChunk_sound [3,19,5,3,113921,13,3,5,47,3,7,61,3,32941,53,3,401,5,3,541,19,3,5,238711769,3,5103121,842161,3,16825261,569,3,7,5,3,43] 98478363965751981 rfl)))))

private lemma g186 : Span 186 186 :=
  pair 186 p183670944093871963 p183670944093873079 rfl rfl rfl rfl
    (odd_range_append (cur := 183670944093871965) (a := 278) (b := 279)
      (odd_range_append (cur := 183670944093871965) (a := 139) (b := 139)
      (odd_range_append (cur := 183670944093871965) (a := 69) (b := 70)
      (odd_range_append (cur := 183670944093871965) (a := 34) (b := 35)
      (checkOddChunk_sound [3,107,7,3,17,5,3,79,31,3,5,5273,3,112139,11,3,7,2593,3,71,5,3,1427,7,3,5,29,3,41,19,3,13,223,3] 183670944093871965 rfl)
      (checkOddChunk_sound [85313,5,3,7,17,3,5,127,3,20899,7,3,257,11,3,166399,5,3,77933,47,3,5,23,3,7,20089,3,37,911,3,241,5,3,19,491] 183670944093872033 rfl))
      (odd_range_append (cur := 183670944093872103) (a := 35) (b := 35)
      (checkOddChunk_sound [3,5,103,3,739,24197,3,1249,8274493,3,7,5,3,101,13,3,5,7,3,5119,17,3,11,331,3,3301,5,3,2908889,37,3,5,31,3,41579] 183670944093872103 rfl)
      (checkOddChunk_sound [244619,3,17,7,3,13,5,3,151,11,3,5,9787,3,1531,499,3,7,13,3,11,5,3,167,7,3,5,251,3,5437643,370443431,3,179,4373,3] 183670944093872173 rfl)))
      (odd_range_append (cur := 183670944093872243) (a := 69) (b := 70)
      (odd_range_append (cur := 183670944093872243) (a := 34) (b := 35)
      (checkOddChunk_sound [51325597,5,3,7,19,3,5,11,3,13,7,3,41,67,3,89,5,3,11,691,3,5,13,3,7,821,3,59,71777,3,51818803,5,3,37] 183670944093872243 rfl)
      (checkOddChunk_sound [32159,3,5,683,3,163,11,3,19,168781,3,7,5,3,13,211,3,5,7,3,1910927,23,3,52057,252716209,3,2789,5,3,129597289,35227,3,5,708311,3] 183670944093872311 rfl))
      (odd_range_append (cur := 183670944093872381) (a := 35) (b := 35)
      (checkOddChunk_sound [17,37,3,290672671,7,3,883,5,3,23,11699,3,5,83,3,11,337,3,7,811,3,29,5,3,71,7,3,5,3907,3,19,13,3,47,17] 183670944093872381 rfl)
      (checkOddChunk_sound [3,79,5,3,7,421,3,5,227,3,1742473,7,3,11,19,3,17,5,3,293,23,3,5,20011,3,7,137,3,223015867,43,3,41,5,3,103] 183670944093872451 rfl))))
      (odd_range_append (cur := 183670944093872521) (a := 139) (b := 140)
      (odd_range_append (cur := 183670944093872521) (a := 69) (b := 70)
      (odd_range_append (cur := 183670944093872521) (a := 34) (b := 35)
      (checkOddChunk_sound [11,3,5,61,3,37,59,3,23,29,3,7,5,3,26479,17,3,5,7,3,191,19160291,3,547,15161,3,13,5,3,53,2741,3,5,11] 183670944093872521 rfl)
      (checkOddChunk_sound [3,139,19,3,29,7,3,3823,5,3,11,79,3,5,449,3,1153,487,3,7,23,3,2803,5,3,167633,7,3,5,163,3,13,11,3,607] 183670944093872589 rfl))
      (odd_range_append (cur := 183670944093872659) (a := 35) (b := 35)
      (checkOddChunk_sound [100811,3,31,5,3,7,67,3,5,13,3,43,7,3,17,3613,3,44477539,5,3,22051,467,3,5,19,3,7,29,3,116656103,11,3,73,5,3] 183670944093872659 rfl)
      (checkOddChunk_sound [13,227233,3,5,757,3,11,53318929,3,4967,21563,3,7,5,3,41,269,3,5,7,3,29,1163,3,113,19687,3,19,5,3,17,53,3,5,102259] 183670944093872729 rfl)))
      (odd_range_append (cur := 183670944093872799) (a := 70) (b := 70)
      (odd_range_append (cur := 183670944093872799) (a := 35) (b := 35)
      (checkOddChunk_sound [3,39241561,97,3,11,7,3,23,5,3,2887,19,3,5,37,3,7632701,13,3,7,8263,3,128894239,5,3,31,7,3,5,17,3,1279,4651,3,187111] 183670944093872799 rfl)
      (checkOddChunk_sound [73,3,11,5,3,7,199,3,5,29,3,17,7,3,19,109,3,5857,5,3,1097,13,3,5,11,3,7,41,3,79,1231,3,193,5,3] 183670944093872869 rfl))
      (odd_range_append (cur := 183670944093872939) (a := 35) (b := 35)
      (checkOddChunk_sound [11,117474943,3,5,307,3,23,179,3,4519,17,3,7,5,3,14155439,149,3,5,7,3,46549,11,3,356961443,13,3,17,5,3,33122591,10597,3,5,2423] 183670944093872939 rfl)
      (checkOddChunk_sound [3,19,3319,3,2281,7,3,157,5,3,317,20471287,3,5,107,3,13,23,3,7,11,3,2069,5,3,27143,7,3,5,13,3,11,67,3,29527] 183670944093873009 rfl)))))

private lemma g187 : Span 187 187 :=
  pair 187 p31068473876462989 p31068473876464111 rfl rfl rfl rfl
    (odd_range_append (cur := 31068473876462991) (a := 280) (b := 280)
      (odd_range_append (cur := 31068473876462991) (a := 140) (b := 140)
      (odd_range_append (cur := 31068473876462991) (a := 70) (b := 70)
      (odd_range_append (cur := 31068473876462991) (a := 35) (b := 35)
      (checkOddChunk_sound [3,227,5,3,13477,11,3,5,47,3,9437,23,3,2357,53,3,7,5,3,79,709,3,5,7,3,59,18547031,3,9203,13,3,21727,5,3,23] 31068473876462991 rfl)
      (checkOddChunk_sound [19,3,5,11,3,6871,17,3,43,7,3,249863,5,3,11,29,3,5,73,3,13,109,3,7,101,3,35393,5,3,587,7,3,5,13,3] 31068473876463061 rfl))
      (odd_range_append (cur := 31068473876463131) (a := 35) (b := 35)
      (checkOddChunk_sound [41,11,3,19,6661,3,1583,5,3,7,23,3,5,173,3,37,7,3,47237677,97,3,1429,5,3,13,263,3,5,79,3,7,20844517,3,23,11] 31068473876463131 rfl)
      (checkOddChunk_sound [3,1031413,5,3,17,59023,3,5,1831,3,11,193,3,777463,105542257,3,7,5,3,99869797,83,3,5,7,3,19,163,3,13,433,3,107,5,3,501577] 31068473876463201 rfl)))
      (odd_range_append (cur := 31068473876463271) (a := 70) (b := 70)
      (odd_range_append (cur := 31068473876463271) (a := 35) (b := 35)
      (checkOddChunk_sound [5069159,3,5,17,3,103,13,3,11,7,3,89,5,3,281,461,3,5,71,3,17,31,3,7,1543,3,29,5,3,52181,7,3,5,53,3] 31068473876463271 rfl)
      (checkOddChunk_sound [41759371,18059,3,34583,331,3,11,5,3,7,13,3,5,7673,3,509,7,3,41,17,3,37,5,3,61,13566307,3,5,11,3,7,19,3,83,631] 31068473876463341 rfl))
      (odd_range_append (cur := 31068473876463411) (a := 35) (b := 35)
      (checkOddChunk_sound [3,13,5,3,11,43,3,5,23,3,409,229,3,31,13,3,7,5,3,71,1305743,3,5,7,3,13157887,11,3,4392523,3001,3,23,5,3,19] 31068473876463411 rfl)
      (checkOddChunk_sound [17,3,5,103,3,13,2274551,3,29,7,3,79,5,3,5362993,61,3,5,13,3,881,641,3,7,11,3,127,5,3,109,7,3,5,4289,3] 31068473876463481 rfl))))
      (odd_range_append (cur := 31068473876463551) (a := 140) (b := 140)
      (odd_range_append (cur := 31068473876463551) (a := 70) (b := 70)
      (odd_range_append (cur := 31068473876463551) (a := 35) (b := 35)
      (checkOddChunk_sound [11,6263,3,97,5717,3,199,5,3,7,47,3,5,853,3,661,7,3,941,2687,3,19,5,3,8850073,5776027,3,5,3257,3,7,29,3,11,61819] 31068473876463551 rfl)
      (checkOddChunk_sound [3,31,5,3,52021,19,3,5,151,3,175753,349,3,13,89,3,7,5,3,1277,11,3,5,7,3,29,13,3,6121,37,3,11,5,3,51539] 31068473876463621 rfl))
      (odd_range_append (cur := 31068473876463691) (a := 35) (b := 35)
      (checkOddChunk_sound [107,3,5,113,3,383,23,3,19,7,3,980803,5,3,17,3067,3,5,11,3,48938159,71,3,7,83,3,11617,5,3,11,7,3,5,109,3] 31068473876463691 rfl)
      (checkOddChunk_sound [53,129516133,3,367,3798643,3,769,5,3,7,233,3,5,17,3,3440933,7,3,1999,137013917,3,13,5,3,31,829,3,5,467,3,7,17077,3,37,13] 31068473876463761 rfl)))
      (odd_range_append (cur := 31068473876463831) (a := 70) (b := 70)
      (odd_range_append (cur := 31068473876463831) (a := 35) (b := 35)
      (checkOddChunk_sound [3,10772623,5,3,9439,23,3,5,1091,3,43,47,3,1163,11,3,7,5,3,41,31,3,5,7,3,11,3660893,3,23,17,3,59289721,5,3,103] 31068473876463831 rfl)
      (checkOddChunk_sound [37,3,5,13,3,94541,197,3,101,7,3,17,5,3,68687,389,3,5,43,3,743,167,3,7,2557,3,24558673,5,3,13,7,3,5,6166271,3] 31068473876463901 rfl))
      (odd_range_append (cur := 31068473876463971) (a := 35) (b := 35)
      (checkOddChunk_sound [2741,19,3,79,23,3,9369859,5,3,7,11,3,5,419,3,875269,7,3,887,2089,3,11,5,3,29,6705481,3,5,4547,3,7,41,3,13,139] 31068473876463971 rfl)
      (checkOddChunk_sound [3,1201,5,3,19,10753,3,5,11,3,87251,13,3,1370981,251,3,7,5,3,11,327511,3,5,7,3,337,17,3,20887,5569,3,59,5,3,43] 31068473876464041 rfl)))))

private lemma g188 : Span 188 188 :=
  pair 188 p57701567767397551 p57701567767398679 rfl rfl rfl rfl
    (odd_range_append (cur := 57701567767397553) (a := 281) (b := 282)
      (odd_range_append (cur := 57701567767397553) (a := 140) (b := 141)
      (odd_range_append (cur := 57701567767397553) (a := 70) (b := 70)
      (odd_range_append (cur := 57701567767397553) (a := 35) (b := 35)
      (checkOddChunk_sound [3,5,43,3,7,389,3,13,50276087,3,29,5,3,6653,41,3,5,11,3,617,13,3,110958427,17,3,7,5,3,11,203596769,3,5,7,3,7691] 57701567767397553 rfl)
      (checkOddChunk_sound [19,3,549569,23774561,3,17,5,3,2899691,509,3,5,839,3,59,11,3,283,7,3,41,5,3,47,13,3,5,503,3,241,337,3,7,29,3] 57701567767397623 rfl))
      (odd_range_append (cur := 57701567767397693) (a := 35) (b := 35)
      (checkOddChunk_sound [37,5,3,19,7,3,5,223,3,151,48648403,3,31,11,3,13,5,3,7,24683,3,5,19,3,11,7,3,29,13,3,227,5,3,3571,211] 57701567767397693 rfl)
      (checkOddChunk_sound [3,5,37,3,7,139,3,89,31,3,79,5,3,1427,23,3,5,2347,3,13,17,3,11,73,3,7,5,3,127,113,3,5,7,3,157] 57701567767397763 rfl)))
      (odd_range_append (cur := 57701567767397833) (a := 70) (b := 71)
      (odd_range_append (cur := 57701567767397833) (a := 35) (b := 35)
      (checkOddChunk_sound [43943,3,17,269,3,601,5,3,67,11,3,5,47,3,115099,29,3,1783,7,3,11,5,3,13,75533489,3,5,59,3,225343,179,3,7,3943,3] 57701567767397833 rfl)
      (checkOddChunk_sound [31,5,3,41,7,3,5,11,3,29,19379,3,19,23,3,53,5,3,7,79,3,5,116443,3,47,7,3,13,7669,3,661,5,3,147211,433] 57701567767397903 rfl))
      (odd_range_append (cur := 57701567767397973) (a := 35) (b := 36)
      (checkOddChunk_sound [3,5,1163,3,7,11,3,43,37,3,27993841,5,3,2302543,325477,3,5,17,3,50441,151,3,499,27647,3,7,5,3,4996279,311,3,5,7,3,17] 57701567767397973 rfl)
      (checkOddChunk_sound [103,3,113,11,3,149,5,3,36058159,13,3,5,23,3,11,41,3,71,7,3,7351,5,3,31,263,3,5,173,3,73,90914921,3,7,17,3,13] 57701567767398043 rfl))))
      (odd_range_append (cur := 57701567767398115) (a := 141) (b := 141)
      (odd_range_append (cur := 57701567767398115) (a := 70) (b := 71)
      (odd_range_append (cur := 57701567767398115) (a := 35) (b := 35)
      (checkOddChunk_sound [5,3,18200657,7,3,5,439,3,491,89,3,11,13,3,17,5,3,7,31,3,5,3191,3,15121,7,3,2459,1009,3,2179,5,3,6263,11,3] 57701567767398115 rfl)
      (checkOddChunk_sound [5,36277,3,7,19,3,30133,107,3,11,5,3,383,17,3,5,13,3,2437,283,3,9284047,59785793,3,7,5,3,1260167,59,3,5,7,3,23,431] 57701567767398185 rfl))
      (odd_range_append (cur := 57701567767398255) (a := 35) (b := 36)
      (checkOddChunk_sound [3,79,101,3,11393,5,3,11,10289,3,5,181537,3,373,83,3,1213,7,3,2659,5,3,244021,257,3,5,19,3,89,11,3,7,41,3,599] 57701567767398255 rfl)
      (checkOddChunk_sound [5,3,139,7,3,5,31,3,389,23,3,13,199,3,9311,5,3,7,71,3,5,5333,3,307,7,3,97,11,3,19,5,3,23,92569,3,5] 57701567767398325 rfl)))
      (odd_range_append (cur := 57701567767398397) (a := 70) (b := 71)
      (odd_range_append (cur := 57701567767398397) (a := 35) (b := 35)
      (checkOddChunk_sound [4493,3,7,75126083,3,79613,55163,3,107,5,3,421,19,3,5,691,3,911,37,3,118423,226873043,3,7,5,3,17,13,3,5,7,3,31,53,3] 57701567767398397 rfl)
      (checkOddChunk_sound [11,1451,3,1237,5,3,1733,23,3,5,1637,3,65381,747829,3,19,7,3,13,5,3,11784347,11,3,5,17,3,4991347,31,3,7,13,3,11,5] 57701567767398467 rfl))
      (odd_range_append (cur := 57701567767398537) (a := 35) (b := 36)
      (checkOddChunk_sound [3,73,7,3,5,2780801,3,17,364717,3,19186169,29,3,193,5,3,7,97,3,5,11,3,13,7,3,163,43,3,2473,5,3,11,51061,3,5] 57701567767398537 rfl)
      (checkOddChunk_sound [13,3,7,3856147,3,29,17,3,89203,5,3,109,1409,3,5,2287,3,229,11,3,31,19,3,7,5,3,13,103,3,5,7,3,8741,1693,3,997] 57701567767398607 rfl)))))

private lemma g189 : Span 189 189 :=
  pair 189 p59847994456941689 p59847994456942823 rfl rfl rfl rfl
    (odd_range_append (cur := 59847994456941691) (a := 283) (b := 283)
      (odd_range_append (cur := 59847994456941691) (a := 141) (b := 142)
      (odd_range_append (cur := 59847994456941691) (a := 70) (b := 71)
      (odd_range_append (cur := 59847994456941691) (a := 35) (b := 35)
      (checkOddChunk_sound [7,3,5,17,3,443,47,3,41,131,3,11,5,3,7,43520749,3,5,1049,3,17,7,3,479,42797,3,13,5,3,634717,92796989,3,5,11,3] 59847994456941691 rfl)
      (checkOddChunk_sound [7,43,3,677,13,3,37,5,3,11,19,3,5,59,3,31,85661,3,47,17,3,7,5,3,79,673,3,5,7,3,13,11,3,541,1471] 59847994456941761 rfl))
      (odd_range_append (cur := 59847994456941831) (a := 35) (b := 36)
      (checkOddChunk_sound [3,17,5,3,853,10883,3,5,13,3,102653,23,3,19,7,3,16061,5,3,73,29,3,5,53,3,101,151,3,7,11,3,137,5,3,13] 59847994456941831 rfl)
      (checkOddChunk_sound [7,3,5,599,3,11,1493,3,2287,139,3,397,5,3,7,227,3,5,97,3,179,7,3,809,9173,3,41,5,3,54517,47916997,3,5,79,3,7] 59847994456941901 rfl)))
      (odd_range_append (cur := 59847994456941973) (a := 71) (b := 71)
      (odd_range_append (cur := 59847994456941973) (a := 35) (b := 36)
      (checkOddChunk_sound [23233283,3,11,71,3,53,5,3,1499,23,3,5,977,3,127,13,3,3167869,19,3,7,5,3,17827,11,3,5,7,3,6009631,89,3,17,31,3] 59847994456941973 rfl)
      (checkOddChunk_sound [11,5,3,2339,131779331,3,5,342899,3,160669,3035191,3,12781,7,3,17903,5,3,47,13,3,5,11,3,210477779,113,3,7,61,3,29,5,3,11,7,3] 59847994456942043 rfl))
      (odd_range_append (cur := 59847994456942115) (a := 35) (b := 36)
      (checkOddChunk_sound [5,41,3,71,19,3,45979,23,3,13,5,3,7,59,3,5,13623431,3,20051363,7,3,25101689,13,3,31,5,3,24179,3518311,3,5,1009,3,7,6131] 59847994456942115 rfl)
      (checkOddChunk_sound [3,2113,167,3,43,5,3,19,277,3,5,17,3,13,1403533,3,37,11,3,7,5,3,739021,571,3,5,7,3,11,157,3,34234931,181,3,1171,5] 59847994456942185 rfl))))
      (odd_range_append (cur := 59847994456942257) (a := 141) (b := 142)
      (odd_range_append (cur := 59847994456942257) (a := 70) (b := 71)
      (odd_range_append (cur := 59847994456942257) (a := 35) (b := 35)
      (checkOddChunk_sound [3,59,929,3,5,23,3,191,2473,3,29,7,3,79,5,3,13,37,3,5,3457,3,53,509,3,7,17,3,19,5,3,113,7,3,5] 59847994456942257 rfl)
      (checkOddChunk_sound [107,3,401,577,3,857,65921,3,17,5,3,7,11,3,5,189313763,3,47,7,3,13,52893319,3,11,5,3,859,103,3,5,271,3,7,13,3] 59847994456942327 rfl))
      (odd_range_append (cur := 59847994456942397) (a := 35) (b := 36)
      (checkOddChunk_sound [8540243,348149,3,631,5,3,8753,17,3,5,11,3,6192493,109,3,19,5843,3,7,5,3,11,79,3,5,7,3,23,73,3,136276319,25169,3,19783957,5] 59847994456942397 rfl)
      (checkOddChunk_sound [3,2311,13,3,5,149,3,173,11,3,101,7,3,863,5,3,85369,811,3,5,269,3,641,17,3,7,97,3,13,5,3,953,7,3,5,43] 59847994456942467 rfl)))
      (odd_range_append (cur := 59847994456942539) (a := 71) (b := 71)
      (odd_range_append (cur := 59847994456942539) (a := 35) (b := 36)
      (checkOddChunk_sound [3,19,23,3,17,11,3,718357,5,3,7,67,3,5,29,3,11,7,3,24930779,19,3,40432187,5,3,23,281,3,5,31,3,7,3593,3,1091] 59847994456942539 rfl)
      (checkOddChunk_sound [41,3,59,5,3,53,3719,3,5,13,3,4004057,9209,3,11,263,3,7,5,3,17,4111,3,5,7,3,37,112019,3,7639,22547557,3,1609,5,3,13] 59847994456942609 rfl))
      (odd_range_append (cur := 59847994456942681) (a := 35) (b := 36)
      (checkOddChunk_sound [11,3,5,10433,3,41,19,3,79601,7,3,11,5,3,43,233,3,5,17,3,31,1229,3,7,669857,3,10524359,5,3,83,7,3,5,11,3] 59847994456942681 rfl)
      (checkOddChunk_sound [17,139,3,13,163,3,127,5,3,7,113,3,5,11353,3,12107,7,3,31873,151,3,103,5,3,29,1951,3,5,19,3,7,11,3,373,17,3] 59847994456942751 rfl)))))

private lemma g190 : Span 190 190 :=
  pair 190 p79017505670475503 p79017505670476643 rfl rfl rfl rfl
    (odd_range_append (cur := 79017505670475505) (a := 284) (b := 285)
      (odd_range_append (cur := 79017505670475505) (a := 142) (b := 142)
      (odd_range_append (cur := 79017505670475505) (a := 71) (b := 71)
      (odd_range_append (cur := 79017505670475505) (a := 35) (b := 36)
      (checkOddChunk_sound [5,3,23,37,3,5,17,3,31,151,3,79,503,3,7,5,3,191,13,3,5,7,3,17,6722239,3,149858887,11,3,857,5,3,139,337,3] 79017505670475505 rfl)
      (checkOddChunk_sound [5,1229,3,11,31,3,30853,7,3,13,5,3,43,23,3,5,787,3,19,61,3,7,13,3,29,5,3,15329,7,3,5,27277,3,2131,991,3] 79017505670475575 rfl))
      (odd_range_append (cur := 79017505670475647) (a := 35) (b := 36)
      (checkOddChunk_sound [11,19,3,17,5,3,7,1259,3,5,109,3,13,7,3,827,929,3,4685713,5,3,229,11,3,5,13,3,7,83,3,31,277,3,11,5] 79017505670475647 rfl)
      (checkOddChunk_sound [3,67,17,3,5,2897,3,6983,37,3,11411,23,3,7,5,3,13,179,3,5,7,3,1094791,19,3,751,31,3,347,5,3,11,455317,3,5,677] 79017505670475717 rfl)))
      (odd_range_append (cur := 79017505670475789) (a := 71) (b := 71)
      (odd_range_append (cur := 79017505670475789) (a := 35) (b := 36)
      (checkOddChunk_sound [3,233436271,97,3,29,7,3,263,5,3,1226611,32788361,3,5,93913,3,547,11,3,7,1535603,3,89,5,3,19,7,3,5,139,3,113,13,3,17] 79017505670475789 rfl)
      (checkOddChunk_sound [197,3,103,5,3,7,27487,3,5,19,3,37,7,3,15383,11,3,31,5,3,251,293,3,5,215893,3,7,29,3,5659,107,3,23,5,3,1693] 79017505670475859 rfl))
      (odd_range_append (cur := 79017505670475931) (a := 35) (b := 36)
      (checkOddChunk_sound [13,3,5,2194939,3,101,43,3,41,59,3,7,5,3,17,161069773,3,5,7,3,29,14401,3,11,61,3,13,5,3,163,19,3,5,389,3] 79017505670475931 rfl)
      (checkOddChunk_sound [79,23609,3,499,7,3,839,5,3,106621,11,3,5,17,3,1231,409,3,7,709,3,11,5,3,173,7,3,5,18474217,3,13,691,3,19,103,3] 79017505670476001 rfl))))
      (odd_range_append (cur := 79017505670476073) (a := 142) (b := 143)
      (odd_range_append (cur := 79017505670476073) (a := 71) (b := 71)
      (odd_range_append (cur := 79017505670476073) (a := 35) (b := 36)
      (checkOddChunk_sound [65539,5,3,7,16223,3,5,11,3,7541,7,3,2591,49681,3,37,5,3,11,41,3,5,601,3,7,239,3,151,17,3,107,5,3,13,31] 79017505670476073 rfl)
      (checkOddChunk_sound [3,5,229,3,3863,11,3,769,71,3,7,5,3,179174453,131,3,5,7,3,19,53,3,12212939,89,3,41,5,3,23,43,3,5,863,3,1697,1949] 79017505670476143 rfl))
      (odd_range_append (cur := 79017505670476215) (a := 35) (b := 36)
      (checkOddChunk_sound [3,13,7,3,61,5,3,88069,17,3,5,1627,3,11,13,3,7,359,3,197,5,3,267491377,7,3,5,955777,3,1531,4967,3,9811,1595381,3,859] 79017505670476215 rfl)
      (checkOddChunk_sound [5,3,7,23,3,5,47,3,71,7,3,11,64007,3,36833,5,3,29,13,3,5,31,3,7,17,3,23,76041961,3,137,5,3,494873,11,3,5] 79017505670476285 rfl)))
      (odd_range_append (cur := 79017505670476357) (a := 71) (b := 72)
      (odd_range_append (cur := 79017505670476357) (a := 35) (b := 36)
      (checkOddChunk_sound [41,3,2804917,4363,3,17,1583,3,7,5,3,7519009,157,3,5,7,3,47,167,3,457,13,3,139,5,3,19,42115637,3,5,11,3,59,2789,3] 79017505670476357 rfl)
      (checkOddChunk_sound [25083941,7,3,131,5,3,11,223,3,5,19,3,13,208939463,3,7,43,3,278191,5,3,17,7,3,5,13,3,103,11,3,293,487,3,29,5,3] 79017505670476427 rfl))
      (odd_range_append (cur := 79017505670476499) (a := 36) (b := 36)
      (checkOddChunk_sound [7,53,3,5,14623319,3,293831,7,3,58414583,105883,3,19,5,3,13,17637031,3,5,17,3,7,36551,3,37,11,3,401,5,3,18617,19,3,5,23,3] 79017505670476499 rfl)
      (checkOddChunk_sound [11,1381,3,569,47,3,7,5,3,61,241,3,5,7,3,239,41,3,13,29,3,23,5,3,588293,37,3,5,127,3,43,13,3,11,7,3] 79017505670476571 rfl)))))

private lemma g191 : Span 191 191 :=
  pair 191 p60592199607166471 p60592199607167617 rfl rfl rfl rfl
    (odd_range_append (cur := 60592199607166473) (a := 286) (b := 286)
      (odd_range_append (cur := 60592199607166473) (a := 143) (b := 143)
      (odd_range_append (cur := 60592199607166473) (a := 71) (b := 72)
      (odd_range_append (cur := 60592199607166473) (a := 35) (b := 36)
      (checkOddChunk_sound [3,5,47,3,97,101341,3,13,59,3,7,5,3,81967,29,3,5,7,3,383,11,3,51239,23,3,151,5,3,19,139,3,5,1129,3,613] 60592199607166473 rfl)
      (checkOddChunk_sound [17,3,563,7,3,193,5,3,29,809,3,5,19,3,43,7499,3,7,11,3,41,5,3,2617,7,3,5,683,3,11,34273,3,59,61,3,79] 60592199607166543 rfl))
      (odd_range_append (cur := 60592199607166615) (a := 36) (b := 36)
      (checkOddChunk_sound [5,3,7,503,3,5,157,3,149,7,3,15391,872749,3,13,5,3,6421,439,3,5,23,3,7,281,3,11,13,3,251,5,3,17,19,3,5] 60592199607166615 rfl)
      (checkOddChunk_sound [12343943,3,257,20357,3,72689609,2311,3,7,5,3,239,11,3,5,7,3,13,499,3,547,369791,3,11,5,3,317,71,3,5,13,3,379,263,3,19] 60592199607166687 rfl)))
      (odd_range_append (cur := 60592199607166759) (a := 71) (b := 72)
      (odd_range_append (cur := 60592199607166759) (a := 35) (b := 36)
      (checkOddChunk_sound [7,3,1031,5,3,8311,79,3,5,11,3,17,10627,3,7,431,3,181,5,3,11,7,3,5,46589,3,197,1358977,3,20287,983,3,67,5,3] 60592199607166759 rfl)
      (checkOddChunk_sound [7,53,3,5,739,3,23,7,3,313,17,3,47,5,3,103,83,3,5,31,3,7,77283559,3,13,449,3,17,5,3,89,101,3,5,1555727,3] 60592199607166829 rfl))
      (odd_range_append (cur := 60592199607166901) (a := 36) (b := 36)
      (checkOddChunk_sound [10903,13,3,29,11,3,7,5,3,107,661,3,5,7,3,11,23,3,53,193,3,58979,5,3,20261497,17,3,5,67,3,59,342233,3,82729,7,3] 60592199607166901 rfl)
      (checkOddChunk_sound [57594781,5,3,23,13,3,5,122887,3,31,41,3,7,3467,3,37,5,3,9543829,7,3,5,1449001,3,14533,19,3,83,16912757,3,13,5,3,7,11,3] 60592199607166973 rfl))))
      (odd_range_append (cur := 60592199607167045) (a := 143) (b := 143)
      (odd_range_append (cur := 60592199607167045) (a := 71) (b := 72)
      (odd_range_append (cur := 60592199607167045) (a := 35) (b := 36)
      (checkOddChunk_sound [5,389,3,196331,7,3,13619,13,3,11,5,3,3041039,23,3,5,37,3,7,409,3,17,10303,3,101,5,3,19,131,3,5,11,3,13,191] 60592199607167045 rfl)
      (checkOddChunk_sound [3,23,10169,3,7,5,3,11,6626597,3,5,7,3,271,3491,3,673,53,3,1033,5,3,1171,4567,3,5,71,3,5641,11,3,31,7,3,163,5] 60592199607167115 rfl))
      (odd_range_append (cur := 60592199607167187) (a := 36) (b := 36)
      (checkOddChunk_sound [3,13,55663,3,5,29,3,1109,3798953,3,7,23,3,19,5,3,61,7,3,5,149,3,877,419,3,4328057,11,3,2507881,5,3,7,19,3,5,17] 60592199607167187 rfl)
      (checkOddChunk_sound [3,11,7,3,13,32077,3,8573,5,3,263,127,3,5,25162337,3,7,13,3,52223,37,3,58217,5,3,71,946163,3,5,173,3,41,47,3,11,229] 60592199607167259 rfl)))
      (odd_range_append (cur := 60592199607167331) (a := 71) (b := 72)
      (odd_range_append (cur := 60592199607167331) (a := 35) (b := 36)
      (checkOddChunk_sound [3,7,5,3,73091,61,3,5,7,3,38167,2633,3,1563811,17,3,31,5,3,156641479,11,3,5,2309,3,2787553,521,3,463,7,3,11,5,3,1289] 60592199607167331 rfl)
      (checkOddChunk_sound [8450899,3,5,6469,3,4657,1009,3,7,40751,3,13,5,3,29,7,3,5,11,3,19,216872599,3,37,13,3,3323,5,3,7,17,3,5,53,3,1123] 60592199607167401 rfl))
      (odd_range_append (cur := 60592199607167473) (a := 36) (b := 36)
      (checkOddChunk_sound [7,3,103,19,3,16363,5,3,152791,66037,3,5,101,3,7,11,3,993589,163,3,3437963,5,3,24826051,37,3,5,13,3,23,7687,3,22817,23383799,3,7] 60592199607167473 rfl)
      (checkOddChunk_sound [5,3,31,59,3,5,7,3,79,17,3,41,11,3,53,5,3,13,3267073,3,5,605531,3,11,19,3,17,7,3,29,5,3,2347,31,3,5] 60592199607167545 rfl)))))

private lemma g192 : Span 192 192 :=
  pair 192 p125996288873077487 p125996288873078639 rfl rfl rfl rfl
    (odd_range_append (cur := 125996288873077489) (a := 287) (b := 288)
      (odd_range_append (cur := 125996288873077489) (a := 143) (b := 144)
      (odd_range_append (cur := 125996288873077489) (a := 71) (b := 72)
      (odd_range_append (cur := 125996288873077489) (a := 35) (b := 36)
      (checkOddChunk_sound [659,3,13,5,3,71,3541,3,5,709,3,7,11,3,1034659,13,3,19,5,3,1213,1101377,3,5,311,3,1481,17,3,47,23,3,7,5,3] 125996288873077489 rfl)
      (checkOddChunk_sound [414061,19,3,5,7,3,13,2381,3,17,11,3,18287,5,3,59,5281,3,5,13,3,11,53,3,41,7,3,1423,5,3,769,359,3,5,193,3] 125996288873077559 rfl))
      (odd_range_append (cur := 125996288873077631) (a := 36) (b := 36)
      (checkOddChunk_sound [4691,101,3,7,31,3,5233,5,3,13,7,3,5,229,3,77917397,137,3,11,191,3,1231,5,3,7,109,3,5,23,3,35267,7,3,5863987,38933,3] 125996288873077631 rfl)
      (checkOddChunk_sound [67,5,3,53,11,3,5,1579,3,7,239,3,13,911,3,11,5,3,43,1319,3,5,17,3,19,13,3,61,105185683,3,7,5,3,751,41,3] 125996288873077703 rfl)))
      (odd_range_append (cur := 125996288873077775) (a := 72) (b := 72)
      (odd_range_append (cur := 125996288873077775) (a := 36) (b := 36)
      (checkOddChunk_sound [5,7,3,17,29,3,421,19,3,149717,5,3,11,7427327,3,5,173,3,139,293,3,1424723,7,3,37,5,3,47,13,3,5,67,3,29,11,3] 125996288873077775 rfl)
      (checkOddChunk_sound [7,17,3,41,5,3,2459,7,3,5,617,3,23,42017,3,199,61,3,13,5,3,7,167,3,5,37,3,683,7,3,127,11,3,199267,5,3] 125996288873077847 rfl))
      (odd_range_append (cur := 125996288873077919) (a := 36) (b := 36)
      (checkOddChunk_sound [6961,53,3,5,149,3,7,2609,3,137,9882073,3,59,5,3,31,17,3,5,29,3,13,23,3,131,25733,3,7,5,3,19,81321547,3,5,7,3] 125996288873077919 rfl)
      (checkOddChunk_sound [10246939,98213,3,11,189701,3,126173,5,3,23,31,3,5,19,3,2483059,2671,3,53,7,3,1759,5,3,13,11,3,5,8237,3,191,17,3,7,83,3] 125996288873077991 rfl))))
      (odd_range_append (cur := 125996288873078063) (a := 144) (b := 144)
      (odd_range_append (cur := 125996288873078063) (a := 72) (b := 72)
      (odd_range_append (cur := 125996288873078063) (a := 36) (b := 36)
      (checkOddChunk_sound [11,5,3,107,7,3,5,6515953,3,340661,43,3,17,139,3,19,5,3,7,23,3,5,11,3,47,7,3,13,37,3,61,5,3,11,19,3] 125996288873078063 rfl)
      (checkOddChunk_sound [5,347,3,7,13,3,23,97,3,173,5,3,311,127,3,5,1093,3,1063,11,3,3737003,59,3,7,5,3,17,2331421,3,5,7,3,239,1061,3] 125996288873078135 rfl))
      (odd_range_append (cur := 125996288873078207) (a := 36) (b := 36)
      (checkOddChunk_sound [19,71,3,73,5,3,1930297,13,3,5,2003,3,131311,509,3,7333,7,3,5407,5,3,197,157,3,5,17,3,11,41,3,7,79,3,13,5,3] 125996288873078207 rfl)
      (checkOddChunk_sound [619,7,3,5,181,3,17,18701,3,59,13,3,349,5,3,7,143609,3,5,829,3,19,7,3,11,70663,3,1223,5,3,359,37,3,5,21481,3] 125996288873078279 rfl)))
      (odd_range_append (cur := 125996288873078351) (a := 72) (b := 72)
      (odd_range_append (cur := 125996288873078351) (a := 36) (b := 36)
      (checkOddChunk_sound [7,7205339,3,811,17,3,29,5,3,223,11,3,5,13,3,75738697,31,3,444341,227,3,7,5,3,193,76961,3,5,7,3,1201,4621021,3,89,124699,3] 125996288873078351 rfl)
      (checkOddChunk_sound [23,5,3,13,241,3,5,11,3,101,70459,3,859,7,3,599,5,3,11,17,3,5,1091,3,233,19,3,7,29,3,29243,5,3,37,7,3] 125996288873078423 rfl))
      (odd_range_append (cur := 125996288873078495) (a := 36) (b := 36)
      (checkOddChunk_sound [5,107,3,521,11,3,13,41,3,43,5,3,7,23468507,3,5,593,3,2339,7,3,29,251,3,69701777,5,3,19,37693,3,5,53,3,7,17,3] 125996288873078495 rfl)
      (checkOddChunk_sound [4329253,11,3,229,5,3,215143,47,3,5,19,3,11,51607,3,17,43,3,7,5,3,17884693,13,3,5,7,3,277,42892061,3,36513403,421,3,1847,5,3] 125996288873078567 rfl)))))

private lemma g193 : Span 193 193 :=
  pair 193 p74224828152967109 p74224828152968267 rfl rfl rfl rfl
    (odd_range_append (cur := 74224828152967111) (a := 289) (b := 289)
      (odd_range_append (cur := 74224828152967111) (a := 144) (b := 145)
      (odd_range_append (cur := 74224828152967111) (a := 72) (b := 72)
      (odd_range_append (cur := 74224828152967111) (a := 36) (b := 36)
      (checkOddChunk_sound [61,3,5,19,3,7,37,3,59,11,3,53,5,3,101,13,3,5,613,3,11,134760137,3,17337611,257,3,7,5,3,229,4597,3,5,7,3,1151] 74224828152967111 rfl)
      (checkOddChunk_sound [47,3,271,311,3,13,5,3,17,114319,3,5,1597,3,23,41,3,11,7,3,89,5,3,1021,19,3,5,1117,3,173,599,3,7,379,3,227] 74224828152967183 rfl))
      (odd_range_append (cur := 74224828152967255) (a := 36) (b := 36)
      (checkOddChunk_sound [5,3,79,7,3,5,17,3,13,281,3,47,31,3,11,5,3,7,73,3,5,13,3,17,7,3,19,163246417,3,241,5,3,133815523,251,3,5] 74224828152967255 rfl)
      (checkOddChunk_sound [11,3,7,647,3,373721,3299,3,433,5,3,11,499,3,5,479,3,1423,59,3,3319,17,3,7,5,3,839,109841,3,5,7,3,107,11,3,83] 74224828152967327 rfl)))
      (odd_range_append (cur := 74224828152967399) (a := 72) (b := 73)
      (odd_range_append (cur := 74224828152967399) (a := 36) (b := 36)
      (checkOddChunk_sound [13772753,3,17,5,3,228421,569,3,5,71,3,19,3487793,3,13,7,3,6337,5,3,457,23,3,5,521,3,43,13,3,7,11,3,29,5,3,7925783] 74224828152967399 rfl)
      (checkOddChunk_sound [7,3,5,61,3,11,115249,3,23,491,3,37,5,3,7,1907,3,5,197,3,113,7,3,3217,2659,3,3701,5,3,509,13,3,5,43,3,7] 74224828152967471 rfl))
      (odd_range_append (cur := 74224828152967543) (a := 36) (b := 37)
      (checkOddChunk_sound [97,3,11,157,3,449,5,3,47,151,3,5,37,3,359,17,3,62824757,23,3,7,5,3,31,11,3,5,7,3,63743,643,3,17,13,3,11] 74224828152967543 rfl)
      (checkOddChunk_sound [5,3,1217,7351,3,5,229,3,163,263,3,29,7,3,541,5,3,19,31,3,5,11,3,13,53,3,7,1617949,3,127,5,3,11,7,3,5,13] 74224828152967615 rfl))))
      (odd_range_append (cur := 74224828152967689) (a := 144) (b := 145)
      (odd_range_append (cur := 74224828152967689) (a := 72) (b := 72)
      (odd_range_append (cur := 74224828152967689) (a := 36) (b := 36)
      (checkOddChunk_sound [3,60149,22397,3,24189757,4801,3,1031,5,3,7,3359,3,5,23,3,61,7,3,1321,73,3,79,5,3,13,701,3,5,47,3,7,29,3,89,7963] 74224828152967689 rfl)
      (checkOddChunk_sound [3,19,5,3,53,409,3,5,17,3,79337,30519277,3,41,11,3,7,5,3,1019,19,3,5,7,3,11,12570919,3,13,107,3,251,5,3,149,103] 74224828152967761 rfl))
      (odd_range_append (cur := 74224828152967833) (a := 36) (b := 36)
      (checkOddChunk_sound [3,5,31,3,47,13,3,383,7,3,109,5,3,12511,31539763,3,5,349,3,15427,419,3,7,17,3,1087,5,3,167,7,3,5,11579,3,23,331] 74224828152967833 rfl)
      (checkOddChunk_sound [3,26497,51817,3,17,5,3,7,11,3,5,29,3,97,7,3,37,27397,3,11,5,3,67,41,3,5,163,3,7,113,3,43,7237,3,13,5] 74224828152967905 rfl)))
      (odd_range_append (cur := 74224828152967977) (a := 72) (b := 73)
      (odd_range_append (cur := 74224828152967977) (a := 36) (b := 36)
      (checkOddChunk_sound [3,16939243,17,3,5,11,3,19,23,3,2437,13,3,7,5,3,11,37,3,5,7,3,73,31,3,401,19,3,41,5,3,23,181,3,5,1867] 74224828152967977 rfl)
      (checkOddChunk_sound [3,13,11,3,997,7,3,33289,5,3,232741,59,3,5,13,3,1997,17,3,7,51479,3,719,5,3,47311261,7,3,5,577,3,24613307,89,3,17,11] 74224828152968049 rfl))
      (odd_range_append (cur := 74224828152968121) (a := 36) (b := 37)
      (checkOddChunk_sound [3,47,5,3,7,23,3,5,59119,3,11,7,3,31,101,3,859,5,3,29,227,3,5,73,3,7,2446051,3,23,1889221,3,1759,5,3,59,2347] 74224828152968121 rfl)
      (checkOddChunk_sound [3,5,41,3,10079,3167,3,11,31,3,7,5,3,17,53639,3,5,7,3,43801,13,3,22193,3638251,3,103,5,3,429589,11,3,5,19,3,397,2393,3] 74224828152968193 rfl)))))

private lemma g194 : Span 194 194 :=
  pair 194 p216345819354183383 p216345819354184547 rfl rfl rfl rfl
    (odd_range_append (cur := 216345819354183385) (a := 290) (b := 291)
      (odd_range_append (cur := 216345819354183385) (a := 145) (b := 145)
      (odd_range_append (cur := 216345819354183385) (a := 72) (b := 73)
      (odd_range_append (cur := 216345819354183385) (a := 36) (b := 36)
      (checkOddChunk_sound [5,3,13,23,3,5,17,3,658079,73,3,7,11,3,134951,5,3,10169449,7,3,5,41,3,11,376245559,3,23,1770157,3,6481,5,3,7,37,3,5] 216345819354183385 rfl)
      (checkOddChunk_sound [31,3,97,7,3,13,79,3,29,5,3,4937,1759987,3,5,260461013,3,7,13,3,11,17,3,139,5,3,41,47,3,5,43661,3,72623,19,3,1429] 216345819354183457 rfl))
      (odd_range_append (cur := 216345819354183529) (a := 36) (b := 37)
      (checkOddChunk_sound [23,3,7,5,3,4934341,11,3,5,7,3,61,2393,3,53,55636363,3,11,5,3,947,13,3,5,7202219,3,31,109621,3,111052607,7,3,199,5,3,19] 216345819354183529 rfl)
      (checkOddChunk_sound [17,3,5,11,3,10883,127,3,7,83,3,13,5,3,11,7,3,5,19,3,218941,31,3,29,13,3,1451,5,3,7,1297,3,5,23,3,149,7] 216345819354183601 rfl)))
      (odd_range_append (cur := 216345819354183675) (a := 72) (b := 73)
      (odd_range_append (cur := 216345819354183675) (a := 36) (b := 36)
      (checkOddChunk_sound [3,181,311,3,853,5,3,19718131,499,3,5,569197,3,7,17,3,34263071,145823,3,19,5,3,1381,107,3,5,13,3,1163,89,3,17,11,3,7,5] 216345819354183675 rfl)
      (checkOddChunk_sound [3,421,19,3,5,7,3,11,29,3,31,53,3,545947,5,3,13,139,3,5,1423,3,66324509,47,3,67,7,3,8663,5,3,27155717,491,3,5,31991] 216345819354183747 rfl))
      (odd_range_append (cur := 216345819354183819) (a := 36) (b := 37)
      (checkOddChunk_sound [3,29,137,3,7,31,3,163,5,3,17,7,3,5,202537639,3,23,383,3,13,101,3,337,5,3,7,11,3,5,197,3,71,7,3,47,1069] 216345819354183819 rfl)
      (checkOddChunk_sound [3,11,5,3,1723,353,3,5,17,3,7,16883,3,61,41,3,503,5,3,653,67,3,5,11,3,17,23,3,7219,59,3,7,5,3,11,13,3] 216345819354183891 rfl))))
      (odd_range_append (cur := 216345819354183965) (a := 145) (b := 146)
      (odd_range_append (cur := 216345819354183965) (a := 72) (b := 73)
      (odd_range_append (cur := 216345819354183965) (a := 36) (b := 36)
      (checkOddChunk_sound [5,7,3,275419,100971847,3,1987,19,3,179,5,3,23,199,3,5,1613,3,41,11,3,19927,7,3,13,5,3,617,24407,3,5,54443,3,124251383,263,3] 216345819354183965 rfl)
      (checkOddChunk_sound [7,13,3,17,5,3,167,7,3,5,241,3,101,5389441,3,59,11,3,42019,5,3,7,23,3,5,43,3,11,7,3,137,3709,3,131,5,3] 216345819354184037 rfl))
      (odd_range_append (cur := 216345819354184109) (a := 36) (b := 37)
      (checkOddChunk_sound [431,17,3,5,13,3,7,2733259,3,23,4468777,3,73,5,3,31,1621,3,5,593,3,8813627,89459,3,11,163,3,7,5,3,13,65447,3,5,7,3] 216345819354184109 rfl)
      (checkOddChunk_sound [7043,44711,3,12968269,761669,3,53,5,3,67,11,3,5,19,3,1193,17,3,7019,7,3,11,5,3,62591,2269,3,5,97,3,36666017,227,3,7,2137,3,146077] 216345819354184181 rfl)))
      (odd_range_append (cur := 216345819354184255) (a := 73) (b := 73)
      (odd_range_append (cur := 216345819354184255) (a := 36) (b := 37)
      (checkOddChunk_sound [5,3,43,7,3,5,11,3,197,13,3,463,73,3,19,5,3,7,359,3,5,109,3,311,7,3,71,967,3,157,5,3,4493,19,3,5] 216345819354184255 rfl)
      (checkOddChunk_sound [113,3,7,11,3,139,37,3,29,5,3,17,13,3,5,23,3,479,107,3,523,6842503,3,7,5,3,211,1783,3,5,7,3,401,2621,3,19,11] 216345819354184327 rfl))
      (odd_range_append (cur := 216345819354184401) (a := 36) (b := 37)
      (checkOddChunk_sound [3,13,5,3,541,41,3,5,17,3,11,4451,3,3167,7,3,631,5,3,309059347,1005359,3,5,19745179,3,17,1728733,3,7,29,3,151,5,3,881,7] 216345819354184401 rfl)
      (checkOddChunk_sound [3,5,1901,3,13,313,3,11,1259,3,41,5,3,7,13151,3,5,13,3,19,7,3,29,17,3,3571,5,3,582859,11,3,5,103,3,7,11681,3] 216345819354184473 rfl)))))

private lemma g195 : Span 195 195 :=
  pair 195 p125160515463958367 p125160515463959537 rfl rfl rfl rfl
    (odd_range_append (cur := 125160515463958369) (a := 292) (b := 292)
      (odd_range_append (cur := 125160515463958369) (a := 146) (b := 146)
      (odd_range_append (cur := 125160515463958369) (a := 73) (b := 73)
      (odd_range_append (cur := 125160515463958369) (a := 36) (b := 37)
      (checkOddChunk_sound [19,3,7,5,3,17,11,3,5,7,3,4483093,47,3,3833,83,3,11,5,3,59,61,3,5,29,3,1147229,20123,3,1471,7,3,73,5,3,821] 125160515463958369 rfl)
      (checkOddChunk_sound [193,3,5,11,3,23,428173,3,7,89,3,313,5,3,11,7,3,5,58211,3,13,19,3,47,43,3,3911,5,3,7,80447,3,5,13,3,1319,7] 125160515463958441 rfl))
      (odd_range_append (cur := 125160515463958515) (a := 36) (b := 37)
      (checkOddChunk_sound [3,37,421,3,127,5,3,101,79,3,5,1223,3,7,23,3,38903,17,3,3073799,5,3,13,199,3,5,37699,3,31,6493913,3,263,11,3,7,5] 125160515463958515 rfl)
      (checkOddChunk_sound [3,23,29,3,5,7,3,11,3413,3,36341,727,3,131,5,3,67,1531,3,5,113,3,281,31,3,13,7,3,10501,5,3,29,17,3,5,211,3] 125160515463958587 rfl)))
      (odd_range_append (cur := 125160515463958661) (a := 73) (b := 73)
      (odd_range_append (cur := 125160515463958661) (a := 36) (b := 37)
      (checkOddChunk_sound [43,13,3,7,2667263,3,19,5,3,6029,7,3,5,29663,3,9919379,107,3,71,81283,3,169777,5,3,7,11,3,5,1693,3,1171,7,3,23,2417,3] 125160515463958661 rfl)
      (checkOddChunk_sound [11,5,3,37,13,3,5,43,3,7,17,3,31,587,3,59,5,3,47,49033,3,5,11,3,167,241,3,17,9137,3,7,5,3,11,84347,3,5] 125160515463958733 rfl))
      (odd_range_append (cur := 125160515463958807) (a := 36) (b := 37)
      (checkOddChunk_sound [7,3,401,37,3,2143,13,3,29,5,3,557,21929,3,5,6163,3,523,11,3,79,7,3,113,5,3,97,53,3,5,1033,3,13,7937,3,7] 125160515463958807 rfl)
      (checkOddChunk_sound [3347,3,201947,5,3,17,7,3,5,13,3,19,599,3,107,11,3,239,5,3,7,4959719,3,5,293,3,11,7,3,17465131,19,3,31,5,3,13,103] 125160515463958879 rfl))))
      (odd_range_append (cur := 125160515463958953) (a := 146) (b := 146)
      (odd_range_append (cur := 125160515463958953) (a := 73) (b := 73)
      (odd_range_append (cur := 125160515463958953) (a := 36) (b := 37)
      (checkOddChunk_sound [3,5,17,3,7,1091,3,53,359,3,541,5,3,181,71,3,5,291041,3,17,89,3,11,59,3,7,5,3,357241,2293,3,5,7,3,61,32789] 125160515463958953 rfl)
      (checkOddChunk_sound [3,13,1000721,3,4493,5,3,119047,11,3,5,2621,3,47,13,3,9649,7,3,11,5,3,593,3559,3,5,6966341,3,13245391,11831,3,7,313,3,17,5,3] 125160515463959025 rfl))
      (odd_range_append (cur := 125160515463959099) (a := 36) (b := 37)
      (checkOddChunk_sound [4507,7,3,5,11,3,1289,29,3,59,26041,3,71,5,3,7,13,3,5,109,3,23,7,3,189061,991,3,95783,5,3,795737,17,3,5,19,3] 125160515463959099 rfl)
      (checkOddChunk_sound [7,11,3,43,53,3,13,5,3,3331,31,3,5,147799,3,476479,40424807,3,5711,13,3,7,5,3,57947,35317,3,5,7,3,37811,23,3,41,11,3,19] 125160515463959171 rfl)))
      (odd_range_append (cur := 125160515463959245) (a := 73) (b := 73)
      (odd_range_append (cur := 125160515463959245) (a := 36) (b := 37)
      (checkOddChunk_sound [5,3,3193903,1973,3,5,37,3,11,17,3,157,7,3,1613,5,3,23,19,3,5,13,3,95565803,2657,3,7,11933,3,260441,5,3,73,7,3,5] 125160515463959245 rfl)
      (checkOddChunk_sound [48989,3,79,677,3,11,2629973,3,47,5,3,7,181,3,5,5333,3,2797,7,3,19,22039,3,103,5,3,983,11,3,5,31,3,7,857,3,61,891551] 125160515463959317 rfl))
      (odd_range_append (cur := 125160515463959391) (a := 36) (b := 37)
      (checkOddChunk_sound [3,11,5,3,17,41,3,5,71,3,733,72883,3,13,607,3,7,5,3,277,311,3,5,7,3,97,13,3,227,167,3,4173973,5,3,11,29] 125160515463959391 rfl)
      (checkOddChunk_sound [3,5,17,3,19,13121,3,598099,7,3,41,5,3,149,13784257,3,5,53,3,17,11,3,7,19,3,293,5,3,29,7,3,5,89,3,113,54139,3] 125160515463959463 rfl)))))

private lemma g196 : Span 196 196 :=
  pair 196 p200984626360730041 p200984626360731217 rfl rfl rfl rfl
    (odd_range_append (cur := 200984626360730043) (a := 293) (b := 294)
      (odd_range_append (cur := 200984626360730043) (a := 146) (b := 147)
      (odd_range_append (cur := 200984626360730043) (a := 73) (b := 73)
      (odd_range_append (cur := 200984626360730043) (a := 36) (b := 37)
      (checkOddChunk_sound [3,5,11,3,7,277,3,61,43,3,743849,5,3,11,19,3,5,53,3,298464499,313,3,128523167,31,3,7,5,3,17,283,3,5,7,3,1677443,11] 200984626360730043 rfl)
      (checkOddChunk_sound [3,73,263,3,1304539,5,3,167899,1138591,3,5,23,3,191,7477,3,13,7,3,29,5,3,599,89,3,5,17,3,37,13,3,7,11,3,23,5,3] 200984626360730115 rfl))
      (odd_range_append (cur := 200984626360730189) (a := 36) (b := 37)
      (checkOddChunk_sound [331,7,3,5,2063,3,11,179,3,223,653,3,31,5,3,7,397223,3,5,619,3,43,7,3,233,125243,3,1699,5,3,4193447,13,3,5,282313,3] 200984626360730189 rfl)
      (checkOddChunk_sound [7,73,3,11,17,3,1663,5,3,139,10683271,3,5,439,3,109,113,3,42043,19,3,7,5,3,28879,11,3,5,7,3,23,331369,3,29,13,3,11] 200984626360730261 rfl)))
      (odd_range_append (cur := 200984626360730335) (a := 73) (b := 74)
      (odd_range_append (cur := 200984626360730335) (a := 36) (b := 37)
      (checkOddChunk_sound [5,3,89,370469107,3,5,86754097,3,148913,249291083,3,402383,7,3,137,5,3,523,17,3,5,11,3,13,59,3,7,47,3,37,5,3,11,7,3,5] 200984626360730335 rfl)
      (checkOddChunk_sound [13,3,251,19,3,337,402139,3,61,5,3,7,41,3,5,83,3,3203,7,3,9421,2333,3,2237,5,3,13,31,3,5,37,3,7,17,3,353,349] 200984626360730407 rfl))
      (odd_range_append (cur := 200984626360730481) (a := 37) (b := 37)
      (checkOddChunk_sound [3,47,5,3,19,6257,3,5,101,3,29,41911,3,17,11,3,7,5,3,113,487,3,5,7,3,11,79,3,13,643,3,97,5,3,27961,23,3] 200984626360730481 rfl)
      (checkOddChunk_sound [5,67,3,179,13,3,18289,7,3,1171,5,3,14437,315829,3,5,2551,3,7814561,593,3,7,20980339,3,19,5,3,17,7,3,5,29,3,647,1439,3,373] 200984626360730555 rfl))))
      (odd_range_append (cur := 200984626360730629) (a := 147) (b := 147)
      (odd_range_append (cur := 200984626360730629) (a := 73) (b := 74)
      (odd_range_append (cur := 200984626360730629) (a := 36) (b := 37)
      (checkOddChunk_sound [509,3,28099,5,3,7,11,3,5,31,3,503,7,3,234499,601,3,11,5,3,3301,47,3,5,17,3,7,271,3,103,23,3,13,5,3,101] 200984626360730629 rfl)
      (checkOddChunk_sound [73,3,5,11,3,17,53,3,19,13,3,7,5,3,11,991,3,5,7,3,7321,22817,3,43,181,3,82716779,5,3,41,1123,3,5,311329,3,13,11] 200984626360730701 rfl))
      (odd_range_append (cur := 200984626360730775) (a := 37) (b := 37)
      (checkOddChunk_sound [3,449,7,3,4800193,5,3,61,29,3,5,13,3,28031,211,3,7,1321,3,17,5,3,53,7,3,5,23,3,19,31,3,37,11,3,1327,5,3] 200984626360730775 rfl)
      (checkOddChunk_sound [7,331,3,5,1459,3,11,7,3,127,19,3,23,5,3,10979,17,3,5,149,3,7,103,3,71,1275173,3,131,5,3,10151,37,3,5,293,3,18121] 200984626360730849 rfl)))
      (odd_range_append (cur := 200984626360730923) (a := 73) (b := 74)
      (odd_range_append (cur := 200984626360730923) (a := 36) (b := 37)
      (checkOddChunk_sound [41,3,11,92973367,3,7,5,3,269,1409,3,5,7,3,1413007,13,3,31,67,3,1229,5,3,3673,11,3,5,1949,3,691,17,3,37379,7,3,11] 200984626360730923 rfl)
      (checkOddChunk_sound [5,3,4597,193,3,5,79,3,23,82008779,3,7,31,3,29,5,3,88836827,7,3,5,11,3,769,23173,3,47,563,3,1090097,5,3,7,24097,3,5,10169] 200984626360730995 rfl))
      (odd_range_append (cur := 200984626360731069) (a := 37) (b := 37)
      (checkOddChunk_sound [3,8081,7,3,4649,152783,3,13,5,3,63799,43,3,5,19,3,7,11,3,22807,13,3,139,5,3,17,127,3,5,9679,3,151,37,3,53,29,3] 200984626360731069 rfl)
      (checkOddChunk_sound [7,5,3,23,173,3,5,7,3,13,109,3,54013,11,3,19,5,3,426283747,71,3,5,13,3,11,1889,3,29,7,3,9433,5,3,59,19,3,5] 200984626360731143 rfl)))))

private lemma g197 : Span 197 197 :=
  pair 197 p172766268126495557 p172766268126496739 rfl rfl rfl rfl
    (odd_range_append (cur := 172766268126495559) (a := 295) (b := 295)
      (odd_range_append (cur := 172766268126495559) (a := 147) (b := 148)
      (odd_range_append (cur := 172766268126495559) (a := 73) (b := 74)
      (odd_range_append (cur := 172766268126495559) (a := 36) (b := 37)
      (checkOddChunk_sound [231671933,3,13,5,3,2131,11,3,5,71,3,2052751,225671,3,19,7,3,11,5,3,3253,89,3,5,97,3,53,29,3,7,381523,3,61,5,3,83] 172766268126495559 rfl)
      (checkOddChunk_sound [7,3,5,11,3,13,229,3,349,32909,3,43,5,3,7,251983,3,5,13,3,29,7,3,769,1429,3,47,5,3,37,47303,3,5,53017,3,7,11] 172766268126495631 rfl))
      (odd_range_append (cur := 172766268126495705) (a := 37) (b := 37)
      (checkOddChunk_sound [3,271365359,6113,3,23,5,3,13,167,3,5,35407,3,137,17,3,509,19,3,7,5,3,5237,26399,3,5,7,3,15887,37,3,17,11,3,443,5,3] 172766268126495705 rfl)
      (checkOddChunk_sound [89,79,3,5,29,3,11,347,3,13,7,3,541,5,3,193,59497,3,5,263,3,32797,13,3,7,359,3,733,5,3,467,7,3,5,6037,3,23] 172766268126495779 rfl)))
      (odd_range_append (cur := 172766268126495853) (a := 74) (b := 74)
      (odd_range_append (cur := 172766268126495853) (a := 37) (b := 37)
      (checkOddChunk_sound [19,3,11,283,3,1301,5,3,7,47,3,5,587,3,31,7,3,307,23159,3,1487,5,3,981209,11,3,5,59,3,7,251,3,157,88789,3,11,5] 172766268126495853 rfl)
      (checkOddChunk_sound [3,19,2779703,3,5,17,3,5154209,23,3,127,41177,3,7,5,3,6949,29,3,5,7,3,17,30687817,3,617,13,3,130147,5,3,11,67,3,5,43,3] 172766268126495927 rfl))
      (odd_range_append (cur := 172766268126496001) (a := 37) (b := 37)
      (checkOddChunk_sound [44587,71,3,304883,7,3,39607,5,3,29,103,3,5,101,3,13,11,3,7,17,3,19,5,3,23957,7,3,5,13,3,679277,76212931,3,31,2877631,3,17] 172766268126496001 rfl)
      (checkOddChunk_sound [5,3,7,19,3,5,191,3,113,7,3,41,11,3,821,5,3,13,61,3,5,742999,3,7,11113,3,23,31,3,37,5,3,6199,17,3,5,269] 172766268126496075 rfl))))
      (odd_range_append (cur := 172766268126496149) (a := 147) (b := 148)
      (odd_range_append (cur := 172766268126496149) (a := 73) (b := 74)
      (odd_range_append (cur := 172766268126496149) (a := 36) (b := 37)
      (checkOddChunk_sound [3,163,47,3,19,7433,3,7,5,3,43,1993,3,5,7,3,4225541,47264561,3,11,97,3,29,5,3,2657,127,3,5,37,3,233,13,3,1453,7] 172766268126496149 rfl)
      (checkOddChunk_sound [3,18089803,5,3,101,11,3,5,2741,3,1627,17,3,7,151,3,11,5,3,67,7,3,5,227,3,19,182443,3,17,107,3,173,5,3,7,13,3] 172766268126496221 rfl))
      (odd_range_append (cur := 172766268126496295) (a := 37) (b := 37)
      (checkOddChunk_sound [5,11,3,1249,7,3,24986233,19,3,89,5,3,11,84761,3,5,55140011,3,7,797,3,401,361775891,3,13,5,3,2033873,11447,3,5,23,3,1289,11,3,29] 172766268126496295 rfl)
      (checkOddChunk_sound [13,3,7,5,3,17,523,3,5,7,3,95341063,67,3,223,1091,3,23,5,3,2053,7079,3,5,439,3,13,19,3,43,7,3,103,5,3,31,93361721] 172766268126496369 rfl)))
      (odd_range_append (cur := 172766268126496443) (a := 74) (b := 74)
      (odd_range_append (cur := 172766268126496443) (a := 37) (b := 37)
      (checkOddChunk_sound [3,5,13,3,11,3083,3,7,53,3,547,5,3,109,7,3,5,61,3,17,29,3,347,449,3,107,5,3,7,31,3,5,41,3,7673,7,3] 172766268126496443 rfl)
      (checkOddChunk_sound [11,397,3,11003,5,3,47,479,3,5,19,3,7,113,3,359,17,3,137,5,3,229,11,3,5,1183709,3,71,1621,3,13,2917,3,7,5,3,41] 172766268126496517 rfl))
      (odd_range_append (cur := 172766268126496591) (a := 37) (b := 37)
      (checkOddChunk_sound [4368943,3,5,7,3,2064317,13,3,52501,1167667,3,19,5,3,1783,521,3,5,11,3,317,23,3,271231,7,3,11004089,5,3,11,17,3,5,29,3,67,149] 172766268126496591 rfl)
      (checkOddChunk_sound [3,7,89,3,1409,5,3,23,7,3,5,31,3,883,11,3,30389,569,3,3499,5,3,7,971,3,5,47,3,61,7,3,19,79,3,13,5,3] 172766268126496665 rfl)))))

private lemma g198 : Span 198 198 :=
  pair 198 p349406882169475043 p349406882169476231 rfl rfl rfl rfl
    (odd_range_append (cur := 349406882169475045) (a := 296) (b := 297)
      (odd_range_append (cur := 349406882169475045) (a := 148) (b := 148)
      (odd_range_append (cur := 349406882169475045) (a := 74) (b := 74)
      (odd_range_append (cur := 349406882169475045) (a := 37) (b := 37)
      (checkOddChunk_sound [5,3,230122117,31,3,5,17,3,487,648029,3,7,29,3,79,5,3,23,7,3,5,37,3,13,283,3,11,631,3,251,5,3,7,41,3,5,13] 349406882169475045 rfl)
      (checkOddChunk_sound [3,43,7,3,29,1433,3,270700343,5,3,10883,11,3,5,24481,3,7,19,3,373,17,3,11,5,3,13,23,3,5,18799723,3,7937,509,3,18133,3739,3] 349406882169475119 rfl))
      (odd_range_append (cur := 349406882169475193) (a := 37) (b := 37)
      (checkOddChunk_sound [7,5,3,281,1151,3,5,7,3,2688337,26107,3,23,56731,3,131,5,3,11,79,3,5,31,3,14717,29,3,13,7,3,751,5,3,3331,17,3,5] 349406882169475193 rfl)
      (checkOddChunk_sound [19,3,3744781,11,3,7,10387891,3,105246587,5,3,15641,7,3,5,937,3,29,89,3,67,23,3,27803,5,3,7,1164749,3,5,181,3,66107,7,3,12007,11] 349406882169475267 rfl)))
      (odd_range_append (cur := 349406882169475341) (a := 74) (b := 74)
      (odd_range_append (cur := 349406882169475341) (a := 37) (b := 37)
      (checkOddChunk_sound [3,19,5,3,2084107,13,3,5,41,3,7,17,3,9323863,29669,3,3893059,5,3,43,19,3,5,929,3,2273,163,3,17,317,3,7,5,3,206383,5113,3] 349406882169475341 rfl)
      (checkOddChunk_sound [5,7,3,123701,31,3,11,13,3,71,5,3,41,67,3,5,23,3,9551,83,3,19,7,3,337,5,3,233,11,3,5,4838363,3,13,9049,3,7] 349406882169475415 rfl))
      (odd_range_append (cur := 349406882169475489) (a := 37) (b := 37)
      (checkOddChunk_sound [209123,3,11,5,3,17,7,3,5,13,3,3584869,2870669,3,569,659,3,743,5,3,7,37,3,5,11,3,513283,7,3,31,47,3,82487,5,3,11,16404637] 349406882169475489 rfl)
      (checkOddChunk_sound [3,5,17,3,7,1224121,3,35831,1951,3,6047,5,3,239,29,3,5,101,3,17,11,3,7411,19,3,7,5,3,83,11968949,3,5,7,3,23,389,3] 349406882169475563 rfl))))
      (odd_range_append (cur := 349406882169475637) (a := 148) (b := 149)
      (odd_range_append (cur := 349406882169475637) (a := 74) (b := 74)
      (odd_range_append (cur := 349406882169475637) (a := 37) (b := 37)
      (checkOddChunk_sound [13,103,3,47,5,3,29,97,3,5,61,3,53,13,3,16187,7,3,73,5,3,37,349,3,5,947,3,11,1032697,3,7,127,3,17,5,3,59] 349406882169475637 rfl)
      (checkOddChunk_sound [7,3,5,71,3,521,19,3,13492547,253681,3,31,5,3,7,13,3,5,131,3,36187,7,3,11,347,3,3229,5,3,23,17,3,5,197,3,7,79146451] 349406882169475711 rfl))
      (odd_range_append (cur := 349406882169475785) (a := 37) (b := 37)
      (checkOddChunk_sound [3,9556489,1297103,3,13,5,3,19,11,3,5,3923,3,5657,107,3,8093,13,3,7,5,3,7507,47,3,5,7,3,139,67,3,4247389,41,3,579721,5,3] 349406882169475785 rfl)
      (checkOddChunk_sound [71,23,3,5,11,3,13,17,3,8369,7,3,142981,5,3,11,383,3,5,13,3,37,109,3,7,241,3,19,5,3,31,7,3,5,2221,3,41] 349406882169475859 rfl)))
      (odd_range_append (cur := 349406882169475933) (a := 74) (b := 75)
      (odd_range_append (cur := 349406882169475933) (a := 37) (b := 37)
      (checkOddChunk_sound [11,3,1039279,29,3,6908813,5,3,7,19,3,5,8081,3,653,7,3,20693,377759947,3,1059547,5,3,53,31,3,5,3659,3,7,1381,3,29,11,3,2521,5] 349406882169475933 rfl)
      (checkOddChunk_sound [3,17,47951,3,5,17192341,3,11,61,3,13,2000939,3,7,5,3,97,1544503,3,5,7,3,103,13,3,79686031,3301,3,59,5,3,1277,6653,3,5,17,3] 349406882169476007 rfl))
      (odd_range_append (cur := 349406882169476081) (a := 37) (b := 38)
      (checkOddChunk_sound [12433,6073,3,11,7,3,3473653,5,3,499,30367,3,5,251,3,17,29,3,7,139,3,37,5,3,1122263,7,3,5,23,3,19,71,3,167,824189,3,11] 349406882169476081 rfl)
      (checkOddChunk_sound [5,3,7,151,3,5,31,3,29,7,3,41,17,3,13,5,3,27542573,53,3,5,11,3,7,101,3,47,13,3,17,5,3,11,397,3,5,289127,3] 349406882169476155 rfl)))))

private lemma g199 : Span 199 199 :=
  pair 199 p272671045607764619 p272671045607765813 rfl rfl rfl rfl
    (odd_range_append (cur := 272671045607764621) (a := 298) (b := 298)
      (odd_range_append (cur := 272671045607764621) (a := 149) (b := 149)
      (odd_range_append (cur := 272671045607764621) (a := 74) (b := 75)
      (odd_range_append (cur := 272671045607764621) (a := 37) (b := 37)
      (checkOddChunk_sound [19,3,5,25849,3,43,71341,3,33427,11,3,7,5,3,2333,67,3,5,7,3,11,79,3,14917613,5101,3,53150743,5,3,163,109,3,5,13,3,310291,241] 272671045607764621 rfl)
      (checkOddChunk_sound [3,19,7,3,59,5,3,1523,17,3,5,43,3,7703,4188619,3,7,13591,3,991,5,3,13,7,3,5,31,3,53,23,3,83,141773,3,859,5,3] 272671045607764695 rfl))
      (odd_range_append (cur := 272671045607764769) (a := 37) (b := 38)
      (checkOddChunk_sound [7,11,3,5,29,3,139301,7,3,443,73,3,11,5,3,23,519643,3,5,139,3,7,17,3,13,41,3,37,5,3,457,1401737,3,5,11,3,2897] 272671045607764769 rfl)
      (checkOddChunk_sound [13,3,17,19,3,7,5,3,11,216128177,3,5,7,3,31,46274297,3,3617,113,3,8713,5,3,43,23,3,5,37,3,41,11,3,3527,7,3,431,5,3] 272671045607764843 rfl)))
      (odd_range_append (cur := 272671045607764919) (a := 74) (b := 75)
      (odd_range_append (cur := 272671045607764919) (a := 37) (b := 37)
      (checkOddChunk_sound [67,13,3,5,15319,3,83023,31,3,7,59,3,131,5,3,17,7,3,5,1289,3,61,19,3,239,11,3,13,5,3,7,2833,3,5,71,3,11] 272671045607764919 rfl)
      (checkOddChunk_sound [7,3,47,13,3,129013541,5,3,29,4001,3,5,17,3,7,179,3,3037,23,3,5393147,5,3,19,222073,3,5,194867,3,13,67,3,11,97,3,7,5] 272671045607764993 rfl))
      (odd_range_append (cur := 272671045607765067) (a := 37) (b := 38)
      (checkOddChunk_sound [3,53,149,3,5,7,3,73,61,3,521,83,3,4211,5,3,115933,11,3,5,34213,3,353,4783,3,109,7,3,11,5,3,13,347,3,5,79,3] 272671045607765067 rfl)
      (checkOddChunk_sound [501367,10163,3,7,1753,3,17,5,3,88599157,7,3,5,11,3,389,23971,3,103,1175417,3,29,5,3,7,19,3,5,2207,3,401,7,3,13,73340053,3,23,5] 272671045607765141 rfl))))
      (odd_range_append (cur := 272671045607765217) (a := 149) (b := 149)
      (odd_range_append (cur := 272671045607765217) (a := 74) (b := 75)
      (odd_range_append (cur := 272671045607765217) (a := 37) (b := 37)
      (checkOddChunk_sound [3,1847,17,3,5,73,3,7,11,3,233,4691,3,31,5,3,4733,599,3,5,677,3,101,823,3,19,167,3,7,5,3,47,53,3,5,7,3] 272671045607765217 rfl)
      (checkOddChunk_sound [8641,59,3,211,11,3,12583,5,3,19943449,13,3,5,331743883,3,11,17,3,61,7,3,89,5,3,277,37,3,5,89896211,3,23,5391443,3,7,2377,3,13] 272671045607765291 rfl))
      (odd_range_append (cur := 272671045607765365) (a := 37) (b := 38)
      (checkOddChunk_sound [5,3,149,7,3,5,3767,3,19,103,3,11,13,3,41,5,3,7,130367,3,5,218249,3,59,7,3,2017,19,3,1223,5,3,31,11,3,5,661] 272671045607765365 rfl)
      (checkOddChunk_sound [3,7,23,3,97,61,3,11,5,3,17,14543,3,5,13,3,983429,29,3,157,45293,3,7,5,3,23,31,3,5,7,3,465416257,229,3,3299,79702603,3,173] 272671045607765439 rfl)))
      (odd_range_append (cur := 272671045607765515) (a := 74) (b := 75)
      (odd_range_append (cur := 272671045607765515) (a := 37) (b := 37)
      (checkOddChunk_sound [5,3,11,1033,3,5,17,3,29,19,3,54361,7,3,947,5,3,1627,577,3,5,41,3,17,11,3,7,1873,3,37748899,5,3,8105561,7,3,5,83] 272671045607765515 rfl)
      (checkOddChunk_sound [3,1163,10366607,3,13,53,3,167,5,3,7,79,3,5,397,3,337,7,3,23,11,3,29207,5,3,41,97,3,5,19,3,7,3673,3,163,4217,3] 272671045607765589 rfl))
      (odd_range_append (cur := 272671045607765663) (a := 37) (b := 38)
      (checkOddChunk_sound [17,5,3,1277,261622849,3,5,31,3,48251011,701,3,191,89,3,7,5,3,6619,13,3,5,7,3,37,41177,3,11,23,3,19,5,3,131,17,3,5] 272671045607765663 rfl)
      (checkOddChunk_sound [1597,3,169789,457,3,118998709,7,3,13,5,3,123439451,11,3,5,34369,3,109,40093993,3,7,13,3,11,5,3,197,7,3,5,60617,3,31,41,3,168773351,743,3] 272671045607765737 rfl)))))

private lemma g200 : Span 200 200 :=
  pair 200 p399081457010391689 p399081457010392889 rfl rfl rfl rfl
    (odd_range_append (cur := 399081457010391691) (a := 299) (b := 300)
      (odd_range_append (cur := 399081457010391691) (a := 149) (b := 150)
      (odd_range_append (cur := 399081457010391691) (a := 74) (b := 75)
      (odd_range_append (cur := 399081457010391691) (a := 37) (b := 37)
      (checkOddChunk_sound [43,3,5,37,3,7,97,3,1607,601,3,17,5,3,2969,31,3,5,11,3,19,127,3,104801,241,3,7,5,3,11,79,3,5,7,3,45077,491] 399081457010391691 rfl)
      (checkOddChunk_sound [3,89,19,3,67,5,3,13,17,3,5,99617989,3,80885383,11,3,287579,7,3,49169,5,3,653,615609223,3,5,248050721,3,40163,727,3,7,181,3,29,5,3] 399081457010391765 rfl))
      (odd_range_append (cur := 399081457010391839) (a := 37) (b := 38)
      (checkOddChunk_sound [23,7,3,5,163,3,367,61,3,13,11,3,43,5,3,7,478351,3,5,28921,3,11,7,3,2273,751,3,2525417,5,3,1973,113,3,5,31,3,7] 399081457010391839 rfl)
      (checkOddChunk_sound [41,3,17,37,3,628921,5,3,1087,23,3,5,53,3,1489,31769,3,11,29,3,7,5,3,19,13,3,5,7,3,34019,461,3,23,189640637,3,193,5,3] 399081457010391913 rfl)))
      (odd_range_append (cur := 399081457010391989) (a := 75) (b := 75)
      (odd_range_append (cur := 399081457010391989) (a := 37) (b := 38)
      (checkOddChunk_sound [2417,11,3,5,19,3,1153,2243,3,29,7,3,11,5,3,17,131,3,5,47,3,31,619,3,7,13,3,53,5,3,229,7,3,5,11,3,139] 399081457010391989 rfl)
      (checkOddChunk_sound [97283,3,37,23,3,19,5,3,7,2647,3,5,17,3,13,7,3,61,59,3,593,5,3,40975937,19,3,5,13,3,7,11,3,113,3917,3,233,5,3] 399081457010392063 rfl))
      (odd_range_append (cur := 399081457010392139) (a := 37) (b := 38)
      (checkOddChunk_sound [107,37,3,5,1753,3,839,73,3,3853,41,3,7,5,3,13,4297,3,5,7,3,29,49031,3,19,11,3,68399,5,3,257,16567,3,5,23,3,11] 399081457010392139 rfl)
      (checkOddChunk_sound [2767,3,31,7,3,17,5,3,10151051,32957,3,5,2534551,3,41,48889,3,7,439,3,23,5,3,269,7,3,5,659,3,211,13,3,11,31,3,131,5,3] 399081457010392213 rfl))))
      (odd_range_append (cur := 399081457010392289) (a := 150) (b := 150)
      (odd_range_append (cur := 399081457010392289) (a := 75) (b := 75)
      (odd_range_append (cur := 399081457010392289) (a := 37) (b := 38)
      (checkOddChunk_sound [7,17,3,5,29,3,19,7,3,123395053,47,3,9689,5,3,409,11,3,5,5623,3,7,238423,3,748541,19,3,11,5,3,3163,13,3,5,71,3,53] 399081457010392289 rfl)
      (checkOddChunk_sound [37,3,179,193,3,7,5,3,43,1031,3,5,7,3,23,17,3,281,5743,3,13,5,3,11,4719917,3,5,2683,3,4597,35634031,3,17,7,3,331,5,3] 399081457010392363 rfl))
      (odd_range_append (cur := 399081457010392439) (a := 37) (b := 38)
      (checkOddChunk_sound [1723,101,3,5,20774213,3,6143,11,3,7,432690149,3,61,5,3,303895789,7,3,5,27691,3,13,23,3,41,2340607,3,157,5,3,7,6691,3,5,13,3,37] 399081457010392439 rfl)
      (checkOddChunk_sound [7,3,827311,11,3,857,5,3,17,1409407,3,5,16661,3,7,140053,3,310439,103,3,181,5,3,13,215591221,3,5,19,3,59,53,3,67,113,3,7,5,3] 399081457010392513 rfl)))
      (odd_range_append (cur := 399081457010392589) (a := 75) (b := 75)
      (odd_range_append (cur := 399081457010392589) (a := 37) (b := 38)
      (checkOddChunk_sound [31,47,3,5,7,3,129583031,13219,3,11,58695547,3,3203,5,3,13711,23,3,5,941,3,17,5857309,3,13,7,3,19,5,3,991,11,3,5,89,3,610579] 399081457010392589 rfl)
      (checkOddChunk_sound [13,3,7,677,3,11,5,3,53,7,3,5,44351,3,19949,211,3,3797,17,3,29,5,3,7,67,3,5,11,3,353,7,3,191,1297,3,17,5,3] 399081457010392663 rfl))
      (odd_range_append (cur := 399081457010392739) (a := 37) (b := 38)
      (checkOddChunk_sound [11,13,3,5,71119,3,7,47543,3,19,23,3,2547029,5,3,3218093,137,3,5,83,3,107,11,3,226669,401,3,7,5,3,661,17,3,5,7,3,1223] 399081457010392739 rfl)
      (checkOddChunk_sound [3461167,3,1097,13,3,22556063,5,3,61,173,3,5,31,3,109,149,3,40237,7,3,587,5,3,277,45696793,3,5,97,3,11,47,3,7,2039,3,73,5,3] 399081457010392813 rfl)))))

private lemma g201 : Span 201 201 :=
  pair 201 p475086744253214827 p475086744253216033 rfl rfl rfl rfl
    (odd_range_append (cur := 475086744253214829) (a := 301) (b := 301)
      (odd_range_append (cur := 475086744253214829) (a := 150) (b := 151)
      (odd_range_append (cur := 475086744253214829) (a := 75) (b := 75)
      (odd_range_append (cur := 475086744253214829) (a := 37) (b := 38)
      (checkOddChunk_sound [3,4910329,19,3,401,107,3,20921,5,3,7,157,3,5,17,3,3701839,7,3,10159,31,3,13,5,3,1493,1613,3,5,67,3,7,23,3,563,13,3] 475086744253214829 rfl)
      (checkOddChunk_sound [41,5,3,19,43,3,5,23017,3,1472137,140401553,3,13272229,11,3,7,5,3,23,29,3,5,7,3,11,483686053,3,113,17,3,211,5,3,1907,79801,3,5,13] 475086744253214903 rfl))
      (odd_range_append (cur := 475086744253214979) (a := 37) (b := 38)
      (checkOddChunk_sound [3,829,547,3,15913,7,3,17,5,3,29,14549,3,5,266137,3,89,53,3,7,103,3,19,5,3,13,7,3,5,304169,3,199,131,3,10211,5615303,3] 475086744253214979 rfl)
      (checkOddChunk_sound [107,5,3,7,11,3,5,41,3,863,7,3,23,4933,3,11,5,3,1656659,599,3,5,349,3,7,147283,3,13,12979,3,1601,5,3,53,2069,3,5,11] 475086744253215053 rfl)))
      (odd_range_append (cur := 475086744253215129) (a := 75) (b := 76)
      (odd_range_append (cur := 475086744253215129) (a := 37) (b := 38)
      (checkOddChunk_sound [3,331,13,3,19,47,3,7,5,3,11,37,3,5,7,3,641,17,3,1063,23,3,29,5,3,31,73,3,5,353,3,8963,11,3,17,7,3] 475086744253215129 rfl)
      (checkOddChunk_sound [11057,5,3,37861,13,3,5,181,3,2531,83,3,7,42937,3,47,5,3,3607,7,3,5,137,3,19,97,3,156307919,11,3,13,5,3,7,254209,3,5,99950699] 475086744253215203 rfl))
      (odd_range_append (cur := 475086744253215279) (a := 38) (b := 38)
      (checkOddChunk_sound [3,11,7,3,457,13,3,179,5,3,17,59,3,5,23,3,7,41,3,221055827,379,3,167,5,3,565769,53,3,5,410251007,3,13,2161,3,11,337,3,7] 475086744253215279 rfl)
      (checkOddChunk_sound [5,3,41161,4271,3,5,7,3,977,37,3,109,1993,3,1312681,5,3,83,11,3,5,215671873,3,17,19,3,4549,7,3,11,5,3,13,47,3,5,31,3] 475086744253215355 rfl))))
      (odd_range_append (cur := 475086744253215431) (a := 150) (b := 151)
      (odd_range_append (cur := 475086744253215431) (a := 75) (b := 75)
      (odd_range_append (cur := 475086744253215431) (a := 37) (b := 38)
      (checkOddChunk_sound [103,234244499,3,7,199,3,151,5,3,257,7,3,5,11,3,16067,29,3,92683,17,3,73,5,3,7,71,3,5,70667,3,23,7,3,13,16787,3,17] 475086744253215431 rfl)
      (checkOddChunk_sound [5,3,1933,821,3,5,19,3,7,11,3,271,139,3,2633,5,3,61,37799,3,5,3361,3,31,1789,3,67,41,3,7,5,3,2503,17,3,5,7,3] 475086744253215505 rfl))
      (odd_range_append (cur := 475086744253215581) (a := 37) (b := 38)
      (checkOddChunk_sound [659,23,3,307,11,3,19,5,3,43,13,3,5,1019,3,11,31,3,39217,7,3,71,5,3,23,19,3,5,29,3,41,6654937,3,7,53,3,13] 475086744253215581 rfl)
      (checkOddChunk_sound [5,3,412739,7,3,5,254488687,3,1193,17,3,11,13,3,877,5,3,7,67,3,5,2053,3,79,7,3,17,1823,3,3469,5,3,5197,11,3,5,53269,3] 475086744253215655 rfl)))
      (odd_range_append (cur := 475086744253215731) (a := 75) (b := 76)
      (odd_range_append (cur := 475086744253215731) (a := 37) (b := 38)
      (checkOddChunk_sound [7,367,3,31,929,3,11,5,3,86201,55541,3,5,13,3,47524669,38851,3,23,853,3,7,5,3,612690119,64189,3,5,7,3,127,157,3,47,31,3,2711] 475086744253215731 rfl)
      (checkOddChunk_sound [5,3,11,29,3,5,37,3,19,22613,3,45377,7,3,392351,5,3,101,15269,3,5,263,3,60637,11,3,7,19,3,56873,5,3,29,7,3,5,17,3] 475086744253215805 rfl))
      (odd_range_append (cur := 475086744253215881) (a := 38) (b := 38)
      (checkOddChunk_sound [967,190843,3,13,173,3,353,5,3,7,89,3,5,71,3,17,7,3,27299,11,3,31,5,3,65053,63773,3,5,10061,3,7,43,3,24371,10303,3,631837553,5] 475086744253215881 rfl)
      (checkOddChunk_sound [3,67,76379,3,5,53,3,1847,19,3,487,17,3,7,5,3,20983,13,3,5,7,3,51507133,11311,3,11,59,3,17,5,3,6866131,149,3,5,61,3,109] 475086744253215957 rfl)))))

private lemma g202 : Span 202 202 :=
  pair 202 p460909189461777919 p460909189461779131 rfl rfl rfl rfl
    (odd_range_append (cur := 460909189461777921) (a := 302) (b := 303)
      (odd_range_append (cur := 460909189461777921) (a := 151) (b := 151)
      (odd_range_append (cur := 460909189461777921) (a := 75) (b := 76)
      (odd_range_append (cur := 460909189461777921) (a := 37) (b := 38)
      (checkOddChunk_sound [3,1279,5,3,2339651,7,3,5,251,3,37,23,3,11,1489,3,13,5,3,7,7210807,3,5,20789,3,197,7,3,224729,13,3,19,5,3,23,11,3] 460909189461777921 rfl)
      (checkOddChunk_sound [5,1213,3,7,29,3,23593,683401,3,11,5,3,43,19,3,5,17,3,13,179,3,2729,103,3,7,5,3,47,15361,3,5,7,3,17,557,3,12959,269] 460909189461777995 rfl))
      (odd_range_append (cur := 460909189461778071) (a := 38) (b := 38)
      (checkOddChunk_sound [3,349,5,3,11,23,3,5,31,3,100591,147481,3,19,7,3,109,5,3,13,6661,3,5,2749,3,151,11,3,7,17,3,20058043,5,3,59,7,3,5] 460909189461778071 rfl)
      (checkOddChunk_sound [1063,3,10909,12893,3,26234063,14347,3,17,5,3,7,83,3,5,29,3,919,7,3,13,11,3,193,5,3,677,149,3,5,3748763,3,7,13,3,632459411,23,3] 460909189461778147 rfl)))
      (odd_range_append (cur := 460909189461778223) (a := 75) (b := 76)
      (odd_range_append (cur := 460909189461778223) (a := 37) (b := 38)
      (checkOddChunk_sound [930481,5,3,139,17,3,5,37,3,683,6338333,3,80351413,19,3,7,5,3,199,380117,3,5,7,3,947,31,3,11,911,3,58530289,5,3,142622101,13,3,5] 460909189461778223 rfl)
      (checkOddChunk_sound [137,3,229,12473,3,881,7,3,1059413,5,3,10333,11,3,5,431,3,47,17,3,7,107,3,11,5,3,104173,7,3,5,23,3,109519,19,3,17,13,3] 460909189461778297 rfl))
      (odd_range_append (cur := 460909189461778373) (a := 38) (b := 38)
      (checkOddChunk_sound [41,5,3,7,1150117,3,5,11,3,179,7,3,31,89,3,23,5,3,11,997,3,5,52027,3,7,151,3,131,67,3,347,5,3,19,1117,3,5,13] 460909189461778373 rfl)
      (checkOddChunk_sound [3,71,11,3,619,31,3,7,5,3,17,97,3,5,7,3,227,9199,3,89567,181,3,59,5,3,13,271,3,5,139,3,1951,653,3,113,7,3,691] 460909189461778449 rfl))))
      (odd_range_append (cur := 460909189461778525) (a := 151) (b := 152)
      (odd_range_append (cur := 460909189461778525) (a := 75) (b := 76)
      (odd_range_append (cur := 460909189461778525) (a := 37) (b := 38)
      (checkOddChunk_sound [5,3,307,344639,3,5,17,3,11,257,3,7,53,3,19,5,3,32843,7,3,5,1481,3,17,301949,3,13,127,3,29,5,3,7,19,3,5,66721] 460909189461778525 rfl)
      (checkOddChunk_sound [3,468973,7,3,11,41205733,3,47,5,3,41,43,3,5,1249,3,7,23,3,313,17,3,223,5,3,101,11,3,5,61,3,5484719,43781,3,19,83,3,7] 460909189461778599 rfl))
      (odd_range_append (cur := 460909189461778675) (a := 38) (b := 38)
      (checkOddChunk_sound [5,3,23,13,3,5,7,3,182701,6551,3,67,29,3,21436229,5,3,82721,2297,3,5,11,3,60679,73,3,761,7,3,13,5,3,11,17,3,5,1101511,3] 460909189461778675 rfl)
      (checkOddChunk_sound [11657,27179,3,7,13,3,17657,5,3,31,7,3,5,880823,3,19,11,3,1632167,1553,3,43,5,3,7,47,3,5,2447,3,13,7,3,23,19,3,20101,5] 460909189461778751 rfl)))
      (odd_range_append (cur := 460909189461778827) (a := 76) (b := 76)
      (odd_range_append (cur := 460909189461778827) (a := 38) (b := 38)
      (checkOddChunk_sound [3,37,31,3,5,13,3,7,17,3,59,11,3,173,5,3,97,2357,3,5,53,3,11,29,3,17,43,3,7,5,3,13,5651,3,5,7,3,61] 460909189461778827 rfl)
      (checkOddChunk_sound [37,3,6871,23,3,401113,5,3,3516049,4457,3,5,94513,3,29,19,3,11,7,3,19721903,5,3,40013,131,3,5,787,3,2179,1063661,3,7,113,3,53,5,3] 460909189461778903 rfl))
      (odd_range_append (cur := 460909189461778979) (a := 38) (b := 38)
      (checkOddChunk_sound [17,7,3,5,163161391,3,336983,13,3,163,337,3,11,5,3,7,11159,3,5,31,3,57193,7,3,151,41,3,45121,5,3,1598237,37277,3,5,11,3,7,97] 460909189461778979 rfl)
      (checkOddChunk_sound [3,239,27243949,3,139,5,3,11,13,3,5,421,3,17,47,3,127,223,3,7,5,3,67,4507,3,5,7,3,41,11,3,410387,137,3,13,5,3,811] 460909189461779055 rfl)))))

private lemma g203 : Span 203 203 :=
  pair 203 p140935513411946599 p140935513411947817 rfl rfl rfl rfl
    (odd_range_append (cur := 140935513411946601) (a := 304) (b := 304)
      (odd_range_append (cur := 140935513411946601) (a := 152) (b := 152)
      (odd_range_append (cur := 140935513411946601) (a := 76) (b := 76)
      (odd_range_append (cur := 140935513411946601) (a := 38) (b := 38)
      (checkOddChunk_sound [3,7,5,3,9733,19,3,5,7,3,594709,6379,3,11,23,3,31,5,3,977,859,3,5,3137,3,17,3943,3,59,7,3,245513,5,3,13,11,3,5] 140935513411946601 rfl)
      (checkOddChunk_sound [17581,3,37,29,3,7,11083,3,11,5,3,14591,7,3,5,3259,3,107,1499,3,53,17,3,419,5,3,7,236188109,3,5,11,3,29,7,3,13,157,3] 140935513411946677 rfl))
      (odd_range_append (cur := 140935513411946753) (a := 38) (b := 38)
      (checkOddChunk_sound [17,5,3,11,20607781,3,5,23,3,7,13,3,193,1489,3,641,5,3,3709,83,3,5,1721,3,19,11,3,74257,41,3,7,5,3,31,17,3,5,7] 140935513411946753 rfl)
      (checkOddChunk_sound [3,113,47,3,1699,19,3,43,5,3,3041,13,3,5,29,3,3607,101,3,263,7,3,89,5,3,239,31,3,5,61,3,11,59,3,7,5717,3,13] 140935513411946829 rfl)))
      (odd_range_append (cur := 140935513411946905) (a := 76) (b := 76)
      (odd_range_append (cur := 140935513411946905) (a := 38) (b := 38)
      (checkOddChunk_sound [5,3,73,7,3,5,3594583,3,1459,17,3,47,13,3,1601,5,3,7,5527,3,5,10751957,3,23,7,3,11,11563697,3,98004877,5,3,3863,12263,3,5,37,3] 140935513411946905 rfl)
      (checkOddChunk_sound [7,91291,3,541,6427,3,71,5,3,97,11,3,5,13,3,59,181,3,4649,165533,3,7,5,3,19,29,3,5,7,3,17387,23,3,32566477,12407431,3,167,5] 140935513411946981 rfl))
      (odd_range_append (cur := 140935513411947057) (a := 38) (b := 38)
      (checkOddChunk_sound [3,13,1876999,3,5,11,3,1319,21569,3,461,7,3,67,5,3,11,103,3,5,151,3,43,11113,3,7,653,3,298819,5,3,137,7,3,5,17,3,61] 140935513411947057 rfl)
      (checkOddChunk_sound [11,3,13,107,3,19,5,3,7,307669,3,5,527381,3,17,7,3,4691,269,3,109,5,3,32099,19,3,5,43,3,7,97,3,2087,11,3,503,5,3] 140935513411947133 rfl))))
      (odd_range_append (cur := 140935513411947209) (a := 152) (b := 152)
      (odd_range_append (cur := 140935513411947209) (a := 76) (b := 76)
      (odd_range_append (cur := 140935513411947209) (a := 38) (b := 38)
      (checkOddChunk_sound [47,1019,3,5,67,3,11,257,3,23,17,3,7,5,3,17997907,13,3,5,7,3,8010437,31,3,19,18553,3,17,5,3,81299,6047,3,5,71,3,2333,113] 140935513411947209 rfl)
      (checkOddChunk_sound [3,11,7,3,13,5,3,16921,41,3,5,509,3,11565721,11789,3,7,13,3,104417,5,3,131,7,3,5,173,3,7583,1277,3,37,65129,3,11,5,3,7] 140935513411947285 rfl))
      (odd_range_append (cur := 140935513411947361) (a := 38) (b := 38)
      (checkOddChunk_sound [250398427,3,5,281,3,13,7,3,31,29,3,41,5,3,8297,109,3,5,11,3,7,1009,3,89,19,3,7495981,5,3,11,37,3,5,148873,3,57163621,17,3] 140935513411947361 rfl)
      (checkOddChunk_sound [29,31,3,7,5,3,13,2128283,3,5,7,3,997,11,3,17,101,3,70179649,5,3,1151,211,3,5,247444259,3,47,73,3,61,7,3,23,5,3,113,1912903] 140935513411947437 rfl)))
      (odd_range_append (cur := 140935513411947513) (a := 76) (b := 76)
      (odd_range_append (cur := 140935513411947513) (a := 38) (b := 38)
      (checkOddChunk_sound [3,5,79939,3,25575383,19,3,7,11,3,127,5,3,397,7,3,5,41,3,11,13,3,2937667,251,3,31,5,3,7,941,3,5,166399,3,97,7,3,26759] 140935513411947513 rfl)
      (checkOddChunk_sound [599,3,77167,5,3,19,59,3,5,4637,3,7,4547,3,11,61,3,523,5,3,41,13,3,5,17,3,23,37,3,171863,400949,3,7,5,3,1229,11,3] 140935513411947589 rfl))
      (odd_range_append (cur := 140935513411947665) (a := 38) (b := 38)
      (checkOddChunk_sound [5,7,3,17,367,3,401,47,3,11,5,3,659,157,3,5,7219,3,151,43,3,269,7,3,19,5,3,59,167,3,5,11,3,223,23,3,7,17] 140935513411947665 rfl)
      (checkOddChunk_sound [3,136439189,5,3,11,7,3,5,4349,3,13,89,3,12611,797,3,17,5,3,7,107,3,5,13,3,37,7,3,1223,4373,3,149,5,3,8889893,31,3,5] 140935513411947741 rfl)))))

private lemma g204 : Span 204 204 :=
  pair 204 p203986478517455989 p203986478517457213 rfl rfl rfl rfl
    (odd_range_append (cur := 203986478517455991) (a := 305) (b := 306)
      (odd_range_append (cur := 203986478517455991) (a := 152) (b := 153)
      (odd_range_append (cur := 203986478517455991) (a := 76) (b := 76)
      (odd_range_append (cur := 203986478517455991) (a := 38) (b := 38)
      (checkOddChunk_sound [3,211469,5,3,23,383,3,5,397,3,13,89,3,184832771,7,3,173,5,3,59,41,3,5,13,3,11,757,3,7,6134137,3,13171,5,3,19,7,3,5] 203986478517455991 rfl)
      (checkOddChunk_sound [79,3,797681,43,3,31,17,3,5081,5,3,7,23,3,5,19,3,595577,7,3,11,73,3,17,5,3,149,3169,3,5,61,3,7,47,3,23,31,3] 203986478517456067 rfl))
      (odd_range_append (cur := 203986478517456143) (a := 38) (b := 38)
      (checkOddChunk_sound [1579,5,3,59453,11,3,5,1061,3,53,67,3,13,158405921,3,7,5,3,103,17,3,5,7,3,89,13,3,643,907,3,97,5,3,37,19,3,5,11] 203986478517456143 rfl)
      (checkOddChunk_sound [3,10799,15961753,3,47,7,3,114269,5,3,11,519391,3,5,113,3,2694847,127,3,7,1266919,3,31,5,3,137,7,3,5,41,3,5039,11,3,19,29,3,283416031] 203986478517456219 rfl)))
      (odd_range_append (cur := 203986478517456295) (a := 76) (b := 77)
      (odd_range_append (cur := 203986478517456295) (a := 38) (b := 38)
      (checkOddChunk_sound [5,3,7,314189,3,5,197,3,11661289,7,3,17,131,3,13,5,3,547769,43,3,5,1249,3,7,38011,3,29,11,3,271,5,3,41,977,3,5,23,3] 203986478517456295 rfl)
      (checkOddChunk_sound [11,53,3,3217,30491,3,7,5,3,3727,1619,3,5,7,3,13,523,3,25301,174890293,3,23,5,3,17,8353,3,5,13,3,37,251,3,11,7,3,4861,5] 203986478517456371 rfl))
      (odd_range_append (cur := 203986478517456447) (a := 38) (b := 39)
      (checkOddChunk_sound [3,31,587,3,5,223,3,443,29,3,7,11031469,3,113,5,3,13,7,3,5,17,3,1675703,61,3,2762713,157,3,11,5,3,7,31,3,5,683,3,17] 203986478517456447 rfl)
      (checkOddChunk_sound [7,3,4412377,179,3,101,5,3,157669,79,3,5,11,3,7,19,3,13,239,3,887,5,3,11,17669,3,5,211,3,131,13,3,175277,17,3,7,5,3,2113] 203986478517456523 rfl))))
      (odd_range_append (cur := 203986478517456601) (a := 153) (b := 153)
      (odd_range_append (cur := 203986478517456601) (a := 76) (b := 77)
      (odd_range_append (cur := 203986478517456601) (a := 38) (b := 38)
      (checkOddChunk_sound [461,3,5,7,3,12239,11,3,692711,59,3,17,5,3,19,4027,3,5,29,3,727,23,3,9521,7,3,37,5,3,317,13,3,5,19,3,264183427,3257,3] 203986478517456601 rfl)
      (checkOddChunk_sound [7,11,3,929,5,3,23,7,3,5,31,3,11,8848739,3,1021,241,3,13,5,3,7,227,3,5,37,3,1621,7,3,59,13,3,19,5,3,109,193] 203986478517456677 rfl))
      (odd_range_append (cur := 203986478517456753) (a := 38) (b := 39)
      (checkOddChunk_sound [3,5,48103157,3,7,294787,3,11,41,3,59879,5,3,569,19,3,5,613,3,13,17,3,53,855683,3,7,5,3,491,11,3,5,7,3,31,883,3,17] 203986478517456753 rfl)
      (checkOddChunk_sound [303217,3,11,5,3,73,309293,3,5,43,3,41,10806127,3,19,7,3,23021,5,3,13,6203,3,5,11,3,279283981,31,3,7,319873651,3,269,5,3,11,7,3,5] 203986478517456829 rfl)))
      (odd_range_append (cur := 203986478517456907) (a := 76) (b := 77)
      (odd_range_append (cur := 203986478517456907) (a := 38) (b := 38)
      (checkOddChunk_sound [40255781,3,4271,379,3,38693,23,3,673,5,3,7,1860377,3,5,101,3,3853,7,3,13,37,3,17959,5,3,107,34429,3,5,67,3,7,13,3,109843,47,3] 203986478517456907 rfl)
      (checkOddChunk_sound [641,5,3,2203,2141,3,5,17,3,761,103,3,31,11,3,7,5,3,43,2153,3,5,7,3,11,101986879,3,239,2677,3,29,5,3,751,13,3,5,23] 203986478517456983 rfl))
      (odd_range_append (cur := 203986478517457059) (a := 38) (b := 39)
      (checkOddChunk_sound [3,173,311,3,3511,7,3,47,5,3,3659,89,3,5,109159,3,59,19913,3,7,17,3,13,5,3,51907,7,3,5,5425283,3,28099,19,3,157,13,3,17] 203986478517457059 rfl)
      (checkOddChunk_sound [5,3,7,11,3,5,24133,3,113,7,3,431,29,3,11,5,3,31277,37,3,5,101063,3,7,509,3,20183,419,3,31,5,3,19,17,3,5,11,3,173696881] 203986478517457135 rfl)))))

private lemma interval : Span 103 204 :=
  (join (join (join (join (join (join (join g103 g104) (join g105 g106)) (join (join g107 g108) g109)) (join (join (join g110 g111) g112) (join (join g113 g114) g115))) (join (join (join (join g116 g117) (join g118 g119)) (join (join g120 g121) g122)) (join (join (join g123 g124) g125) (join (join g126 g127) g128)))) (join (join (join (join (join g129 g130) (join g131 g132)) (join (join g133 g134) g135)) (join (join (join g136 g137) g138) (join (join g139 g140) g141))) (join (join (join (join g142 g143) g144) (join (join g145 g146) g147)) (join (join (join g148 g149) g150) (join (join g151 g152) g153))))) (join (join (join (join (join (join g154 g155) (join g156 g157)) (join (join g158 g159) g160)) (join (join (join g161 g162) g163) (join (join g164 g165) g166))) (join (join (join (join g167 g168) (join g169 g170)) (join (join g171 g172) g173)) (join (join (join g174 g175) g176) (join (join g177 g178) g179)))) (join (join (join (join (join g180 g181) (join g182 g183)) (join (join g184 g185) g186)) (join (join (join g187 g188) g189) (join (join g190 g191) g192))) (join (join (join (join g193 g194) g195) (join (join g196 g197) g198)) (join (join (join g199 g200) g201) (join (join g202 g203) g204))))))

theorem result : OMA.R_oeis_a137876_R1_H1_R1_H2_R1.H1 := by
  intro m hlo hhi hmod
  obtain ⟨p,q,hp,⟨_, hq, hgap⟩, he⟩ := interval (m/3) (by omega) (by omega)
  exact ⟨p/18 + 1, p, q, by omega, hp, hq, by omega, by omega, by omega, hgap⟩

end A137876Gaps

theorem OMA.solution : OMA.R_oeis_a137876_R1_H1_R1_H2_R1.H1 :=
  A137876Gaps.result
