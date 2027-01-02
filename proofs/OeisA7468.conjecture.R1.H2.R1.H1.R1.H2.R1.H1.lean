import OMAReductions.R_OeisA7468_conjecture_R1_H2_R1_H1_R1_H2_R1
import Mathlib

private def frc (x : ℕ) (F : ℕ → Bool) : Bool :=
  Nat.rec (F 0) (fun n _ => F (n + 1)) x

private theorem frc_eq (x : ℕ) (F : ℕ → Bool) : frc x F = F x := by cases x <;> rfl

/-- For `B < n < (B + 1) ^ 2`, being coprime to the product of the primes up to `B` is the same as
being prime. -/
private theorem gcd_prime {B Q : ℕ} (L : List ℕ) (hQ : L.prod = Q) (hL : ∀ q ∈ L, 0 < q ∧ q ≤ B)
    (hB : ∀ d < B + 1, 2 ≤ d → Nat.beq (Nat.gcd d Q) 1 = false) {n : ℕ} (h1 : B < n)
    (h2 : n < (B + 1) * (B + 1)) (h3 : 2 ≤ n) : Nat.beq (Nat.gcd n Q) 1 = true ↔ n.Prime := by
  rw [Nat.beq_eq]
  constructor
  · intro h
    by_contra hp
    have hm : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hp
    have h4 := hB n.minFac (by nlinarith) hm.two_le
    rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq] at h4
    have h5 : n.minFac ∣ Q := by
      by_contra h6
      exact h4 ((Nat.Prime.coprime_iff_not_dvd hm).mpr h6)
    have h6 := Nat.dvd_gcd (Nat.minFac_dvd n) h5
    rw [h] at h6
    exact hm.one_lt.ne' (Nat.dvd_one.mp h6)
  · intro hp
    refine (Nat.Prime.coprime_iff_not_dvd hp).mpr ?_
    intro h
    rw [← hQ] at h
    obtain ⟨q, hq, hd⟩ := (Prime.dvd_prod_iff hp.prime).mp h
    have := Nat.le_of_dvd (hL q hq).1 hd
    have := (hL q hq).2
    omega

private def L1 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]
private def Q1 : ℕ := 1922760350154212639070
set_option maxRecDepth 100000 in
private def L2 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
   197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
   311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
   431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
   557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
   661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797,
   809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929,
   937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039,
   1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153,
   1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279,
   1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409,
   1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499,
   1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613,
   1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741,
   1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873,
   1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999,
   2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113,
   2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251,
   2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371,
   2377, 2381, 2383, 2389, 2393, 2399]
private def Q2 : ℕ :=
  1040601409259347307201936192180013345347014657661481674909487127315775177503686880595638769067372563846598523942614636734666037394466736676767376766772139444337953182801020212046966620754733944587196386019851684172289789627555144798861708096993281159898282109788034252065451039548249911401392971342809618092235359486014133921255952208769369326059161391345853896057953327303951645891358009787224205830067606822995116270397694458349180567630356146159825702427322054544754752754643486383201441571621226189433643636788627570547402217021626496647400260019158925499454072818271438715426626884035250801465758628560172400953007098778663686277758908419723113336323466371153156574391356591854054281766436978319094161405317079333099385962088492365133502000941014098715125563854871855500551871219889003233247883877324310209562899035485814140712376812035246617104641761442462284922470358869360011682234793183229828225786244178097999620255401943164707395024489228228900406344989958533052173810516162207566524127683064434870800810263983510

private def isp1 (n : ℕ) : Bool :=
  cond (Nat.blt n 60) (Nat.testBit 585619824295159980 n) (Nat.beq (Nat.gcd n Q1) 1)

private def isp (n : ℕ) : Bool :=
  Nat.blt n 5784025 && cond (Nat.blt n 2405) (isp1 n) (Nat.beq (Nat.gcd n Q2) 1)

private theorem tiny : ∀ n < 60, (Nat.testBit 585619824295159980 n = true ↔ n.Prime) := by
  decide +kernel
private theorem c1 : ∀ d < 59 + 1, 2 ≤ d → Nat.beq (Nat.gcd d Q1) 1 = false := by decide +kernel
private theorem c2 : ∀ d < 2404 + 1, 2 ≤ d → Nat.beq (Nat.gcd d Q2) 1 = false := by decide +kernel
private theorem p1 : L1.prod = Q1 := by decide +kernel
set_option maxRecDepth 100000 in
private theorem p2 : L2.prod = Q2 := by decide +kernel
private theorem b1 : ∀ q ∈ L1, 0 < q ∧ q ≤ 59 := by decide +kernel
set_option maxRecDepth 100000 in
private theorem b2 : ∀ q ∈ L2, 0 < q ∧ q ≤ 2404 := by decide +kernel

private theorem isp1_iff {n : ℕ} (h : n < 2405) : isp1 n = true ↔ n.Prime := by
  unfold isp1
  rcases hc : Nat.blt n 60 with _ | _
  · rw [cond_false]
    have h1 : ¬ n < 60 := by rw [← Nat.blt_eq, hc]; decide
    exact gcd_prime L1 p1 b1 c1 (by omega) (by omega) (by omega)
  · rw [cond_true]
    exact tiny n (by rwa [Nat.blt_eq] at hc)

private theorem isp_iff {n : ℕ} (h : n < 5784025) : isp n = true ↔ n.Prime := by
  unfold isp
  rw [(Nat.blt_eq.symm ▸ h : Nat.blt n 5784025 = true), Bool.true_and]
  rcases hc : Nat.blt n 2405 with _ | _
  · rw [cond_false]
    have h1 : ¬ n < 2405 := by rw [← Nat.blt_eq, hc]; decide
    exact gcd_prime L2 p2 b2 c2 (by omega) (by omega) (by omega)
  · rw [cond_true]
    exact isp1_iff (by rwa [Nat.blt_eq] at hc)

private theorem isp_sound {n : ℕ} (h : isp n = true) : n.Prime := by
  refine (isp_iff ?_).mp h
  unfold isp at h
  rw [Bool.and_eq_true, Nat.blt_eq] at h
  exact h.1

private theorem isp_complete {n : ℕ} (hp : n.Prime) (hb : n < 5784025) : isp n = true :=
  (isp_iff hb).mpr hp

private theorem count_gap (P : ℕ → Prop) [DecidablePred P] (a : ℕ) : ∀ d,
    (∀ k, a ≤ k → k < a + d → ¬ P k) → Nat.count P (a + d) = Nat.count P a := by
  intro d
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro h
    rw [← Nat.add_assoc, Nat.count_succ, if_neg (h (a + d) (by omega) (by omega)), Nat.add_zero]
    exact ih fun k h1 h2 => h k h1 (by omega)

set_option maxRecDepth 100000 in
private theorem L2p : ∀ r ∈ L2, isp1 r = true := by decide +kernel

private theorem L2_prime {j : ℕ} (h1 : 2404 < j) (h2 : j < 5784025) :
    j.Prime ↔ ∀ r ∈ L2, ¬ r ∣ j := by
  constructor
  · intro hp r hr hd
    have h3 := b2 r hr
    rcases (Nat.dvd_prime hp).mp hd with h4 | h4
    · subst h4; exact absurd hr (by decide +kernel)
    · omega
  · intro h
    by_contra hp
    have hm : j.minFac.Prime := Nat.minFac_prime (by omega)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < j) hp
    have h4 := c2 j.minFac (by
      by_contra hc
      have := Nat.pow_le_pow_left (not_lt.mp hc) 2
      norm_num at this
      omega) hm.two_le
    rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq] at h4
    have h5 : j.minFac ∣ Q2 := by
      by_contra h6
      exact h4 ((Nat.Prime.coprime_iff_not_dvd hm).mpr h6)
    rw [← p2] at h5
    obtain ⟨r, hr, hd⟩ := (Prime.dvd_prod_iff hm.prime).mp h5
    have h6 : 0 < r ∧ r ≤ 2404 := b2 r hr
    have h7 : Nat.Prime r := (isp1_iff (by omega)).mp (L2p r hr)
    have h8 := (Nat.prime_dvd_prime_iff_eq hm h7).mp hd
    exact h r hr (h8 ▸ Nat.minFac_dvd j)

private def gs (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 => 2 ^ (r * c) ||| gs r c

private theorem gs_spec (r : ℕ) (hr : 0 < r) : ∀ c, gs r c * (2 ^ r - 1) + 1 = 2 ^ (r * c) ∧
    gs r c < 2 ^ (r * c) ∧ ∀ j, (gs r c).testBit j = true ↔ r ∣ j ∧ j < r * c := by
  intro c
  have h2 : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  induction c with
  | zero => exact ⟨by simp [gs], by simp [gs], fun j => by simp [gs]⟩
  | succ c ih =>
    obtain ⟨h3, h4, h5⟩ := ih
    have h6 : gs r (c + 1) = 2 ^ (r * c) + gs r c := by
      have := Nat.two_pow_add_eq_or_of_lt h4 1
      rw [Nat.mul_one] at this
      rw [gs, this]
    have h7 : 2 ^ (r * (c + 1)) = 2 ^ (r * c) * 2 ^ r := by rw [Nat.mul_succ, pow_add]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h2
    refine ⟨?_, ?_, ?_⟩
    · have h8 : gs r c * (d + 1) + 1 = 2 ^ (r * c) := by
        rw [hd, show 2 + d - 1 = d + 1 by omega] at h3; exact h3
      rw [h6, h7, hd, show 2 + d - 1 = d + 1 by omega]
      nlinarith [h8]
    · rw [h6, h7]; nlinarith
    · intro j
      rw [gs, Nat.testBit_or, Bool.or_eq_true, h5, Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · rintro (rfl | ⟨h8, h9⟩)
        · exact ⟨dvd_mul_right _ _, by rw [Nat.mul_succ]; omega⟩
        · exact ⟨h8, by rw [Nat.mul_succ]; omega⟩
      · rintro ⟨⟨e, rfl⟩, h9⟩
        have h10 : e < c + 1 := Nat.lt_of_mul_lt_mul_left h9
        rcases Nat.lt_succ_iff_lt_or_eq.mp h10 with h11 | rfl
        · exact Or.inr ⟨dvd_mul_right _ _, Nat.mul_lt_mul_of_pos_left h11 hr⟩
        · exact Or.inl rfl

/-- Bit mask of the multiples of `r` up to `4568521`. -/
private def mult (r : ℕ) : ℕ := (2 ^ (r * (4568521 / r + 1)) - 1) / (2 ^ r - 1)

private theorem mult_spec (r : ℕ) (hr : 0 < r) (j : ℕ) :
    (mult r).testBit j = true ↔ r ∣ j ∧ j < r * (4568521 / r + 1) := by
  obtain ⟨h1, -, h3⟩ := gs_spec r hr (4568521 / r + 1)
  have h2 : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  have h4 : mult r = gs r (4568521 / r + 1) := by
    rw [mult, ← h1, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]
  rw [h4]; exact h3 j

private def cov : List ℕ → ℕ
  | [] => 0
  | r :: rs => mult r ||| cov rs

private theorem cov_spec (j : ℕ) (hj : j ≤ 4568521) : ∀ rs : List ℕ, (∀ r ∈ rs, 0 < r) →
    ((cov rs).testBit j = true ↔ ∃ r ∈ rs, r ∣ j) := by
  intro rs
  induction rs with
  | nil => intro _; simp [cov]
  | cons r rs ih =>
    intro h
    have h1 := h r List.mem_cons_self
    have h2 := Nat.lt_mul_div_succ 4568521 h1
    rw [cov, Nat.testBit_or, Bool.or_eq_true, mult_spec r h1,
      ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    constructor
    · rintro (⟨h3, -⟩ | ⟨q, hq, h3⟩)
      · exact ⟨r, List.mem_cons_self, h3⟩
      · exact ⟨q, List.mem_cons_of_mem _ hq, h3⟩
    · rintro ⟨q, hq, h3⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inl ⟨h3, by omega⟩
      · exact Or.inr ⟨q, hq, h3⟩

private theorem cov_prime {j : ℕ} (h1 : 2404 < j) (h2 : j ≤ 4568521) :
    (cov L2).testBit j = false ↔ j.Prime := by
  rw [L2_prime h1 (by omega), Bool.eq_false_iff, ne_eq, cov_spec j h2 L2 fun r hr => (b2 r hr).1]
  push Not; rfl

/-- The positions of the one bits of `x`. -/
private def bits (x : ℕ) : Finset ℕ := (Finset.range x).filter fun i => x.testBit i = true

private theorem mem_bits (x i : ℕ) : i ∈ bits x ↔ x.testBit i = true := by
  rw [bits, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  exact fun h => lt_of_lt_of_le Nat.lt_two_pow_self (Nat.ge_two_pow_of_testBit h)

private theorem bits_top (x : ℕ) (hx : x ≠ 0) : Nat.log2 x ∉ bits (x - 2 ^ Nat.log2 x) ∧
    bits x = insert (Nat.log2 x) (bits (x - 2 ^ Nat.log2 x)) := by
  have h1 : 2 ^ Nat.log2 x ≤ x := Nat.log2_self_le hx
  have h2 : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
  generalize Nat.log2 x = l at *
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le h1
  rw [Nat.add_sub_cancel_left]
  have h3 : y < 2 ^ l := by rw [pow_succ] at h2; omega
  have h4 : y.testBit l = false := Nat.testBit_lt_two_pow h3
  refine ⟨by rw [mem_bits, h4]; decide, ?_⟩
  ext i
  rw [Finset.mem_insert, mem_bits, mem_bits]
  rcases lt_trichotomy i l with h5 | rfl | h5
  · rw [Nat.testBit_two_pow_add_gt h5]; simp [h5.ne]
  · rw [Nat.testBit_two_pow_add_eq, h4]; simp
  · have h6 : 2 ^ (l + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h5
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 h6),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h3 (le_trans (Nat.pow_le_pow_right (by decide) h5.le) le_rfl))]
    simp [h5.ne']

private theorem sum_bits : ∀ y : ℕ, y = ∑ i ∈ bits y, 2 ^ i := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    by_cases hy : y = 0
    · subst hy; simp [bits]
    · obtain ⟨h1, h2⟩ := bits_top y hy
      have h3 : 2 ^ Nat.log2 y ≤ y := Nat.log2_self_le hy
      have h4 : 0 < 2 ^ Nat.log2 y := Nat.two_pow_pos _
      rw [h2, Finset.sum_insert h1, ← ih _ (by omega)]
      omega

/-- Modulo `(2 ^ 32 - 1) ^ 2`, the power `2 ^ (32 * j)` is `1 + j * (2 ^ 32 - 1)`. -/
private theorem pow_lin (j : ℕ) :
    ∃ k, 2 ^ (32 * j) = 1 + j * 4294967295 + k * 18446744065119617025 := by
  induction j with
  | zero => exact ⟨0, by norm_num⟩
  | succ j ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨j + k * 4294967296, ?_⟩
    rw [Nat.mul_succ, pow_add, hk]
    norm_num
    ring

/-- If the one bits of `y` sit at multiples of 32, one remainder gives their number and the sum of
their positions. -/
private theorem lane (y : ℕ) (h : ∀ i ∈ bits y, 32 ∣ i ∧ i < 1100000) :
    y % 18446744065119617025 % 4294967295 = (bits y).card ∧
    y % 18446744065119617025 / 4294967295 = ∑ i ∈ bits y, i / 32 := by
  have h1 : (bits y).card ≤ 34375 := by
    have h2 := Finset.card_le_card_of_injOn (s := bits y) (t := Finset.range 34375) (fun i => i / 32)
      (fun i hi => by
        have := h i hi
        simp only [Finset.coe_range, Set.mem_Iio]; omega)
      (fun i hi j hj hij => by
        have h3 := h i hi
        have h4 := h j hj
        have h5 : i / 32 = j / 32 := hij
        omega)
    rwa [Finset.card_range] at h2
  have h2 : ∑ i ∈ bits y, i / 32 ≤ (bits y).card * 34375 := by
    have h3 := Finset.sum_le_card_nsmul (bits y) (fun i => i / 32) 34375 (fun i hi => by
      have := h i hi
      show i / 32 ≤ 34375; omega)
    rwa [smul_eq_mul] at h3
  choose k hk using pow_lin
  have h3 : y = (bits y).card + (∑ i ∈ bits y, i / 32) * 4294967295 +
      (∑ i ∈ bits y, k (i / 32)) * 18446744065119617025 := by
    conv_lhs => rw [sum_bits y]
    rw [Finset.sum_congr rfl (g := fun i => 1 + i / 32 * 4294967295 +
      k (i / 32) * 18446744065119617025) (fun i hi => by
        rw [← hk, Nat.mul_div_cancel' (h i hi).1])]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.sum_mul, Finset.sum_mul]
  generalize (bits y).card = c at *
  generalize ∑ i ∈ bits y, i / 32 = J at *
  generalize ∑ i ∈ bits y, k (i / 32) = e at *
  have h4 : y % 18446744065119617025 = c + J * 4294967295 := by omega
  rw [h4]
  constructor <;> omega

/-- Count the one bits of `x` and add up their positions, shifted by `o`, 32 residue classes at a
time; `M` marks the multiples of 32. -/
private def lanes (M x o : ℕ) (K : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, c, s => K c s
  | r + 1, c, s => frc (((x >>> r) &&& M) % 18446744065119617025) fun A =>
      frc (c + A % 4294967295) fun c' =>
      frc (s + (32 * (A / 4294967295) + (o + r) * (A % 4294967295))) fun s' => lanes M x o K r c' s'

private theorem lanes_spec (x o : ℕ) (K : ℕ → ℕ → Bool) (hx : x < 2 ^ 1100000) : ∀ r c s, r ≤ 32 →
    lanes (mult 32) x o K r c s = true →
    K (c + ((bits x).filter fun i => i % 32 < r).card)
      (s + ∑ i ∈ (bits x).filter (fun i => i % 32 < r), (o + i)) = true := by
  have hlt : ∀ i, x.testBit i = true → i < 1100000 := by
    intro i h
    by_contra hc
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide)
      (not_lt.mp hc)))] at h
    exact absurd h (by decide)
  intro r
  induction r with
  | zero => intro c s _ h; simpa [lanes] using h
  | succ r ih =>
    intro c s hr h
    simp only [lanes, frc_eq] at h
    have h1 := ih _ _ (by omega) h
    have hm : ∀ i, i ∈ bits ((x >>> r) &&& mult 32) ↔ x.testBit (r + i) = true ∧ 32 ∣ i := by
      intro i
      rw [mem_bits, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, mult_spec 32 (by decide)]
      constructor
      · exact fun h => ⟨h.1, h.2.1⟩
      · intro h
        have := hlt _ h.1
        exact ⟨h.1, h.2, by omega⟩
    obtain ⟨h2, h3⟩ := lane ((x >>> r) &&& mult 32) (fun i hi => by
      have h4 := (hm i).mp hi
      have := hlt _ h4.1
      exact ⟨h4.2, by omega⟩)
    have h4 : (bits x).filter (fun i => i % 32 < r + 1) = (bits x).filter (fun i => i % 32 < r) ∪
        (bits ((x >>> r) &&& mult 32)).map (addLeftEmbedding r) := by
      ext i
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_map, mem_bits]
      constructor
      · rintro ⟨h5, h6⟩
        by_cases h7 : i % 32 < r
        · exact Or.inl ⟨h5, h7⟩
        · refine Or.inr ⟨i - r, (hm _).mpr ⟨?_, by omega⟩, ?_⟩
          · rw [Nat.add_sub_cancel' (by omega)]; exact h5
          · exact Nat.add_sub_cancel' (by omega)
      · rintro (h5 | ⟨k, h5, h6⟩)
        · exact ⟨h5.1, by omega⟩
        · have h7 : r + k = i := h6
          have h8 := (hm k).mp h5
          rw [h7] at h8
          exact ⟨h8.1, by omega⟩
    have h5 : Disjoint ((bits x).filter (fun i => i % 32 < r))
        ((bits ((x >>> r) &&& mult 32)).map (addLeftEmbedding r)) := by
      rw [Finset.disjoint_left]
      intro i h6 h7
      obtain ⟨k, h8, h9⟩ := Finset.mem_map.mp h7
      have h10 : r + k = i := h9
      have h11 := ((hm k).mp h8).2
      have h12 := (Finset.mem_filter.mp h6).2
      omega
    have h6 : ∑ i ∈ bits ((x >>> r) &&& mult 32), (o + (addLeftEmbedding r) i) =
        32 * (∑ i ∈ bits ((x >>> r) &&& mult 32), i / 32) +
          (o + r) * (bits ((x >>> r) &&& mult 32)).card := by
      rw [Finset.mul_sum, mul_comm (o + r), ← smul_eq_mul (a := Finset.card _), ← Finset.sum_const,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [addLeftEmbedding_apply, Nat.mul_div_cancel' ((hm i).mp hi).2]
      ring
    rw [h4, Finset.card_union_of_disjoint h5, Finset.sum_union h5, Finset.card_map, Finset.sum_map, h6]
    rw [h2, h3] at h1
    convert h1 using 2 <;> ring

private theorem lanes_all (x o : ℕ) (K : ℕ → ℕ → Bool) (hx : x < 2 ^ 1100000)
    (h : lanes (mult 32) x o K 32 0 0 = true) :
    K (bits x).card (∑ i ∈ bits x, (o + i)) = true := by
  have h1 := lanes_spec x o K hx 32 0 0 le_rfl h
  rw [Finset.filter_true_of_mem (fun i _ => Nat.mod_lt i (by decide)), Nat.zero_add, Nat.zero_add] at h1
  exact h1

/-- Number and sum of the primes in `[b, b')`, read off the mask `C` of composites. -/
private def seg (M C b b' : ℕ) (K : ℕ → ℕ → Bool) : Bool :=
  Nat.ble (b' - b) 1100000 &&
  frc ((2 ^ (b' - b) - 1) ^^^ ((C >>> b) % 2 ^ (b' - b))) fun y => lanes M y b K 32 0 0

private theorem seg_spec (b b' : ℕ) (K : ℕ → ℕ → Bool) (h1 : 2404 < b) (h2 : b ≤ b')
    (h3 : b' ≤ 4568521 + 1) (h : seg (mult 32) (cov L2) b b' K = true) :
    K ((Finset.Ico b b').filter Nat.Prime).card (∑ p ∈ (Finset.Ico b b').filter Nat.Prime, p) = true := by
  rw [seg, frc_eq, Bool.and_eq_true, Nat.ble_eq] at h
  have h4 := lanes_all _ _ _ (lt_of_lt_of_le (Nat.xor_lt_two_pow (n := b' - b)
    (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (Nat.mod_lt _ (Nat.two_pow_pos _)))
    (Nat.pow_le_pow_right (by decide) h.1)) h.2
  have h5 : (Finset.Ico b b').filter Nat.Prime =
      (bits ((2 ^ (b' - b) - 1) ^^^ ((cov L2 >>> b) % 2 ^ (b' - b)))).map (addLeftEmbedding b) := by
    ext p
    rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_map]
    constructor
    · rintro ⟨⟨h6, h7⟩, h8⟩
      refine ⟨p - b, ?_, Nat.add_sub_cancel' h6⟩
      rw [mem_bits, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight, Nat.add_sub_cancel' h6, (cov_prime (by omega) (by omega)).mpr h8,
        decide_eq_true (by omega)]
      rfl
    · rintro ⟨i, h6, h7⟩
      have h7' : b + i = p := h7
      rw [mem_bits, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight, h7'] at h6
      by_cases h8 : i < b' - b
      · rw [decide_eq_true h8, Bool.true_and, Bool.true_xor, Bool.not_eq_true'] at h6
        exact ⟨⟨by omega, by omega⟩, (cov_prime (by omega) (by omega)).mp h6⟩
      · rw [decide_eq_false h8] at h6; exact absurd h6 (by simp)
  rw [h5, Finset.card_map, Finset.sum_map]
  simpa [addLeftEmbedding_apply] using h4

private theorem count_add (b b' : ℕ) (h : b ≤ b') : Nat.count Nat.Prime b' =
    Nat.count Nat.Prime b + ((Finset.Ico b b').filter Nat.Prime).card := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range,
    ← Finset.card_union_of_disjoint]
  · congr 1
    rw [← Finset.filter_union, Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) h]
  · refine Finset.disjoint_filter_filter ?_
    rw [Finset.range_eq_Ico]
    exact Finset.Ico_disjoint_Ico_consecutive 0 b b'

private theorem nth_sum (b b' st n : ℕ) (h1 : Nat.count Nat.Prime b = st)
    (h2 : Nat.count Nat.Prime b' = st + n) :
    ∑ i ∈ Finset.range n, Nat.nth Nat.Prime (st + i) =
      ∑ p ∈ (Finset.Ico b b').filter Nat.Prime, p := by
  have hi := Nat.infinite_setOfPred_prime
  refine Finset.sum_nbij (fun i => Nat.nth Nat.Prime (st + i)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hin
    rw [Finset.mem_range] at hin
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨?_, ?_⟩, Nat.prime_nth_prime _⟩
    · by_contra hc
      have h3 := Nat.count_strict_mono (Nat.prime_nth_prime (st + i)) (not_le.mp hc)
      rw [Nat.count_nth_of_infinite hi, h1] at h3
      omega
    · by_contra hc
      have h3 := Nat.count_monotone Nat.Prime (not_lt.mp hc)
      rw [Nat.count_nth_of_infinite hi, h2] at h3
      omega
  · intro i _ j _ hij
    have := Nat.nth_injective hi hij
    omega
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hp
    have h3 := Nat.count_monotone Nat.Prime hp.1.1
    have h4 := Nat.count_strict_mono hp.2 hp.1.2
    refine ⟨Nat.count Nat.Prime p - st, ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_range]; omega
    · show Nat.nth Nat.Prime (st + (Nat.count Nat.Prime p - st)) = p
      rw [show st + (Nat.count Nat.Prime p - st) = Nat.count Nat.Prime p by omega]
      exact Nat.nth_count hp.2

set_option maxRecDepth 100000 in
/-- For `n = 401, …, 800`: the end of the `n`-th block of primes, and the whole part of the square
root of a quarter of its sum (0 where that is not needed). -/
private def W : List (ℕ × ℕ) := [
  (1028617, 0), (1034249, 10181), (1040057, 0), (1045469, 0), (1051291, 0), (1057019, 0),
  (1062947, 0), (1068491, 0), (1074251, 0), (1079849, 10506), (1085459, 0), (1091273, 0),
  (1096829, 0), (1102669, 10668), (1108259, 0), (1113859, 0), (1119799, 0), (1125713, 10831),
  (1131463, 0), (1137209, 0), (1143227, 0), (1149361, 0), (1155223, 0), (1161001, 0),
  (1166597, 0), (1172573, 0), (1178537, 0), (1184243, 0), (1190159, 0), (1196219, 11325),
  (1202317, 0), (1208789, 0), (1214623, 0), (1220717, 11493), (1226801, 0), (1233097, 11578),
  (1239449, 0), (1245701, 0), (1251707, 0), (1257859, 11748), (1263943, 0), (1270051, 11832),
  (1276271, 0), (1282529, 0), (1288691, 0), (1295191, 0), (1301467, 0), (1307821, 0),
  (1314163, 0), (1320721, 0), (1326757, 0), (1333273, 0), (1339693, 0), (1346063, 0),
  (1352753, 0), (1359091, 0), (1365503, 0), (1372079, 0), (1378427, 0), (1385017, 0),
  (1391447, 0), (1397873, 12692), (1404397, 0), (1411013, 0), (1417891, 0), (1424573, 12867),
  (1431113, 0), (1437427, 12953), (1444213, 0), (1450747, 0), (1457363, 0), (1464031, 0),
  (1470971, 0), (1477639, 13217), (1484207, 0), (1490933, 0), (1497593, 0), (1504493, 13393),
  (1510933, 0), (1517837, 0), (1524773, 0), (1531997, 0), (1538837, 0), (1545917, 13661),
  (1552807, 0), (1559521, 13750), (1566577, 0), (1573643, 0), (1580653, 0), (1587959, 13930),
  (1594961, 0), (1602067, 0), (1608821, 0), (1616063, 0), (1623157, 0), (1630117, 14202),
  (1636909, 0), (1644451, 14292), (1651609, 0), (1658749, 14383), (1666111, 0), (1673107, 0),
  (1680079, 0), (1687453, 0), (1694767, 0), (1701803, 14657), (1709203, 0), (1716509, 14749),
  (1724153, 0), (1731437, 14841), (1738909, 0), (1746299, 14934), (1753181, 0), (1760981, 15025),
  (1768523, 0), (1775909, 0), (1783237, 0), (1790809, 15212), (1798241, 0), (1805677, 0),
  (1813003, 0), (1820711, 15398), (1828051, 0), (1835413, 0), (1843273, 0), (1851029, 0),
  (1858261, 0), (1865711, 15677), (1873357, 0), (1880993, 15771), (1888759, 0), (1896229, 15864),
  (1904179, 0), (1911841, 15960), (1919431, 0), (1927139, 16054), (1934869, 0), (1942547, 16148),
  (1950367, 0), (1958351, 0), (1966241, 0), (1974541, 16339), (1982291, 0), (1990243, 0),
  (1997867, 0), (2005763, 0), (2013593, 0), (2021431, 16624), (2029369, 0), (2037223, 16720),
  (2045377, 0), (2053643, 16817), (2061589, 0), (2069569, 0), (2077891, 0), (2085989, 17011),
  (2093953, 0), (2102207, 17108), (2110189, 0), (2118301, 17204), (2126639, 0), (2134921, 17302),
  (2142971, 0), (2151241, 17399), (2159041, 0), (2167579, 17495), (2175827, 0), (2184197, 0),
  (2192459, 0), (2200997, 0), (2209283, 0), (2217673, 17790), (2226313, 0), (2234513, 0),
  (2243027, 0), (2251591, 0), (2259769, 0), (2268043, 0), (2276117, 0), (2285167, 18184),
  (2293591, 0), (2301889, 18284), (2310547, 0), (2319409, 18384), (2327993, 0), (2336707, 0),
  (2345459, 0), (2354227, 0), (2362873, 0), (2371361, 18685), (2380363, 0), (2388697, 0),
  (2397523, 0), (2406199, 0), (2415019, 0), (2423711, 18986), (2432669, 0), (2441503, 0),
  (2450293, 0), (2459029, 19188), (2467903, 0), (2476913, 19289), (2485897, 0), (2494711, 19391),
  (2503537, 0), (2512463, 0), (2521643, 0), (2530153, 19594), (2539267, 0), (2548543, 19696),
  (2557553, 0), (2566561, 0), (2575453, 0), (2584061, 19899), (2593363, 0), (2602399, 0),
  (2611751, 0), (2620883, 20104), (2630107, 0), (2639207, 0), (2648137, 0), (2657129, 20309),
  (2666281, 0), (2675921, 0), (2685169, 0), (2694253, 20516), (2703611, 0), (2712659, 20619),
  (2721899, 0), (2731571, 0), (2741093, 0), (2750513, 0), (2759957, 0), (2769121, 0),
  (2778697, 0), (2788133, 21037), (2797913, 0), (2806963, 21141), (2816141, 0), (2825423, 0),
  (2834753, 0), (2844239, 0), (2853883, 0), (2863733, 21453), (2873281, 0), (2883091, 0),
  (2892823, 0), (2902477, 21666), (2912131, 0), (2921861, 21771), (2931527, 0), (2941231, 21877),
  (2951077, 0), (2961083, 0), (2970551, 0), (2980513, 0), (2990381, 0), (2999921, 22196),
  (3009779, 0), (3019769, 22302), (3029731, 0), (3039833, 0), (3049741, 0), (3059659, 22518),
  (3069841, 0), (3079357, 22625), (3089173, 0), (3099233, 0), (3109279, 0), (3118987, 22839),
  (3129221, 0), (3139393, 22946), (3149591, 0), (3159451, 0), (3169549, 0), (3179741, 0),
  (3189547, 0), (3199589, 0), (3209419, 0), (3219479, 0), (3229631, 0), (3239627, 23484),
  (3250129, 0), (3260339, 23593), (3270607, 0), (3280811, 23702), (3291109, 0), (3301861, 0),
  (3311951, 0), (3322399, 0), (3332921, 0), (3343127, 0), (3353789, 0), (3364723, 0),
  (3374909, 0), (3385267, 0), (3395701, 0), (3405979, 0), (3416431, 0), (3426937, 0),
  (3437297, 0), (3447749, 0), (3458381, 0), (3469223, 24691), (3480289, 0), (3491291, 0),
  (3502207, 0), (3512689, 24916), (3523649, 0), (3534533, 25028), (3545467, 0), (3556321, 0),
  (3567007, 0), (3577891, 0), (3588509, 0), (3599369, 0), (3609817, 0), (3620597, 0),
  (3630971, 0), (3641933, 25584), (3653557, 0), (3664421, 0), (3675229, 0), (3685999, 0),
  (3696727, 0), (3707741, 25921), (3718669, 0), (3729311, 0), (3740291, 0), (3751421, 0),
  (3762877, 0), (3774181, 26260), (3785153, 0), (3796537, 0), (3807511, 0), (3818291, 0),
  (3829391, 0), (3840671, 26600), (3851801, 0), (3862997, 26713), (3874513, 0), (3885941, 26828),
  (3896677, 0), (3908207, 26942), (3919523, 0), (3930559, 27056), (3942041, 0), (3953249, 0),
  (3964871, 0), (3976337, 0), (3988021, 0), (3999727, 0), (4011037, 0), (4022567, 0),
  (4033903, 0), (4044869, 27630), (4056589, 0), (4068131, 0), (4079477, 0), (4090997, 0),
  (4102723, 0), (4114189, 0), (4126201, 0), (4138279, 0), (4149811, 0), (4161299, 0),
  (4172881, 0), (4184563, 28325), (4196081, 0), (4207717, 0), (4219693, 0), (4231429, 28557),
  (4243361, 0), (4255061, 28674), (4266961, 0), (4279057, 0), (4291211, 0), (4303087, 28910),
  (4315057, 0), (4326991, 0), (4338923, 0), (4351027, 29145), (4363207, 0), (4374893, 29263),
  (4387039, 0), (4399363, 29381), (4411493, 0), (4423157, 29499), (4435097, 0), (4446661, 0),
  (4458697, 0), (4470793, 29732), (4482971, 0), (4494761, 0), (4506893, 0), (4519519, 29969),
  (4531847, 0), (4544411, 30089), (4556399, 0), (4568521, 0)]

private def good (n r s : ℕ) : Bool :=
  Nat.beq (n % 2) 1 || (!(Nat.beq (s % 4) 0) || (Nat.blt (r * r) (s / 4) &&
    Nat.blt (s / 4) ((r + 1) * (r + 1))))

private def run (M C : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, _ => true
  | w :: ws, n, b => Nat.blt b w.1 && Nat.ble w.1 4568521 &&
      seg M C b w.1 (fun c s => Nat.beq c n && good n w.2 s) && run M C ws (n + 1) w.1

private theorem run_spec : ∀ ws n b, run (mult 32) (cov L2) ws n b = true → 2404 < b →
    Nat.count Nat.Prime b = n * (n - 1) / 2 → ∀ m, n ≤ m → m < n + ws.length →
    ∃ r, good m r (OeisA7468.a m) = true := by
  intro ws
  induction ws with
  | nil => intro n b _ _ _ m h1 h2; simp at h2; omega
  | cons w ws ih =>
    intro n b h hb hc m h1 h2
    simp only [run, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := h
    have h7 := seg_spec b w.1 _ hb h3.le (by omega) h5
    simp only [Bool.and_eq_true, Nat.beq_eq] at h7
    have h8 := count_add b w.1 h3.le
    rw [h7.1, hc] at h8
    rcases Nat.eq_or_lt_of_le h1 with rfl | h9
    · refine ⟨w.2, ?_⟩
      have h10 : OeisA7468.a n = ∑ p ∈ (Finset.Ico b w.1).filter Nat.Prime, p :=
        nth_sum b w.1 _ n hc h8
      rw [h10]; exact h7.2
    · refine ih (n + 1) w.1 h6 (by omega) ?_ m h9 (by rw [List.length_cons] at h2; omega)
      rw [h8, Nat.add_sub_cancel]
      have h11 : (n + 1) * n = n * (n - 1) + n * 2 := by
        rcases n with _ | n
        · rfl
        · rw [Nat.add_sub_cancel]; ring
      rw [h11, Nat.add_mul_div_right _ _ (by decide)]

set_option maxRecDepth 100000 in
private theorem run_ok : frc (mult 32) (fun M => frc (cov L2) (fun C =>
    seg M C 2405 1023079 (fun c _ => Nat.beq c 79843) && run M C W 401 1023079)) = true := by decide +kernel

private theorem base_count : Nat.count Nat.Prime 2405 = 357 := by
  rw [Nat.count_eq_card_filter_range]
  rw [Finset.filter_congr (q := fun n => isp1 n = true)
    (fun n hn => (isp1_iff (Finset.mem_range.mp hn)).symm)]
  decide +kernel

theorem OMA.solution : OMA.R_OeisA7468_conjecture_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n h1 h2 h3 h4 _
  have h := run_ok
  rw [frc_eq, frc_eq, Bool.and_eq_true] at h
  have h5 := seg_spec 2405 1023079 _ (by decide) (by decide) (by decide) h.1
  rw [Nat.beq_eq] at h5
  have h6 := count_add 2405 1023079 (by decide)
  rw [h5, base_count] at h6
  obtain ⟨r, h7⟩ := run_spec W 401 1023079 h.2 (by decide) h6 n (by omega)
    (by rw [show W.length = 400 by decide +kernel]; omega)
  simp only [good, Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq] at h7
  rcases h7 with h7 | h7 | ⟨h7, h8⟩
  · omega
  · exact absurd h4 h7
  · have h9 : (OeisA7468.a n / 4).sqrt ^ 2 ≤ OeisA7468.a n / 4 := Nat.sqrt_le' _
    refine lt_of_le_of_ne h9 fun h10 => ?_
    rw [← h10, sq] at h7 h8
    have := Nat.mul_self_lt_mul_self_iff.mp h7
    have := Nat.mul_self_lt_mul_self_iff.mp h8
    omega
