import OMAReductions.R_OeisA238902_conjecture_1_R1_H2_R1

/-!
# The next case of Sun's first conjecture after 200000

The witness 740 and target counts are from @csjune (note 3482853).
We verify both counts from zero using a segmented bit sieve. The upper count
extends the very same computation that yields the lower count. Each window
uses a local bound on possible least prime divisors.
The sieve lemmas are from @Eloitor, with credit to @Dolcruz and Neal Patel.
Source: https://github.com/lefttosolve2/open-math-agents/pull/263289
The window calculation adapts @para1lel's proof submitted by @damred.
Source: https://github.com/lefttosolve2/open-math-agents/pull/272776
-/
-- uses note #3482853

namespace NextIteratedCount
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/OeisA238902.conjecture_2.R1.H1.lean (via LTS Wiki)
theorem geo_succ {q : ℕ} (hq : 2 ≤ q) (L : ℕ) :
    (q ^ (L + 1) - 1) / (q - 1) = q * ((q ^ L - 1) / (q - 1)) + 1 := by
  obtain ⟨s, hs⟩ : q - 1 ∣ q ^ L - 1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 L
  have h1 : 1 ≤ q ^ L := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
  have hpos : 0 < q - 1 := by omega
  have key : q ^ (L + 1) - 1 = (q - 1) * (q * s + 1) := by
    zify [h1, h2, (by omega : 1 ≤ q)] at hs ⊢
    rw [pow_succ]
    have hsm := congrArg (fun z : ℤ => (q : ℤ) * z) hs
    nlinarith only [hsm]
  rw [key, hs, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]

theorem stripe {d : ℕ} (hd : 0 < d) (L i : ℕ) (hi : i < d * L) :
    (((2^d)^L - 1) / (2^d - 1)).testBit i = true ↔ d ∣ i := by
  induction L generalizing i with
  | zero => simp at hi
  | succ L ih =>
    have h : 2 ≤ 2^d := (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) hd)
    rw [geo_succ h, Nat.testBit_two_pow_mul_add _ (show 1 < 2^d by omega)]
    rw [Nat.mul_succ] at hi
    split_ifs with hs
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      exact ⟨fun e => e.symm ▸ dvd_zero d, fun dv => Nat.eq_zero_of_dvd_of_lt dv hs⟩
    · rw [ih _ (by omega)]
      exact ⟨fun dv => by simpa [Nat.sub_add_cancel (by omega : d ≤ i)] using Nat.dvd_add dv (dvd_refl d),
         fun dv => Nat.dvd_sub dv (dvd_refl d)⟩

/-- Sieve the entire initial interval with one bit per integer. Each stripe begins at 2d. -/
theorem bit_sieve (N : ℕ) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d)
    {i : ℕ} (hi : i < N) :
    (ds.foldl (fun B d =>
      let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^N-1) ^^^ 3)).testBit i = true ↔ i.Prime := by
  have aux (l : List ℕ) (hl : ∀ d ∈ l, 2 ≤ d) (B : ℕ) :
      (l.foldl (fun B d =>
        let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
        B ^^^ (B &&& M)) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ l, ¬ (2*d ≤ i ∧ d ∣ i) := by
    induction l generalizing B with
    | nil => simp
    | cons d l ih =>
      have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) (hl d List.mem_cons_self)
      have bound := Nat.lt_mul_div_succ N hd
      have hm : ((((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)).testBit i = true ↔
          2*d ≤ i ∧ d ∣ i := by
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, stripe hd _ _ (by omega)]
        have dv : d ∣ 2*d := dvd_mul_left _ _
        exact ⟨fun ⟨a,b⟩ => ⟨a, by simpa [Nat.sub_add_cancel a] using Nat.dvd_add b dv⟩,
          fun ⟨a,b⟩ => ⟨a, Nat.dvd_sub b dv⟩⟩
      rw [List.foldl_cons, ih (fun e he => hl e (List.mem_cons_of_mem d he)),
        List.forall_mem_cons, ← hm, Nat.testBit_xor, Nat.testBit_land]
      cases B.testBit i <;> simp
      grind
  rw [aux ds hds]
  have hinit : ((2^N-1) ^^^ 3).testBit i = true ↔ 2 ≤ i := by
    rw [show (3:ℕ) = 2^2-1 by decide, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_xor, Bool.not_eq_true',
      decide_eq_false_iff_not]
    omega
  rw [hinit]
  constructor
  · rintro ⟨h2, hn⟩
    by_contra hc
    have hp := Nat.minFac_prime (show i ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < i by omega) hc
    rw [sq] at hs
    exact hn _ (hall _ hp (hs.trans_lt hi))
      ⟨(Nat.mul_le_mul_right _ hp.two_le).trans hs, Nat.minFac_dvd i⟩
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h, dv⟩
    have := hds d hd
    rcases hp.eq_one_or_self_of_dvd d dv with e | e <;> omega


/-- Count a column of bits. Base 65536 is one modulo 65535, and the column
    is short enough that reduction modulo 65535 loses no information. -/
theorem column (L : ℕ) (hl : L < 65535) (x : ℕ) :
    (x &&& (((2^16)^L - 1) / (2^16 - 1))) % 65535 =
      Nat.count (fun i => x.testBit (16*i) = true) L := by
  induction L generalizing x with
  | zero => simp
  | succ L ih =>
    have step : x &&& (((2^16)^(L+1) - 1) / (2^16 - 1)) =
        2^16 * ((x / 2^16) &&& (((2^16)^L - 1) / (2^16 - 1))) + x%2 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [geo_succ (by decide : 2 ≤ (2:ℕ)^16), Nat.testBit_land,
        Nat.testBit_two_pow_mul_add _ (by decide : 1 < 2^16),
        Nat.testBit_two_pow_mul_add _ (show x%2 < 2^16 by omega)]
      split_ifs with h
      · by_cases hi : i = 0
        · subst i
          simp [Nat.testBit_zero]
        · have hz : Nat.testBit 1 i = false := Bool.eq_false_iff.mpr
            (fun ht => hi (Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht))
          rw [hz, Bool.and_false]
          rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp [e, hz]
      · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]
    rw [step, Nat.count_succ']
    simp only [Nat.mul_succ, Nat.add_comm (16 * _ : ℕ) 16]
    have h := ih (by omega) (x / 2^16)
    simp only [Nat.testBit_div_two_pow, Nat.add_comm (16 * _ : ℕ) 16] at h
    have hc := Nat.count_le (n := L) (fun i => x.testBit (16 + 16*i) = true)
    simp only [Nat.mul_zero, Nat.testBit_zero, decide_eq_true_iff]
    rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp only [e, ↓reduceIte, zero_ne_one] <;> omega

theorem columns (x L : ℕ) (hl : L < 65535) :
    (((List.range 16).map (fun r => ((x >>> r) &&& (((2^16)^L - 1) / (2^16 - 1))) % 65535))).sum =
      Nat.count (fun i => x.testBit i = true) (16*L) := by
  simp only [column L hl, Nat.testBit_shiftRight]
  have aux (n : ℕ) :
      ((List.range n).map (fun r => Nat.count (fun i => x.testBit (r + 16*i) = true) L)).sum =
        ∑ r ∈ range n, Nat.count (fun i => x.testBit (r + 16*i) = true) L := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
  rw [aux]
  clear aux hl
  induction L with
  | zero => simp
  | succ L ih =>
    simp only [Nat.count_succ (fun i => x.testBit (_ + 16*i) = true) L, sum_add_distrib, ih]
    rw [Nat.mul_succ, Nat.count_add, Nat.count_eq_card_filter_range _ 16, sum_boole, Nat.cast_id]
    congr 2
    exact filter_congr fun i _ => by rw [Nat.add_comm i]


theorem count_bits {lo N B : ℕ} (hb : ∀ i < N, B.testBit i = true ↔ Nat.Prime (lo+i))
    (a b : ℕ) (ha : lo ≤ a) (hab : a ≤ b) (hN : b ≤ lo+N) (hlen : (b-a)/16+1 < 65535) :
    let x := (B >>> (a-lo)) % 2^(b-a)
    let L := (b-a)/16+1
    let mask := ((2^16)^L - 1) / (2^16 - 1)
    Nat.count Nat.Prime b = Nat.count Nat.Prime a +
      ((List.range 16).map (fun r => ((x >>> r) &&& mask) % 65535)).sum := by
  intro x L mask
  unfold mask
  rw [columns x L hlen]
  conv_lhs => rw [← Nat.add_sub_of_le hab, Nat.count_add]
  congr 1
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  ext i
  simp only [mem_filter, mem_range, x, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Bool.and_eq_true, decide_eq_true_iff]
  unfold L
  by_cases hi : i < b - a
  · rw [hb _ (by omega), show lo + (a-lo+i) = a+i by omega]
    simp [hi, show i < 16 * ((b-a)/16+1) by omega]
  · simp [hi]

theorem prime_mask {N D : ℕ} (hN : N ≤ D*D) (hD : D ≤ 65536) :
    let S := (List.range' 2 254).foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(D/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^D-1) ^^^ 3)
    let ds := (List.range D).filter (fun p => S.testBit p)
    let B := ds.foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^N-1) ^^^ 3)
    ∀ i < N, B.testBit i = true ↔ Nat.Prime (0+i) := by
  intro S ds B
  have sm : ∀ i < D, S.testBit i = true ↔ Nat.Prime i := by
    refine fun i hi => bit_sieve D (List.range' 2 254) ?_ ?_ hi
    · intro p hp h
      have := hp.two_le
      have h' : p < 256 := by nlinarith
      exact List.mem_range'.mpr ⟨p-2, by omega, by omega⟩
    · intro p h
      obtain ⟨i, _, rfl⟩ := List.mem_range'.mp h
      omega
  simp only [Nat.zero_add]
  refine fun i hi => bit_sieve N ds ?_ ?_ hi
  · intro p hp h
    have e : p < D := by nlinarith
    exact List.mem_filter.mpr ⟨List.mem_range.mpr e, (sm p e).mpr hp⟩
  · intro p h
    obtain ⟨hh, ht⟩ := List.mem_filter.mp h
    exact ((sm p (List.mem_range.mp hh)).mp ht).two_le


/-- Away from zero, include the preceding multiple and then shift the mask
    back by the remainder. For d < lo, every multiple here is composite. -/
theorem later_sieve {lo S : ℕ} (hlo : 2 ≤ lo) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < lo+S → p ∈ ds)
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d < lo) {i : ℕ} (hi : i < S) :
    (ds.foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(S/d+2) - 1) / (2^d - 1)) >>> (lo%d)
      B ^^^ (B &&& M)) (2^S-1)).testBit i = true ↔ Nat.Prime (lo+i) := by
  have aux (l : List ℕ) (hl : ∀ d ∈ l, 2 ≤ d ∧ d < lo) (B : ℕ) :
      (l.foldl (fun (B d : ℕ) =>
        let M := (((2^d)^(S/d+2) - 1) / (2^d - 1)) >>> (lo%d)
        B ^^^ (B &&& M)) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ l, ¬ d ∣ lo+i := by
    induction l generalizing B with
    | nil => simp
    | cons d l ih =>
      have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) (hl d List.mem_cons_self).1
      have bound := Nat.lt_mul_div_succ S hd
      have hm : ((((2^d)^(S/d+2) - 1) / (2^d - 1)) >>> (lo%d)).testBit i = true ↔
          d ∣ lo+i := by
        have h : lo%d+i < d*(S/d+2) := by
          rw [Nat.mul_succ]
          have := Nat.mod_lt lo hd
          omega
        rw [Nat.testBit_shiftRight, stripe hd _ _ h]
        have e : lo+i = lo%d+i+d*(lo/d) := by have := Nat.mod_add_div lo d; omega
        rw [e, Nat.dvd_add_left (dvd_mul_right d (lo/d))]
      rw [List.foldl_cons, ih (fun e he => hl e (List.mem_cons_of_mem d he)),
        List.forall_mem_cons, ← hm, Nat.testBit_xor, Nat.testBit_land]
      cases B.testBit i <;> simp
  rw [aux ds hds, Nat.testBit_two_pow_sub_one, decide_eq_true hi, eq_self, true_and]
  constructor
  · intro hn
    by_contra hc
    have hp := Nat.minFac_prime (show lo+i ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < lo+i by omega) hc
    rw [sq] at hs
    exact hn _ (hall _ hp (hs.trans_lt (by omega))) (Nat.minFac_dvd _)
  · intro hp d hd dv
    have := hds d hd
    rcases hp.eq_one_or_self_of_dvd d dv with e | e <;> omega


theorem later_mask {lo S D : ℕ} (hlo : D ≤ lo) (h2 : 2 ≤ lo) (hN : lo+S ≤ D*D) (hD : D ≤ 65536) :
    let small := (List.range' 2 254).foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(D/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^D-1) ^^^ 3)
    let ds := (List.range D).filter (fun p => small.testBit p)
    let B := ds.foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(S/d+2) - 1) / (2^d - 1)) >>> (lo%d)
      B ^^^ (B &&& M)) (2^S-1)
    ∀ i < S, B.testBit i = true ↔ Nat.Prime (lo+i) := by
  intro small ds B
  have sm : ∀ i < D, small.testBit i = true ↔ Nat.Prime i := by
    refine fun i hi => bit_sieve D (List.range' 2 254) ?_ ?_ hi
    · intro p hp h
      have := hp.two_le
      have h' : p < 256 := by nlinarith
      exact List.mem_range'.mpr ⟨p-2, by omega, by omega⟩
    · intro p h
      obtain ⟨i, _, rfl⟩ := List.mem_range'.mp h
      omega
  refine fun i hi => later_sieve h2 ds ?_ ?_ hi
  · intro p hp h
    have e : p < D := by nlinarith
    exact List.mem_filter.mpr ⟨List.mem_range.mpr e, (sm p e).mpr hp⟩
  · intro p h
    obtain ⟨hh, ht⟩ := List.mem_filter.mp h
    exact ⟨((sm p (List.mem_range.mp hh)).mp ht).two_le, (List.mem_range.mp hh).trans_le hlo⟩

theorem witness {n k j : ℕ} (hk : 1 ≤ k) (hle : k ≤ n)
    (h : Nat.primeCounting (Nat.primeCounting (k*n)) = j*j) : 0 < OeisA238902.a n := by
  apply Finset.card_pos.mpr
  refine ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨hk, hle⟩, ?_⟩⟩
  dsimp only
  rw [h, Nat.sqrt_eq, sq]

-- Count bits in one window [a,b). The 16 columns each contain fewer than
-- 65535 bits, so their sums are determined by reduction modulo 65535.
private def window (D a b : ℕ) : ℕ :=
  let small := (List.range' 2 254).foldl (fun (B d : ℕ) =>
    let M := (((2^d)^(D/d+1) - 1) / (2^d - 1)) <<< (2*d)
    B ^^^ (B &&& M)) ((2^D-1) ^^^ 3)
  let ds := (List.range D).filter (fun p => small.testBit p)
  let S := b-a
  let B := ds.foldl (fun (B d : ℕ) =>
    let M := (((2^d)^(S/d+2) - 1) / (2^d - 1)) >>> (a%d)
    B ^^^ (B &&& M)) (2^S-1)
  let x := B % 2^S
  let mask := ((2^16)^(S/16+1) - 1) / (2^16 - 1)
  ((List.range 16).map (fun r => ((x >>> r) &&& mask) % 65535)).sum

private theorem window_eq {D a b : ℕ} (hd : D ≤ 65536) (hD : D ≤ a) (ha : 2 ≤ a)
    (hab : a ≤ b) (hb : b ≤ D*D) (hlen : b ≤ a+1000000) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a + window D a b := by
  have bits := later_mask (S := b-a) hD ha (by omega) hd
  have h := count_bits bits a b le_rfl hab (by omega) (by omega)
  simp only [Nat.sub_self, Nat.shiftRight_zero] at h
  exact h

-- Give the kernel a separate closed calculation for each window. This
-- keeps the intermediate masks local even across the gap of 19 million.
private def advance (D a b x y : ℕ) : Bool :=
  decide (D ≤ 65536 ∧ D ≤ a+1 ∧ 2 ≤ a+1 ∧ a ≤ b ∧ b+1 ≤ D*D ∧ b ≤ a+1000000 ∧
    y = x + window D (a+1) (b+1))


private theorem link {D a b x y : ℕ} (hx : Nat.primeCounting a = x)
    (h : advance D a b x y = true) : Nat.primeCounting b = y := by
  obtain ⟨hd,hD,ha,hab,hb,hlen,hy⟩ := of_decide_eq_true h
  change Nat.count Nat.Prime (a+1) = x at hx
  change Nat.count Nat.Prime (b+1) = y
  rw [window_eq hd hD ha (by omega) hb (by omega), hx, ← hy]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem start : Nat.primeCounting 100000 = 9592 := by
  have bits := prime_mask (N := 100001) (D := 317) (by decide) (by decide)
  have h := count_bits bits 0 100001 (by decide) (by decide) (by decide) (by decide)
  change Nat.count Nat.Prime 100001 = 9592
  rw [h]
  decide +kernel


-- A single proof keeps the segmented calculations sequential.
set_option maxRecDepth 65536 in
set_option maxHeartbeats 128000000 in
private theorem counts :
    Nat.primeCounting 148000740 = 8338249 ∧ Nat.primeCounting 8338249 = 561001 := by
  have h := start
  have h := link (D := 1001) (b := 1000000) (y := 78498) h (by decide +kernel)
  have h := link (D := 1415) (b := 2000000) (y := 148933) h (by decide +kernel)
  have h := link (D := 1733) (b := 3000000) (y := 216816) h (by decide +kernel)
  have h := link (D := 2001) (b := 4000000) (y := 283146) h (by decide +kernel)
  have h := link (D := 2237) (b := 5000000) (y := 348513) h (by decide +kernel)
  have h := link (D := 2450) (b := 6000000) (y := 412849) h (by decide +kernel)
  have h := link (D := 2646) (b := 7000000) (y := 476648) h (by decide +kernel)
  have h := link (D := 2829) (b := 8000000) (y := 539777) h (by decide +kernel)
  have h := link (D := 2888) (b := 8338249) (y := 561001) h (by decide +kernel)
  have hl := h
  have h := link (D := 3001) (b := 9000000) (y := 602489) h (by decide +kernel)
  have h := link (D := 3163) (b := 10000000) (y := 664579) h (by decide +kernel)
  have h := link (D := 3317) (b := 11000000) (y := 726517) h (by decide +kernel)
  have h := link (D := 3465) (b := 12000000) (y := 788060) h (by decide +kernel)
  have h := link (D := 3606) (b := 13000000) (y := 849252) h (by decide +kernel)
  have h := link (D := 3742) (b := 14000000) (y := 910077) h (by decide +kernel)
  have h := link (D := 3873) (b := 15000000) (y := 970704) h (by decide +kernel)
  have h := link (D := 4001) (b := 16000000) (y := 1031130) h (by decide +kernel)
  have h := link (D := 4124) (b := 17000000) (y := 1091314) h (by decide +kernel)
  have h := link (D := 4243) (b := 18000000) (y := 1151367) h (by decide +kernel)
  have h := link (D := 4359) (b := 19000000) (y := 1211050) h (by decide +kernel)
  have h := link (D := 4473) (b := 20000000) (y := 1270607) h (by decide +kernel)
  have h := link (D := 4583) (b := 21000000) (y := 1329943) h (by decide +kernel)
  have h := link (D := 4691) (b := 22000000) (y := 1389261) h (by decide +kernel)
  have h := link (D := 4796) (b := 23000000) (y := 1448221) h (by decide +kernel)
  have h := link (D := 4899) (b := 24000000) (y := 1507122) h (by decide +kernel)
  have h := link (D := 5001) (b := 25000000) (y := 1565927) h (by decide +kernel)
  have h := link (D := 5100) (b := 26000000) (y := 1624527) h (by decide +kernel)
  have h := link (D := 5197) (b := 27000000) (y := 1683065) h (by decide +kernel)
  have h := link (D := 5292) (b := 28000000) (y := 1741430) h (by decide +kernel)
  have h := link (D := 5386) (b := 29000000) (y := 1799676) h (by decide +kernel)
  have h := link (D := 5478) (b := 30000000) (y := 1857859) h (by decide +kernel)
  have h := link (D := 5568) (b := 31000000) (y := 1915979) h (by decide +kernel)
  have h := link (D := 5657) (b := 32000000) (y := 1973815) h (by decide +kernel)
  have h := link (D := 5745) (b := 33000000) (y := 2031667) h (by decide +kernel)
  have h := link (D := 5831) (b := 34000000) (y := 2089379) h (by decide +kernel)
  have h := link (D := 5917) (b := 35000000) (y := 2146775) h (by decide +kernel)
  have h := link (D := 6001) (b := 36000000) (y := 2204262) h (by decide +kernel)
  have h := link (D := 6083) (b := 37000000) (y := 2261623) h (by decide +kernel)
  have h := link (D := 6165) (b := 38000000) (y := 2318966) h (by decide +kernel)
  have h := link (D := 6245) (b := 39000000) (y := 2376402) h (by decide +kernel)
  have h := link (D := 6325) (b := 40000000) (y := 2433654) h (by decide +kernel)
  have h := link (D := 6404) (b := 41000000) (y := 2490756) h (by decide +kernel)
  have h := link (D := 6481) (b := 42000000) (y := 2547620) h (by decide +kernel)
  have h := link (D := 6558) (b := 43000000) (y := 2604535) h (by decide +kernel)
  have h := link (D := 6634) (b := 44000000) (y := 2661384) h (by decide +kernel)
  have h := link (D := 6709) (b := 45000000) (y := 2718160) h (by decide +kernel)
  have h := link (D := 6783) (b := 46000000) (y := 2775053) h (by decide +kernel)
  have h := link (D := 6856) (b := 47000000) (y := 2831693) h (by decide +kernel)
  have h := link (D := 6929) (b := 48000000) (y := 2888144) h (by decide +kernel)
  have h := link (D := 7001) (b := 49000000) (y := 2944531) h (by decide +kernel)
  have h := link (D := 7072) (b := 50000000) (y := 3001134) h (by decide +kernel)
  have h := link (D := 7142) (b := 51000000) (y := 3057494) h (by decide +kernel)
  have h := link (D := 7212) (b := 52000000) (y := 3113843) h (by decide +kernel)
  have h := link (D := 7281) (b := 53000000) (y := 3170052) h (by decide +kernel)
  have h := link (D := 7349) (b := 54000000) (y := 3226203) h (by decide +kernel)
  have h := link (D := 7417) (b := 55000000) (y := 3282200) h (by decide +kernel)
  have h := link (D := 7484) (b := 56000000) (y := 3338330) h (by decide +kernel)
  have h := link (D := 7550) (b := 57000000) (y := 3394435) h (by decide +kernel)
  have h := link (D := 7616) (b := 58000000) (y := 3450336) h (by decide +kernel)
  have h := link (D := 7682) (b := 59000000) (y := 3506314) h (by decide +kernel)
  have h := link (D := 7746) (b := 60000000) (y := 3562115) h (by decide +kernel)
  have h := link (D := 7811) (b := 61000000) (y := 3618045) h (by decide +kernel)
  have h := link (D := 7875) (b := 62000000) (y := 3673600) h (by decide +kernel)
  have h := link (D := 7938) (b := 63000000) (y := 3729306) h (by decide +kernel)
  have h := link (D := 8001) (b := 64000000) (y := 3785086) h (by decide +kernel)
  have h := link (D := 8063) (b := 65000000) (y := 3840554) h (by decide +kernel)
  have h := link (D := 8125) (b := 66000000) (y := 3896123) h (by decide +kernel)
  have h := link (D := 8186) (b := 67000000) (y := 3951767) h (by decide +kernel)
  have h := link (D := 8247) (b := 68000000) (y := 4007342) h (by decide +kernel)
  have h := link (D := 8307) (b := 69000000) (y := 4062674) h (by decide +kernel)
  have h := link (D := 8367) (b := 70000000) (y := 4118064) h (by decide +kernel)
  have h := link (D := 8427) (b := 71000000) (y := 4173373) h (by decide +kernel)
  have h := link (D := 8486) (b := 72000000) (y := 4228658) h (by decide +kernel)
  have h := link (D := 8545) (b := 73000000) (y := 4284089) h (by decide +kernel)
  have h := link (D := 8603) (b := 74000000) (y := 4339254) h (by decide +kernel)
  have h := link (D := 8661) (b := 75000000) (y := 4394304) h (by decide +kernel)
  have h := link (D := 8718) (b := 76000000) (y := 4449611) h (by decide +kernel)
  have h := link (D := 8775) (b := 77000000) (y := 4504535) h (by decide +kernel)
  have h := link (D := 8832) (b := 78000000) (y := 4559544) h (by decide +kernel)
  have h := link (D := 8889) (b := 79000000) (y := 4614444) h (by decide +kernel)
  have h := link (D := 8945) (b := 80000000) (y := 4669382) h (by decide +kernel)
  have h := link (D := 9001) (b := 81000000) (y := 4724409) h (by decide +kernel)
  have h := link (D := 9056) (b := 82000000) (y := 4779430) h (by decide +kernel)
  have h := link (D := 9111) (b := 83000000) (y := 4834317) h (by decide +kernel)
  have h := link (D := 9166) (b := 84000000) (y := 4889139) h (by decide +kernel)
  have h := link (D := 9220) (b := 85000000) (y := 4943731) h (by decide +kernel)
  have h := link (D := 9274) (b := 86000000) (y := 4998470) h (by decide +kernel)
  have h := link (D := 9328) (b := 87000000) (y := 5053180) h (by decide +kernel)
  have h := link (D := 9381) (b := 88000000) (y := 5107832) h (by decide +kernel)
  have h := link (D := 9434) (b := 89000000) (y := 5162565) h (by decide +kernel)
  have h := link (D := 9487) (b := 90000000) (y := 5216954) h (by decide +kernel)
  have h := link (D := 9540) (b := 91000000) (y := 5271659) h (by decide +kernel)
  have h := link (D := 9592) (b := 92000000) (y := 5326237) h (by decide +kernel)
  have h := link (D := 9644) (b := 93000000) (y := 5380681) h (by decide +kernel)
  have h := link (D := 9696) (b := 94000000) (y := 5435104) h (by decide +kernel)
  have h := link (D := 9747) (b := 95000000) (y := 5489749) h (by decide +kernel)
  have h := link (D := 9798) (b := 96000000) (y := 5544201) h (by decide +kernel)
  have h := link (D := 9849) (b := 97000000) (y := 5598565) h (by decide +kernel)
  have h := link (D := 9900) (b := 98000000) (y := 5652996) h (by decide +kernel)
  have h := link (D := 9950) (b := 99000000) (y := 5707123) h (by decide +kernel)
  have h := link (D := 10001) (b := 100000000) (y := 5761455) h (by decide +kernel)
  have h := link (D := 10050) (b := 101000000) (y := 5815663) h (by decide +kernel)
  have h := link (D := 10100) (b := 102000000) (y := 5869979) h (by decide +kernel)
  have h := link (D := 10149) (b := 103000000) (y := 5924283) h (by decide +kernel)
  have h := link (D := 10199) (b := 104000000) (y := 5978489) h (by decide +kernel)
  have h := link (D := 10247) (b := 105000000) (y := 6032696) h (by decide +kernel)
  have h := link (D := 10296) (b := 106000000) (y := 6086767) h (by decide +kernel)
  have h := link (D := 10345) (b := 107000000) (y := 6140828) h (by decide +kernel)
  have h := link (D := 10393) (b := 108000000) (y := 6194963) h (by decide +kernel)
  have h := link (D := 10441) (b := 109000000) (y := 6249178) h (by decide +kernel)
  have h := link (D := 10489) (b := 110000000) (y := 6303309) h (by decide +kernel)
  have h := link (D := 10536) (b := 111000000) (y := 6357241) h (by decide +kernel)
  have h := link (D := 10584) (b := 112000000) (y := 6411057) h (by decide +kernel)
  have h := link (D := 10631) (b := 113000000) (y := 6465061) h (by decide +kernel)
  have h := link (D := 10678) (b := 114000000) (y := 6518853) h (by decide +kernel)
  have h := link (D := 10724) (b := 115000000) (y := 6572650) h (by decide +kernel)
  have h := link (D := 10771) (b := 116000000) (y := 6626563) h (by decide +kernel)
  have h := link (D := 10817) (b := 117000000) (y := 6680446) h (by decide +kernel)
  have h := link (D := 10863) (b := 118000000) (y := 6734218) h (by decide +kernel)
  have h := link (D := 10909) (b := 119000000) (y := 6787896) h (by decide +kernel)
  have h := link (D := 10955) (b := 120000000) (y := 6841648) h (by decide +kernel)
  have h := link (D := 11001) (b := 121000000) (y := 6895267) h (by decide +kernel)
  have h := link (D := 11046) (b := 122000000) (y := 6949036) h (by decide +kernel)
  have h := link (D := 11091) (b := 123000000) (y := 7002672) h (by decide +kernel)
  have h := link (D := 11136) (b := 124000000) (y := 7056480) h (by decide +kernel)
  have h := link (D := 11181) (b := 125000000) (y := 7110142) h (by decide +kernel)
  have h := link (D := 11225) (b := 126000000) (y := 7163814) h (by decide +kernel)
  have h := link (D := 11270) (b := 127000000) (y := 7217427) h (by decide +kernel)
  have h := link (D := 11314) (b := 128000000) (y := 7271035) h (by decide +kernel)
  have h := link (D := 11358) (b := 129000000) (y := 7324733) h (by decide +kernel)
  have h := link (D := 11402) (b := 130000000) (y := 7378187) h (by decide +kernel)
  have h := link (D := 11446) (b := 131000000) (y := 7431705) h (by decide +kernel)
  have h := link (D := 11490) (b := 132000000) (y := 7485189) h (by decide +kernel)
  have h := link (D := 11533) (b := 133000000) (y := 7538552) h (by decide +kernel)
  have h := link (D := 11576) (b := 134000000) (y := 7591934) h (by decide +kernel)
  have h := link (D := 11619) (b := 135000000) (y := 7645461) h (by decide +kernel)
  have h := link (D := 11662) (b := 136000000) (y := 7698729) h (by decide +kernel)
  have h := link (D := 11705) (b := 137000000) (y := 7752208) h (by decide +kernel)
  have h := link (D := 11748) (b := 138000000) (y := 7805490) h (by decide +kernel)
  have h := link (D := 11790) (b := 139000000) (y := 7858828) h (by decide +kernel)
  have h := link (D := 11833) (b := 140000000) (y := 7912199) h (by decide +kernel)
  have h := link (D := 11875) (b := 141000000) (y := 7965300) h (by decide +kernel)
  have h := link (D := 11917) (b := 142000000) (y := 8018617) h (by decide +kernel)
  have h := link (D := 11959) (b := 143000000) (y := 8072049) h (by decide +kernel)
  have h := link (D := 12001) (b := 144000000) (y := 8125404) h (by decide +kernel)
  have h := link (D := 12042) (b := 145000000) (y := 8178593) h (by decide +kernel)
  have h := link (D := 12084) (b := 146000000) (y := 8231786) h (by decide +kernel)
  have h := link (D := 12125) (b := 147000000) (y := 8285087) h (by decide +kernel)
  have h := link (D := 12166) (b := 148000000) (y := 8338205) h (by decide +kernel)
  have h := link (D := 12166) (b := 148000740) (y := 8338249) h (by decide +kernel)
  exact ⟨h, hl⟩

end NextIteratedCount

open NextIteratedCount in
theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R1_H2_R1.H1 := by
  intro n _ he
  subst n
  refine witness (k := 740) (j := 749) (by decide) (by decide) ?_
  change Nat.primeCounting (Nat.primeCounting 148000740) = 561001
  rw [counts.1, counts.2]
