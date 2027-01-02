import OMAReductions.R_oeis_a237656_R1_H2_R1_H2_R1
import Mathlib

/-!
# Complete residue systems from prime counts at squares

All moduli in [201,400] are handled with a table of π(i²) for 0 ≤ i ≤ 4689.
Each modulus group has its own cutoff, justified using the same table.
I computed the counts and coverage independently and compared with A237656.
Source: https://github.com/lefttosolve2/open-math-agents/pull/263289
Credit for the sieve and count lemmas to @Eloitor, @Dolcruz and Neal Patel.
Source: https://github.com/lefttosolve2/open-math-agents/pull/357777
The strict cutoff and mask approach follows @mattdax and @Qwer2077.
Source: https://github.com/lefttosolve2/open-math-agents/pull/368789
The balanced range checker is from @justinehler.
-/
namespace SquareCountResidues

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

/-- Endpoints are stored as exclusive bounds, so counting below x+1 gives π(x). -/
theorem table_sound {lo N B : ℕ} (hb : ∀ i < N, B.testBit i = true ↔ Nat.Prime (lo+i))
    {p c : ℕ → ℕ} {t : ℕ} (m : ℕ) (prev : ∀ i ≤ t, Nat.count Nat.Prime (p i) = c i)
    (ok : (List.range m).all (fun r =>
      let i := t+r
      let a := p i
      let b := p (i+1)
      let x := (B >>> (a-lo)) % 2^(b-a)
      let L := (b-a)/16+1
      let mask := ((2^16)^L - 1) / (2^16 - 1)
      decide (lo ≤ a ∧ a ≤ b ∧ b ≤ lo+N ∧ L < 65535 ∧ c (i+1) = c i +
        ((List.range 16).map (fun r => ((x >>> r) &&& mask) % 65535)).sum)) = true) :
    ∀ i ≤ t+m, Nat.count Nat.Prime (p i) = c i := by
  intro i hi
  induction i with
  | zero => exact prev 0 (Nat.zero_le _)
  | succ i ih =>
    by_cases h : i < t
    · exact prev _ h
    have e := List.all_eq_true.mp ok (i-t) (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_iff, Nat.add_sub_of_le (by omega : t ≤ i)] at e
    rw [count_bits hb _ _ e.1 e.2.1 e.2.2.1 e.2.2.2.1, ih (by omega)]
    exact e.2.2.2.2.symm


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

private lemma count_le_of_le {a b : ℕ} (h : a ≤ b) : Nat.count Nat.Prime a ≤ Nat.count Nat.Prime b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [Nat.count_succ]; omega

private lemma lt_nth_prime_of_pc_lt {n k : ℕ} (hn : 0 < n) (hpc : Nat.primeCounting k < n) :
    k < Nat.nth Nat.Prime (n - 1) := by
  by_contra hle
  have hle' : Nat.nth Nat.Prime (n - 1) ≤ k := by omega
  have hcn : Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1) + 1) = n := by
    rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
    omega
  have hmono : Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1) + 1) ≤ Nat.count Nat.Prime (k + 1) :=
    count_le_of_le (by omega)
  rw [hcn] at hmono
  change n ≤ Nat.primeCounting k at hmono
  omega


private def pos (i : ℕ) : ℕ := i ^ 2 + 1
private def amount (i : ℕ) : ℕ :=
  (0x2a5f6f52d90a95b654a542a4e5b524eda9150d481cea3c7351c09a8cf9545f06a2b3b51365a88a2d43c56a19d750acda8446d419a2a08a35022aa7ffed3f7229f7274f983a7ba853d47a9e5f14f0cda775353b1ca9d4814e825a72f4538f229c3334df87a6eb5536cea9b24f4d6e1a6a62534a5a9a0c14ce47a660c5327f698fa54c5aaa61c7d305ce97ee14bd4ba5d9752e3e696da74b493a593052c0ba95c1b4abf9a54e5d29ed694b2f4a365a509e527c42939ed49adfa4c54d25a52928fd49254a481c52384e917bf489a5a43bb521502906514810ca3f75d1f36e8f58d478a7a3b3ed1d1b68e46b4701aa370ed1afde8d39d467bea32c1518dbe8c28545f3da2e92516c468b1d3456bca2a515149ea8a0d144e3aa26055127c288f9544592a21bdd1059a87e8343d32a1d8cd0e3de86da1434c2a1955d0c24285ccf42c48a150ad0a02e84ba3423bea10d6d07e8683b1941b73a0ca3d05cd682a494130aa086fd03b3a8197740a95a043ed0195a80853402039ffe64ff6527f70f3f95d9fbb1cfd54a7e6313f1059f77e4fb3927d5613e8a29f33dcf917a7c4833e0219ef0e4f70327b3a73d7b89ead04f4dfa7a2f73cf569e6a14f2c82792153c7079e2754f0b8e781b53bec29de564eea52770fd3b6539da1b4ec84e760173ae0b9d5f4cea70e74f653a5ad9d1c44e85fe73ec539d509cd9f4e645672e0f394f99c982ce439a71dc538cc89c54fce21ea70ccf384429c124ce00c26fc5137c259bd044ddfaa6ebbd373bc9b8d1cdbe7e6db0d36b6e9b4a1cd9cba6ca393630e9b079cd7b626b98135ac09ac4b4d5a1e6a8e5352609a81e4d38726980734a169a3f8cd1796687b5341c899fd5ccf64a6771d3397299bb7ccd54a666753310c99784ccb3c6655b9328cb99354cc9256645213208d98f38cc715e634713182f98b154c502a623fb31001986fbcc2f8e61381307c0982cfcc0e0a602f32ff8897ebb4bedf25f2f32f77197ab3cbcd9a5e2ab2ef499769c4bad365d25d2e72597293cb8c6e5c2032dee596e74cb6b265b1532d6b196a4d4b49da5a0eb2ce639661fcb29125907d2c637962104b084657fdf2bdde95df14ae75256fa92b5c3959d9cac6a655f3b2ad93955c5caa68a54f0d2a579951b84a85b653edf29d5a94da5ca64ea52e832951f94991ca44aa51e5328d10945824a242a50e1b285029417d4a03624fdd127cd493d6dc9e36e4ed71274b69396249c2e24dd5f26ca793546c9a1c64ccd32646893136c981be4bcfd25c8292d364961aa4ac992544e929244940c249c7b24c3c925274920ea48c932443c9211749008647c4723c0391cf548dfde46bc9233f2918f348c03245c2b22c0991500c89f8244bbb223d8910e5487f1243b7f21bbf90cd7485eaa42b2d2139e908c8483e5e41b2720b82904c5c81e2a40b2b20396900ccc7fea63fb871fbb88fce2c7dece3eb4f1f3c38f8dcc7beba3db3f1ebab8f4d3c79ec23cb551e3cd8f0e8c77f523bbbb1dbd38ece6c75ee23ab7d1d3be8e8d7c73efa39b511cbaa8e4d9c71e4238b0b1c3788e0bd46fdfe37afb1bb9d8dccfc6de8636b591b3c08d8dbc6bef635b7d1abc98d4e8469f0a34b6d1a3dc8d0efc6800e33be919bfd8cd0846604e32c471942b8c9204640fe31c9318c3f8c51fc620c230c531841e8c102c6004a2fc1317c1c8bd18c5e0ba2ec751744a8b926c5c0be2dc8516c4d8b53145a1c62ccf51648a8b1474582762bd0515c788ad404562322ad3d154b98a965c5434e29da514cf38a57b4523ce28de3145048a18445048e27e8d13d5689da644e53226eab1355d899bec4c61e25f1312d95895c444a69224f431259e891d84486da23f9d11de888de9c4674a22fb7115ca889e344477e21feb10df4885ffc4284e210511061e8820844086e200510fe2b87e2143e9661f0d90f66b87a45c3ca0e1e0dd0ee7d8763fc3a9f61d1070e68f87251c38a9e1c18f0deda86e6c436b7e1b1c30d70386a8cc34c921a2870cf5b866bd432e52193590c7c2862eac30fa2183df0c00285f0dc2f07e174730b84485b25c2d11e164df0b0868574fc2b28e155610a8b685362c29322145cd0a0e984f7dc27426135f1098f984b85c25466126630914b847a742356e116f108999843d04216aa10795081e783ffb41f86a0f86107a2e83c2841d9620e8b50726f8383dc1ba560d93706abe83464419b3a0c9bf062f383082417cbe0ba7b05b5382cb4c15df20ab2d053a0828d7413eea09bdf04bf682502c1205208c3d044248211dc1016607ce103c8f81d5fc0e32a06df50350e8199640c51205eab02d59815b740a60e04f1d025b3811ed4087de0401d01e0a80e0f406906030ab0166e80a42404a6e0216100edd80676402c56012690075e802c7c00eaa0037afffcd7fef13ff031ff43aff82f7fb25bfd1b9fe4eeff0987f75bbfb31dfd59efe8e47f37ebf9479fc684fe1637efc6bf76edfb788fd9e87ebfd3f5859fa87cfd2547e83ebf3a95f9960fcab47e46d3f1c41f8a5efc35f7e0b7befe11f7b56fbbda7dcf83ee025f6c5cfb44b7d92e3ec1f1f5d50facd67d5763ea3d9f4e30fa53e7d1acbe863df3f60f9dc07cdf13e67ddf2feef96117ca153e4905f20c8f8e897c6533e2b31f1206f871c7c2a6be0da1f0314f7fb07bee53defa5ef436f783e7bb2c3dd1d5ee53ef70c27b7753db43ded646f693f7b3b2bd9639ec746f61d67affa3d7839eb87ef5a477ac383d5a6dea97ef52ce7a875bd3c61e9a5af4b517a4b8bd1e19e8b38f43bc7a0ed3d002de7c52f3c4c79d33bce271e6d78f34ee79992bcc4ede5ed0f2d99795e73ca7cde505ef266879246bc8ab1e4196f1eef78e93bc6d4de32d0f179b78adfbc4fade2424f10347872bbc31c5e1534f08b7783703c13d9e0652f014f77fb9bbf6b5df7bcefa1977c27bbd965de8eaef2a37786d3bbbf5dda5aeeb56774bdbb9ed1dcbb4ee3fa771193b8185dbd0eedcbd76d70bb6415dae6eed553769b9bb46b9d9facece04766153b2969d910cec6c07628abb0c9dd8284ebf7575ed5baef59d7408eb83f75b34bad249d65aceb0ff7579a3ab579d5758ea9b6753f23a983dd487eea27d7504e3a7b69d39fee9b3774ca23a5dc1d2b32e93c4748fbba40a1d1c98e8c7d745553a234dd0e26e854e741b03a063dcff64e7ded73e11b9e95dcf114e76ba73a7e39ccf9ce2f0e6fa0736ebb9afd5cd434e68527333e3992d5cc5c6e611872f9eb975c9cb750e59df72c13395979ca906e52b47287c393c85c9aa6e4b84724e0b91fc9c8c5ae446172150390341c7dfce3d2071da4b8e615c6f74e35be719fc38c8a5c60a2e2ea27166138abcdc5266e276f712d0b88eedc4400e202e70f30b8724dc358ae18f370b9a385575c271ce11cd7080c383951c192ce0ace70486381cfdc0afee03af700f7380075bfcb4dfc7a6fd59b7e3c9bee5edf54f6f9bd37c729bdff8dee3f6f63ab7aafdbd1d2de7186f2b0378e4dbc38ede01b6ef2ab77275bb5b4dd91a6ebb4b756a5ba7ccdd2286e834373a59b999adcaf76e497371d79b8b30dc3c36e104370129b7ceedbc976dd74b6e499b6ebcdb59a6d9e8b6c88db608edae676d65a36abcdb529eda76d6d2d4b68fb1b4458da0726cf5236739db3648d996f6cbd0b65781b2826d924f6c83d363af9b19fad8b376c4bab61eedb0becd84196c130b60259afdacd7d186bdaa35e639aef9ed761c6ba2eb5ca79ae1ccd6f1d6b6b5b5aeadad3c2d682b6b3343592c5ac604d613a6afc035778dab81cd5a546ac4cb55b75aaa62d53696a8d8353fe5a9c5ad4c766a557b523a9a8e66d457b6a1d6b50829a8086d3e7f69e5db4ebc1a729ed378b69ae4b4d015a64b0d30a869773b4b4c1a56e8d29b6693fd349915a4908d22c16907eb47d05a3af4d1bca68d09b46195a2d5ed14ed68995b445a1a1f88d0e0168621342a71a11d0d0737682bdb40f49a0464d006c67f5e33f40d9f6c0cf99d67befb3d8959e8c0cf2976787833bd259db2acebe167516b3a1b19cd86ce50f671b0b386899bfeccde4666e53336b819b280cd79c66aef3350719a4d4cd0a56677bb33509996facc9cb6640b33199998958cc2f6660a5b2fe4197baecbc1a65d31b2e2dd96deecb52f659c332c70195feccae5165649b2ab9595278ca76b652df32905d944e4ca0b864f8732757d9373ac99ea64c1db259ed9298ec9316648afb23e8d91bf4c8c54645553223e590e7ec85b2642033208f1900f8c7ec763e9831ee518f3c4c782d63b3db1d3558e64cc7177637deb1b8498d8d6c6abb63489b19d318cb36c63df6312331822d8bdeec5d1162da9b166718afeec565b62a5ab14c498a2cac4f97626f03130b9894eec48d86238fb115d18877ec421e6203db0fb6d87a42c3b6c61ce1b0e00986cb4c34b46198b30c56985f7cc2e0f61637b0ab1d8523ac275e612d3b09035844c8c20af60f7cb075518377ec1a1c60c3cb05b3182a5cc136a608e1b0406981cd0c0cc560599b025e980fa0c063460248b00bc580270bff8f5fefdaff12d7f52abf8e45fb9b2fd6a17e7bebf2335f8462fbba57da74beb9f5f5012fa1017cd4cbe4f05f19d2f86597c010bde6d5ee65af6ca57b2f0bd7e45eb17af52297a5c2bd1125e7c22f37a179892bcaad5e47caf1d8978b5ebc4125e135af032977e76bbd7f5ddea2ee8b97713abb6fe5dab0aeceed76412bb0555d76b2eb51d75738ba9e25d413ae99bd749b0ba3395d0c82e7fc573ca8b9ca95cd882e65b172f68b96145ca312e4ad572236b8f8f5c6f1ae31057153cb89115c3b5ae170970834b825f5c066adfc796fb24b7bfd5bd27ade2cd6ee38b757b5b9e2adc8e56e144b6eff5b6b32daf356d462b68875b37c2d95a16c772b62195b0382d7b616baacb5ba35ad02ad61e56adb2b55495a9dbad482d6a0ceb4ec75a697ad2e7d693f4b48675a36a2d14d56871eb41f95a029acfabd67a1ab3b6e59ceaace08d66d1ab34fb599beacc7c56608cb2eb2596852cad85653aeb283259349ac93e9646a6b21b259006ac79c9639b2b1b4658cd7ac608962d2ab14fb589adac473162058b0ea9586862c2dad613b8b082e58347ac1415606c4b01ba580182bfa755f9dcafb5e57ce22be1055ed6caf514579bdabc7b55e0a4aeea45767fabadc95d3daae84f5735e2b94695c70cae202570362b7b515baa2adbc456d1cab62815ae12ad57d569f52b49915a178acf23566c22b2fbd594b6ac8c456393ab15e9587d4ac25556062aafca157b2cabc0855d322ae35d56e8cab5ba55a19aaca5d5620aaaf75556faaab15555586aa932553c5aa97ed548ccaa2e5550b0aa7f3153c70a9ca454d8c2a65d952fd6a965854a5c2a4cb15231ca900c5473a2a33ad5169ea89c754416aa1a6d50a1ca8372540f12a01154fd86a7d2c53dd329e8294f0fea770d53ab5a9cf6d4e48ca70ae5379929b6754d844a6a9953485a99e254cbe4a645953160a984c14bf46a5e2552e4b296c054b2c0a57e652b332953514a68ea51d652827a93b3549a80a4bbf5251a2922cd48e5ca458652200a909e5481d4a3f5e51ee328f13547582a394151bd828d86d46938a3315518c628bfe545cc2a2cd9515a628a7194505aa26a65128ea88e754441ca209e50f90a8764543830a1a9050c87285e2942c18a148750974a845b541fd8a0e6b50675282dc5413b6a08575036a281549407aca02475005f27fd1d3fba89fc504fd6527e5493ef6a9f6394fa5727cc753e3349f00d4f749a7b43d3d72a9ea164f44d279c6d3cb1e9e4074f13a2783b13bede9ddf24ee32276be93b2fe9d7f74eb38a753d93a6cc9d1e14e831273b7d39a9c9cbcd4e52a27231d38e9e9c5cd4e227270b69382aa9bfcc4df1626f295376349b9b24dc12a6daad36a549b3ab4d90b26c2a135e4e9adb24d61326aa75352409a79e4d312a692b9346349a1a54d018a67af133a7499bb64cd2026633932e9c995d34ca2e264b7d322bc98fe64c730a633e1316fc98a034c43da61c0930adc983fb4c13a2603f52ff0097e104be45a5ec812f31e978124bb4f25d4792e758972264b85e25bcf92db5896c3d4b55ea5a5192cf80966354b25a258ce12c3a49604c4af66a575412b79495a534ac6aa55d952abe6954834a97da545bd29ff694e8e4a68ba52eb52946e948bc4a3a3a5170d28884942cf4a0a5a4ff6127cc693d0849dbea4e819271209372b49ad2a4d0dd2659a93179497fe24ba01259ec92b7b49504a4a26124e66925c449225248b75242ba91fed48f30a473b5236e0919f248c4a245c4522b3a9143348960a444f521fb690e704867fa42e0121428908b3483a22416f5208b4902de480b8a400191fd2c8fd3347dd023e8e91f17c8f74847adfa3d1511e5e48f17d4780aa3ba751da4c8ebaf4751aa3a3111ce988e5d847230a38bb51c32a8e01846f5ba374e51b7688da5446c73235da91ac0a8d49746995a346b11a07c8cecc466b1232fd9195108c8ff463c02318891897c8c336460ed23018117dda8bd8845e04a2ea75172488b7b245b25a2d361166da8b1e94583ea2bc1d15b608ac3b45563a2a585150168a6a74529c228f51144ea8a0f644fc8a278ad1398889b5a44cf3a261d112e2a895a444a26a24bb1122da88ff644745a234b91178a88a5644476a21e1110c1e884aa441a6220771100da87f0043eca21f0f50f5b08797643c07a1da790ea50873bd43930a1c3ed0df1c86e1943658a1ad410d3da8687143385a196bd0c882862d8430b2a17ffd0bd3a85d4442df9a169a90b2048579842b16a153510a6ee8521f4285d213d8509c1884ca44259ba1270d090b6846f8422c7a110bd085b8841684200920fae507a9c83bf541d4820e4d906f928365c41a78a0ce7d0646a830df417c220b8490596882b4f414f8a0a22d04e56825c141232a08c39043588204940f6ea075e10381481ab340ca5a05fa902d1681518409d1a0492d021f080f9d40716a03345016ca80a0140452201d8100bee804974019d2007810010c7ff1f3fee79ff1c0ff6327f9c73fc389fdc20feb4a7f4473f97a9fc63cfe0547eec63f6b59fb054fd55e7e9563f3fb1f9a68fca607e3d83f1419f84d4fbf5e7de6d3ee8d9f6ee0fb4967d8e93ebc21f5880fa9967d3793e90c9f4358f9ef07ce1d3e65a9f2d3cf93ea7c88c3e3a19f17e8f89167c33e3e0f31f0224f7e8a7bdf03de4d1eecacf73ac7b88a3db9e1ed7c8f69207b32c3d8ed1ec1dcf5e387adc53d6341eac18f537e7a8663d3881e9708f48ea7a31e3d0dc1e8170f3e0879dae3ce299e6bd4f335e798603cb871e56e0f28ca793053c8db9e4188f1e2278dba3c62e9e2c2cf13647885c3c37f1e169cf08b2782fd3c0d39e0128efdea77dae3be299dec14ef358778613bb819dd6dcee8b47730f3b8d99dc1f4ede3876dcd3b63c1dac98ed3a4768763b3971d9790ec952763603b1061d82fcebec675e013ae5f1d6d6ceb412758b23abac1d584cea9b4753853a91b9d4370e9f0674e263a6619d2dc8e9432748ca3a3bf9d18d4e89d4743993a1229d03f4e7f7073e6139e8a1ceef4e75067391e39be39cd9d8e6a2c733cc399451cc4b8e5fd872e9b396ab1cb040e557472970394099c9b24e4b007242f391659c85c4e404871edb38ec71c7104e35e6719aa38c2a1c5c34e2b7271462389861c4734e212670f4b387019c32f4e16f670a383846d9c1e34e0c74704f3381d61c0988e02346ffc837f3b1bf4a4df7b06fa8d37c9f9bdfb0ded686f56937a119bcb64de3206f04f377859bb748dd90a6eb3b375001ba2dcdcefe6e6323726c1b8e44dc4906e10236fe19b79f0dba346dbd836d489b6534dafea6d6b636aba9b50a4da5c66d1a4368271b3c48d9baa6cc8e365a09b2800d91606c76d363139b1390d87406c260360939aff78d7d3c6bd5135e041aeb0cd730c6b84935b879ad724d68fc6b34b359039ac2ecd5ef26ae343567e1aaf04d55126a9553540d1a9b80d4b306a45f351909a8770d413e69f6834f0e1a7360d371069a5834c901a5f40d2cf469539349fc1a4a84d22c869023347739a3668d18b068b10344e89a2250d0eb86861b3426d9a0e40d04ca6813833ffc19fad8cfad267c3233d7999e728cf1166775433b0419d324ce71c672503388399bf50cdd1e66d593360b99ab84cd3506686b333979997b0cc9486636d3310e9983f0cbf8665e7d32ea2197058cb5be6599c32c2e995ca4cabce654db329cd994920ca22664fd932748993540c981a64aeb324dc9921a0c8e70645fe3226c990e7cc84ca6412f3200218fb30c7b1e63c5531d8a98e77cc71386376031b0918d354c673a6326b3189518bfd0c5d3a62d683161818abf4c53a06289f313b51898a8c49d8623b931146188534c404e61ef130edf98722cc368661a1a30c73985eb0c2cf66154d30a13984ba0c238861096307b79838d0c19f460bc530549182594c106660705302e5181210c06ba6022d3007697fec4bfce25fd3a2fe0917eb88bf3565f8892fba917d89cbe9e85f3cc2f95017c5f4be0865ef0a2f6ee97b2d0bd7185ea4d2f494979fd8bcd865e59c2f233178ca0bc42c5e0df2efce9779ccbba805dc1c2ed7797674cbb1505d75c2eb1a175450ba7e85d2bc2e8d11741b0b9e745ce0b2e66e172ec4b94fe5c95c2e416171c40b8bc25c4ab2e1c3170918b82385bff82df6316f67cb78dc5bb332dd0916e370b6f685b6962dab316d124b66305b1ef2d85e16bdecb5cc65ad392d60496ab78b536e5a8912d3b31698f0b4a165a3dd2d157968638b40c459f482cf0d9673b0b378c59a8e2ccb1966138b2e4c595fd2ca68164e90b24f8591672c817963c08b1ba258ca52c5bf162968b1264588062c36a9616f8b090a583542c116160420affc857ec42bed695f20caf6be57a3e2bc8815dfd8aed9c575b02ba4095cd88ae45e571132b7ed15baf0adb3e56c722b5ad15a904ad244567f52b3699596a0ac904563662b11e158474abffe55ecb2aed515724cab6de55a552ac99956038aadd6555c32aa52154e24aa4e25514c2a818153c58a9bd054cbe2a5cc1529c8a92b45482b2a37e151780a897e543a22a13a950554a807453f1529efc94f33ca777253a9c29cbb94e1b4a6e685360729a6d94ced4a651a5317b2982d94bcd4a5c2a52cf2295f094aae0a53385288c293ab9498bca4a2e5241029175148734a416251f9d28f3714753ca386051b2228d069463b4a2f8e516be28ad1145228a26d051254288a11440a0a1e2e50df928663142ed4a153e509802842e941d24a0c7050518281fb940b70a03a4500a427fbd93f9889fa8e4fc2627d8493e7b49f1ce4f7dc27b5f13d6a09e9224f37e2793613c5149e05a4ef252770593b38c9d79a4eac5274d093a21c9ceec4e65b272a01390cc9c62a4e1ef27071137f349bd4c4dd9726e44136dc49b4c04d95126c1e135cb49ac344d51326a04934ba09a3ac4d0c3267db933a6099af24cc63265a41328e89923c4c80f26379131788989964c3bc2614b1305c4980d44bf4725f1812f440977fc4bad825ceb92e2ec96f6c4b6ab25ac992d230966f04b264258a512c0bc95e524ae152568712aff8955dc4a9e92546d129f1494d764a5a12524c128e48945164a17125030927d3c93c6c49d3324e10126c68934324990924bff925bc892bda494db249e8924af892344490a2247c2923a2c91af848c79245b692296c912a2488492439f1218a490a284840b241829207c8901a647fc023f5f11f6f08f96e47b9623d4391e5c88f0c44775c23b2691d5048e882473482391e11c4c88e07646f392371391b4508d82846b0c234fe91a3e88cfc8466e5232e89192f08c76e462b7230d611828c8bf4645e9e22ec51171e48b6d045a5522ca61161108ae644563122a949150808a62a4520a2288911400c89e1044e0e22688113010895f4449ef22478911fe488df24460222278910fa8885b6441d52206c10ff3487d8643dbc21e5c10eecc875544399b21c5290deb086d284358a21a4010ce0c864fa4317a2184310be1c85d0442d7e2163d90ae1c854fe4297721437109dc884ce64257821236108d94844964214b21027907d1483c8a41d3620e22106d44834904194420c21105d1082c904154720a31904da4824d04115220830103da481ce240d7420632902d58814aa4094e20429901d5c80cbc4055d2022c100d28804964014f2002a8ffd707fc923fd461fe248fed287f4a63f9491fc278fddb07ecf03f57c1fa448fce507e51e3f1981f8440fbe3c7dd1e3ed8a1f63c0fadec7d4f63e9731f4428f9e1c7cd0c3e58a1f24a0f8ea87c5603e1a51f0588f7ed87bd6a3ddc31ee620f6f447b5cc3d9eb1ec738f5fcc7ae1e3d6191ea988f50bc7a66a3d2451e8a40f416879eca3ce641e6ba8f3238797383cab91e4e08f232878fb23c6ed1e2ff0f142c788183c3201e10f8f0494780523bf2e1df1a0ef4f0778943bb5a1dd300ee574770da3b76b1db3b0ed5e4769183b3921d94d0ec6b8761583afc21d7628eb6d47599c3abf31d5830ea864752523a8381d39b8e992c74ac23a4701d1bc8e8a147432c3a0a81cfd48e7acc73b8239ce51cdf78e6c207341a3991c1cc188e5ce872c883955d1ca318e4de8724f23918c1c8518e3ec871d7e38de01c6728e2fb4715fe38a0b1c48d0e20c070e6e386481c2a90e119c706da382711c0bf8e02406ff2e37ea21bedc8df32c6f7be37aef1bcf90de4246f05c377391bb1f0dd52c6e8c63737f1b94b0dc6a46e17036fcc1b7728db7f86d9fe36c1b1b5940da8e46d27a368711b3c78d9a746cb38364b61b1e48d8b806c3c8360f01b0010d7cac6bc7635d551ae340d6e186b548359b11ac678d5fbc6ae0a356231aa988d513c6a6d23528e1a8ce0d42c869f9e34ee11a6f98d34286984e34b481a5298d2588691043479a1a35c0d172c689b6343f01a18c0d08d4682883406719fc70cfab467b6e33ce019dfa0cec48674663393f19c2f8cde0866d2a335ad19a670ccfa06661033227198a18cc17c65eea32e97196dd8cb36c6580032b14195198ca578650ea32796193560c973c649e432407191878c8894642ae3207318fc38c7a8863b7831cc618df30c6bdc6341a3193518c288c5dcc62d30315b818a6b0c4fec6263a3123d188ac8c41e461f1630eab186ed0c33ec6183c30b3e185280c25f86115a307ca183798c186c60a9e3045e181bf0c0a8460378300d717fff8bfc7c5fc782fd5a17e3d0bee545f5802f9e417c7d8be0c85eec22f67617ad50bd3185e7ba2f304179120bc5085e0b62ef8c1775c8bb7345d9da2ec1c1759e0ba9bc5d3162e8a4173e70b9bf05cc4e2e5521723c8b8e6c5c5882e1ee1708a8b80b85be902de7016ec68b72bc5b7be2dafe16d148b65485b0ee2d79f16b630b57e05aa3a2d44f169c08b4a605a38a2d0d8168028b3cf459cc02cd841665a8b2f70595fa2ca25164a68b220458f522c6ca162fd0b14a0588a42c384161590b0798582182c03015fac8afa0057b522bcd915dfd0aec70574b62b98215c598adf9c56e2a2b64015ab88ad24c567722b2ec159130ac530561082af9d1576e0ab84055a5a2ac5e155c18aaac8553ca2a910154258a9ddc54d362a5ca152778a9084546a22a280150e10a83c45404629f5214f3c8a76e4539b429c1614da88a6a1453374298f114c0b0a5d5c52d14295b014a6e8a50445268229271148d60a43b05204228f571473e0a368c519aa28c011459a0a2954512f8288c1143f88a1c9050cb828592142620a0fd85065a28252140c20a02f85000027f3613f3d89f6884f9a427bfe13d9f09e9fc4f36e278ed13c0d89dd484ed1e275cb13a7a09d0b84e6ca27299138f009c4484e08a26f6d1374f09b7804da2e26c45135bd09aad44d3cc269211342d099e204cd8c265ff132a00991bc4c75a262e31310c8985404c10425fb912f810978e44bae425ca312df0096c884b4bc2599d12c6e0960404aea62568112add8953a84a8542536e129578947b44a24825064127d3893b9849c2e24d4e12645892f404961024a46124ba8922dc48fdc247231232c89167c489a02440c121a0090a0048382240f91201a88fdbc47d6e23dfb11ea508f2284779c23b0a11d2988e650471962381b11baa08da2046b902350011a2388ce3846594232001189c88c1fc45f9222efe1171f08b5dc4595a22bf11159c08aa244538e2290e11426889e1c44d8422610112a588923444796223111112f888660441982201310fab087a5443baa21d1510e2a886e5c435a421a1a10cb88862d842ff82173b10b3d0856bc429e621446109c4884b4c42424211561084e883fa441e4020e69106d508339c4187c20b82105638828284129a20894103ed881c8840cca205a91028008115c4074a202f3101180805b0401501fff40ffa207fa2c3fba61fd190fe3687eed43f5f21fa4e0fccf87e3943f0581f7840fb6487d8483ead41f4a90f9f507ccbc3e4f81f1c40f88d07c1743df721ef060f72407b6243d9b81ec2b0f5b207aad43d3f81e9500f454079fac3ce661e67c0f2e60794503c8d21e3c10f18c8789803c34a1e0f50f017877e103bda21de190eeb50772fc3b81e1db660ed5b0767d83b2701d88d0ebef875ca03ad1a1d5ce0ea978751f03a7a41d3290e93b8747283a2241d0720e7db873c2c39cd01cdb60e67a0731243973e1caec0e51b072670391d81c83b0e3c4071b7c38c881c5920e2790710ec3872a1c2f00e120870654381d81c0330dfc606fb3837c381bd780de6806f070376e21bab70dd0706e5ac3717a1b8080dbaa06dad436c041b5620da6106d03c366c41b2b50d90906c570361621b00a0d7b086bac435c1c1ad680d65e86b050356c01aaac0d50506a55c3514a1a8030d3b1069b0c34c621a5800d26a8690b03471e1a2f10d12586865c341c41a0350cfca067bc033c9019da50ce828671683374e19b020cd320666ec3321e198730cbe5065c8832d0e195d50ca9a865224327e6193550c95a064838322c0190bc0c80f863df031db618e410c6ce8633d43189418ba80c5810629903138a189200c441061f9430e7a186980c2ff8615583097e184260c1c3060b643046a1818f0c0780601542ff7c17f250bf3b85f7582fa6217c900bdf705ed402f53e17a000bcb405e3482f04e1777e0bb6f05d9102eb4e175020ba3805cf982e684172a30b90305c5b42e1a6170380b7cb05bbe02dca616dae0b68e05b2042d7e016b5e0b56005a88c2d31a168f40b429859ee42ce38166770b2ee8594d82c924163f40b1ad058b1c2c4521618c0b07b85812c2bf5215f110af3485775c2ba7a15c990ae02856dbc2b5b015a440acd70564742b106157e60aba5855ab02ac281557b0aa7b0551602a7801532f0a94d8547c82a2c4150c00a80f853e2429de614e5d0a6e50534bc2991614bec0a5b1852b2c29478149a70a4838521d028fc0147460a35a85186c28b0c144f60a22b050f4028686142ae0a10f050628281fc1406909fec04fd2427d6813e1909ec904f408278dc13bd009da884eaf4274541399109c8184e1b426fac1374909b5a04d87826b28134fb09a2e84cf4c26674132a20990b84c600261d813068097ea04bd1425d7212e2a096cf04b4402591412c06095b804aba02549c129bf0949904a29c250261277f093790499b824bc812558092648490f024768123330914f84883424304120fb09039847f8023eac11ecd08f220476e823a4011c9008e02846de0235d411a6308cf504658c2318e1182f08bcf845c7822d2e1161a08ac6045404228ec113e9089b3844b642249a111c9088a28442d42204a10fa108786843a4021c1c10d7f0867804318c217c410b540856304290c213641092e084588420a820f40107190834f04184820b0c1050808242040ff420708102f8081360407c0202ce100db0802803ff1c1fe6e0febf07f1a83f6d81fa680fcab07e1183eec01f6400faa207d1403e6581f2300f89007c0503de0c1edfa0f68107afc03d5d81e9e20f472079f603cda41e5cc0f26d078f483c5a81e1cc0f063077f003bd541ddb20ee50076e403b5341d9aa0ec4a075e603ad301d5920ea4d074eb03a5881d1cc0e86e073f6039dc01cdd20e66a072f50395b41c9e00e46f071f9838dc41c5d40e26b070fc0385f81c20a0e08a07006037e241be120de8906f0203760c1ba120dc9106e0f036e781b6480daa106d158366c41b2640d8b506c1e035f081ae940d6c306b250357481aaac0d4df06a2f834f901a6e20d2fd0693f0348041a31a0d10a0684a83406c19f480cf2d067588338f819b880cd4906667833148197c00cb6a0657f832a38194240c9990649083229c190700c7c9063ad831b9018cde0c5fd062c40314681892e0c41b061d3030cc0185820c245060e6830574181c20c06e05ffc82fe1817e280bea105f1402f6c417a7c0bcd405e3482ef90176dc0bafd05d4482e83c173400b92e05c5b82e11416fb00b75c05b7282d9c816c080b59705a9082d2c41689c0b3cd059b102cbb4165100b215058d482c4d0161860b051057f302bde415e1a0ae9b0571602b70c15aba0ace00563d82b0341573c0ab2f0556182a968153c60a9720548502a254150500a7ba053a2029b3414cd40a5f6052c882948c149720a451051f2828dc0146120a2ab0511b828710142b40a0f20503e02804813f5409f3e04f6702797813be209d9c04e99827310138b409bf104dc0826c8c1355809a3d04ced8265ac131f80988d04c13025f1412e9c096e504b450258a812b820955c04a7c0252381285a093cd049b0024bcc1252a09236048ed8245ac121f60909304813823f1811ed408f070474b8238b811b7e08d57046758232241185008bcb045b2022be81153608a37044e702259811216088a20441d821f8810ef2087130435702191410bdc0859104297021330108ec08415041d8820d34105ea0829304117020700102bc080f50404a8200f80ffc007f7d03f8d01fae80fcba07dff03ece81f5140f9ca07c7803e0f01eeec0f6c607b0903d5c81e9700f3ea0799603c9c81e3700f0e60782503be581dda00ee24076bd03b2b01d7e40eb2e0753a03a6d01d20c0e846073c4039b401cc380e56207255038fd01c6a00e292070e80384901c0d40dfb006f820379281bb240dce406e10036de01b5700d9fe06cac0362881afe40d72e06b350356e01a9f40d452069ca034b801a4680d1880686e0340b019f140ced80670c033590199440cc00065a4032a80193fc0c95e0645403201018eb00c6bc0630c031598189780c402061ba030b28184600c1700606c0300c817eec0beca05f1502f610179cc0bc3605dc002eba8174a40b9a005c7c02e15016f5c0b6ee05b2402d67816a000b44e059d802cc68164f40b1da0589702c238160040af520575b02b85015af00acc60561c02ae60155d00aa4e054d202a410150b40a7bc053930299f014bbc0a53c0524c029028146dc0a2e6051200286b0142340a08804ffc027d0813d3409e0004eb40273501386409b9c04d7c0269a8133a00993c04c4a025fd812eb4096d004b1f0256a812a3009488049fe024d901258009226048c30243a8120ac08fbe04794023a9811c2408d7804676023188117a408b3e045520228701131c088f604437021f6010e94086b60431702164810a0c08488041f6020d681057c08236040d2020450101040801203fbe01fb900fc9407dd003e9e01f2880f85807b9e03d8e01ea380f3f40797803c7101e1700efc80776603b6901d9500ebb00755403a6701d0e80e788073400395b01c8b80e360071340385401c0c00df5406f280375401b8a00db4806d100364701b0280d6f006af80353f01a7f00d2ec068f60343c01a0100cf1c06718033490198300cb140650c032490190680c73c0630a031450188480c328061220304e0180980bf6005f3602f630179000bb7805d4002e6a0171780b7c805b6a02d790169d00b4080598802c870162380b0280579c02b97015ad00ac84055d602aa90153980a8ec05408029c2014c780a55005236028e20145780a1c405074027fe013e7809e3c04eba0272601376009acc04cfe0264d0130880975404b3e0256c0129a8093e804990024910122e8090b0047ea023bb011c0808d4404632022e0011530089d40448202209010e8808660042d60213a01082008354041440206f0101d80801803fb001fa700fba807cfc03e1c01ed300f510079b403c7e01e0e00ef10076a803af001d4b00e8d00739c0396e01c8400e2a007098037f201bc400dc8806d7c0366001afe00d6a806a9c034fe01a4f00d0e0067b0033860198e00caf8064d80321c018dd00c5800620c030b00182a00c01805f5402f560178200ba8005c9802df4016cb00b500059bc02c840161400af580570802b240156b00aa1005454029d8014c600a4d0051b40288e01420009f9004f240273c01372009a7004c8c025f2012d500956804a1c024c60123d009098047b40238e011a3008c000455002258011000086c8042bc021180106b0082200407c01ff200fd4007d9003e4801ed200f440078e003be801da600eb5007498039bc01c9000e290070080377c01b7000d94006b600353c01a6200d0a006730033280195200c8b006350031240184600c04005f1802f080174800b87005b1802d0c0164600b0200572002b140155200a8e005380029340145e00a14004f980274c0137200998004bd0025600127c0091e004830023a401190008af004470021cc010ba008460041400202400fe0007d4003dc001e7000f080076c003aa801ce000e3a0070400373001b3c00d6600696003418019b800ca20063a0031200182c00be6005da002df80169c00b1e00578002b280153400a7000523002870013e8009c8004cd0025c0012840091600476002308011300086a0042200207000fe8007d0003d6001e0000eac007360038a001bb000d8c0069e0034200195800c6400616002f500171800b4800582002b200151800a380050200270001308009480048400234001128008500040e001f7000f380076800392001bd000d90006940033200189000bd0005bc002ca00156000a48004fc00264001270008d8004480020e000fb00078000390001b6000d2000640002fc0016a000ac000510002680012400089000408001e8000e40006900031800170000aa0004e000240001080007a00036000180000b00004e000220000f0000640002c000120000780002c0001200006000020000080000000000 >>> (21 * i)) % 2097152

set_option maxHeartbeats 128000000 in
set_option maxRecDepth 32768 in
private theorem counts : ∀ i ≤ 4689, Nat.count Nat.Prime (pos i) = amount i := by
  have h : ∀ i ≤ 0, Nat.count Nat.Prime (pos i) = amount i := by
    intro i hi
    obtain rfl : i = 0 := by omega
    change Nat.count Nat.Prime 1 = 0
    rw [Nat.count_succ]
    simp
    exact Nat.not_prime_zero
  have h : ∀ i ≤ 210, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (prime_mask (N := 44101) (D := 211) (by decide) (by decide))
      (p := pos) (c := amount) (t := 0) 210 h (by decide +kernel)
  have h : ∀ i ≤ 420, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 44101) (S := 132300) (D := 421) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 210) 210 h (by decide +kernel)
  have h : ∀ i ≤ 630, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 176401) (S := 220500) (D := 631) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 420) 210 h (by decide +kernel)
  have h : ∀ i ≤ 840, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 396901) (S := 308700) (D := 841) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 630) 210 h (by decide +kernel)
  have h : ∀ i ≤ 1050, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 705601) (S := 396900) (D := 1051) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 840) 210 h (by decide +kernel)
  have h : ∀ i ≤ 1260, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 1102501) (S := 485100) (D := 1261) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 1050) 210 h (by decide +kernel)
  have h : ∀ i ≤ 1451, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 1587601) (S := 517801) (D := 1452) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 1260) 191 h (by decide +kernel)
  have h : ∀ i ≤ 1620, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 2105402) (S := 518999) (D := 1621) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 1451) 169 h (by decide +kernel)
  have h : ∀ i ≤ 1773, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 2624401) (S := 519129) (D := 1774) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 1620) 153 h (by decide +kernel)
  have h : ∀ i ≤ 1914, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 3143530) (S := 519867) (D := 1915) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 1773) 141 h (by decide +kernel)
  have h : ∀ i ≤ 2045, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 3663397) (S := 518629) (D := 2046) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 1914) 131 h (by decide +kernel)
  have h : ∀ i ≤ 2168, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 4182026) (S := 518199) (D := 2169) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 2045) 123 h (by decide +kernel)
  have h : ∀ i ≤ 2284, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 4700225) (S := 516432) (D := 2285) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 2168) 116 h (by decide +kernel)
  have h : ∀ i ≤ 2395, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 5216657) (S := 519369) (D := 2396) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 2284) 111 h (by decide +kernel)
  have h : ∀ i ≤ 2501, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 5736026) (S := 518976) (D := 2502) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 2395) 106 h (by decide +kernel)
  have h : ∀ i ≤ 2602, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 6255002) (S := 515403) (D := 2603) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 2501) 101 h (by decide +kernel)
  have h : ∀ i ≤ 2700, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 6770405) (S := 519596) (D := 2701) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 2602) 98 h (by decide +kernel)
  have h : ∀ i ≤ 2794, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 7290001) (S := 516436) (D := 2795) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 2700) 94 h (by decide +kernel)
  have h : ∀ i ≤ 2885, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 7806437) (S := 516789) (D := 2886) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 2794) 91 h (by decide +kernel)
  have h : ∀ i ≤ 2973, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 8323226) (S := 515504) (D := 2974) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 2885) 88 h (by decide +kernel)
  have h : ∀ i ≤ 3059, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 8838730) (S := 518752) (D := 3060) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 2973) 86 h (by decide +kernel)
  have h : ∀ i ≤ 3142, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 9357482) (S := 514683) (D := 3143) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 3059) 83 h (by decide +kernel)
  have h : ∀ i ≤ 3223, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 9872165) (S := 515565) (D := 3224) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 3142) 81 h (by decide +kernel)
  have h : ∀ i ≤ 3302, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 10387730) (S := 515475) (D := 3303) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 3223) 79 h (by decide +kernel)
  have h : ∀ i ≤ 3379, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 10903205) (S := 514437) (D := 3380) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 3302) 77 h (by decide +kernel)
  have h : ∀ i ≤ 3455, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 11417642) (S := 519384) (D := 3456) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 3379) 76 h (by decide +kernel)
  have h : ∀ i ≤ 3529, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 11937026) (S := 516816) (D := 3530) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 3455) 74 h (by decide +kernel)
  have h : ∀ i ≤ 3601, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 12453842) (S := 513360) (D := 3602) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 3529) 72 h (by decide +kernel)
  have h : ∀ i ≤ 3672, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 12967202) (S := 516383) (D := 3673) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 3601) 71 h (by decide +kernel)
  have h : ∀ i ≤ 3742, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 13483585) (S := 518980) (D := 3743) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 3672) 70 h (by decide +kernel)
  have h : ∀ i ≤ 3810, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 14002565) (S := 513536) (D := 3811) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 3742) 68 h (by decide +kernel)
  have h : ∀ i ≤ 3877, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 14516101) (S := 515029) (D := 3878) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 3810) 67 h (by decide +kernel)
  have h : ∀ i ≤ 3943, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 15031130) (S := 516120) (D := 3944) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 3877) 66 h (by decide +kernel)
  have h : ∀ i ≤ 4008, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 15547250) (S := 516815) (D := 4009) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 3943) 65 h (by decide +kernel)
  have h : ∀ i ≤ 4072, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 16064065) (S := 517120) (D := 4073) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 4008) 64 h (by decide +kernel)
  have h : ∀ i ≤ 4135, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 16581185) (S := 517041) (D := 4136) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 4072) 63 h (by decide +kernel)
  have h : ∀ i ≤ 4197, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 17098226) (S := 516584) (D := 4198) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 4135) 62 h (by decide +kernel)
  have h : ∀ i ≤ 4258, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 17614810) (S := 515755) (D := 4259) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 4197) 61 h (by decide +kernel)
  have h : ∀ i ≤ 4318, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 18130565) (S := 514560) (D := 4319) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 4258) 60 h (by decide +kernel)
  have h : ∀ i ≤ 4377, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 18645125) (S := 513005) (D := 4378) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 4318) 59 h (by decide +kernel)
  have h : ∀ i ≤ 4436, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 19158130) (S := 519967) (D := 4437) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 4377) 59 h (by decide +kernel)
  have h : ∀ i ≤ 4494, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 19678097) (S := 517940) (D := 4495) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 4436) 58 h (by decide +kernel)
  have h : ∀ i ≤ 4551, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 20196037) (S := 515565) (D := 4552) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 4494) 57 h (by decide +kernel)
  have h : ∀ i ≤ 4607, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 20711602) (S := 512848) (D := 4608) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 4551) 56 h (by decide +kernel)
  have h : ∀ i ≤ 4663, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 21224450) (S := 519120) (D := 4664) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 4607) 56 h (by decide +kernel)
  have h : ∀ i ≤ 4689, Nat.count Nat.Prime (pos i) = amount i :=
    table_sound (later_mask (lo := 21743570) (S := 243152) (D := 4690) (by decide) (by decide) (by decide) (by decide))
      (p := pos) (c := amount) (t := 4663) 26 h (by decide +kernel)
  exact h

private def lim (n : ℕ) : ℕ :=
  if n < 280 then 2369 else if n < 307 then 2878 else if n < 387 then 3867 else 4689

private theorem lim_bound {n : ℕ} (hn : 200 < n) : lim n < 2 * Nat.nth Nat.Prime n - 2 := by
  have aux : ∀ m, Nat.primeCounting m ≤ n → m < Nat.nth Nat.Prime n := by
    intro m hm
    have h := lt_nth_prime_of_pc_lt (n := n+1) (k := m) (by omega) (by omega)
    simpa using h
  unfold lim
  split_ifs
  · have h : Nat.primeCounting 1225 = 200 := counts 35 (by decide)
    have := aux 1225 (by omega)
    omega
  · have h : Nat.primeCounting 1764 = 274 := counts 42 (by decide)
    have := aux 1764 (by omega)
    omega
  · have h : Nat.primeCounting 2025 = 306 := counts 45 (by decide)
    have := aux 2025 (by omega)
    omega
  · have h : Nat.primeCounting 2601 = 378 := counts 51 (by decide)
    have := aux 2601 (by omega)
    omega


private def scan (n : ℕ) : ℕ → ℕ → ℕ
  | 0, mask => mask
  | i + 1, mask => scan n i (mask ||| (1 <<< (amount (i+1) % n)))

private lemma scan_sound {n r : ℕ} (i : ℕ) (acc : ℕ)
    (h : (scan n i acc).testBit r = true) :
    acc.testBit r = true ∨ ∃ k, 1 ≤ k ∧ k ≤ i ∧ amount k % n = r := by
  induction i generalizing acc with
  | zero => exact Or.inl h
  | succ i ih =>
    rw [scan] at h
    rcases ih _ h with ha | ⟨k, h₁, h₂, h₃⟩
    · rw [Nat.testBit_lor, Bool.or_eq_true] at ha
      rcases ha with ha | ha
      · exact Or.inl ha
      · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at ha
        exact Or.inr ⟨i+1, by omega, le_rfl, ha⟩
    · exact Or.inr ⟨k, h₁, by omega, h₃⟩

private def chk (n : ℕ) : Bool := scan n (lim n) 0 == 2^n - 1

private def allRange (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, len => if len = 0 then true else f lo
  | fuel + 1, lo, len =>
    if len = 0 then true
    else if len = 1 then f lo
    else
      let h := len / 2
      allRange f fuel lo h && allRange f fuel (lo + h) (len - h)

private lemma allRange_spec (f : ℕ → Bool) :
    ∀ fuel lo len, len ≤ 2 ^ fuel → allRange f fuel lo len = true →
      ∀ x, lo ≤ x → x < lo + len → f x = true
  | 0, lo, len, hlen, hall, x, hlo, hhi => by
    have hle1 : len ≤ 1 := by simpa using hlen
    unfold allRange at hall
    split_ifs at hall with h0
    · omega
    · have hx : x = lo := by omega
      subst hx; exact hall
  | fuel + 1, lo, len, hlen, hall, x, hlo, hhi => by
    unfold allRange at hall
    split_ifs at hall with h0 h1
    · omega
    · have : x = lo := by omega
      subst this; exact hall
    · rw [Bool.and_eq_true] at hall
      have hpow : len ≤ 2 * 2 ^ fuel := by rw [pow_succ'] at hlen; exact hlen
      have hh1 : len / 2 ≤ 2 ^ fuel := by omega
      have hh2 : len - len / 2 ≤ 2 ^ fuel := by omega
      by_cases hx : x < lo + len / 2
      · exact allRange_spec f fuel lo (len / 2) hh1 hall.1 x hlo hx
      · exact allRange_spec f fuel (lo + len / 2) (len - len / 2) hh2 hall.2 x (by omega) (by omega)


set_option maxRecDepth 32768 in
set_option maxHeartbeats 64000000 in
private lemma covers (n : ℕ) (hlo : 200 < n) (hhi : n ≤ 400) : chk n = true := by
  by_cases h201 : n < 211
  · exact allRange_spec chk 4 201 10 (by decide) (by decide +kernel) n (by omega) (by omega)
  by_cases h211 : n < 221
  · exact allRange_spec chk 4 211 10 (by decide) (by decide +kernel) n (by omega) (by omega)
  by_cases h221 : n < 231
  · exact allRange_spec chk 4 221 10 (by decide) (by decide +kernel) n (by omega) (by omega)
  by_cases h231 : n < 241
  · exact allRange_spec chk 4 231 10 (by decide) (by decide +kernel) n (by omega) (by omega)
  by_cases h241 : n < 251
  · exact allRange_spec chk 4 241 10 (by decide) (by decide +kernel) n (by omega) (by omega)
  by_cases h251 : n < 261
  · exact allRange_spec chk 4 251 10 (by decide) (by decide +kernel) n (by omega) (by omega)
  by_cases h261 : n < 271
  · exact allRange_spec chk 4 261 10 (by decide) (by decide +kernel) n (by omega) (by omega)
  by_cases h271 : n < 281
  · exact allRange_spec chk 4 271 10 (by decide) (by decide +kernel) n (by omega) (by omega)
  by_cases h281 : n < 291
  · exact allRange_spec chk 4 281 10 (by decide) (by decide +kernel) n (by omega) (by omega)
  by_cases h291 : n < 301
  · exact allRange_spec chk 4 291 10 (by decide) (by decide +kernel) n (by omega) (by omega)
  by_cases h301 : n < 311
  · exact allRange_spec chk 4 301 10 (by decide) (by decide +kernel) n (by omega) (by omega)
  by_cases h311 : n < 321
  · exact allRange_spec chk 4 311 10 (by decide) (by decide +kernel) n (by omega) (by omega)
  by_cases h321 : n < 331
  · exact allRange_spec chk 4 321 10 (by decide) (by decide +kernel) n (by omega) (by omega)
  by_cases h331 : n < 341
  · exact allRange_spec chk 4 331 10 (by decide) (by decide +kernel) n (by omega) (by omega)
  by_cases h341 : n < 351
  · exact allRange_spec chk 4 341 10 (by decide) (by decide +kernel) n (by omega) (by omega)
  by_cases h351 : n < 361
  · exact allRange_spec chk 4 351 10 (by decide) (by decide +kernel) n (by omega) (by omega)
  by_cases h361 : n < 371
  · exact allRange_spec chk 4 361 10 (by decide) (by decide +kernel) n (by omega) (by omega)
  by_cases h371 : n < 381
  · exact allRange_spec chk 4 371 10 (by decide) (by decide +kernel) n (by omega) (by omega)
  by_cases h381 : n < 391
  · exact allRange_spec chk 4 381 10 (by decide) (by decide +kernel) n (by omega) (by omega)
  exact allRange_spec chk 4 391 10 (by decide) (by decide +kernel) n (by omega) (by omega)

end SquareCountResidues

open SquareCountResidues in
theorem OMA.solution : OMA.R_oeis_a237656_R1_H2_R1_H2_R1.H1 := by
  intro n hn hhi r hr
  have h := covers n hn hhi
  rw [chk, beq_iff_eq] at h
  have hc : (scan n (lim n) 0).testBit r = true := by
    rw [h, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hr
  rcases scan_sound _ _ hc with h0 | ⟨k,h₁,h₂,h₃⟩
  · simp at h0
  · refine ⟨k, h₁, h₂.trans_lt (lim_bound hn), ?_⟩
    have hl : lim n ≤ 4689 := by unfold lim; split_ifs <;> omega
    have hk : Nat.primeCounting (k^2) = amount k := counts k (h₂.trans hl)
    rwa [hk]
