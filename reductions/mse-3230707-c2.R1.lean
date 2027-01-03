import OMAStatements.S_mse_3230707_c2

/-!
# Consecutive sexy prime pairs with sums divisible by 10: lossless R1 reduction

We split `OMA.S_mse_3230707_c2.main` into an exact biconditional pair of open goals:

* `H1`: If there are infinitely many sexy prime pairs `(p, p + 6)`, then there are infinitely
  many with `p ≡ 2 (mod 5)` (equivalently `10 ∣ 2p + 6`).
* `H2`: If there are infinitely many sexy prime pairs with `p ≡ 2 (mod 5)`, then for every `L`
  there is a window `[a, b)` containing at least `L` sexy prime pairs and no sexy prime pair
  outside `2 (mod 5)`.

In addition to proving `H1 → H2 → main` and the exact equivalence `(H1 ∧ H2) ↔ main`, this file
establishes:
* `sum_dvd_iff`, `mod5_cases`, and `mod30_cases` (classifying sexy prime pairs modulo `5` and `30`);
* `card_window` and `run_iff_window` (converting consecutive `sexy` runs into clean windows);
* `run_le_four` (the explicit window `[2137, 2268)` covering `L ≤ 4`);
* `crt_blocking_admissible` (an unconditional CRT construction producing, for every `L ≥ 1`,
  moduli `M ∣ Q` with `30 ∣ M`, a residue `c > 0`, and `L` offsets `M * i` such that all `2L`
  linear forms `Q * t + c + M * i` and `Q * t + c + M * i + 6` are admissible, satisfy
  `(c + M * i) ≡ 7 (mod 30)`, and unconditionally block every bad sexy prime pair in the interval
  `[Q * t + c, Q * t + c + M * (L - 1)]` for every `t ≥ 1`).
-/

namespace OMA.R_mse_3230707_c2_R1

/-- Infinitely many sexy prime pairs imply infinitely many with smaller member `2 (mod 5)`. -/
def H1 : Prop :=
  {p : ℕ | p.Prime ∧ (p + 6).Prime}.Infinite →
    {p : ℕ | p.Prime ∧ (p + 6).Prime ∧ p % 5 = 2}.Infinite

/-- Infinitely many sexy prime pairs with smaller member `2 (mod 5)` imply arbitrarily large
    windows containing at least `L` sexy prime pairs, all with smaller member `2 (mod 5)`. -/
def H2 : Prop :=
  {p : ℕ | p.Prime ∧ (p + 6).Prime ∧ p % 5 = 2}.Infinite →
    ∀ L : ℕ, ∃ a b : ℕ,
      L ≤ ((Finset.Ico a b).filter (fun m => m.Prime ∧ (m + 6).Prime)).card ∧
      ∀ m ∈ Finset.Ico a b, m.Prime → (m + 6).Prime → m % 5 = 2

theorem sum_dvd_iff (p : ℕ) : 10 ∣ p + (p + 6) ↔ p % 5 = 2 := by
  omega

theorem mod5_cases {p : ℕ} (hp : p.Prime ∧ (p + 6).Prime) (h5 : p ≠ 5) :
    p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 := by
  have hnd1 : ¬ 5 ∣ p := by
    intro hd
    exact h5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp.1).mp hd).symm
  have hnd2 : ¬ 5 ∣ p + 6 := by
    intro hd
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp.2).mp hd
    omega
  omega

theorem mod30_cases {p : ℕ} (hp : p.Prime ∧ (p + 6).Prime) (h5 : 5 < p) :
    p % 30 = 7 ∨ p % 30 = 17 ∨ p % 30 = 1 ∨ p % 30 = 11 ∨ p % 30 = 13 ∨ p % 30 = 23 := by
  have hnd2 : ¬ 2 ∣ p := by
    intro hd
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.1).mp hd
    omega
  have hnd3 : ¬ 3 ∣ p := by
    intro hd
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.1).mp hd
    omega
  have hm5 := mod5_cases hp (by omega)
  omega

private theorem count_eq_filter_card (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    Nat.count P n = ((Finset.range n).filter P).card := by
  rw [Nat.count_eq_card_filter_range]

theorem card_window {a b : ℕ} (hab : a ≤ b) :
    ((Finset.Ico a b).filter (fun p => p.Prime ∧ (p + 6).Prime)).card =
      Nat.count (fun p => p.Prime ∧ (p + 6).Prime) b -
      Nat.count (fun p => p.Prime ∧ (p + 6).Prime) a := by
  have hunion : Finset.range b = Finset.range a ∪ Finset.Ico a b := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range a) (Finset.Ico a b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range] at hx1
    simp only [Finset.mem_Ico] at hx2
    omega
  have hcard :
      ((Finset.range b).filter (fun p => p.Prime ∧ (p + 6).Prime)).card =
        ((Finset.range a).filter (fun p => p.Prime ∧ (p + 6).Prime)).card +
        ((Finset.Ico a b).filter (fun p => p.Prime ∧ (p + 6).Prime)).card := by
    rw [hunion, Finset.filter_union]
    exact Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx1 hx2 =>
      Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hx1).1 (Finset.mem_filter.mp hx2).1)
  rw [count_eq_filter_card (fun p => p.Prime ∧ (p + 6).Prime) b,
      count_eq_filter_card (fun p => p.Prime ∧ (p + 6).Prime) a]
  omega

theorem run_iff_window (h : {p : ℕ | p.Prime ∧ (p + 6).Prime}.Infinite) (L : ℕ) :
    (∃ j : ℕ, ∀ i < L, OMA.S_mse_3230707_c2.sexy (j + i) % 5 = 2) ↔
      ∃ a b : ℕ,
        L ≤ ((Finset.Ico a b).filter (fun m => m.Prime ∧ (m + 6).Prime)).card ∧
        ∀ m ∈ Finset.Ico a b, m.Prime → (m + 6).Prime → m % 5 = 2 := by
  have hinf : (setOf (fun p : ℕ => p.Prime ∧ (p + 6).Prime)).Infinite := h
  constructor
  · rintro ⟨j, hj⟩
    let a := OMA.S_mse_3230707_c2.sexy j
    let b := OMA.S_mse_3230707_c2.sexy (j + L)
    have hsm : StrictMono OMA.S_mse_3230707_c2.sexy := Nat.nth_strictMono hinf
    have hab : a ≤ b := hsm.monotone (Nat.le_add_right j L)
    refine ⟨a, b, ?_, ?_⟩
    · rw [card_window hab]
      have hca : Nat.count (fun p => p.Prime ∧ (p + 6).Prime) a = j :=
        Nat.count_nth_of_infinite hinf j
      have hcb : Nat.count (fun p => p.Prime ∧ (p + 6).Prime) b = j + L :=
        Nat.count_nth_of_infinite hinf (j + L)
      omega
    · intro m hm hmp hm6
      simp only [Finset.mem_Ico] at hm
      have hkm : OMA.S_mse_3230707_c2.sexy (Nat.count (fun p => p.Prime ∧ (p + 6).Prime) m) = m :=
        Nat.nth_count (show (fun p => p.Prime ∧ (p + 6).Prime) m from ⟨hmp, hm6⟩)
      have hjle : j ≤ Nat.count (fun p => p.Prime ∧ (p + 6).Prime) m := by
        rw [← Nat.count_nth_of_infinite hinf j]
        exact Nat.count_monotone _ hm.1
      have hlt : Nat.count (fun p => p.Prime ∧ (p + 6).Prime) m < j + L := by
        by_contra hge
        push_neg at hge
        have hle :
            OMA.S_mse_3230707_c2.sexy (j + L) ≤
              OMA.S_mse_3230707_c2.sexy (Nat.count (fun p => p.Prime ∧ (p + 6).Prime) m) :=
          hsm.monotone hge
        rw [hkm] at hle
        omega
      have hi : Nat.count (fun p => p.Prime ∧ (p + 6).Prime) m - j < L := by omega
      have hidx : j + (Nat.count (fun p => p.Prime ∧ (p + 6).Prime) m - j) =
          Nat.count (fun p => p.Prime ∧ (p + 6).Prime) m := by omega
      rw [← hkm, ← hidx]
      exact hj _ hi
  · rintro ⟨a, b, hcard, hall⟩
    by_cases hL0 : L = 0
    · exact ⟨0, fun i hi => by omega⟩
    have hab : a ≤ b := by
      by_contra hlt
      push_neg at hlt
      have hempty : Finset.Ico a b = ∅ := Finset.Ico_eq_empty_of_le (le_of_lt hlt)
      rw [hempty] at hcard
      simp at hcard
      omega
    let j := Nat.count (fun p => p.Prime ∧ (p + 6).Prime) a
    have hcb : j + L ≤ Nat.count (fun p => p.Prime ∧ (p + 6).Prime) b := by
      rw [card_window hab] at hcard
      omega
    refine ⟨j, fun i hi => ?_⟩
    have hmem : OMA.S_mse_3230707_c2.sexy (j + i) ∈ Finset.Ico a b := by
      rw [Finset.mem_Ico]
      refine ⟨?_, ?_⟩
      · have hle1 : a ≤ OMA.S_mse_3230707_c2.sexy j := Nat.le_nth_count hinf a
        have hle2 : OMA.S_mse_3230707_c2.sexy j ≤ OMA.S_mse_3230707_c2.sexy (j + i) :=
          (Nat.nth_strictMono hinf).monotone (Nat.le_add_right j i)
        exact le_trans hle1 hle2
      · exact Nat.nth_lt_of_lt_count (lt_of_lt_of_le (Nat.add_lt_add_left hi j) hcb)
    have hp := Nat.nth_mem_of_infinite hinf (j + i)
    exact hall _ hmem hp.1 hp.2

theorem run_le_four (h : {p : ℕ | p.Prime ∧ (p + 6).Prime}.Infinite) {L : ℕ} (hL : L ≤ 4) :
    ∃ j : ℕ, ∀ i < L,
      10 ∣ OMA.S_mse_3230707_c2.sexy (j + i) + (OMA.S_mse_3230707_c2.sexy (j + i) + 6) := by
  have hw :
      L ≤ ((Finset.Ico 2137 2268).filter (fun m => m.Prime ∧ (m + 6).Prime)).card ∧
      ∀ m ∈ Finset.Ico 2137 2268, m.Prime → (m + 6).Prime → m % 5 = 2 := by
    constructor
    · have hsub :
          ({2137, 2207, 2237, 2267} : Finset ℕ) ⊆
            (Finset.Ico 2137 2268).filter (fun m => m.Prime ∧ (m + 6).Prime) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          (simp only [Finset.mem_filter, Finset.mem_Ico]; norm_num)
      have hc : ({2137, 2207, 2237, 2267} : Finset ℕ).card = 4 := by norm_num
      exact le_trans hL (hc ▸ Finset.card_le_card hsub)
    · intro m hm hmp hm6
      simp only [Finset.mem_Ico] at hm
      by_cases hmod : m % 5 = 2
      · exact hmod
      · have hm' := mod5_cases ⟨hmp, hm6⟩ (by omega)
        have hbad : m % 5 = 1 ∨ m % 5 = 3 := by omega
        have h2 : m % 2 = 1 := by
          have hnd : ¬ 2 ∣ m := fun hd => by
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hmp).mp hd
            omega
          omega
        have h3 : m % 3 ≠ 0 := fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hmp).mp (Nat.dvd_of_mod_eq_zero hd)
          omega
        have hmod30 : m % 30 = 1 ∨ m % 30 = 11 ∨ m % 30 = 13 ∨ m % 30 = 23 := by omega
        have hcases :
            m = 2141 ∨ m = 2143 ∨ m = 2153 ∨ m = 2161 ∨ m = 2171 ∨ m = 2173 ∨
            m = 2183 ∨ m = 2191 ∨ m = 2201 ∨ m = 2203 ∨ m = 2213 ∨ m = 2221 ∨
            m = 2231 ∨ m = 2233 ∨ m = 2243 ∨ m = 2251 ∨ m = 2261 ∨ m = 2263 := by omega
        exfalso
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (have := And.intro hmp hm6; norm_num at this)
  obtain ⟨j, hj⟩ := (run_iff_window h L).mpr ⟨2137, 2268, hw.1, hw.2⟩
  exact ⟨j, fun i hi => (sum_dvd_iff _).mpr (hj i hi)⟩

private theorem exists_crt_primes (s : Finset ℕ) (r : ℕ → ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∃ c : ℕ, ∀ p ∈ s, c ≡ r p [MOD p] := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun p hp => (Finset.notMem_empty p hp).elim⟩
  | @insert a t ha ih =>
    have ha_p : a.Prime := hs a (Finset.mem_insert_self a t)
    have ht_p : ∀ p ∈ t, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    obtain ⟨c₀, hc₀⟩ := ih ht_p
    let P := ∏ p ∈ t, p
    have hcop : Nat.Coprime a P := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_p := ht_p p hp
      have hne : a ≠ p := fun heq => ha (heq ▸ hp)
      exact (Nat.coprime_primes ha_p hp_p).mpr hne
    let cr := Nat.chineseRemainder hcop (r a) c₀
    refine ⟨cr.val, fun p hp => ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hpt
    · exact cr.property.1
    · exact (cr.property.2.of_dvd (Finset.dvd_prod_of_mem (fun x => x) hpt)).trans (hc₀ p hpt)

private theorem exists_fresh_primes (B : ℕ) (s : Finset ℕ) :
    ∃ f : ℕ → ℕ, (∀ d ∈ s, (f d).Prime ∧ B < f d) ∧ Set.InjOn f (s : Set ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 2, fun _ hd => (Finset.notMem_empty _ hd).elim, by simp⟩
  | @insert a t ha ih =>
    obtain ⟨f, hf, hinj⟩ := ih
    let U := max B (t.sup f)
    obtain ⟨q, hq_ge, hq_p⟩ := Nat.exists_infinite_primes (U + 1)
    have hq_gt_B : B < q := lt_of_le_of_lt (le_max_left B _) (Nat.lt_of_succ_le hq_ge)
    have hq_gt_t : ∀ d ∈ t, f d < q := fun d hd =>
      lt_of_le_of_lt (le_trans (Finset.le_sup hd) (le_max_right B _)) (Nat.lt_of_succ_le hq_ge)
    refine ⟨fun x => if x = a then q else f x, ?_, ?_⟩
    · intro d hd
      by_cases hda : d = a
      · simp [hda, hq_p, hq_gt_B]
      · have hdt : d ∈ t := (Finset.mem_insert.mp hd).resolve_left hda
        simpa [hda] using hf d hdt
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hx hy
      by_cases hxa : x = a <;> by_cases hya : y = a
      · exact hxa.trans hya.symm
      · exfalso
        have hyt : y ∈ t := hy.resolve_left hya
        simp only [hxa, ↓reduceIte, hya] at hxy
        exact ne_of_gt (hq_gt_t y hyt) hxy
      · exfalso
        have hxt : x ∈ t := hx.resolve_left hxa
        simp only [hxa, ↓reduceIte, hya] at hxy
        exact ne_of_lt (hq_gt_t x hxt) hxy
      · have hxt : x ∈ t := hx.resolve_left hxa
        have hyt : y ∈ t := hy.resolve_left hya
        simp only [hxa, ↓reduceIte, hya] at hxy
        exact hinj hxt hyt hxy

/-- Unconditional CRT blocking and admissibility theorem for consecutive good sexy prime pairs.
    For every `L ≥ 1`, there exist moduli `M ∣ Q` (with `30 ∣ M` and `30 ≤ M`) and `c > 0` such that:
    1. Every target slot `c + M * i` (`i < L`) satisfies `(c + M * i) ≡ 7 (mod 30)` (so `≡ 2 (mod 5)`).
    2. The `2L` linear forms `Q * t + c + M * i` and `Q * t + c + M * i + 6` are admissible
       at every prime `q`.
    3. For every `t ≥ 1`, every sexy prime pair in `[Q * t + c, Q * t + c + M * (L - 1)]`
       has smaller member `≡ 2 (mod 5)`. -/
theorem crt_blocking_admissible (L : ℕ) (hL : 1 ≤ L) :
    ∃ (Q c M : ℕ),
      0 < Q ∧ 0 < c ∧ 30 ≤ M ∧ 30 ∣ M ∧ M ∣ Q ∧
      (∀ i < L, (c + M * i) % 5 = 2 ∧ (c + M * i) % 30 = 7) ∧
      (∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ i < L,
        ¬ q ∣ (Q * t + c + M * i) ∧ ¬ q ∣ (Q * t + c + M * i + 6)) ∧
      (∀ t : ℕ, 1 ≤ t → ∀ m : ℕ,
        Q * t + c ≤ m → m ≤ Q * t + c + M * (L - 1) →
        m.Prime → (m + 6).Prime → m % 5 = 2) := by
  classical
  let smallPrimes : Finset ℕ := (Finset.range (2 * L + 7)).filter Nat.Prime
  have h2_mem : 2 ∈ smallPrimes :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have h3_mem : 3 ∈ smallPrimes :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_three⟩
  have h5_mem : 5 ∈ smallPrimes :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_five⟩
  let M : ℕ := ∏ q ∈ smallPrimes, q
  have hM_pos : 0 < M := Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.pos
  have h2M : 2 ∣ M := Finset.dvd_prod_of_mem (fun x => x) h2_mem
  have h3M : 3 ∣ M := Finset.dvd_prod_of_mem (fun x => x) h3_mem
  have h5M : 5 ∣ M := Finset.dvd_prod_of_mem (fun x => x) h5_mem
  have h30M : 30 ∣ M := by
    have h6M : 6 ∣ M := by
      have : Nat.Coprime 2 3 := by norm_num
      exact this.mul_dvd_of_dvd_of_dvd h2M h3M
    have : Nat.Coprime 6 5 := by norm_num
    exact this.mul_dvd_of_dvd_of_dvd h6M h5M
  have hM_ge : 30 ≤ M := Nat.le_of_dvd hM_pos h30M
  let bad : Finset ℕ :=
    (Finset.range (M * (L - 1) + 1)).filter (fun d => (7 + d) % 5 = 1 ∨ (7 + d) % 5 = 3)
  let B : ℕ := M * L + 12
  obtain ⟨f, hf_prop, hf_inj⟩ := exists_fresh_primes B bad
  let blockPrimes : Finset ℕ := bad.image f
  have hdisj : Disjoint smallPrimes blockPrimes := by
    rw [Finset.disjoint_left]
    intro q hqs hqb
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hqb
    have hlt_small : f d < 2 * L + 7 := Finset.mem_range.mp (Finset.mem_filter.mp hqs).1
    have hgt_B : B < f d := (hf_prop d hd).2
    have hBL : 2 * L + 7 ≤ B := by
      have : 30 * L ≤ M * L := Nat.mul_le_mul_right L hM_ge
      omega
    omega
  let allPrimes : Finset ℕ := smallPrimes ∪ blockPrimes
  have hall_p : ∀ q ∈ allPrimes, q.Prime := by
    intro q hq
    rcases Finset.mem_union.mp hq with hqs | hqb
    · exact (Finset.mem_filter.mp hqs).2
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hqb
      exact (hf_prop d hd).1
  let Q : ℕ := ∏ q ∈ allPrimes, q
  have hQ_pos : 0 < Q := Finset.prod_pos fun q hq => (hall_p q hq).pos
  have hMQ : M ∣ Q := by
    have : Q = M * ∏ q ∈ blockPrimes, q := Finset.prod_union hdisj
    exact ⟨∏ q ∈ blockPrimes, q, this⟩
  let kill : ℕ → ℕ := fun d => if d % M = 6 then d + 6 else d
  have hkill_lt : ∀ d ∈ bad, kill d < f d := by
    intro d hd
    have hd_le : d ≤ M * (L - 1) := by
      have := (Finset.mem_filter.mp hd).1
      rw [Finset.mem_range] at this
      omega
    have hML : M * (L - 1) ≤ M * L := Nat.mul_le_mul_left M (Nat.sub_le L 1)
    have hgt_B : B < f d := (hf_prop d hd).2
    dsimp [kill]
    split_ifs <;> omega
  have hkill_mod : ∀ d ∈ bad, kill d % M ≠ 0 ∧ kill d % M ≠ 6 := by
    intro d hd
    have hd5 : (7 + d) % 5 = 1 ∨ (7 + d) % 5 = 3 := (Finset.mem_filter.mp hd).2
    have hdm5 : d % 5 ≠ 0 := by omega
    have hdmM0 : d % M ≠ 0 := by
      intro h0
      have hdvd : 5 ∣ d := dvd_trans h5M (Nat.dvd_of_mod_eq_zero h0)
      omega
    dsimp [kill]
    split_ifs with h6
    · have : (d + 6) % M = 12 := by
        rw [Nat.add_mod, h6, Nat.mod_eq_of_lt (show 6 < M by omega),
            Nat.mod_eq_of_lt (show 6 + 6 < M by omega)]
      omega
    · exact ⟨hdmM0, h6⟩
  let res : ℕ → ℕ := fun q =>
    if q = 2 then 1
    else if q = 3 then 1
    else if q ∈ smallPrimes then 2
    else if hqb : q ∈ blockPrimes then
      let d := (Finset.mem_image.mp hqb).choose
      q - kill d
    else 0
  have hres_block : ∀ d ∈ bad, res (f d) = f d - kill d := by
    intro d hd
    have hmem : f d ∈ blockPrimes := Finset.mem_image_of_mem f hd
    have hnot_small : f d ∉ smallPrimes := Finset.disjoint_right.mp hdisj hmem
    have hne2 : f d ≠ 2 := fun h2 => hnot_small (h2 ▸ h2_mem)
    have hne3 : f d ≠ 3 := fun h3 => hnot_small (h3 ▸ h3_mem)
    have hchoose : (Finset.mem_image.mp hmem).choose = d := by
      have hspec := (Finset.mem_image.mp hmem).choose_spec
      exact hf_inj hspec.1 hd hspec.2
    simp only [res, hne2, ↓reduceIte, hne3, hnot_small, hmem, ↓reduceDIte, hchoose]
  obtain ⟨c, hc⟩ := exists_crt_primes allPrimes res hall_p
  have hc2 : c % 2 = 1 := by
    have := hc 2 (Finset.mem_union_left _ h2_mem)
    simpa [res, Nat.ModEq] using this
  have hc3 : c % 3 = 1 := by
    have := hc 3 (Finset.mem_union_left _ h3_mem)
    simpa [res, Nat.ModEq] using this
  have hc5 : c % 5 = 2 := by
    have := hc 5 (Finset.mem_union_left _ h5_mem)
    simpa [res, h5_mem, Nat.ModEq] using this
  have hc30 : c % 30 = 7 := by omega
  have hc_pos : 0 < c := by omega
  have hblock_dvd : ∀ d ∈ bad, f d ∣ c + kill d := by
    intro d hd
    have hmem : f d ∈ allPrimes := Finset.mem_union_right _ (Finset.mem_image_of_mem f hd)
    have hmod := hc (f d) hmem
    rw [hres_block d hd] at hmod
    have hlt := hkill_lt d hd
    have hle : kill d ≤ f d := le_of_lt hlt
    have hpos : 0 < kill d :=
      Nat.pos_of_ne_zero fun h0 => (hkill_mod d hd).1 (by simp [h0])
    have : (c + kill d) % f d = 0 := by
      rw [Nat.add_mod, hmod]
      have hsum : (f d - kill d) % f d + kill d % f d = f d := by
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt]
        omega
      rw [hsum, Nat.mod_self]
    exact Nat.dvd_of_mod_eq_zero this
  refine ⟨Q, c, M, hQ_pos, hc_pos, hM_ge, h30M, hMQ, ?_, ?_, ?_⟩
  · intro i _
    have hd30 : 30 ∣ M * i := dvd_mul_of_dvd_left h30M i
    have hd5 : 5 ∣ M * i := dvd_mul_of_dvd_left h5M i
    omega
  · intro q hq
    by_cases hqs : q ∈ smallPrimes
    · refine ⟨0, fun i _ => ?_⟩
      have hqM : q ∣ M := Finset.dvd_prod_of_mem (fun x => x) hqs
      have hqMi : q ∣ M * i := dvd_mul_of_dvd_left hqM i
      have hmod := hc q (Finset.mem_union_left _ hqs)
      have hnc : ¬ q ∣ c := by
        intro hdvd
        have h0 : c % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
        by_cases h2 : q = 2
        · subst h2; simp [res, Nat.ModEq] at hmod; omega
        · by_cases h3 : q = 3
          · subst h3; simp [res, Nat.ModEq] at hmod; omega
          · simp [res, h2, h3, hqs, Nat.ModEq] at hmod
            have hq5 : 5 ≤ q := by
              have hge2 := hq.two_le
              have hne4 : q ≠ 4 := fun h4 => (by norm_num : ¬ (4 : ℕ).Prime) (h4 ▸ hq)
              omega
            have : 2 % q = 2 := Nat.mod_eq_of_lt (by omega)
            omega
      have hnc6 : ¬ q ∣ c + 6 := by
        intro hdvd
        have h0 : (c + 6) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
        by_cases h2 : q = 2
        · subst h2; simp [res, Nat.ModEq] at hmod; omega
        · by_cases h3 : q = 3
          · subst h3; simp [res, Nat.ModEq] at hmod; omega
          · simp [res, h2, h3, hqs, Nat.ModEq] at hmod
            have hq5 : 5 ≤ q := by
              have hge2 := hq.two_le
              have hne4 : q ≠ 4 := fun h4 => (by norm_num : ¬ (4 : ℕ).Prime) (h4 ▸ hq)
              omega
            have h2m : 2 % q = 2 := Nat.mod_eq_of_lt (by omega)
            have h8d : q ∣ 8 := by
              have h8 : (c + 6) % q = 8 % q := by
                rw [Nat.add_mod, hmod, ← Nat.add_mod]
              exact Nat.dvd_of_mod_eq_zero (by rw [← h8, h0])
            have hqle : q ≤ 8 := Nat.le_of_dvd (by norm_num) h8d
            interval_cases q
            · exact (by norm_num : ¬ (5 ∣ 8)) h8d
            · exact (by norm_num : ¬ (6 : ℕ).Prime) hq
            · exact (by norm_num : ¬ (7 ∣ 8)) h8d
            · exact (by norm_num : ¬ (8 : ℕ).Prime) hq
      constructor
      · intro hdvd
        apply hnc
        simpa [Nat.dvd_add_left hqMi] using hdvd
      · intro hdvd
        apply hnc6
        have hrw : Q * 0 + c + M * i + 6 = (c + 6) + M * i := by ring
        rw [hrw] at hdvd
        exact (Nat.dvd_add_left hqMi).mp hdvd
    · by_cases hqb : q ∈ blockPrimes
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hqb
        refine ⟨0, fun i hi => ?_⟩
        have hkd := hblock_dvd d hd
        have hlt_k := hkill_lt d hd
        have hMi_lt : M * i + 6 < f d := by
          have hi1 : i ≤ L - 1 := by omega
          have h1 : M * i ≤ M * (L - 1) := Nat.mul_le_mul_left M hi1
          have h2 : M * (L - 1) ≤ M * L := Nat.mul_le_mul_left M (Nat.sub_le L 1)
          have hgt := (hf_prop d hd).2
          omega
        have hdiff_ne : ∀ u : ℕ, u < f d → u % M = 0 ∨ u % M = 6 → ¬ f d ∣ c + u := by
          intro u hu hum hdu
          have hne : u ≠ kill d := by
            intro heq
            rw [heq] at hum
            rcases hum with h0 | h6
            · exact (hkill_mod d hd).1 h0
            · exact (hkill_mod d hd).2 h6
          rcases lt_or_gt_of_ne hne with hlt_u | hgt_u
          · have hd2 : f d ∣ kill d - u := by
              have hsub : (c + kill d) - (c + u) = kill d - u := by omega
              rw [← hsub]
              exact Nat.dvd_sub hkd hdu
            have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt_u) hd2
            omega
          · have hd1 : f d ∣ u - kill d := by
              have hsub : (c + u) - (c + kill d) = u - kill d := by omega
              rw [← hsub]
              exact Nat.dvd_sub hdu hkd
            have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt_u) hd1
            omega
        constructor
        · simpa using hdiff_ne (M * i) (by omega) (Or.inl (Nat.mul_mod_right M i))
        · have hrw : c + M * i + 6 = c + (M * i + 6) := by ring
          simp only [mul_zero, zero_add, hrw]
          exact hdiff_ne (M * i + 6) hMi_lt (Or.inr (by
            rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
            exact Nat.mod_eq_of_lt (by omega)))
      · have hq_gt : 2 * L + 7 ≤ q := by
          by_contra hlt
          push_neg at hlt
          exact hqs (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hq⟩)
        have hq_not_all : q ∉ allPrimes := by
          intro hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exact hqs h1
          · exact hqb h2
        have hq_nd_Q : ¬ q ∣ Q := by
          intro hdvd
          have hmem := (hq.prime.dvd_finset_prod_iff (fun x => x)).mp hdvd
          obtain ⟨p, hp, hqp⟩ := hmem
          have heq := (Nat.prime_dvd_prime_iff_eq hq (hall_p p hp)).mp hqp
          exact hq_not_all (heq ▸ hp)
        haveI : Fact q.Prime := ⟨hq⟩
        have hQne : (Q : ZMod q) ≠ 0 := by
          intro h0
          exact hq_nd_Q ((ZMod.natCast_eq_zero_iff Q q).mp h0)
        let badT : Finset (ZMod q) :=
          (Finset.range L).biUnion fun i =>
            {-(Q : ZMod q)⁻¹ * ((c + M * i : ℕ) : ZMod q),
             -(Q : ZMod q)⁻¹ * ((c + M * i + 6 : ℕ) : ZMod q)}
        have hcard_lt : badT.card < (Finset.univ : Finset (ZMod q)).card := by
          calc badT.card
              ≤ ∑ i ∈ Finset.range L,
                  ({-(Q : ZMod q)⁻¹ * ((c + M * i : ℕ) : ZMod q),
                    -(Q : ZMod q)⁻¹ * ((c + M * i + 6 : ℕ) : ZMod q)} : Finset (ZMod q)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _i ∈ Finset.range L, 2 :=
                Finset.sum_le_sum fun _ _ => Finset.card_le_two
            _ = 2 * L := by simp [mul_comm]
            _ < q := by omega
            _ = (Finset.univ : Finset (ZMod q)).card := by simp [ZMod.card]
        obtain ⟨t0, _, ht0⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
        refine ⟨t0.val, fun i hi => ?_⟩
        have hne_form : ∀ b : ℕ,
            -(Q : ZMod q)⁻¹ * (b : ZMod q) ∈ badT → ¬ q ∣ (Q * t0.val + b) := by
          intro b hb hdvd
          have h0 : ((Q * t0.val + b : ℕ) : ZMod q) = 0 :=
            (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
          push_cast at h0
          rw [ZMod.natCast_zmod_val] at h0
          have ht_eq : t0 = -(Q : ZMod q)⁻¹ * (b : ZMod q) := by
            have h1 : (Q : ZMod q) * t0 = -(b : ZMod q) := eq_neg_of_add_eq_zero_left h0
            have := congrArg (fun x => (Q : ZMod q)⁻¹ * x) h1
            simpa [← mul_assoc, inv_mul_cancel₀ hQne] using this
          exact ht0 (ht_eq ▸ hb)
        constructor
        · have hb : -(Q : ZMod q)⁻¹ * ((c + M * i : ℕ) : ZMod q) ∈ badT :=
            Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, by simp⟩
          simpa [add_assoc] using hne_form (c + M * i) hb
        · have hb : -(Q : ZMod q)⁻¹ * ((c + M * i + 6 : ℕ) : ZMod q) ∈ badT :=
            Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, by simp⟩
          simpa [add_assoc] using hne_form (c + M * i + 6) hb
  · intro t ht m hlo hhi hmp hm6
    let d := m - (Q * t + c)
    have hm_eq : m = Q * t + c + d := by omega
    have hd_le : d ≤ M * (L - 1) := by omega
    have hm_gt5 : 5 < m := by
      have : Q ≤ Q * t := Nat.le_mul_of_pos_right Q ht
      omega
    by_contra hne2
    have h5m := mod5_cases ⟨hmp, hm6⟩ (by omega)
    have hQ5 : 5 ∣ Q := dvd_trans h5M hMQ
    have h7d : (7 + d) % 5 = 1 ∨ (7 + d) % 5 = 3 := by
      have : m % 5 = (7 + d) % 5 := by
        rw [hm_eq, Nat.add_mod, Nat.add_mod (Q * t),
            Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hQ5 t), zero_add, hc5]
        omega
      omega
    have hd_bad : d ∈ bad :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h7d⟩
    have hf_p : (f d).Prime := (hf_prop d hd_bad).1
    have hf_dvd_Q : f d ∣ Q :=
      Finset.dvd_prod_of_mem (fun x => x) (Finset.mem_union_right _ (Finset.mem_image_of_mem f hd_bad))
    have hf_le_Q : f d ≤ Q := Nat.le_of_dvd hQ_pos hf_dvd_Q
    have hf_lt_m : f d < m := by
      have : Q ≤ Q * t := Nat.le_mul_of_pos_right Q ht
      omega
    have hkd := hblock_dvd d hd_bad
    by_cases h6 : d % M = 6
    · have hkill_eq : kill d = d + 6 := by simp [kill, h6]
      rw [hkill_eq] at hkd
      have hdvd_m6 : f d ∣ m + 6 := by
        have : m + 6 = Q * t + (c + (d + 6)) := by omega
        rw [this]
        exact dvd_add (dvd_mul_of_dvd_left hf_dvd_Q t) hkd
      have heq := (Nat.prime_dvd_prime_iff_eq hf_p hm6).mp hdvd_m6
      omega
    · have hkill_eq : kill d = d := by simp [kill, h6]
      rw [hkill_eq] at hkd
      have hdvd_m : f d ∣ m := by
        have : m = Q * t + (c + d) := by omega
        rw [this]
        exact dvd_add (dvd_mul_of_dvd_left hf_dvd_Q t) hkd
      have heq := (Nat.prime_dvd_prime_iff_eq hf_p hmp).mp hdvd_m
      omega

theorem main : H1 → H2 → type_of% @OMA.S_mse_3230707_c2.main := by
  intro h1 h2 hinf L
  obtain ⟨a, b, hcard, hall⟩ := h2 (h1 hinf) L
  obtain ⟨j, hj⟩ := (run_iff_window hinf L).mpr ⟨a, b, hcard, hall⟩
  exact ⟨j, fun i hi => (sum_dvd_iff _).mpr (hj i hi)⟩

theorem main_iff_H1_and_H2 : (H1 ∧ H2) ↔ type_of% @OMA.S_mse_3230707_c2.main := by
  constructor
  · rintro ⟨h1, h2⟩
    exact main h1 h2
  · intro hm
    refine ⟨?_, ?_⟩
    · intro hinf
      refine Set.infinite_of_forall_exists_gt fun N => ?_
      obtain ⟨j, hj⟩ := hm hinf (N + 2)
      let p := OMA.S_mse_3230707_c2.sexy (j + (N + 1))
      have hmem := Nat.nth_mem_of_infinite hinf (j + (N + 1))
      have hdvd := hj (N + 1) (by omega)
      have hgt : N < p := by
        have hle : j + (N + 1) ≤ p := (Nat.nth_strictMono hinf).le_apply
        omega
      exact ⟨p, ⟨hmem.1, hmem.2, (sum_dvd_iff p).mp hdvd⟩, hgt⟩
    · intro hgood L
      have hinf : {p : ℕ | p.Prime ∧ (p + 6).Prime}.Infinite :=
        hgood.mono fun _ hp => ⟨hp.1, hp.2.1⟩
      obtain ⟨j, hj⟩ := hm hinf L
      exact (run_iff_window hinf L).mp ⟨j, fun i hi => (sum_dvd_iff _).mp (hj i hi)⟩

end OMA.R_mse_3230707_c2_R1
