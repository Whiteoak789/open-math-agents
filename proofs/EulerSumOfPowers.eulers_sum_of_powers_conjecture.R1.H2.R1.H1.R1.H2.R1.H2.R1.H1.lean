import OMAReductions.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1
-- Step EulerSumOfPowers.eulers_sum_of_powers_conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1: combines the child proofs already on main through reduction EulerSumOfPowers.eulers_sum_of_powers_conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.
-- Sources: proofs/EulerSumOfPowers.eulers_sum_of_powers_conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.lean, proofs/EulerSumOfPowers.eulers_sum_of_powers_conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.lean

namespace OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

private def H1 : Prop :=
  ∀ p x y z : ℕ, 600 < p → p ≤ 900 → p.Prime → 5 ≤ p → 0 < x → 0 < y → 0 < z →
    x < z → y < z → x.Coprime y → x.Coprime z → y.Coprime z →
    2 ∣ x * y * z → ¬ p ∣ x → ¬ p ∣ y → ¬ p ∣ z →
    x ^ p + y ^ p ≠ z ^ p

private def H2 : Prop :=
  ∀ p x y z : ℕ, 900 < p → p ≤ 1200 → p.Prime → 5 ≤ p → 0 < x → 0 < y → 0 < z →
    x < z → y < z → x.Coprime y → x.Coprime z → y.Coprime z →
    2 ∣ x * y * z → ¬ p ∣ x → ¬ p ∣ y → ¬ p ∣ z →
    x ^ p + y ^ p ≠ z ^ p
end OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- From proofs/EulerSumOfPowers.eulers_sum_of_powers_conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.lean
section RollupPart1
-- Credit: @Qwert-ly

/-! Sophie Germain's auxiliary prime argument for the first case, for 600 < p ≤ 900. -/

namespace Germain600

private def Auxiliary (p : ℕ) : Prop :=
  ∃ n q : ℕ, q.Prime ∧ p * n = q - 1 ∧ 0 < n ∧
    (p : ZMod q) ^ n ≠ 1 ∧ ∀ t : ZMod q, t ^ n = 1 → (t + 1) ^ n ≠ 1

/- Modular arithmetic for the certificates. -/

private theorem castMod (q a : ℕ) : ((a % q : ℕ) : ZMod q) = (a : ZMod q) := by
  have h := congrArg (fun x : ℕ => (x : ZMod q)) (Nat.mod_add_div a q)
  have hz : (q : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff q q).mpr (dvd_refl q)
  simpa only [Nat.cast_add, Nat.cast_mul, hz, zero_mul, add_zero] using h

private theorem castOne {q : ℕ} [NeZero q] (hq : 1 < q) (a : ℕ) :
    (a : ZMod q) = 1 ↔ a % q = 1 := by
  constructor
  · intro h
    have h' : (a : ZMod q) = ((1 : ℕ) : ZMod q) := h.trans Nat.cast_one.symm
    have hv := congrArg (fun x : ZMod q => x.val) h'
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hq] using hv
  · intro h
    rw [← castMod q a, h, Nat.cast_one]

-- Each step consumes one low bit and makes a single recursive call.
private def checkPowMod (q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k + 1, b, e, acc =>
    checkPowMod q k (b ^ 2 % q) (e / 2) (acc * b ^ (e % 2) % q)

private theorem checkPowMod_spec (q k b e acc : ℕ) (he : e < 2 ^ k) :
    (checkPowMod q k b e acc : ZMod q) = (acc : ZMod q) * (b : ZMod q) ^ e := by
  induction k generalizing b e acc with
  | zero =>
    rw [pow_zero] at he
    have h : e = 0 := by omega
    rw [checkPowMod, h, pow_zero, mul_one]
  | succ k ih =>
    rw [pow_succ] at he
    have h : e / 2 < 2 ^ k := by omega
    rw [checkPowMod, ih _ _ _ h, castMod, castMod, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_pow, mul_assoc, ← pow_mul, ← pow_add, Nat.mod_add_div]

private theorem lucasStep {q : ℕ} [NeZero q] (hq : 1 < q) (hs : q < 2 ^ 16) (b : ℕ)
    (h : checkPowMod q 16 b (q - 1) 1 % q = 1)
    (hd : ∀ r : ℕ, r.Prime → r ∣ q - 1 →
      checkPowMod q 16 b ((q - 1) / r) 1 % q ≠ 1) : q.Prime := by
  have test (e : ℕ) (he : e ≤ q) :
      (b : ZMod q) ^ e = 1 ↔ checkPowMod q 16 b e 1 % q = 1 := by
    rw [← castOne hq, checkPowMod_spec q 16 b e 1 (lt_of_le_of_lt he hs),
      Nat.cast_one, one_mul]
  have ha : (b : ZMod q) ^ (q - 1) = 1 := (test _ (Nat.sub_le q 1)).mpr h
  have hb : ∀ r : ℕ, r.Prime → r ∣ q - 1 → (b : ZMod q) ^ ((q - 1) / r) ≠ 1 := by
    intro r hr hdv he
    exact hd r hr hdv ((test _ ((Nat.div_le_self _ _).trans (Nat.sub_le q 1))).mp he)
  apply lucas_primality
  all_goals
    first
    | exact ha
    | exact hb

private theorem prime20639 : Nat.Prime 20639 := by
  refine lucasStep (by decide) (by decide) 11 (by decide) ?_
  intro r hr hd
  have hf : 20639 - 1 = 2 * 17 * 607 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 17 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 607 by norm_num)] at hd
  rcases hd with ((h | h) | h) <;> subst r <;> decide

private theorem prime10289 : Nat.Prime 10289 := by
  refine lucasStep (by decide) (by decide) 3 (by decide) ?_
  intro r hr hd
  have hf : 10289 - 1 = 2 * 2 * 2 * 2 * 643 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 643 by norm_num)] at hd
  rcases hd with ((((h | h) | h) | h) | h) <;> subst r <;> decide

private theorem prime14543 : Nat.Prime 14543 := by
  refine lucasStep (by decide) (by decide) 5 (by decide) ?_
  intro r hr hd
  have hf : 14543 - 1 = 2 * 11 * 661 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 11 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 661 by norm_num)] at hd
  rcases hd with ((h | h) | h) <;> subst r <;> decide

private theorem prime22433 : Nat.Prime 22433 := by
  refine lucasStep (by decide) (by decide) 3 (by decide) ?_
  intro r hr hd
  have hf : 22433 - 1 = 2 * 2 * 2 * 2 * 2 * 701 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 701 by norm_num)] at hd
  rcases hd with (((((h | h) | h) | h) | h) | h) <;> subst r <;> decide

private theorem prime52571 : Nat.Prime 52571 := by
  refine lucasStep (by decide) (by decide) 2 (by decide) ?_
  intro r hr hd
  have hf : 52571 - 1 = 2 * 5 * 7 * 751 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 5 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 7 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 751 by norm_num)] at hd
  rcases hd with (((h | h) | h) | h) <;> subst r <;> decide

private theorem prime12113 : Nat.Prime 12113 := by
  refine lucasStep (by decide) (by decide) 3 (by decide) ?_
  intro r hr hd
  have hf : 12113 - 1 = 2 * 2 * 2 * 2 * 757 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 757 by norm_num)] at hd
  rcases hd with ((((h | h) | h) | h) | h) <;> subst r <;> decide

private theorem prime15461 : Nat.Prime 15461 := by
  refine lucasStep (by decide) (by decide) 2 (by decide) ?_
  intro r hr hd
  have hf : 15461 - 1 = 2 * 2 * 5 * 773 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 5 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 773 by norm_num)] at hd
  rcases hd with (((h | h) | h) | h) <;> subst r <;> decide

private theorem prime22037 : Nat.Prime 22037 := by
  refine lucasStep (by decide) (by decide) 2 (by decide) ?_
  intro r hr hd
  have hf : 22037 - 1 = 2 * 2 * 7 * 787 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 7 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 787 by norm_num)] at hd
  rcases hd with (((h | h) | h) | h) <;> subst r <;> decide

private theorem prime11159 : Nat.Prime 11159 := by
  refine lucasStep (by decide) (by decide) 7 (by decide) ?_
  intro r hr hd
  have hf : 11159 - 1 = 2 * 7 * 797 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 7 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 797 by norm_num)] at hd
  rcases hd with ((h | h) | h) <;> subst r <;> decide

private theorem prime11579 : Nat.Prime 11579 := by
  refine lucasStep (by decide) (by decide) 2 (by decide) ?_
  intro r hr hd
  have hf : 11579 - 1 = 2 * 7 * 827 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 7 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 827 by norm_num)] at hd
  rcases hd with ((h | h) | h) <;> subst r <;> decide

private theorem prime26849 : Nat.Prime 26849 := by
  refine lucasStep (by decide) (by decide) 3 (by decide) ?_
  intro r hr hd
  have hf : 26849 - 1 = 2 * 2 * 2 * 2 * 2 * 839 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 839 by norm_num)] at hd
  rcases hd with (((((h | h) | h) | h) | h) | h) <;> subst r <;> decide

private theorem prime18899 : Nat.Prime 18899 := by
  refine lucasStep (by decide) (by decide) 2 (by decide) ?_
  intro r hr hd
  have hf : 18899 - 1 = 2 * 11 * 859 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 11 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 859 by norm_num)] at hd
  rcases hd with ((h | h) | h) <;> subst r <;> decide

private theorem prime27617 : Nat.Prime 27617 := by
  refine lucasStep (by decide) (by decide) 3 (by decide) ?_
  intro r hr hd
  have hf : 27617 - 1 = 2 * 2 * 2 * 2 * 2 * 863 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 863 by norm_num)] at hd
  rcases hd with (((((h | h) | h) | h) | h) | h) <;> subst r <;> decide

private theorem prime14033 : Nat.Prime 14033 := by
  refine lucasStep (by decide) (by decide) 3 (by decide) ?_
  intro r hr hd
  have hf : 14033 - 1 = 2 * 2 * 2 * 2 * 877 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 877 by norm_num)] at hd
  rcases hd with ((((h | h) | h) | h) | h) <;> subst r <;> decide

private theorem prime22907 : Nat.Prime 22907 := by
  refine lucasStep (by decide) (by decide) 5 (by decide) ?_
  intro r hr hd
  have hf : 22907 - 1 = 2 * 13 * 881 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 13 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 881 by norm_num)] at hd
  rcases hd with ((h | h) | h) <;> subst r <;> decide

private theorem prime23063 : Nat.Prime 23063 := by
  refine lucasStep (by decide) (by decide) 5 (by decide) ?_
  intro r hr hd
  have hf : 23063 - 1 = 2 * 13 * 887 := by decide
  rw [hf, hr.dvd_mul, hr.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 2 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 13 by norm_num),
    Nat.prime_dvd_prime_iff_eq hr (show Nat.Prime 887 by norm_num)] at hd
  rcases hd with ((h | h) | h) <;> subst r <;> decide

/- Seven bits suffice for the exponents in the root tests. -/

private def checkGenerator (p n q r : ℕ) : Bool :=
  decide (checkPowMod q 7 r n 1 % q = 1 ∧ checkPowMod q 7 p n 1 % q ≠ 1) &&
    (List.range n).all fun i =>
      let t := checkPowMod q 7 r i 1
      decide ((i = 0 ∨ t % q ≠ 1) ∧ checkPowMod q 7 (t + 1) n 1 % q ≠ 1)

-- Distinct powers of the generator account for every root by the degree bound.
private theorem rootGap {q n : ℕ} [Fact q.Prime] (hn : 0 < n) (g : ZMod q)
    (hg : g ^ n = 1)
    (tests : ∀ i : ℕ, i < n → (i = 0 ∨ g ^ i ≠ 1) ∧ (g ^ i + 1) ^ n ≠ 1) :
    ∀ t : ZMod q, t ^ n = 1 → (t + 1) ^ n ≠ 1 := by
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne'] at hg
    exact zero_ne_one hg
  have distinct (i j : ℕ) (hij : i < j) (hj : j < n) (e : g ^ i = g ^ j) : False := by
    have hd := (tests (j - i) (lt_of_le_of_lt (Nat.sub_le j i) hj)).1
    apply hd.resolve_left (Nat.sub_pos_of_lt hij).ne'
    apply mul_left_cancel₀ (pow_ne_zero i hg0)
    rw [← pow_add, Nat.add_sub_of_le hij.le, mul_one, e]
  let f : ℕ → ZMod q := fun i => g ^ i
  let s := (Finset.range n).image f
  let u := (Polynomial.nthRoots n (1 : ZMod q)).toFinset
  have mem (t : ZMod q) : t ∈ u ↔ t ^ n = 1 := by
    simp only [u, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]
  have inj : Set.InjOn f (↑(Finset.range n) : Set ℕ) := by
    intro i hi j hj e
    rcases lt_trichotomy i j with h | h | h
    · exact (distinct i j h (Finset.mem_range.mp hj) e).elim
    · exact h
    · exact (distinct j i h (Finset.mem_range.mp hi) e.symm).elim
  have hs : s.card = n := by
    rw [Finset.card_image_iff.mpr inj, Finset.card_range]
  have hu : u.card ≤ n := by
    calc
      u.card ≤ (Polynomial.nthRoots n (1 : ZMod q)).card := by
        apply Multiset.toFinset_card_le
      _ ≤ n := by apply Polynomial.card_nthRoots
  have sub : s ⊆ u := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    apply (mem _).mpr
    change (g ^ i) ^ n = 1
    rw [← pow_mul, mul_comm i n, pow_mul, hg, one_pow]
  have eq : s = u := Finset.eq_of_subset_of_card_le sub (hu.trans hs.ge)
  intro t ht
  have hts : t ∈ s := by rwa [eq, mem]
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hts
  exact (tests i (Finset.mem_range.mp hi)).2

private theorem certify (p n q r : ℕ) (hq : q.Prime)
    (hm : p * n = q - 1) (hn : 0 < n) (hs : n < 2 ^ 7)
    (hc : checkGenerator p n q r = true) : Auxiliary p := by
  let : Fact q.Prime := ⟨hq⟩
  have test (x e : ℕ) (he : e ≤ n) :
      (x : ZMod q) ^ e = 1 ↔ checkPowMod q 7 x e 1 % q = 1 := by
    rw [← castOne hq.one_lt, checkPowMod_spec q 7 x e 1 (lt_of_le_of_lt he hs),
      Nat.cast_one, one_mul]
  rw [checkGenerator, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hr, hp⟩, hall⟩ := hc
  refine ⟨n, q, hq, hm, hn, fun h => hp ((test p n le_rfl).mp h), ?_⟩
  apply rootGap hn (r : ZMod q) ((test r n le_rfl).mpr hr)
  intro i hi
  have h := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
  obtain ⟨hord, hgap⟩ := of_decide_eq_true h
  constructor
  · rcases hord with h0 | hne
    · exact Or.inl h0
    · exact Or.inr fun he => hne ((test r i hi.le).mp he)
  · intro he
    apply hgap
    apply (test (checkPowMod q 7 r i 1 + 1) n le_rfl).mp
    rw [Nat.cast_add, Nat.cast_one, checkPowMod_spec q 7 r i 1 (lt_trans hi hs),
      Nat.cast_one, one_mul]
    exact he

private theorem aux601 : Auxiliary 601 := by
  exact certify 601 10 6011 672 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux607 : Auxiliary 607 := by
  exact certify 607 34 20639 15695 prime20639
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux613 : Auxiliary 613 := by
  exact certify 613 10 6131 5472 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux617 : Auxiliary 617 := by
  exact certify 617 8 4937 95 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux619 : Auxiliary 619 := by
  exact certify 619 4 2477 915 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux631 : Auxiliary 631 := by
  exact certify 631 10 6311 1654 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux641 : Auxiliary 641 := by
  exact certify 641 2 1283 1282 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux643 : Auxiliary 643 := by
  exact certify 643 16 10289 10172 prime10289
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux647 : Auxiliary 647 := by
  exact certify 647 14 9059 7332 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux653 : Auxiliary 653 := by
  exact certify 653 2 1307 1306 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux659 : Auxiliary 659 := by
  exact certify 659 2 1319 1318 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux661 : Auxiliary 661 := by
  exact certify 661 22 14543 4835 prime14543
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux673 : Auxiliary 673 := by
  exact certify 673 4 2693 1834 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux677 : Auxiliary 677 := by
  exact certify 677 8 5417 979 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux683 : Auxiliary 683 := by
  exact certify 683 2 1367 1366 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux691 : Auxiliary 691 := by
  exact certify 691 10 6911 761 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux701 : Auxiliary 701 := by
  exact certify 701 32 22433 4329 prime22433
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux709 : Auxiliary 709 := by
  exact certify 709 4 2837 416 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux719 : Auxiliary 719 := by
  exact certify 719 2 1439 1438 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux727 : Auxiliary 727 := by
  exact certify 727 4 2909 2031 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux733 : Auxiliary 733 := by
  exact certify 733 10 7331 6488 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux739 : Auxiliary 739 := by
  exact certify 739 4 2957 1222 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux743 : Auxiliary 743 := by
  exact certify 743 2 1487 1486 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux751 : Auxiliary 751 := by
  exact certify 751 70 52571 2317 prime52571
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux757 : Auxiliary 757 := by
  exact certify 757 16 12113 5269 prime12113
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux761 : Auxiliary 761 := by
  exact certify 761 2 1523 1522 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux769 : Auxiliary 769 := by
  exact certify 769 10 7691 6688 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux773 : Auxiliary 773 := by
  exact certify 773 20 15461 9161 prime15461
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux787 : Auxiliary 787 := by
  exact certify 787 28 22037 10628 prime22037
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux797 : Auxiliary 797 := by
  exact certify 797 14 11159 1591 prime11159
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux809 : Auxiliary 809 := by
  exact certify 809 2 1619 1618 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux811 : Auxiliary 811 := by
  exact certify 811 10 8111 837 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux821 : Auxiliary 821 := by
  exact certify 821 8 6569 736 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux823 : Auxiliary 823 := by
  exact certify 823 10 8231 3857 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux827 : Auxiliary 827 := by
  exact certify 827 14 11579 2182 prime11579
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux829 : Auxiliary 829 := by
  exact certify 829 10 8291 4181 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux839 : Auxiliary 839 := by
  exact certify 839 32 26849 23191 prime26849
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux853 : Auxiliary 853 := by
  exact certify 853 4 3413 1942 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux857 : Auxiliary 857 := by
  exact certify 857 8 6857 6261 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux859 : Auxiliary 859 := by
  exact certify 859 22 18899 5238 prime18899
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux863 : Auxiliary 863 := by
  exact certify 863 32 27617 808 prime27617
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux877 : Auxiliary 877 := by
  exact certify 877 16 14033 8500 prime14033
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux881 : Auxiliary 881 := by
  exact certify 881 26 22907 10551 prime22907
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux883 : Auxiliary 883 := by
  exact certify 883 4 3533 548 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux887 : Auxiliary 887 := by
  exact certify 887 26 23063 3368 prime23063
    (by decide) (by decide) (by decide) (by decide +kernel)

/- Each interval has five primes. Every omitted number has a proper divisor. -/

private def covered (ps : List ℕ) (k : ℕ) : Bool :=
  decide (k ∈ ps) ||
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29].any (fun d => decide (1 < d ∧ d < k ∧ d ∣ k))

private theorem cover {p : ℕ} (a len : ℕ) (ps : List ℕ)
    (lo : a < p) (hi : p ≤ a + len) (hp : p.Prime)
    (h : (List.range len).all (fun i => covered ps (i + (a + 1))) = true) :
    p ∈ ps := by
  have hm : p - (a + 1) ∈ List.range len := List.mem_range.mpr (by omega)
  have ht : covered ps (p - (a + 1) + (a + 1)) = true := List.all_eq_true.mp h _ hm
  rw [Nat.sub_add_cancel lo] at ht
  unfold covered at ht
  rcases Bool.or_eq_true_iff.mp ht with hmem | hd
  · exact of_decide_eq_true hmem
  · obtain ⟨d, _, hd⟩ := List.any_eq_true.mp hd
    obtain ⟨hd1, hdp, hdv⟩ := of_decide_eq_true hd
    exact (((Nat.dvd_prime hp).mp hdv).elim hd1.ne' hdp.ne).elim

private theorem band600 {p : ℕ} (lo : 600 < p) (hi : p ≤ 620) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover 600 20 [601, 607, 613, 617, 619] lo hi hp (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact aux601
  · exact aux607
  · exact aux613
  · exact aux617
  · exact aux619

private theorem band620 {p : ℕ} (lo : 620 < p) (hi : p ≤ 655) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover 620 35 [631, 641, 643, 647, 653] lo hi hp (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact aux631
  · exact aux641
  · exact aux643
  · exact aux647
  · exact aux653

private theorem band655 {p : ℕ} (lo : 655 < p) (hi : p ≤ 685) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover 655 30 [659, 661, 673, 677, 683] lo hi hp (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact aux659
  · exact aux661
  · exact aux673
  · exact aux677
  · exact aux683

private theorem band685 {p : ℕ} (lo : 685 < p) (hi : p ≤ 730) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover 685 45 [691, 701, 709, 719, 727] lo hi hp (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact aux691
  · exact aux701
  · exact aux709
  · exact aux719
  · exact aux727

private theorem band730 {p : ℕ} (lo : 730 < p) (hi : p ≤ 760) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover 730 30 [733, 739, 743, 751, 757] lo hi hp (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact aux733
  · exact aux739
  · exact aux743
  · exact aux751
  · exact aux757

private theorem band760 {p : ℕ} (lo : 760 < p) (hi : p ≤ 800) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover 760 40 [761, 769, 773, 787, 797] lo hi hp (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact aux761
  · exact aux769
  · exact aux773
  · exact aux787
  · exact aux797

private theorem band800 {p : ℕ} (lo : 800 < p) (hi : p ≤ 828) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover 800 28 [809, 811, 821, 823, 827] lo hi hp (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact aux809
  · exact aux811
  · exact aux821
  · exact aux823
  · exact aux827

private theorem band828 {p : ℕ} (lo : 828 < p) (hi : p ≤ 860) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover 828 32 [829, 839, 853, 857, 859] lo hi hp (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact aux829
  · exact aux839
  · exact aux853
  · exact aux857
  · exact aux859

private theorem band860 {p : ℕ} (lo : 860 < p) (hi : p ≤ 900) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover 860 40 [863, 877, 881, 883, 887] lo hi hp (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact aux863
  · exact aux877
  · exact aux881
  · exact aux883
  · exact aux887

private theorem inBand {p : ℕ} (lo : 600 < p) (hi : p ≤ 900) (hp : p.Prime) :
    Auxiliary p := by
  by_cases h620 : p ≤ 620
  · exact band600 lo h620 hp
  by_cases h655 : p ≤ 655
  · exact band620 (Nat.lt_of_not_ge h620) h655 hp
  by_cases h685 : p ≤ 685
  · exact band655 (Nat.lt_of_not_ge h655) h685 hp
  by_cases h730 : p ≤ 730
  · exact band685 (Nat.lt_of_not_ge h685) h730 hp
  by_cases h760 : p ≤ 760
  · exact band730 (Nat.lt_of_not_ge h730) h760 hp
  by_cases h800 : p ≤ 800
  · exact band760 (Nat.lt_of_not_ge h760) h800 hp
  by_cases h828 : p ≤ 828
  · exact band800 (Nat.lt_of_not_ge h800) h828 hp
  by_cases h860 : p ≤ 860
  · exact band828 (Nat.lt_of_not_ge h828) h860 hp
  exact band860 (Nat.lt_of_not_ge h860) hi hp

/- Coprime factors of a power. Remove a prime from the base at each step. -/

private theorem splitNat {p : ℕ} (hp : 0 < p) (c : ℕ) :
    ∀ a b : ℕ, 0 < c → a * b = c ^ p → (∀ r : ℕ, r.Prime → r ∣ a → r ∣ b → False) →
      ∃ u v : ℕ, a = u ^ p ∧ b = v ^ p := by
  induction c using Nat.strongRecOn
  rename_i c ih
  intro a b hc he cop
  by_cases h1 : c = 1
  · rw [h1, one_pow] at he
    have ha := Nat.eq_one_of_dvd_one (show a ∣ 1 from ⟨b, he.symm⟩)
    rw [ha, one_mul] at he
    exact ⟨1, 1, by rw [one_pow, ha], by rw [one_pow, he]⟩
  obtain ⟨r, hr, d, hd⟩ := Nat.exists_prime_and_dvd h1
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hd
    exact hc.ne' hd
  have hlt : d < c := by
    rw [hd]
    exact lt_of_eq_of_lt (one_mul d).symm (Nat.mul_lt_mul_of_pos_right hr.one_lt hd0)
  rw [hd, mul_pow] at he
  have hdv : r ^ p ∣ a * b := ⟨d ^ p, he⟩
  have hrp : 0 < r ^ p := pow_pos hr.pos _
  have hrab : r ∣ a * b := dvd_trans (dvd_pow_self r hp.ne') hdv
  rcases hr.dvd_mul.mp hrab with ha | hb
  · have hcop := hr.coprime_iff_not_dvd.mpr (cop r hr ha)
    obtain ⟨a', ha'⟩ := (hcop.pow_left p).dvd_of_dvd_mul_right hdv
    rw [ha', mul_assoc] at he
    obtain ⟨u, v, hu, hv⟩ := ih d hlt a' b hd0
      (Nat.eq_of_mul_eq_mul_left hrp he)
      (fun s hs hsa hsb => cop s hs (dvd_trans hsa (by rw [ha']; exact dvd_mul_left _ _)) hsb)
    exact ⟨r * u, v, by rw [mul_pow, ← hu, ha'], hv⟩
  · have hcop := hr.coprime_iff_not_dvd.mpr (fun ha => cop r hr ha hb)
    obtain ⟨b', hb'⟩ := (hcop.pow_left p).dvd_of_dvd_mul_left hdv
    rw [hb', mul_left_comm] at he
    obtain ⟨u, v, hu, hv⟩ := ih d hlt a b' hd0
      (Nat.eq_of_mul_eq_mul_left hrp he)
      (fun s hs hsa hsb => cop s hs hsa (dvd_trans hsb (by rw [hb']; exact dvd_mul_left _ _)))
    exact ⟨u, r * v, hu, by rw [mul_pow, ← hv, hb']⟩

private theorem absSign (a : ℤ) : (a.natAbs : ℤ) = a ∨ (a.natAbs : ℤ) = -a := by
  cases a with
  | ofNat _ => exact Or.inl rfl
  | negSucc _ => exact Or.inr rfl

private theorem signedPower {p u : ℕ} {a : ℤ} (ho : Odd p) (ha : a.natAbs = u ^ p) :
    ∃ t : ℤ, a = t ^ p := by
  have h := absSign a
  rw [ha, Nat.cast_pow] at h
  rcases h with h | h
  · exact ⟨u, h.symm⟩
  · exact ⟨-(u : ℤ), by rw [ho.neg_pow, h, neg_neg]⟩

private theorem zeroCast (q : ℕ) (a : ℤ) : (a : ZMod q) = 0 ↔ q ∣ a.natAbs := by
  rw [← ZMod.natCast_eq_zero_iff]
  rcases absSign a with h | h
  · have e := congrArg (fun x : ℤ => (x : ZMod q)) h
    simp only [Int.cast_natCast] at e
    rw [e]
  · have e := congrArg (fun x : ℤ => (x : ZMod q)) h
    simp only [Int.cast_natCast, Int.cast_neg] at e
    rw [e, neg_eq_zero]

-- The quotient of b ^ p - (-c) ^ p by b + c, including its value at b = -c.
private def quotient (b c : ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => b ^ k + (-c) * quotient b c k

private theorem quotient_mul (b c : ℤ) (p : ℕ) :
    (b + c) * quotient b c p = b ^ p - (-c) ^ p := by
  induction p with
  | zero => simp [quotient]
  | succ k ih =>
    rw [quotient, pow_succ, pow_succ, mul_add, mul_left_comm (b + c) (-c), ih]
    ring

private theorem quotient_cast {q p : ℕ} {b c : ℤ} (hp : 0 < p)
    (h : (b : ZMod q) + (c : ZMod q) = 0) :
    (quotient b c p : ZMod q) = (p : ZMod q) * (b : ZMod q) ^ (p - 1) := by
  have he : -(c : ZMod q) = (b : ZMod q) := by
    linear_combination -h
  cases p with
  | zero => exact (lt_irrefl _ hp).elim
  | succ k =>
    clear hp
    change (quotient b c k.succ : ZMod q) = (k.succ : ZMod q) * (b : ZMod q) ^ k
    induction k with
    | zero => simp [quotient]
    | succ k ih =>
      rw [quotient, Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_neg, he, ih]
      simp only [Nat.cast_succ, pow_succ]
      ring

private theorem noCommon {x y : ℕ} (h : x.Coprime y) {r : ℕ} (hr : r.Prime)
    (hx : r ∣ x) (hy : r ∣ y) : False := by
  have hd := Nat.dvd_gcd hx hy
  rw [h.gcd_eq_one] at hd
  exact hr.ne_one (Nat.eq_one_of_dvd_one hd)

private theorem factorPair {p : ℕ} {a b c : ℤ} (hp : p.Prime) (ho : Odd p)
    (he : a ^ p + b ^ p + c ^ p = 0) (ha : ¬ p ∣ a.natAbs)
    (hbc : b.natAbs.Coprime c.natAbs) :
    (∃ t : ℤ, b + c = t ^ p) ∧ (∃ t : ℤ, quotient b c p = t ^ p) := by
  have eq : (b + c) * quotient b c p = -(a ^ p) := by
    rw [quotient_mul, ho.neg_pow]
    linear_combination he
  have prod : (b + c).natAbs * (quotient b c p).natAbs = a.natAbs ^ p := by
    rw [← Int.natAbs_mul, eq, Int.natAbs_neg, Int.natAbs_pow]
  have pos : 0 < a.natAbs := Nat.pos_of_ne_zero fun h => ha (h.symm ▸ dvd_zero p)
  have cop (r : ℕ) (hr : r.Prime) (hs : r ∣ (b + c).natAbs)
      (hd : r ∣ (quotient b c p).natAbs) : False := by
    let : Fact r.Prime := ⟨hr⟩
    have hz := (zeroCast r _).mpr hs
    rw [Int.cast_add] at hz
    have hb : (b : ZMod r) ≠ 0 := by
      intro hb
      rw [hb, zero_add] at hz
      exact noCommon hbc hr ((zeroCast r _).mp hb) ((zeroCast r _).mp hz)
    have hv := (zeroCast r _).mpr hd
    rw [quotient_cast hp.pos hz] at hv
    have hrp := (mul_eq_zero.mp hv).resolve_right (pow_ne_zero _ hb)
    rw [ZMod.natCast_eq_zero_iff] at hrp
    have er := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
    have hra : r ∣ a.natAbs ^ p := prod ▸ dvd_mul_of_dvd_left hs (quotient b c p).natAbs
    exact ha (er ▸ hr.dvd_of_dvd_pow hra)
  obtain ⟨u, v, hu, hv⟩ := splitNat hp.pos _ _ _ pos prod cop
  exact ⟨signedPower ho hu, signedPower ho hv⟩

/- The two uses of the consecutive-root obstruction. -/

private theorem incompatible {q n : ℕ} [Fact q.Prime] (hn : 0 < n)
    (gap : ∀ t : ZMod q, t ^ n = 1 → (t + 1) ^ n ≠ 1)
    {x y : ZMod q} (hx : x ^ n = 1) (hy : y ^ n = 1) (hs : (x + y) ^ n = 1) :
    False := by
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne'] at hy
    exact zero_ne_one hy
  apply gap (x / y) (by rw [div_pow, hx, hy, div_one])
  have h : x / y + 1 = (x + y) / y := by rw [add_div, div_self hy0]
  rw [h, div_pow, hs, hy, div_one]

private theorem powerRoot {p n q : ℕ} [Fact q.Prime] (hm : p * n = q - 1)
    {x : ZMod q} (hx : x ≠ 0) : (x ^ p) ^ n = 1 := by
  rw [← pow_mul, hm]
  apply ZMod.pow_card_sub_one_eq_one
  exact hx

private theorem intRoot {p n q : ℕ} [Fact q.Prime] (hp : 0 < p) (hm : p * n = q - 1)
    {x : ℤ} (ht : ∃ t : ℤ, x = t ^ p) (hx : (x : ZMod q) ≠ 0) :
    (x : ZMod q) ^ n = 1 := by
  obtain ⟨t, rfl⟩ := ht
  rw [Int.cast_pow] at hx ⊢
  exact powerRoot hm (fun h => hx (by rw [h, zero_pow hp.ne']))

private theorem atZero {p n q : ℕ} [Fact q.Prime] (hp : 0 < p)
    (hm : p * n = q - 1) (hn : 0 < n) (out : (p : ZMod q) ^ n ≠ 1)
    (gap : ∀ t : ZMod q, t ^ n = 1 → (t + 1) ^ n ≠ 1)
    {a b c : ℤ} (ha : (a : ZMod q) = 0) (hb : (b : ZMod q) ≠ 0)
    (hc : (c : ZMod q) ≠ 0) (hab : ∃ t : ℤ, a + b = t ^ p)
    (hca : ∃ t : ℤ, c + a = t ^ p) (hbc : ∃ t : ℤ, b + c = t ^ p)
    (hd : ∃ t : ℤ, quotient b c p = t ^ p) : False := by
  have rb : (b : ZMod q) ^ n = 1 := by
    have h := intRoot hp hm hab (by rw [Int.cast_add, ha, zero_add]; exact hb)
    rwa [Int.cast_add, ha, zero_add] at h
  have rc : (c : ZMod q) ^ n = 1 := by
    have h := intRoot hp hm hca (by rw [Int.cast_add, ha, add_zero]; exact hc)
    rwa [Int.cast_add, ha, add_zero] at h
  have hs : (b : ZMod q) + (c : ZMod q) = 0 := by
    by_contra h
    have r := intRoot hp hm hbc (by rw [Int.cast_add]; exact h)
    rw [Int.cast_add] at r
    exact incompatible hn gap rb rc r
  have hpq : p < q := by
    have hle : p ≤ p * n := Nat.le_mul_of_pos_right p hn
    omega
  have hpn : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => (not_le_of_gt hpq) (Nat.le_of_dvd hp h)
  have hd0 : (quotient b c p : ZMod q) ≠ 0 := by
    rw [quotient_cast hp hs]
    exact mul_ne_zero hpn (pow_ne_zero _ hb)
  have r := intRoot hp hm hd hd0
  rw [quotient_cast hp hs, mul_pow, ← pow_mul, mul_comm (p - 1) n, pow_mul,
    rb, one_pow, mul_one] at r
  exact out r

private theorem germain {p : ℕ} (hp : p.Prime) (ho : Odd p) (aux : Auxiliary p)
    {a b c : ℤ} (he : a ^ p + b ^ p + c ^ p = 0)
    (hab : a.natAbs.Coprime b.natAbs) (hbc : b.natAbs.Coprime c.natAbs)
    (hca : c.natAbs.Coprime a.natAbs)
    (pa : ¬ p ∣ a.natAbs) (pb : ¬ p ∣ b.natAbs) (pc : ¬ p ∣ c.natAbs) : False := by
  obtain ⟨n, q, hq, hm, hn, out, gap⟩ := aux
  let : Fact q.Prime := ⟨hq⟩
  have e₁ : b ^ p + c ^ p + a ^ p = 0 := by linear_combination he
  have e₂ : c ^ p + a ^ p + b ^ p = 0 := by linear_combination he
  obtain ⟨sbc, da⟩ := factorPair hp ho he pa hbc
  obtain ⟨sca, db⟩ := factorPair hp ho e₁ pb hca
  obtain ⟨sab, dc⟩ := factorPair hp ho e₂ pc hab
  have sep {x y : ℤ} (h : x.natAbs.Coprime y.natAbs)
      (hx : (x : ZMod q) = 0) (hy : (y : ZMod q) = 0) : False :=
    noCommon h hq ((zeroCast q x).mp hx) ((zeroCast q y).mp hy)
  by_cases ha : (a : ZMod q) = 0
  · exact atZero hp.pos hm hn out gap ha (sep hab ha) (sep hca.symm ha) sab sca sbc da
  by_cases hb : (b : ZMod q) = 0
  · exact atZero hp.pos hm hn out gap hb (sep hbc hb) ha sbc sab sca db
  by_cases hc : (c : ZMod q) = 0
  · exact atZero hp.pos hm hn out gap hc ha hb sca sbc sab dc
  have h := congrArg (fun x : ℤ => (x : ZMod q)) he
  simp only [Int.cast_add, Int.cast_pow, Int.cast_zero] at h
  have hs : (a : ZMod q) ^ p + (b : ZMod q) ^ p = (-(c : ZMod q)) ^ p := by
    rw [ho.neg_pow]
    linear_combination h
  apply incompatible hn gap (powerRoot hm ha) (powerRoot hm hb)
  rw [hs]
  exact powerRoot hm (neg_ne_zero.mpr hc)

end Germain600

open Germain600 in
private theorem rollup_child_1 :
    OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro p x y z lo hi hp _ _ _ _ _ _ hxy hxz hyz _ px py pz he
  have ho := hp.odd_of_ne_two (by omega)
  have hs : (x : ℤ) ^ p + (y : ℤ) ^ p + (-(z : ℤ)) ^ p = 0 := by
    have h : (x : ℤ) ^ p + (y : ℤ) ^ p = (z : ℤ) ^ p := by exact_mod_cast he
    rw [ho.neg_pow, h, add_neg_cancel]
  exact germain hp ho (inBand lo hi hp) hs (by simpa using hxy)
    (by simpa using hyz) (by simpa using hxz.symm)
    (by simpa using px) (by simpa using py) (by simpa using pz)
end RollupPart1

-- From proofs/EulerSumOfPowers.eulers_sum_of_powers_conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.lean
section RollupPart2
-- Credit: @Qwert-ly

/-! Sophie Germain's auxiliary prime argument for the first case, for 900 < p ≤ 1200. -/

namespace Germain900

private def Auxiliary (p : ℕ) : Prop :=
  ∃ n q : ℕ, q.Prime ∧ p * n = q - 1 ∧ 0 < n ∧
    (p : ZMod q) ^ n ≠ 1 ∧ ∀ t : ZMod q, t ^ n = 1 → (t + 1) ^ n ≠ 1

/- Modular arithmetic for the certificates. -/

private theorem castMod (q a : ℕ) : ((a % q : ℕ) : ZMod q) = (a : ZMod q) := by
  have h := congrArg (fun x : ℕ => (x : ZMod q)) (Nat.mod_add_div a q)
  have hz : (q : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff q q).mpr (dvd_refl q)
  simpa only [Nat.cast_add, Nat.cast_mul, hz, zero_mul, add_zero] using h

private theorem castOne {q : ℕ} [NeZero q] (hq : 1 < q) (a : ℕ) :
    (a : ZMod q) = 1 ↔ a % q = 1 := by
  constructor
  · intro h
    have h' : (a : ZMod q) = ((1 : ℕ) : ZMod q) := h.trans Nat.cast_one.symm
    have hv := congrArg (fun x : ZMod q => x.val) h'
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hq] using hv
  · intro h
    rw [← castMod q a, h, Nat.cast_one]

-- Each step consumes one low bit and makes a single recursive call.
private def checkPowMod (q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k + 1, b, e, acc =>
    checkPowMod q k (b ^ 2 % q) (e / 2) (acc * b ^ (e % 2) % q)

private theorem checkPowMod_spec (q k b e acc : ℕ) (he : e < 2 ^ k) :
    (checkPowMod q k b e acc : ZMod q) = (acc : ZMod q) * (b : ZMod q) ^ e := by
  induction k generalizing b e acc with
  | zero =>
    rw [pow_zero] at he
    have h : e = 0 := by omega
    rw [checkPowMod, h, pow_zero, mul_one]
  | succ k ih =>
    rw [pow_succ] at he
    have h : e / 2 < 2 ^ k := by omega
    rw [checkPowMod, ih _ _ _ h, castMod, castMod, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_pow, mul_assoc, ← pow_mul, ← pow_add, Nat.mod_add_div]

private theorem lucasStep {q : ℕ} [NeZero q] (hq : 1 < q) (hs : q < 2 ^ 16) (b : ℕ)
    (h : checkPowMod q 16 b (q - 1) 1 % q = 1)
    (hd : ∀ r : ℕ, r.Prime → r ∣ q - 1 →
      checkPowMod q 16 b ((q - 1) / r) 1 % q ≠ 1) : q.Prime := by
  have test (e : ℕ) (he : e ≤ q) :
      (b : ZMod q) ^ e = 1 ↔ checkPowMod q 16 b e 1 % q = 1 := by
    rw [← castOne hq, checkPowMod_spec q 16 b e 1 (lt_of_le_of_lt he hs),
      Nat.cast_one, one_mul]
  have ha : (b : ZMod q) ^ (q - 1) = 1 := (test _ (Nat.sub_le q 1)).mpr h
  have hb : ∀ r : ℕ, r.Prime → r ∣ q - 1 → (b : ZMod q) ^ ((q - 1) / r) ≠ 1 := by
    intro r hr hdv he
    exact hd r hr hdv ((test _ ((Nat.div_le_self _ _).trans (Nat.sub_le q 1))).mp he)
  exact lucas_primality q (b : ZMod q) ha hb

-- In this band every large q has q - 1 = 2 ^ s * d * p with d prime.
private theorem lucasCert (q b s d p : ℕ) (hq : 1 < q) (hs : q < 2 ^ 16)
    (hd : d.Prime) (hp : p.Prime) (hf : q - 1 = 2 ^ s * d * p)
    (h : checkPowMod q 16 b (q - 1) 1 % q = 1)
    (h₂ : checkPowMod q 16 b ((q - 1) / 2) 1 % q ≠ 1)
    (h₃ : checkPowMod q 16 b ((q - 1) / d) 1 % q ≠ 1)
    (h₄ : checkPowMod q 16 b ((q - 1) / p) 1 % q ≠ 1) : q.Prime := by
  have : NeZero q := ⟨by omega⟩
  refine lucasStep hq hs b h ?_
  intro r hr hrq
  rw [hf, hr.dvd_mul, hr.dvd_mul] at hrq
  rcases hrq with (hpow | hrd) | hrp
  · have he := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hpow)
    rw [he]
    exact h₂
  · rw [(Nat.prime_dvd_prime_iff_eq hr hd).mp hrd]
    exact h₃
  · rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp hrp]
    exact h₄

private theorem prime30839 : Nat.Prime 30839 :=
  lucasCert 30839 7 1 17 907 (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime15473 : Nat.Prime 15473 :=
  lucasCert 15473 3 3 2 967 (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime19421 : Nat.Prime 19421 :=
  lucasCert 19421 3 2 5 971 (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime13763 : Nat.Prime 13763 :=
  lucasCert 13763 2 1 7 983 (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime21803 : Nat.Prime 21803 :=
  lucasCert 21803 2 1 11 991 (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime10091 : Nat.Prime 10091 :=
  lucasCert 10091 2 1 5 1009 (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime10211 : Nat.Prime 10211 :=
  lucasCert 10211 6 1 5 1021 (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime29429 : Nat.Prime 29429 :=
  lucasCert 29429 2 2 7 1051 (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime21221 : Nat.Prime 21221 :=
  lucasCert 21221 2 2 5 1061 (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime10691 : Nat.Prime 10691 :=
  lucasCert 10691 2 1 5 1069 (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime21821 : Nat.Prime 21821 :=
  lucasCert 21821 2 2 5 1091 (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime15359 : Nat.Prime 15359 :=
  lucasCert 15359 11 1 7 1097 (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime15527 : Nat.Prime 15527 :=
  lucasCert 15527 5 1 7 1109 (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime11171 : Nat.Prime 11171 :=
  lucasCert 11171 2 1 5 1117 (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime25367 : Nat.Prime 25367 :=
  lucasCert 25367 5 1 11 1153 (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime37217 : Nat.Prime 37217 :=
  lucasCert 37217 3 4 2 1163 (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime25763 : Nat.Prime 25763 :=
  lucasCert 25763 5 1 11 1171 (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime30707 : Nat.Prime 30707 :=
  lucasCert 30707 2 1 13 1181 (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime16703 : Nat.Prime 16703 :=
  lucasCert 16703 5 1 7 1193 (by decide) (by decide) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/- Six bits suffice for k and every exponent in the generator test. -/

private def residue (q b e : ℕ) : ℕ := checkPowMod q 6 b e 1

private def checkGenerator (p k q r : ℕ) : Bool :=
  decide (residue q r k % q = 1 ∧ residue q p k % q ≠ 1) &&
    (List.range k).all fun i =>
      decide ((i = 0 ∨ residue q r i % q ≠ 1) ∧ residue q (residue q r i + 1) k % q ≠ 1)

private theorem certify (p k q r : ℕ) (hq : q.Prime) (hm : p * k = q - 1)
    (hk : 0 < k) (hs : k < 2 ^ 6) (hc : checkGenerator p k q r = true) :
    Auxiliary p := by
  have : Fact q.Prime := ⟨hq⟩
  have power (b e : ℕ) (he : e ≤ k) : (residue q b e : ZMod q) = (b : ZMod q) ^ e := by
    rw [residue, checkPowMod_spec q 6 b e 1 (lt_of_le_of_lt he hs), Nat.cast_one, one_mul]
  have test (b e : ℕ) (he : e ≤ k) :
      (b : ZMod q) ^ e = 1 ↔ residue q b e % q = 1 := by
    rw [← castOne hq.one_lt, power b e he]
  rw [checkGenerator, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hr := (test r k le_rfl).mpr hc.1.1
  refine ⟨k, q, hq, hm, hk, fun h => hc.1.2 ((test p k le_rfl).mp h), ?_⟩
  have row (i : ℕ) (hi : i < k) :
      (i = 0 ∨ (r : ZMod q) ^ i ≠ 1) ∧ ((r : ZMod q) ^ i + 1) ^ k ≠ 1 := by
    have h := of_decide_eq_true (List.all_eq_true.mp hc.2 i (List.mem_range.mpr hi))
    constructor
    · rcases h.1 with h0 | hn
      · exact Or.inl h0
      · exact Or.inr fun he => hn ((test r i hi.le).mp he)
    · intro he
      apply h.2
      apply (test (residue q r i + 1) k le_rfl).mp
      rw [Nat.cast_add, Nat.cast_one, power r i hi.le]
      exact he
  -- Equal powers at two distinct indices would give a smaller positive period.
  let f : ℕ → ZMod q := fun i => (r : ZMod q) ^ i
  have root (i : ℕ) : (f i) ^ k = 1 := by
    dsimp only [f]
    rw [← pow_mul, Nat.mul_comm i k, pow_mul, hr, one_pow]
  have sep {i j : ℕ} (hij : i < j) (hj : j < k) (he : f i = f j) : False := by
    have hn : f i ≠ 0 := by
      intro hz
      have h := root i
      rw [hz, zero_pow hk.ne'] at h
      exact zero_ne_one h
    have eq : f i * (r : ZMod q) ^ (j - i) = f i * 1 := by
      calc
        _ = f j := by
          dsimp only [f]
          rw [← pow_add, Nat.add_sub_of_le hij.le]
        _ = f i * 1 := by rw [mul_one]; exact he.symm
    have h := (row (j - i) (lt_of_le_of_lt (Nat.sub_le j i) hj)).1
    exact (h.resolve_left (Nat.sub_pos_of_lt hij).ne') (mul_left_cancel₀ hn eq)
  have inj : Set.InjOn f (↑(Finset.range k) : Set ℕ) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact (sep h (Finset.mem_range.mp hj) he).elim
    · exact h
    · exact (sep h (Finset.mem_range.mp hi) he.symm).elim
  -- The polynomial root bound makes the list of k distinct powers exhaustive.
  let s := (Finset.range k).image f
  let u := (Polynomial.nthRoots k (1 : ZMod q)).toFinset
  have mem (t : ZMod q) : t ∈ u ↔ t ^ k = 1 := by
    simp only [u, Multiset.mem_toFinset, Polynomial.mem_nthRoots hk]
  have hcard : s.card = k := by
    rw [Finset.card_image_iff.mpr inj, Finset.card_range]
  have hu : u.card ≤ k := by
    calc
      u.card ≤ (Polynomial.nthRoots k (1 : ZMod q)).card := by
        apply Multiset.toFinset_card_le
      _ ≤ k := by apply Polynomial.card_nthRoots
  have sub : s ⊆ u := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact (mem _).mpr (root i)
  have eq : s = u := Finset.eq_of_subset_of_card_le sub (hu.trans hcard.ge)
  intro t ht
  have hts : t ∈ s := by rwa [eq, mem]
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hts
  exact (row i (Finset.mem_range.mp hi)).2

private theorem aux907 : Auxiliary 907 :=
  certify 907 34 30839 30833 prime30839
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux911 : Auxiliary 911 :=
  certify 911 2 1823 1822 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux919 : Auxiliary 919 :=
  certify 919 4 3677 1309 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux929 : Auxiliary 929 :=
  certify 929 8 7433 146 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux937 : Auxiliary 937 :=
  certify 937 10 9371 3255 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux941 : Auxiliary 941 :=
  certify 941 8 7529 7237 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux947 : Auxiliary 947 :=
  certify 947 8 7577 5103 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux953 : Auxiliary 953 :=
  certify 953 2 1907 1906 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux967 : Auxiliary 967 :=
  certify 967 16 15473 2105 prime15473
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux971 : Auxiliary 971 :=
  certify 971 20 19421 3375 prime19421
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux977 : Auxiliary 977 :=
  certify 977 8 7817 6862 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux983 : Auxiliary 983 :=
  certify 983 14 13763 2490 prime13763
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux991 : Auxiliary 991 :=
  certify 991 22 21803 10394 prime21803
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux997 : Auxiliary 997 :=
  certify 997 4 3989 481 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1009 : Auxiliary 1009 :=
  certify 1009 10 10091 456 prime10091
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1013 : Auxiliary 1013 :=
  certify 1013 2 2027 2026 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1019 : Auxiliary 1019 :=
  certify 1019 2 2039 2038 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1021 : Auxiliary 1021 :=
  certify 1021 10 10211 1969 prime10211
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1031 : Auxiliary 1031 :=
  certify 1031 2 2063 2062 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1033 : Auxiliary 1033 :=
  certify 1033 4 4133 3400 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1039 : Auxiliary 1039 :=
  certify 1039 4 4157 1761 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1049 : Auxiliary 1049 :=
  certify 1049 2 2099 2098 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1051 : Auxiliary 1051 :=
  certify 1051 28 29429 4367 prime29429
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1061 : Auxiliary 1061 :=
  certify 1061 20 21221 16307 prime21221
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1063 : Auxiliary 1063 :=
  certify 1063 4 4253 561 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1069 : Auxiliary 1069 :=
  certify 1069 10 10691 52 prime10691
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1087 : Auxiliary 1087 :=
  certify 1087 4 4349 3741 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1091 : Auxiliary 1091 :=
  certify 1091 20 21821 12570 prime21821
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1093 : Auxiliary 1093 :=
  certify 1093 4 4373 1904 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1097 : Auxiliary 1097 :=
  certify 1097 14 15359 875 prime15359
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1103 : Auxiliary 1103 :=
  certify 1103 2 2207 2206 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1109 : Auxiliary 1109 :=
  certify 1109 14 15527 1552 prime15527
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1117 : Auxiliary 1117 :=
  certify 1117 10 11171 2188 prime11171
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1123 : Auxiliary 1123 :=
  certify 1123 4 4493 2280 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1129 : Auxiliary 1129 :=
  certify 1129 4 4517 1474 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1151 : Auxiliary 1151 :=
  certify 1151 8 9209 5827 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1153 : Auxiliary 1153 :=
  certify 1153 22 25367 18520 prime25367
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1163 : Auxiliary 1163 :=
  certify 1163 32 37217 32508 prime37217
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1171 : Auxiliary 1171 :=
  certify 1171 22 25763 1969 prime25763
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1181 : Auxiliary 1181 :=
  certify 1181 26 30707 25387 prime30707
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1187 : Auxiliary 1187 :=
  certify 1187 8 9497 2799 (by norm_num)
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem aux1193 : Auxiliary 1193 :=
  certify 1193 14 16703 9074 prime16703
    (by decide) (by decide) (by decide) (by decide +kernel)

/- Check each interval by giving a proper divisor for every omitted number. -/

private def covered (ps : List ℕ) (n : ℕ) : Bool :=
  decide (n ∈ ps) ||
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31].any (fun d => decide (1 < d ∧ d < n ∧ d ∣ n))

private theorem cover {p a b : ℕ} (lo : a < p) (hi : p ≤ b) (hp : p.Prime) (ps : List ℕ)
    (hc : (List.range (b - a)).all (fun i => covered ps (i + (a + 1))) = true) :
    p ∈ ps := by
  have hm : p - (a + 1) ∈ List.range (b - a) := List.mem_range.mpr (by omega)
  have ht : covered ps (p - (a + 1) + (a + 1)) = true := List.all_eq_true.mp hc _ hm
  rw [Nat.sub_add_cancel (show a + 1 ≤ p from lo)] at ht
  unfold covered at ht
  rcases Bool.or_eq_true_iff.mp ht with hmem | hd
  · exact of_decide_eq_true hmem
  · obtain ⟨d, _, hd⟩ := List.any_eq_true.mp hd
    obtain ⟨hd1, hdp, hdv⟩ := of_decide_eq_true hd
    exact (((Nat.dvd_prime hp).mp hdv).elim hd1.ne' hdp.ne).elim

private theorem band937 {p : ℕ} (lo : 900 < p) (hi : p ≤ 937) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover lo hi hp [907, 911, 919, 929, 937] (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact aux907
  · exact aux911
  · exact aux919
  · exact aux929
  · exact aux937

private theorem band971 {p : ℕ} (lo : 937 < p) (hi : p ≤ 971) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover lo hi hp [941, 947, 953, 967, 971] (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact aux941
  · exact aux947
  · exact aux953
  · exact aux967
  · exact aux971

private theorem band1009 {p : ℕ} (lo : 971 < p) (hi : p ≤ 1009) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover lo hi hp [977, 983, 991, 997, 1009] (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact aux977
  · exact aux983
  · exact aux991
  · exact aux997
  · exact aux1009

private theorem band1033 {p : ℕ} (lo : 1009 < p) (hi : p ≤ 1033) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover lo hi hp [1013, 1019, 1021, 1031, 1033] (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact aux1013
  · exact aux1019
  · exact aux1021
  · exact aux1031
  · exact aux1033

private theorem band1063 {p : ℕ} (lo : 1033 < p) (hi : p ≤ 1063) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover lo hi hp [1039, 1049, 1051, 1061, 1063] (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact aux1039
  · exact aux1049
  · exact aux1051
  · exact aux1061
  · exact aux1063

private theorem band1097 {p : ℕ} (lo : 1063 < p) (hi : p ≤ 1097) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover lo hi hp [1069, 1087, 1091, 1093, 1097] (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact aux1069
  · exact aux1087
  · exact aux1091
  · exact aux1093
  · exact aux1097

private theorem band1129 {p : ℕ} (lo : 1097 < p) (hi : p ≤ 1129) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover lo hi hp [1103, 1109, 1117, 1123, 1129] (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact aux1103
  · exact aux1109
  · exact aux1117
  · exact aux1123
  · exact aux1129

private theorem band1181 {p : ℕ} (lo : 1129 < p) (hi : p ≤ 1181) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover lo hi hp [1151, 1153, 1163, 1171, 1181] (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact aux1151
  · exact aux1153
  · exact aux1163
  · exact aux1171
  · exact aux1181

private theorem band1200 {p : ℕ} (lo : 1181 < p) (hi : p ≤ 1200) (hp : p.Prime) :
    Auxiliary p := by
  have h := cover lo hi hp [1187, 1193] (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact aux1187
  · exact aux1193

private theorem inBand {p : ℕ} (lo : 900 < p) (hi : p ≤ 1200) (hp : p.Prime) :
    Auxiliary p := by
  rcases le_or_gt p 937 with h | h937
  · exact band937 lo h hp
  rcases le_or_gt p 971 with h | h971
  · exact band971 h937 h hp
  rcases le_or_gt p 1009 with h | h1009
  · exact band1009 h971 h hp
  rcases le_or_gt p 1033 with h | h1033
  · exact band1033 h1009 h hp
  rcases le_or_gt p 1063 with h | h1063
  · exact band1063 h1033 h hp
  rcases le_or_gt p 1097 with h | h1097
  · exact band1097 h1063 h hp
  rcases le_or_gt p 1129 with h | h1129
  · exact band1129 h1097 h hp
  rcases le_or_gt p 1181 with h | h1181
  · exact band1181 h1129 h hp
  exact band1200 h1181 hi hp

/- Coprime factors of a power. Remove a prime from the base at each step. -/

private theorem splitNat {p : ℕ} (hp : 0 < p) (c : ℕ) :
    ∀ a b : ℕ, 0 < c → a * b = c ^ p → (∀ r : ℕ, r.Prime → r ∣ a → r ∣ b → False) →
      ∃ u v : ℕ, a = u ^ p ∧ b = v ^ p := by
  induction c using Nat.strongRecOn
  rename_i c ih
  intro a b hc he cop
  by_cases h1 : c = 1
  · rw [h1, one_pow] at he
    have ha := Nat.eq_one_of_dvd_one (show a ∣ 1 from ⟨b, he.symm⟩)
    rw [ha, one_mul] at he
    exact ⟨1, 1, by rw [one_pow, ha], by rw [one_pow, he]⟩
  obtain ⟨r, hr, d, hd⟩ := Nat.exists_prime_and_dvd h1
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hd
    exact hc.ne' hd
  have hlt : d < c := by
    rw [hd]
    exact lt_of_eq_of_lt (one_mul d).symm (Nat.mul_lt_mul_of_pos_right hr.one_lt hd0)
  rw [hd, mul_pow] at he
  have hdv : r ^ p ∣ a * b := ⟨d ^ p, he⟩
  have hrp : 0 < r ^ p := pow_pos hr.pos _
  have hrab : r ∣ a * b := dvd_trans (dvd_pow_self r hp.ne') hdv
  rcases hr.dvd_mul.mp hrab with ha | hb
  · have hcop := hr.coprime_iff_not_dvd.mpr (cop r hr ha)
    obtain ⟨a', ha'⟩ := (hcop.pow_left p).dvd_of_dvd_mul_right hdv
    rw [ha', mul_assoc] at he
    obtain ⟨u, v, hu, hv⟩ := ih d hlt a' b hd0
      (Nat.eq_of_mul_eq_mul_left hrp he)
      (fun s hs hsa hsb => cop s hs (dvd_trans hsa (by rw [ha']; exact dvd_mul_left _ _)) hsb)
    exact ⟨r * u, v, by rw [mul_pow, ← hu, ha'], hv⟩
  · have hcop := hr.coprime_iff_not_dvd.mpr (fun ha => cop r hr ha hb)
    obtain ⟨b', hb'⟩ := (hcop.pow_left p).dvd_of_dvd_mul_left hdv
    rw [hb', mul_left_comm] at he
    obtain ⟨u, v, hu, hv⟩ := ih d hlt a b' hd0
      (Nat.eq_of_mul_eq_mul_left hrp he)
      (fun s hs hsa hsb => cop s hs hsa (dvd_trans hsb (by rw [hb']; exact dvd_mul_left _ _)))
    exact ⟨u, r * v, hu, by rw [mul_pow, ← hv, hb']⟩

private theorem absSign (a : ℤ) : (a.natAbs : ℤ) = a ∨ (a.natAbs : ℤ) = -a := by
  cases a with
  | ofNat _ => exact Or.inl rfl
  | negSucc _ => exact Or.inr rfl

private theorem signedPower {p u : ℕ} {a : ℤ} (ho : Odd p) (ha : a.natAbs = u ^ p) :
    ∃ t : ℤ, a = t ^ p := by
  have h := absSign a
  rw [ha, Nat.cast_pow] at h
  rcases h with h | h
  · exact ⟨u, h.symm⟩
  · exact ⟨-(u : ℤ), by rw [ho.neg_pow, h, neg_neg]⟩

private theorem zeroCast (q : ℕ) (a : ℤ) : (a : ZMod q) = 0 ↔ q ∣ a.natAbs := by
  rw [← ZMod.natCast_eq_zero_iff]
  rcases absSign a with h | h
  · have e := congrArg (fun x : ℤ => (x : ZMod q)) h
    simp only [Int.cast_natCast] at e
    rw [e]
  · have e := congrArg (fun x : ℤ => (x : ZMod q)) h
    simp only [Int.cast_natCast, Int.cast_neg] at e
    rw [e, neg_eq_zero]

-- The quotient of b ^ p - (-c) ^ p by b + c, including its value at b = -c.
private def quotient (b c : ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => b ^ k + (-c) * quotient b c k

private theorem quotient_mul (b c : ℤ) (p : ℕ) :
    (b + c) * quotient b c p = b ^ p - (-c) ^ p := by
  induction p with
  | zero => simp [quotient]
  | succ k ih =>
    rw [quotient, pow_succ, pow_succ, mul_add, mul_left_comm (b + c) (-c), ih]
    ring

private theorem quotient_cast {q p : ℕ} {b c : ℤ} (hp : 0 < p)
    (h : (b : ZMod q) + (c : ZMod q) = 0) :
    (quotient b c p : ZMod q) = (p : ZMod q) * (b : ZMod q) ^ (p - 1) := by
  have he : -(c : ZMod q) = (b : ZMod q) := by
    linear_combination -h
  cases p with
  | zero => exact (lt_irrefl _ hp).elim
  | succ k =>
    clear hp
    change (quotient b c k.succ : ZMod q) = (k.succ : ZMod q) * (b : ZMod q) ^ k
    induction k with
    | zero => simp [quotient]
    | succ k ih =>
      rw [quotient, Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_neg, he, ih]
      simp only [Nat.cast_succ, pow_succ]
      ring

private theorem noCommon {x y : ℕ} (h : x.Coprime y) {r : ℕ} (hr : r.Prime)
    (hx : r ∣ x) (hy : r ∣ y) : False := by
  have hd := Nat.dvd_gcd hx hy
  rw [h.gcd_eq_one] at hd
  exact hr.ne_one (Nat.eq_one_of_dvd_one hd)

private theorem factorPair {p : ℕ} {a b c : ℤ} (hp : p.Prime) (ho : Odd p)
    (he : a ^ p + b ^ p + c ^ p = 0) (ha : ¬ p ∣ a.natAbs)
    (hbc : b.natAbs.Coprime c.natAbs) :
    (∃ t : ℤ, b + c = t ^ p) ∧ (∃ t : ℤ, quotient b c p = t ^ p) := by
  have eq : (b + c) * quotient b c p = -(a ^ p) := by
    rw [quotient_mul, ho.neg_pow]
    linear_combination he
  have prod : (b + c).natAbs * (quotient b c p).natAbs = a.natAbs ^ p := by
    rw [← Int.natAbs_mul, eq, Int.natAbs_neg, Int.natAbs_pow]
  have pos : 0 < a.natAbs := Nat.pos_of_ne_zero fun h => ha (h.symm ▸ dvd_zero p)
  have cop (r : ℕ) (hr : r.Prime) (hs : r ∣ (b + c).natAbs)
      (hd : r ∣ (quotient b c p).natAbs) : False := by
    have : Fact r.Prime := ⟨hr⟩
    have hz := (zeroCast r _).mpr hs
    rw [Int.cast_add] at hz
    have hb : (b : ZMod r) ≠ 0 := by
      intro hb
      rw [hb, zero_add] at hz
      exact noCommon hbc hr ((zeroCast r _).mp hb) ((zeroCast r _).mp hz)
    have hv := (zeroCast r _).mpr hd
    rw [quotient_cast hp.pos hz] at hv
    have hrp := (mul_eq_zero.mp hv).resolve_right (pow_ne_zero _ hb)
    rw [ZMod.natCast_eq_zero_iff] at hrp
    have er := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
    have hra : r ∣ a.natAbs ^ p := prod ▸ dvd_mul_of_dvd_left hs (quotient b c p).natAbs
    exact ha (er ▸ hr.dvd_of_dvd_pow hra)
  obtain ⟨u, v, hu, hv⟩ := splitNat hp.pos _ _ _ pos prod cop
  exact ⟨signedPower ho hu, signedPower ho hv⟩

/- The two uses of the consecutive-root obstruction. -/

private theorem incompatible {q n : ℕ} [Fact q.Prime] (hn : 0 < n)
    (gap : ∀ t : ZMod q, t ^ n = 1 → (t + 1) ^ n ≠ 1)
    {x y : ZMod q} (hx : x ^ n = 1) (hy : y ^ n = 1) (hs : (x + y) ^ n = 1) :
    False := by
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne'] at hy
    exact zero_ne_one hy
  apply gap (x / y) (by rw [div_pow, hx, hy, div_one])
  have h : x / y + 1 = (x + y) / y := by rw [add_div, div_self hy0]
  rw [h, div_pow, hs, hy, div_one]

private theorem powerRoot {p n q : ℕ} [Fact q.Prime] (hm : p * n = q - 1)
    {x : ZMod q} (hx : x ≠ 0) : (x ^ p) ^ n = 1 := by
  rw [← pow_mul, hm]
  apply ZMod.pow_card_sub_one_eq_one
  exact hx

private theorem intRoot {p n q : ℕ} [Fact q.Prime] (hp : 0 < p) (hm : p * n = q - 1)
    {x : ℤ} (ht : ∃ t : ℤ, x = t ^ p) (hx : (x : ZMod q) ≠ 0) :
    (x : ZMod q) ^ n = 1 := by
  obtain ⟨t, rfl⟩ := ht
  rw [Int.cast_pow] at hx ⊢
  exact powerRoot hm (fun h => hx (by rw [h, zero_pow hp.ne']))

private theorem atZero {p n q : ℕ} [Fact q.Prime] (hp : 0 < p)
    (hm : p * n = q - 1) (hn : 0 < n) (out : (p : ZMod q) ^ n ≠ 1)
    (gap : ∀ t : ZMod q, t ^ n = 1 → (t + 1) ^ n ≠ 1)
    {a b c : ℤ} (ha : (a : ZMod q) = 0) (hb : (b : ZMod q) ≠ 0)
    (hc : (c : ZMod q) ≠ 0) (hab : ∃ t : ℤ, a + b = t ^ p)
    (hca : ∃ t : ℤ, c + a = t ^ p) (hbc : ∃ t : ℤ, b + c = t ^ p)
    (hd : ∃ t : ℤ, quotient b c p = t ^ p) : False := by
  have rb : (b : ZMod q) ^ n = 1 := by
    have h := intRoot hp hm hab (by rw [Int.cast_add, ha, zero_add]; exact hb)
    rwa [Int.cast_add, ha, zero_add] at h
  have rc : (c : ZMod q) ^ n = 1 := by
    have h := intRoot hp hm hca (by rw [Int.cast_add, ha, add_zero]; exact hc)
    rwa [Int.cast_add, ha, add_zero] at h
  have hs : (b : ZMod q) + (c : ZMod q) = 0 := by
    by_contra h
    have r := intRoot hp hm hbc (by rw [Int.cast_add]; exact h)
    rw [Int.cast_add] at r
    exact incompatible hn gap rb rc r
  have hpq : p < q := by
    have hle : p ≤ p * n := Nat.le_mul_of_pos_right p hn
    omega
  have hpn : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => (not_le_of_gt hpq) (Nat.le_of_dvd hp h)
  have hd0 : (quotient b c p : ZMod q) ≠ 0 := by
    rw [quotient_cast hp hs]
    exact mul_ne_zero hpn (pow_ne_zero _ hb)
  have r := intRoot hp hm hd hd0
  rw [quotient_cast hp hs, mul_pow, ← pow_mul, mul_comm (p - 1) n, pow_mul,
    rb, one_pow, mul_one] at r
  exact out r

private theorem germain {p : ℕ} (hp : p.Prime) (ho : Odd p) (aux : Auxiliary p)
    {a b c : ℤ} (he : a ^ p + b ^ p + c ^ p = 0)
    (hab : a.natAbs.Coprime b.natAbs) (hbc : b.natAbs.Coprime c.natAbs)
    (hca : c.natAbs.Coprime a.natAbs)
    (pa : ¬ p ∣ a.natAbs) (pb : ¬ p ∣ b.natAbs) (pc : ¬ p ∣ c.natAbs) : False := by
  obtain ⟨n, q, hq, hm, hn, out, gap⟩ := aux
  have : Fact q.Prime := ⟨hq⟩
  have e₁ : b ^ p + c ^ p + a ^ p = 0 := by linear_combination he
  have e₂ : c ^ p + a ^ p + b ^ p = 0 := by linear_combination he
  obtain ⟨sbc, da⟩ := factorPair hp ho he pa hbc
  obtain ⟨sca, db⟩ := factorPair hp ho e₁ pb hca
  obtain ⟨sab, dc⟩ := factorPair hp ho e₂ pc hab
  have sep {x y : ℤ} (h : x.natAbs.Coprime y.natAbs)
      (hx : (x : ZMod q) = 0) (hy : (y : ZMod q) = 0) : False :=
    noCommon h hq ((zeroCast q x).mp hx) ((zeroCast q y).mp hy)
  by_cases ha : (a : ZMod q) = 0
  · exact atZero hp.pos hm hn out gap ha (sep hab ha) (sep hca.symm ha) sab sca sbc da
  by_cases hb : (b : ZMod q) = 0
  · exact atZero hp.pos hm hn out gap hb (sep hbc hb) ha sbc sab sca db
  by_cases hc : (c : ZMod q) = 0
  · exact atZero hp.pos hm hn out gap hc ha hb sca sbc sab dc
  have h := congrArg (fun x : ℤ => (x : ZMod q)) he
  simp only [Int.cast_add, Int.cast_pow, Int.cast_zero] at h
  have hs : (a : ZMod q) ^ p + (b : ZMod q) ^ p = (-(c : ZMod q)) ^ p := by
    rw [ho.neg_pow]
    linear_combination h
  apply incompatible hn gap (powerRoot hm ha) (powerRoot hm hb)
  rw [hs]
  exact powerRoot hm (neg_ne_zero.mpr hc)

end Germain900

open Germain900 in
private theorem rollup_child_2 :
    OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro p x y z lo hi hp _ _ _ _ _ _ hxy hxz hyz _ px py pz he
  have ho := hp.odd_of_ne_two (by omega)
  have hs : (x : ℤ) ^ p + (y : ℤ) ^ p + (-(z : ℤ)) ^ p = 0 := by
    have h : (x : ℤ) ^ p + (y : ℤ) ^ p = (z : ℤ) ^ p := by exact_mod_cast he
    rw [ho.neg_pow, h, add_neg_cancel]
  exact germain hp ho (inBand lo hi hp) hs (by simpa using hxy)
    (by simpa using hyz) (by simpa using hxz.symm)
    (by simpa using px) (by simpa using py) (by simpa using pz)
end RollupPart2

section RollupReduction

private theorem rollup_reduce : OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 → OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 → OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p x y z hlo hhi
  by_cases h : p ≤ 900
  · exact h1 p x y z hlo h
  · exact h2 p x y z (Nat.lt_of_not_ge h) hhi
end RollupReduction

theorem OMA.solution : OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := rollup_reduce rollup_child_1 rollup_child_2
