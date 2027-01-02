import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R3_H2_R1

open Erdos1160
open scoped BigOperators

private lemma fac2 (a b : ℕ) (hb : Odd b) : ((2 ^ a) * b).factorization 2 = a := by
  have hb0 : b ≠ 0 := (Odd.pos hb).ne'
  have hnot : ¬ 2 ∣ b := by
    intro hd
    exact (Nat.not_even_iff_odd.mpr hb) ((even_iff_two_dvd).mpr hd)
  rw [Nat.factorization_mul (pow_ne_zero a (by decide)) hb0]
  simp only [Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R3_H2_R1.H1 := by
  intro m
  classical
  let L : Finset ℕ :=
    (Finset.Ico 1 (2 ^ m)).filter
      (fun n => (∀ k < m, n ≠ 2 ^ k) ∧ 3 * m < 4 * n.factorization 2)
  let A : Finset ℕ :=
    (Finset.range m).filter (fun a => 3 * m < 4 * a ∧ a + 2 ≤ m)
  let B : ℕ → Finset ℕ :=
    fun a => (Finset.Ico 3 (2 ^ (m - a))).filter Odd
  have hpow : ∀ a, a ≤ m → 2 ^ m = (2 ^ a) * 2 ^ (m - a) := by
    intro a ha
    rw [← pow_add, Nat.add_sub_cancel' ha]
  have hfac_le :
      ∀ {n : ℕ}, n ∈ L →
        n.factorization 2 + 2 ≤ m ∧
        3 ≤ ordCompl[2] n ∧
        ordCompl[2] n < 2 ^ (m - n.factorization 2) ∧
        Odd (ordCompl[2] n) := by
    intro n hn
    have hmem := Finset.mem_filter.mp hn
    have hI := Finset.mem_Ico.mp hmem.1
    have hnotpow : ∀ k < m, n ≠ 2 ^ k := hmem.2.1
    have hhi : 3 * m < 4 * n.factorization 2 := hmem.2.2
    set a : ℕ := n.factorization 2
    set b : ℕ := ordCompl[2] n
    have hn0 : n ≠ 0 := by omega
    have hn_eq : n = (2 ^ a) * b := by
      simpa [a, b] using (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
    have hbpos : 0 < b := Nat.ordCompl_pos 2 hn0
    have hbodd : Odd b :=
      Nat.not_even_iff_odd.mp
        (fun he => Nat.not_dvd_ordCompl Nat.prime_two hn0 ((even_iff_two_dvd).mp he))
    have ha_lt : a < m := by
      have hle : 2 ^ a ≤ n := by
        rw [hn_eq]
        exact Nat.le_mul_of_pos_right _ hbpos
      have hlt : 2 ^ a < 2 ^ m := lt_of_le_of_lt hle hI.2
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    have hb_ne : b ≠ 1 := by
      intro hb1
      have : n = 2 ^ a := by simpa [hb1, mul_one] using hn_eq
      exact hnotpow a ha_lt this
    have hb3 : 3 ≤ b := by
      by_contra hlt
      have hb2 : b < 3 := by omega
      interval_cases b
      · exact hb_ne rfl
      · exact (Nat.not_even_iff_odd.mpr hbodd) (by decide : Even 2)
    have ha2 : a + 2 ≤ m := by
      by_contra hlt
      have hle : m ≤ a + 1 := by omega
      have hpowm : 2 ^ m ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) hle
      have hthree : (2 ^ (a + 1)) < 3 * 2 ^ a := by
        rw [pow_succ]
        omega
      have hn3 : 3 * 2 ^ a ≤ n := by
        rw [hn_eq]
        have : 3 ≤ b := hb3
        calc
          3 * 2 ^ a = (2 ^ a) * 3 := by ring
          _ ≤ (2 ^ a) * b := Nat.mul_le_mul_left _ this
      have hltn : 2 ^ (a + 1) < n := lt_of_lt_of_le hthree hn3
      have hltm : 2 ^ m < n := lt_of_le_of_lt hpowm hltn
      exact lt_irrefl _ (lt_trans hltm hI.2)
    have hb_lt : b < 2 ^ (m - a) := by
      have ha_le : a ≤ m := by omega
      have hnlt : (2 ^ a) * b < (2 ^ a) * 2 ^ (m - a) := by
        rw [← hpow a ha_le]
        simpa [hn_eq] using hI.2
      exact Nat.lt_of_mul_lt_mul_left hnlt
    exact ⟨by simpa [a] using ha2, by simpa [b] using hb3, by simpa [a, b] using hb_lt,
      by simpa [b] using hbodd⟩
  have heq :
      L = A.biUnion (fun a => (B a).image (fun b => (2 ^ a) * b)) := by
    ext n
    constructor
    · intro hn
      have hpack := hfac_le hn
      set a : ℕ := n.factorization 2
      set b : ℕ := ordCompl[2] n
      have hn0 : n ≠ 0 := by
        have hI := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
        omega
      have hn_eq : n = (2 ^ a) * b := by
        simpa [a, b] using (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
      have ha : a ∈ A := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, hpack.1⟩
        · have hI := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
          have hbpos : 0 < b := Nat.ordCompl_pos 2 hn0
          have hle : 2 ^ a ≤ n := by
            rw [hn_eq]
            exact Nat.le_mul_of_pos_right _ hbpos
          exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt hle hI.2)
        · exact (Finset.mem_filter.mp hn).2.2
      have hb : b ∈ B a := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpack.2.1, hpack.2.2.1⟩, hpack.2.2.2⟩
      refine Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩
      exact Finset.mem_image.mpr ⟨b, hb, hn_eq.symm⟩
    · intro hn
      obtain ⟨a, ha, hn⟩ := Finset.mem_biUnion.mp hn
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hn
      have haA := Finset.mem_filter.mp ha
      have haR := Finset.mem_range.mp haA.1
      have hhi : 3 * m < 4 * a := haA.2.1
      have ha2 : a + 2 ≤ m := haA.2.2
      have hbF := Finset.mem_filter.mp hb
      have hbI := Finset.mem_Ico.mp hbF.1
      have hbodd : Odd b := hbF.2
      have ha_le : a ≤ m := by omega
      have hlt : (2 ^ a) * b < 2 ^ m := by
        calc
          (2 ^ a) * b < (2 ^ a) * 2 ^ (m - a) := Nat.mul_lt_mul_of_pos_left hbI.2 (Nat.two_pow_pos a)
          _ = 2 ^ m := (hpow a ha_le).symm
      have hge : 1 ≤ (2 ^ a) * b := by
        have : 0 < (2 ^ a) * b := Nat.mul_pos (Nat.two_pow_pos a) (by omega)
        omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hge, hlt⟩, ?_, ?_⟩
      · intro k hk hkpow
        have hb1 : b = 1 := by
          have hord : ordCompl[2] ((2 ^ a) * b) = b :=
            Nat.ordCompl_pow_mul_of_not_dvd a Nat.prime_two
              (by
                intro hd
                exact (Nat.not_even_iff_odd.mpr hbodd) ((even_iff_two_dvd).mpr hd))
          have hpow1 : ordCompl[2] (2 ^ k) = 1 := Nat.ordCompl_self_pow Nat.prime_two
          rw [hkpow] at hord
          rw [hord] at hpow1
          exact hpow1
        omega
      · rw [fac2 a b hbodd]
        exact hhi
  have hdisj :
      Set.PairwiseDisjoint (↑A) (fun a => (B a).image (fun b => (2 ^ a) * b)) := by
    intro a ha a' ha' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨b', hb', heq⟩ := Finset.mem_image.mp hn'
    have hbodd : Odd b := (Finset.mem_filter.mp hb).2
    have hbodd' : Odd b' := (Finset.mem_filter.mp hb').2
    have : a = a' := by
      have h1 := fac2 a b hbodd
      have h2 := fac2 a' b' hbodd'
      rw [← heq] at h1
      exact h1.symm.trans h2
    exact hne this
  have hinj : ∀ a ∈ A, Set.InjOn (fun b => (2 ^ a) * b) (↑(B a)) := by
    intro a ha b hb b' hb' h
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) h
  have hsum :
      (∑ n ∈ L, g n) =
        ∑ a ∈ A, ∑ b ∈ B a, g ((2 ^ a) * b) := by
    rw [heq, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl ?_
    intro a ha
    exact Finset.sum_image (hinj a ha)
  simpa [L, A, B] using (le_of_eq hsum)
