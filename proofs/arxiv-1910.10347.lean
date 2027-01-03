import OMAStatements.S_arxiv_1910_10347
import Mathlib

open Polynomial OMA.S_arxiv_1910_10347

private lemma bMon {K : Type*} [Field K] (u : K) (R : Multiset ℤ) : (baseDenom u R).Monic :=
  monic_multiset_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

private lemma uSym {K : Type*} [Field K] (u : K) (R : Multiset ℤ) (m p : ℕ) : uniformDenom u R m p = uniformDenom u R p m := by
  unfold uniformDenom; rw [min_comm, show Int.natAbs ((m : ℤ) - p) = Int.natAbs ((p : ℤ) - m) by omega]

private lemma pole {K : Type*} [Field K] (u : K) (hinj : Function.Injective fun e : ℤ => u ^ e) (n k l m p : ℕ) (e : ℤ) (hμ : 1 ≤ typeAMu1 n k l) :
    (typeADenom u n k l m p).rootMultiplicity (u ^ e) = typeAPoleOrder n k l m p e := by
  classical
  have pm (f : ℕ → Multiset ℤ) (s : Finset ℕ) : (∏ t ∈ s, baseDenom u (f t)).rootMultiplicity (u ^ e) = ∑ t ∈ s, (f t).count e := by
    induction s using Finset.induction_on with
    | empty => simp [← C_1, -map_one, rootMultiplicity_C]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, rootMultiplicity_mul ((bMon u _).mul (monic_prod_of_monic _ _ fun _ _ => bMon u _)).ne_zero, ih]
      have h : baseDenom u (f a) = (((f a).map (u ^ ·)).map (X - C ·)).prod := by simp [baseDenom, Multiset.map_map]
      rw [← count_roots, h, roots_multiset_prod_X_sub_C, Multiset.count_map_eq_count' _ _ hinj e]
  have cnt (M a b t : ℕ) : (((Finset.Icc 1 M).val.map (fun s : ℕ => 2 * (s : ℤ) + (a : ℤ))).map (fun r => r + (b : ℤ) + 2 * (t : ℤ))).count e =
      if (e - (a + b)) % 2 = 0 ∧ 2 + 2 * (t : ℤ) ≤ e - (a + b) ∧ e - (a + b) ≤ 2 * M + 2 * t then 1 else 0 := by
    rw [Multiset.map_map, Multiset.count_map]; change ((Finset.Icc 1 M).filter _).card = _
    split_ifs with h
    · rw [Finset.card_eq_one]; exact ⟨((e - (a + b)) / 2 - t).toNat, by ext s; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, Function.comp]; omega⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro s hs; simp only [Finset.mem_Icc, Function.comp] at *; omega
  unfold typeADenom uniformDenom typeAPoleOrder; rw [pm]
  have req : typeABaseRoots n k l = (Finset.Icc 1 (typeAMu1 n k l)).val.map fun s : ℕ => 2 * (s : ℤ) + (Int.natAbs ((k : ℤ) - l) : ℤ) := by
    unfold typeABaseRoots; simp only [Multiset.bind_def, Multiset.pure_def, Multiset.bind_singleton, Multiset.map_map, Function.comp_def, Int.cast_id]
  rw [req]; simp only [cnt]
  generalize typeAMu1 n k l = M at *; generalize min m p = N
  generalize Int.natAbs ((k : ℤ) - l) = a; generalize Int.natAbs ((m : ℤ) - p) = b
  rw [← Finset.card_filter]
  by_cases h : (a : ℤ) + b + 2 ≤ e ∧ (e - (a + b)) % 2 = 0
  · rw [dif_pos h]; set j : ℕ := Int.toNat ((e - (a + b)) / 2)
    have hf : (Finset.range N).filter (fun t : ℕ => (e - (a + b)) % 2 = 0 ∧ 2 + 2 * (t : ℤ) ≤ e - (a + b) ∧ e - (a + b) ≤ 2 * M + 2 * t) =
        Finset.Ico (j - M) (min N j) := by ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hf, Nat.card_Ico]; split_ifs <;> omega
  · rw [dif_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro t _; omega

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_10347.main := by
  intro K _ u hu hinj
  have bDeg (R : Multiset ℤ) : (baseDenom u R).natDegree = R.card := by
    induction R using Multiset.induction_on with
    | empty => simp [baseDenom]
    | cons a R ih =>
      rw [show baseDenom u (a ::ₘ R) = (X - C (u ^ a)) * baseDenom u R by simp [baseDenom],
        (monic_X_sub_C _).natDegree_mul (bMon u R), ih, natDegree_X_sub_C, Multiset.card_cons, add_comm]
  refine ⟨fun R m p => ⟨uSym u R m p, monic_prod_of_monic _ _ fun _ _ => bMon u _, by
      unfold uniformDenom; rw [natDegree_prod_of_monic _ _ fun _ _ => bMon u _]; simp [bDeg]⟩,
    fun R c => ?_, fun R m p hm hp => ?_, fun R m p hp => ?_,
    fun n k l m p e _ _ _ _ _ _ _ => pole u hinj n k l m p e (by unfold typeAMu1; omega),
    fun n k l m p _ _ _ _ _ => ⟨by unfold typeADenom typeABaseRoots; rw [show typeAMu1 n (n - k) (n - l) = typeAMu1 n k l by unfold typeAMu1; omega,
        show Int.natAbs (((n - k : ℕ) : ℤ) - (n - l : ℕ)) = Int.natAbs ((k : ℤ) - l) by omega],
      by unfold typeADenom typeABaseRoots; rw [show typeAMu1 n l k = typeAMu1 n k l by unfold typeAMu1; omega,
        show Int.natAbs ((l : ℤ) - k) = Int.natAbs ((k : ℤ) - l) by omega, uSym]⟩,
    fun n k m _ _ _ _ h0 => by
      have hp := pole u hinj n k k m m 0 (by unfold typeAMu1; omega)
      have hne : typeADenom u n k k m m ≠ 0 := by
        unfold typeADenom uniformDenom; exact (monic_prod_of_monic _ _ fun _ _ => bMon u _).ne_zero
      rw [show typeAPoleOrder n k k m m 0 = 0 by unfold typeAPoleOrder; exact dif_neg (by omega), zpow_zero] at hp
      have := (rootMultiplicity_pos hne).2 h0; omega⟩
  · induction R using Multiset.induction_on with
    | empty => simp [baseDenom]
    | cons a R ih =>
      have e1 : u ^ (c * ((a ::ₘ R).card : ℤ)) = u ^ c * u ^ (c * (R.card : ℤ)) := by rw [← zpow_add₀ hu]; congr 1; push_cast [Multiset.card_cons]; ring
      have e2 : C (u ^ c) * C (u ^ (-c)) = (1 : K[X]) := by rw [← C_mul, ← zpow_add₀ hu]; simp
      rw [show baseDenom u (a ::ₘ R) = (X - C (u ^ a)) * baseDenom u R by simp [baseDenom],
        show baseDenom u ((a ::ₘ R).map (· + c)) = (X - C (u ^ (a + c))) * baseDenom u (R.map (· + c)) by simp [baseDenom],
        ← ih, e1, mul_comp, sub_comp, X_comp, C_comp, zpow_add₀ hu, C_mul, C_mul]
      linear_combination (X * C (u ^ (c * (R.card : ℤ))) * (baseDenom u R).comp (C (u ^ (-c)) * X)) * e2
  · obtain ⟨m, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
    unfold uniformDenom; rw [show min (m + 1) p = m + 1 by omega, show min (m + 1 - 1) p = m by omega, show min 1 p = 1 by omega]
    constructor
    · rw [Finset.prod_range_succ', Finset.prod_range_one]; simp only [Multiset.map_map]
      exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ _ => congrArg _ (Multiset.map_congr rfl fun _ _ => by simp only [Function.comp]; omega))
        (congrArg _ (Multiset.map_congr rfl fun _ _ => by simp only [Function.comp]; omega))
    · rw [Finset.prod_range_succ, Finset.prod_range_one]; simp only [Multiset.map_map]
      exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ _ => congrArg _ (Multiset.map_congr rfl fun _ _ => by simp only [Function.comp]; omega))
        (congrArg _ (Multiset.map_congr rfl fun _ _ => by simp only [Function.comp]; omega))
  · unfold uniformDenom; rw [show min m p = p by omega, show min (m - 1) p = p by omega]; simp only [Multiset.map_map]
    exact Finset.prod_congr rfl fun _ _ => congrArg _ (Multiset.map_congr rfl fun _ _ => by simp only [Function.comp]; omega)
