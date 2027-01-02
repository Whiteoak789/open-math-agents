import OMAReductions.R_arxiv_2502_09072_c2_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_arxiv_2502_09072_c2
open OMA.R_arxiv_2502_09072_c2_R1

namespace OMA.P_arxiv_2502_09072_c2_R1_H1

/-! ### Section 1: Basic properties of K and non-vanishing of parameters -/

lemma var_ne_zero (i : ℕ) : var i ≠ 0 := by
  unfold var
  exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial ℕ ℚ) K)).2
    (MvPolynomial.X_ne_zero i)

lemma q_ne_zero : q ≠ 0 := var_ne_zero 0

lemma q_sub_one_ne_zero : q - 1 ≠ 0 := by
  intro h
  have h1 : (algebraMap (MvPolynomial ℕ ℚ) K) (MvPolynomial.X 0 - 1) = 0 := by
    simpa [q, var] using h
  have h2 : (MvPolynomial.X 0 - 1 : MvPolynomial ℕ ℚ) = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial ℕ ℚ) K)).mp h1
  have h3 := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h2
  simp at h3

lemma q_pow_ne_one {k : ℕ} (hk : 0 < k) : q ^ k ≠ 1 := by
  intro h
  have h1 : (algebraMap (MvPolynomial ℕ ℚ) K) (MvPolynomial.X 0 ^ k - 1) = 0 := by
    simpa [q, var, sub_eq_zero] using h
  have h2 : (MvPolynomial.X 0 ^ k - 1 : MvPolynomial ℕ ℚ) = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial ℕ ℚ) K)).mp h1
  have h3 := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h2
  simp [zero_pow hk.ne'] at h3

lemma one_sub_q_pow_ne_zero {k : ℕ} (hk : 0 < k) : 1 - q ^ k ≠ 0 :=
  sub_ne_zero.mpr (q_pow_ne_one hk).symm

lemma q_pow_sub_one_ne_zero {k : ℕ} (hk : 0 < k) : q ^ k - 1 ≠ 0 :=
  sub_ne_zero.mpr (q_pow_ne_one hk)

lemma multiT_ne_zero (i : ℕ) : multiT i ≠ 0 := by
  simp only [multiT]
  split
  · exact one_ne_zero
  · exact var_ne_zero i

lemma q_zpow_mul_var_pow_ne_one (m : ℤ) {i d : ℕ} (hi : i ≠ 0) (hd : 0 < d) :
    q ^ m * var i ^ d ≠ 1 := by
  intro h
  -- Evaluate at X 0 = 1, X i = 2 (for all other vars = 1)
  have hmul : q ^ m.natAbs * (q ^ m * var i ^ d) = q ^ m.natAbs := by rw [h, mul_one]
  have hnat : ∃ a b : ℕ, q ^ a * var i ^ d = q ^ b := by
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · exact ⟨k, 0, by simpa using h⟩
    · refine ⟨0, k, ?_⟩
      have h' : q ^ (-(k : ℤ)) * var i ^ d = 1 := h
      have hq : (q ^ k : K) ≠ 0 := pow_ne_zero _ q_ne_zero
      calc (q ^ 0 : K) * var i ^ d = q ^ k * (q ^ (-(k : ℤ)) * var i ^ d) := by
              rw [pow_zero, one_mul, ← mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ hq, one_mul]
        _ = q ^ k := by rw [h', mul_one]
  rcases hnat with ⟨a, b, hab⟩
  have hpoly : (MvPolynomial.X 0 ^ a * MvPolynomial.X i ^ d : MvPolynomial ℕ ℚ) =
      MvPolynomial.X 0 ^ b := by
    apply IsFractionRing.injective (MvPolynomial ℕ ℚ) K
    simpa [q, var] using hab
  have hev := congrArg (MvPolynomial.eval (fun j => if j = i then (2 : ℚ) else 1)) hpoly
  simp [hi.symm] at hev
  have : (2 : ℚ) ^ d ≠ 1 := by
    have h2 : (1 : ℚ) < 2 ^ d := one_lt_pow₀ (by norm_num) hd.ne'
    exact h2.ne'
  exact this hev

lemma q_zpow_mul_var_div_ne_one (m : ℤ) {a b : ℕ} (ha : a ≠ 0) (hab : a ≠ b) :
    q ^ m * (var a / multiT b) ≠ 1 := by
  by_cases hb : b = 0
  · subst hb
    simpa [multiT, pow_one] using q_zpow_mul_var_pow_ne_one m ha one_pos
  · intro h
    have hnat : ∃ e1 e2 : ℕ, q ^ e1 * var a = q ^ e2 * var b := by
      have hmb : multiT b = var b := by simp [multiT, hb]
      rw [hmb] at h
      have hvb : var b ≠ 0 := var_ne_zero b
      have h1 : q ^ m * var a = var b := by
        have := congrArg (· * var b) h
        simpa [mul_assoc, div_mul_cancel₀ _ hvb] using this
      rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
      · exact ⟨k, 0, by simpa using h1⟩
      · refine ⟨0, k, ?_⟩
        have hq : (q ^ k : K) ≠ 0 := pow_ne_zero _ q_ne_zero
        calc (q ^ 0 : K) * var a = q ^ k * (q ^ (-(k : ℤ)) * var a) := by
                rw [pow_zero, one_mul, ← mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ hq, one_mul]
          _ = q ^ k * var b := by rw [h1]
    rcases hnat with ⟨e1, e2, he⟩
    have hpoly : (MvPolynomial.X 0 ^ e1 * MvPolynomial.X a : MvPolynomial ℕ ℚ) =
        MvPolynomial.X 0 ^ e2 * MvPolynomial.X b := by
      apply IsFractionRing.injective (MvPolynomial ℕ ℚ) K
      simpa [q, var] using he
    have hev := congrArg (MvPolynomial.eval (fun j => if j = a then (2 : ℚ) else 1)) hpoly
    simp [ha.symm, hab.symm] at hev

/-! ### Section 2: Hecke algebra, Matsumoto theorem, and trace uniqueness -/

/-- Product of T_i along a word w. -/
def wordProd {A : Type} [Ring A] (T : ℕ → A) (w : List ℕ) : A :=
  (w.map T).prod

lemma wordProd_nil {A : Type} [Ring A] (T : ℕ → A) : wordProd T [] = 1 := rfl
lemma wordProd_cons {A : Type} [Ring A] (T : ℕ → A) (i : ℕ) (w : List ℕ) :
    wordProd T (i :: w) = T i * wordProd T w := rfl
lemma wordProd_append {A : Type} [Ring A] (T : ℕ → A) (w1 w2 : List ℕ) :
    wordProd T (w1 ++ w2) = wordProd T w1 * wordProd T w2 := by
  simp [wordProd]

lemma wordProd_comm_of_gt {A : Type} [Ring A] [Algebra K A] {n : ℕ} {T : ℕ → A}
    (hT : IsHecke n T) {k : ℕ} (hk : k + 1 < n) {u : List ℕ} (hu : ∀ i ∈ u, i + 1 < k) :
    T k * wordProd T u = wordProd T u * T k := by
  induction u with
  | nil => simp [wordProd]
  | cons a u ih =>
    have ha : a + 1 < k := hu a (by simp)
    have hu' : ∀ i ∈ u, i + 1 < k := fun i hi => hu i (by simp [hi])
    calc T k * (T a * wordProd T u)
        = (T k * T a) * wordProd T u := by rw [mul_assoc]
      _ = (T a * T k) * wordProd T u := by rw [(hT.2.2 a k ha hk).symm]
      _ = T a * (T k * wordProd T u) := by rw [mul_assoc]
      _ = T a * (wordProd T u * T k) := by rw [ih hu']
      _ = (T a * wordProd T u) * T k := by rw [mul_assoc]

lemma wordProd_comm_disjoint {A : Type} [Ring A] [Algebra K A] {n : ℕ} {T : ℕ → A}
    (hT : IsHecke n T) {u v : List ℕ}
    (hsep : ∀ a ∈ u, ∀ b ∈ v, a + 1 < b ∧ b + 1 < n) :
    wordProd T u * wordProd T v = wordProd T v * wordProd T u := by
  by_cases hu : u = []
  · subst hu; simp [wordProd]
  · obtain ⟨a0, ha0⟩ := List.exists_mem_of_ne_nil u hu
    induction v with
    | nil => simp [wordProd]
    | cons b v ih =>
      have hb : ∀ a ∈ u, a + 1 < b := fun a ha => (hsep a ha b (by simp)).1
      have hbn : b + 1 < n := (hsep a0 ha0 b (by simp)).2
      have hcomm : T b * wordProd T u = wordProd T u * T b :=
        wordProd_comm_of_gt hT hbn hb
      have hsep' : ∀ a ∈ u, ∀ b' ∈ v, a + 1 < b' ∧ b' + 1 < n :=
        fun a ha b' hb' => hsep a ha b' (by simp [hb'])
      calc wordProd T u * (T b * wordProd T v)
          = (wordProd T u * T b) * wordProd T v := by rw [mul_assoc]
        _ = (T b * wordProd T u) * wordProd T v := by rw [hcomm]
        _ = T b * (wordProd T u * wordProd T v) := by rw [mul_assoc]
        _ = T b * (wordProd T v * wordProd T u) := by rw [ih hsep']
        _ = (T b * wordProd T v) * wordProd T u := by rw [mul_assoc]

/-- Evaluation of a formal K-linear combination of words. -/
def evalComb {A : Type} [Ring A] [Algebra K A] (T : ℕ → A) (L : List (K × List ℕ)) : A :=
  (L.map fun p => p.1 • wordProd T p.2).sum

lemma evalComb_append {A : Type} [Ring A] [Algebra K A] (T : ℕ → A) (L1 L2 : List (K × List ℕ)) :
    evalComb T (L1 ++ L2) = evalComb T L1 + evalComb T L2 := by
  simp [evalComb]

lemma evalComb_mul_left {A : Type} [Ring A] [Algebra K A] (T : ℕ → A)
    (w : List ℕ) (L : List (K × List ℕ)) :
    wordProd T w * evalComb T L = evalComb T (L.map fun p => (p.1, w ++ p.2)) := by
  induction L with
  | nil => simp [evalComb]
  | cons p L ih =>
    simp [evalComb, mul_add, Algebra.mul_smul_comm, wordProd_append] at ih ⊢
    rw [ih]

lemma evalComb_mul_right {A : Type} [Ring A] [Algebra K A] (T : ℕ → A)
    (L : List (K × List ℕ)) (w : List ℕ) :
    evalComb T L * wordProd T w = evalComb T (L.map fun p => (p.1, p.2 ++ w)) := by
  induction L with
  | nil => simp [evalComb]
  | cons p L ih =>
    simp [evalComb, add_mul, Algebra.smul_mul_assoc, wordProd_append] at ih ⊢
    rw [ih]

lemma evalComb_smul {A : Type} [Ring A] [Algebra K A] (T : ℕ → A)
    (c : K) (L : List (K × List ℕ)) :
    c • evalComb T L = evalComb T (L.map fun p => (c * p.1, p.2)) := by
  induction L with
  | nil => simp [evalComb]
  | cons p L ih =>
    simp [evalComb, smul_add, mul_smul] at ih ⊢
    rw [ih]

lemma evalComb_cons {A : Type} [Ring A] [Algebra K A] (T : ℕ → A)
    (p : K × List ℕ) (L : List (K × List ℕ)) :
    evalComb T (p :: L) = p.1 • wordProd T p.2 + evalComb T L := rfl

/-- Split a list at the first occurrence of k. -/
lemma list_split_first {α : Type} [DecidableEq α] (k : α) (w : List α) (hk : k ∈ w) :
    ∃ u v : List α, w = u ++ k :: v ∧ k ∉ u := by
  induction w with
  | nil => simp at hk
  | cons a w ih =>
    by_cases ha : a = k
    · subst ha; exact ⟨[], w, rfl, by simp⟩
    · have hk' : k ∈ w := by
        rcases List.mem_cons.mp hk with rfl | h
        · exact absurd rfl ha
        · exact h
      obtain ⟨u, v, rfl, hu⟩ := ih hk'
      exact ⟨a :: u, v, rfl, by simp [Ne.symm ha, hu]⟩

/-- Universal Hecke reduction: every word in {0, ..., m-1} equals a K-linear combination of words
    in {0, ..., m-1} with at most one occurrence of m-1. -/
lemma hecke_reduce_top : ∀ (m : ℕ) (w : List ℕ), (∀ i ∈ w, i < m) →
    ∃ L : List (K × List ℕ),
      (∀ p ∈ L, (∀ i ∈ p.2, i < m) ∧ (0 < m → p.2.count (m - 1) ≤ 1)) ∧
      ∀ (n : ℕ) (hn : m < n) (A : Type) [Ring A] [Algebra K A] (T : ℕ → A),
        IsHecke n T → wordProd T w = evalComb T L := by
  intro m
  induction m with
  | zero =>
    intro w hw
    have hw0 : w = [] := by
      cases w with
      | nil => rfl
      | cons a _ => exact absurd (hw a (by simp)) (Nat.not_lt_zero _)
    subst hw0
    exact ⟨[(1, [])], by simp, fun _ _ _ _ _ _ _ => by simp [evalComb, wordProd]⟩
  | succ k ih_m =>
    -- Prove by strong induction on w.count k!
    have main : ∀ c : ℕ, ∀ w : List ℕ, (∀ i ∈ w, i < k + 1) → w.count k = c →
        ∃ L : List (K × List ℕ),
          (∀ p ∈ L, (∀ i ∈ p.2, i < k + 1) ∧ p.2.count k ≤ 1) ∧
          ∀ (n : ℕ) (hn : k + 1 < n) (A : Type) [Ring A] [Algebra K A] (T : ℕ → A),
            IsHecke n T → wordProd T w = evalComb T L := by
      intro c
      induction c using Nat.strongRecOn with
      | ind c ih_c =>
        intro w hw hc
        by_cases hc1 : c ≤ 1
        · refine ⟨[(1, w)], ?_, fun _ _ _ _ _ _ _ => by simp [evalComb]⟩
          intro p hp
          simp only [List.mem_singleton] at hp
          subst hp
          exact ⟨hw, hc.symm ▸ hc1⟩
        · -- c ≥ 2: split at first two occurrences of k
          have hk1 : k ∈ w := List.count_pos_iff.mp (by omega)
          obtain ⟨u1, r1, rfl, hu1⟩ := list_split_first k w hk1
          have hr1_cnt : r1.count k = c - 1 := by
            have : (u1 ++ k :: r1).count k = u1.count k + (1 + r1.count k) := by
              simp [List.count_append, List.count_cons, add_comm]
            have hu1_0 : u1.count k = 0 := List.count_eq_zero.mpr hu1
            omega
          have hk2 : k ∈ r1 := List.count_pos_iff.mp (by omega)
          obtain ⟨mid, u2, rfl, hmid⟩ := list_split_first k r1 hk2
          have hmid_lt : ∀ i ∈ mid, i < k := by
            intro i hi
            have hlt := hw i (by simp [hi])
            have hne : i ≠ k := fun h => hmid (h ▸ hi)
            omega
          obtain ⟨Lmid, hLmid_prop, hLmid_eq⟩ := ih_m mid hmid_lt
          -- For each (a, v) in Lmid, T k * wordProd T v * T k reduces to count k ≤ 1!
          -- So u1 ++ [k] ++ v ++ [k] ++ u2 reduces to words with count k < c!
          have step_one : ∀ p ∈ Lmid,
              ∃ L' : List (K × List ℕ),
                (∀ q ∈ L', (∀ i ∈ q.2, i < k + 1) ∧ q.2.count k ≤ 1) ∧
                ∀ (n : ℕ) (hn : k + 1 < n) (A : Type) [Ring A] [Algebra K A] (T : ℕ → A),
                  IsHecke n T → wordProd T (u1 ++ k :: p.2 ++ k :: u2) = evalComb T L' := by
            intro p hp
            obtain ⟨hv_lt, hv_cnt⟩ := hLmid_prop p hp
            -- Split on whether k > 0 and (k - 1) ∈ p.2
            by_cases hk0 : ∃ j, k = j + 1 ∧ j ∈ p.2
            · rcases hk0 with ⟨j, rfl, hj⟩
              have hj_cnt : p.2.count j ≤ 1 := hv_cnt (by omega)
              obtain ⟨v1, v2, hv_eq, hv1⟩ := list_split_first j p.2 hj
              have hv2_not : j ∉ v2 := by
                intro hmem
                have h1 : (v1 ++ j :: v2).count j ≥ 2 := by
                  have hpos : 0 < v2.count j := List.count_pos_iff.mpr hmem
                  simp [List.count_append, List.count_cons]
                  omega
                rw [← hv_eq] at h1
                omega
              have hv1_lt : ∀ i ∈ v1, i + 1 < j + 1 := fun i hi => by
                have hlt := hv_lt i (by rw [hv_eq]; simp [hi])
                have hne : i ≠ j := fun h => hv1 (h ▸ hi)
                omega
              have hv2_lt : ∀ i ∈ v2, i + 1 < j + 1 := fun i hi => by
                have hlt := hv_lt i (by rw [hv_eq]; simp [hi])
                have hne : i ≠ j := fun h => hv2_not (h ▸ hi)
                omega
              let w_new := u1 ++ v1 ++ [j, j + 1, j] ++ v2 ++ u2
              have hw_new_lt : ∀ i ∈ w_new, i < j + 1 + 1 := by
                intro i hi
                simp only [w_new, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
                rcases hi with (((hi | hi) | (rfl | rfl | rfl)) | hi) | hi
                · exact hw i (by simp [hi])
                · exact Nat.lt_succ_of_lt (hv_lt i (by rw [hv_eq]; simp [hi]))
                · omega
                · omega
                · omega
                · exact Nat.lt_succ_of_lt (hv_lt i (by rw [hv_eq]; simp [hi]))
                · exact hw i (by simp [hi])
              have hw_new_cnt : w_new.count (j + 1) < c := by
                have hu1_0 : u1.count (j + 1) = 0 := List.count_eq_zero.mpr hu1
                have hv1_0 : v1.count (j + 1) = 0 := List.count_eq_zero.mpr fun h => by
                  have := hv_lt (j + 1) (by rw [hv_eq]; simp [h]); omega
                have hv2_0 : v2.count (j + 1) = 0 := List.count_eq_zero.mpr fun h => by
                  have := hv_lt (j + 1) (by rw [hv_eq]; simp [h]); omega
                have hu2_cnt : u2.count (j + 1) = c - 2 := by
                  have : (mid ++ (j + 1) :: u2).count (j + 1) = mid.count (j + 1) + (1 + u2.count (j + 1)) := by
                    simp [List.count_append, List.count_cons, add_comm]
                  have hmid_0 : mid.count (j + 1) = 0 := List.count_eq_zero.mpr hmid
                  omega
                have hne : j ≠ j + 1 := by omega
                simp [w_new, List.count_append, List.count_cons, hu1_0, hv1_0, hv2_0, hu2_cnt, hne]
                omega
              obtain ⟨L', hL'_prop, hL'_eq⟩ := ih_c (w_new.count (j + 1)) hw_new_cnt w_new hw_new_lt rfl
              refine ⟨L', hL'_prop, fun n hn A _ _ T hT => ?_⟩
              rw [← hL'_eq n hn A T hT]
              have hc1 : T (j + 1) * wordProd T v1 = wordProd T v1 * T (j + 1) :=
                wordProd_comm_of_gt hT (by omega) hv1_lt
              have hc2 : T (j + 1) * wordProd T v2 = wordProd T v2 * T (j + 1) :=
                wordProd_comm_of_gt hT (by omega) hv2_lt
              have hbr : T (j + 1) * T j * T (j + 1) = T j * T (j + 1) * T j :=
                (hT.2.1 j (by omega)).symm
              simp only [w_new, hv_eq, wordProd_append, wordProd_cons, wordProd_nil, mul_one, mul_assoc]
              calc wordProd T u1 * (T (j + 1) * (wordProd T v1 * (T j * (wordProd T v2 * (T (j + 1) * wordProd T u2)))))
                  = wordProd T u1 * ((T (j + 1) * wordProd T v1) * (T j * ((wordProd T v2 * T (j + 1)) * wordProd T u2))) := by
                      simp only [mul_assoc]
                _ = wordProd T u1 * ((wordProd T v1 * T (j + 1)) * (T j * ((T (j + 1) * wordProd T v2) * wordProd T u2))) := by
                      rw [hc1, ← hc2]
                _ = wordProd T u1 * (wordProd T v1 * ((T (j + 1) * T j * T (j + 1)) * (wordProd T v2 * wordProd T u2))) := by
                      simp only [mul_assoc]
                _ = wordProd T u1 * (wordProd T v1 * ((T j * T (j + 1) * T j) * (wordProd T v2 * wordProd T u2))) := by
                      rw [hbr]
                _ = wordProd T u1 * (wordProd T v1 * (T j * (T (j + 1) * (T j * (wordProd T v2 * wordProd T u2))))) := by
                      simp only [mul_assoc]
            · -- No (k - 1) in p.2: so all elements of p.2 have i + 1 < k, commuting with T k!
              have hv_comm : ∀ i ∈ p.2, i + 1 < k := by
                intro i hi
                have hlt := hv_lt i hi
                by_cases hk_zero : k = 0
                · omega
                · have hne : i ≠ k - 1 := fun h => hk0 ⟨k - 1, by omega, h ▸ hi⟩
                  omega
              let wA := u1 ++ p.2 ++ [k] ++ u2
              let wB := u1 ++ p.2 ++ u2
              have hwA_lt : ∀ i ∈ wA, i < k + 1 := by
                intro i hi
                simp only [wA, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
                rcases hi with ((hi | hi) | rfl) | hi
                · exact hw i (by simp [hi])
                · exact Nat.lt_succ_of_lt (hv_lt i hi)
                · omega
                · exact hw i (by simp [hi])
              have hwB_lt : ∀ i ∈ wB, i < k + 1 := by
                intro i hi
                simp only [wB, List.mem_append] at hi
                rcases hi with (hi | hi) | hi
                · exact hw i (by simp [hi])
                · exact Nat.lt_succ_of_lt (hv_lt i hi)
                · exact hw i (by simp [hi])
              have hu1_0 : u1.count k = 0 := List.count_eq_zero.mpr hu1
              have hp2_0 : p.2.count k = 0 := List.count_eq_zero.mpr fun h => by
                have := hv_lt k h; omega
              have hu2_cnt : u2.count k = c - 2 := by
                have : (mid ++ k :: u2).count k = mid.count k + (1 + u2.count k) := by
                  simp [List.count_append, List.count_cons, add_comm]
                have hmid_0 : mid.count k = 0 := List.count_eq_zero.mpr hmid
                omega
              have hwA_cnt : wA.count k < c := by
                simp [wA, List.count_append, List.count_cons, hu1_0, hp2_0, hu2_cnt]; omega
              have hwB_cnt : wB.count k < c := by
                simp [wB, List.count_append, hu1_0, hp2_0, hu2_cnt]; omega
              obtain ⟨LA, hLA_prop, hLA_eq⟩ := ih_c (wA.count k) hwA_cnt wA hwA_lt rfl
              obtain ⟨LB, hLB_prop, hLB_eq⟩ := ih_c (wB.count k) hwB_cnt wB hwB_lt rfl
              refine ⟨(LA.map fun x => ((q - 1) * x.1, x.2)) ++ (LB.map fun x => (q * x.1, x.2)), ?_, ?_⟩
              · intro r hr
                simp only [List.mem_append, List.mem_map] at hr
                rcases hr with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
                · exact hLA_prop x hx
                · exact hLB_prop x hx
              · intro n hn A _ _ T hT
                rw [evalComb_append, ← evalComb_smul, ← evalComb_smul, ← hLA_eq n hn A T hT, ← hLB_eq n hn A T hT]
                have hcm : T k * wordProd T p.2 = wordProd T p.2 * T k :=
                  wordProd_comm_of_gt hT (by omega) hv_comm
                have hsq : T k * T k = (q - 1) • T k + q • (1 : A) := hT.1 k (by omega)
                simp only [wA, wB, wordProd_append, wordProd_cons, wordProd_nil, mul_one, mul_assoc]
                calc wordProd T u1 * (T k * (wordProd T p.2 * (T k * wordProd T u2)))
                    = wordProd T u1 * ((T k * wordProd T p.2) * (T k * wordProd T u2)) := by
                        simp only [mul_assoc]
                  _ = wordProd T u1 * ((wordProd T p.2 * T k) * (T k * wordProd T u2)) := by
                        rw [hcm]
                  _ = wordProd T u1 * (wordProd T p.2 * ((T k * T k) * wordProd T u2)) := by
                        simp only [mul_assoc]
                  _ = wordProd T u1 * (wordProd T p.2 * (((q - 1) • T k + q • (1 : A)) * wordProd T u2)) := by
                        rw [hsq]
                  _ = (q - 1) • (wordProd T u1 * (wordProd T p.2 * (T k * wordProd T u2))) +
                      q • (wordProd T u1 * (wordProd T p.2 * wordProd T u2)) := by
                        simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, one_mul]
          -- Combine all p ∈ Lmid!
          have combine : ∀ (L0 : List (K × List ℕ)), (∀ p ∈ L0, p ∈ Lmid) →
              ∃ Lout : List (K × List ℕ),
                (∀ r ∈ Lout, (∀ i ∈ r.2, i < k + 1) ∧ r.2.count k ≤ 1) ∧
                ∀ (n : ℕ) (hn : k + 1 < n) (A : Type) [Ring A] [Algebra K A] (T : ℕ → A),
                  IsHecke n T →
                  wordProd T u1 * (T k * evalComb T L0 * (T k * wordProd T u2)) = evalComb T Lout := by
            intro L0 hL0
            induction L0 with
            | nil =>
              exact ⟨[], by simp, fun _ _ _ _ _ _ _ => by simp [evalComb]⟩
            | cons p L0 ih0 =>
              obtain ⟨Lp, hLp_prop, hLp_eq⟩ := step_one p (hL0 p (by simp))
              obtain ⟨Lr, hLr_prop, hLr_eq⟩ := ih0 (fun x hx => hL0 x (by simp [hx]))
              refine ⟨(Lp.map fun x => (p.1 * x.1, x.2)) ++ Lr, ?_, ?_⟩
              · intro r hr
                simp only [List.mem_append, List.mem_map] at hr
                rcases hr with ⟨x, hx, rfl⟩ | hr
                · exact hLp_prop x hx
                · exact hLr_prop r hr
              · intro n hn A _ _ T hT
                rw [evalComb_append, ← evalComb_smul, ← hLp_eq n hn A T hT, ← hLr_eq n hn A T hT,
                    evalComb_cons]
                simp only [wordProd_append, wordProd_cons, mul_add, add_mul,
                  Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
          obtain ⟨Lout, hLout_prop, hLout_eq⟩ := combine Lmid (fun _ h => h)
          refine ⟨Lout, hLout_prop, fun n hn A _ _ T hT => ?_⟩
          have hmid_eval := hLmid_eq n (by omega) A T hT
          rw [← hLout_eq n hn A T hT, ← hmid_eval]
          simp [wordProd_append, wordProd_cons, mul_assoc]
    intro w hw
    obtain ⟨L, hL_prop, hL_eq⟩ := main (w.count k) w hw rfl
    exact ⟨L, fun p hp => ⟨(hL_prop p hp).1, fun _ => (hL_prop p hp).2⟩, hL_eq⟩

/-- Descending / ascending block tail helper: B_r = T (n - r) * ... * T (n - 2). -/
def tailWord (n r : ℕ) : List ℕ :=
  (List.range (r - 1)).map (fun i => (n - r) + i)

lemma blockProduct_append_single {A : Type} [Ring A] (T : ℕ → A) (l : List ℕ) (r s : ℕ) :
    blockProduct T (l ++ [r]) s =
      blockProduct T l s * wordProd T ((List.range (r - 1)).map fun i => (s + l.sum) + i) := by
  induction l generalizing s with
  | nil => simp [blockProduct, wordProd, List.map_map, Function.comp_def]
  | cons a l ih =>
    simp [blockProduct, ih, mul_assoc, add_assoc]

/-- Universal trace reduction: for any word w in {0, ..., n-2}, there is a universal K-linear
    combination of blockProduct T l 0 (with positive parts summing to n) matching τ (wordProd T w)
    for EVERY Hecke algebra A and EVERY trace τ! -/
lemma hecke_trace_reduction : ∀ (n : ℕ) (w : List ℕ), (∀ i ∈ w, i + 1 < n) →
    ∃ cs : List (K × List ℕ),
      (∀ p ∈ cs, (∀ r ∈ p.2, 0 < r) ∧ p.2.sum = n) ∧
      ∀ (A : Type) [Ring A] [Algebra K A] (T : ℕ → A) {M : Type} [AddCommGroup M] [Module K M]
        (τ : A →ₗ[K] M), IsHecke n T → (∀ a b : A, τ (a * b) = τ (b * a)) →
        τ (wordProd T w) = (cs.map fun p => p.1 • τ (blockProduct T p.2 0)).sum := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih_n =>
    by_cases hn0 : n = 0
    · subst hn0
      intro w hw
      have hw0 : w = [] := by
        cases w with
        | nil => rfl
        | cons a _ => exact absurd (hw a (by simp)) (Nat.not_lt_zero _)
      subst hw0
      exact ⟨[(1, [])], by simp, fun _ _ _ _ _ _ _ _ _ _ => by simp [wordProd, blockProduct]⟩
    · -- Inner induction: for r = 1 .. n (going DOWN from n to 1, i.e., induct on d = n - r),
      -- τ (wordProd T w * wordProd T (tailWord n r)) reduces to blockProducts!
      have inner : ∀ d : ℕ, ∀ r : ℕ, r + d = n → 0 < r →
          ∀ w : List ℕ, (∀ i ∈ w, i < d) →
          ∃ cs : List (K × List ℕ),
            (∀ p ∈ cs, (∀ x ∈ p.2, 0 < x) ∧ p.2.sum = n) ∧
            ∀ (A : Type) [Ring A] [Algebra K A] (T : ℕ → A) {M : Type} [AddCommGroup M] [Module K M]
              (τ : A →ₗ[K] M), IsHecke n T → (∀ a b : A, τ (a * b) = τ (b * a)) →
              τ (wordProd T w * wordProd T (tailWord n r)) =
                (cs.map fun p => p.1 • τ (blockProduct T p.2 0)).sum := by
        intro d
        induction d with
        | zero =>
          intro r hrd hr w hw
          have hrn : r = n := by omega
          subst hrn
          have hw0 : w = [] := by
            cases w with
            | nil => rfl
            | cons a _ => exact absurd (hw a (by simp)) (Nat.not_lt_zero _)
          subst hw0
          refine ⟨[(1, [r])], by simp [hr], fun A _ _ T M _ _ τ _ _ => ?_⟩
          simp [wordProd, tailWord, blockProduct, List.map_map, Function.comp_def]
        | succ d' ih_d =>
          intro r hrd hr w hw
          -- Reduce w (elements < d' + 1) to words with at most one occurrence of d'
          obtain ⟨Lw, hLw_prop, hLw_eq⟩ := hecke_reduce_top (d' + 1) w hw
          have step : ∀ p ∈ Lw,
              ∃ cs : List (K × List ℕ),
                (∀ q ∈ cs, (∀ x ∈ q.2, 0 < x) ∧ q.2.sum = n) ∧
                ∀ (A : Type) [Ring A] [Algebra K A] (T : ℕ → A) {M : Type} [AddCommGroup M] [Module K M]
                  (τ : A →ₗ[K] M), IsHecke n T → (∀ a b : A, τ (a * b) = τ (b * a)) →
                  τ (wordProd T p.2 * wordProd T (tailWord n r)) =
                    (cs.map fun q => q.1 • τ (blockProduct T q.2 0)).sum := by
            intro p hp
            obtain ⟨hv_lt, hv_cnt⟩ := hLw_prop p hp
            by_cases hd_mem : d' ∈ p.2
            · -- d' appears ONCE in p.2: p.2 = u ++ [d'] ++ v, with u, v having elements < d'
              obtain ⟨u, v, hv_eq, hu_not⟩ := list_split_first d' p.2 hd_mem
              have hv_not : d' ∉ v := by
                intro hm
                have h1 : (u ++ d' :: v).count d' ≥ 2 := by
                  have hpos : 0 < v.count d' := List.count_pos_iff.mpr hm
                  simp [List.count_append, List.count_cons]; omega
                have hle : p.2.count d' ≤ 1 := by
                  simpa using hv_cnt (Nat.succ_pos d')
                rw [← hv_eq] at h1
                omega
              have hu_lt : ∀ i ∈ u, i < d' := fun i hi => by
                have := hv_lt i (by rw [hv_eq]; simp [hi])
                have : i ≠ d' := fun h => hu_not (h ▸ hi)
                omega
              have hv_lt' : ∀ i ∈ v, i < d' := fun i hi => by
                have := hv_lt i (by rw [hv_eq]; simp [hi])
                have : i ≠ d' := fun h => hv_not (h ▸ hi)
                omega
              have hvu_lt : ∀ i ∈ v ++ u, i < d' := fun i hi => by
                rcases List.mem_append.mp hi with h | h
                · exact hv_lt' i h
                · exact hu_lt i h
              obtain ⟨cs, hcs_prop, hcs_eq⟩ := ih_d (r + 1) (by omega) (by omega) (v ++ u) hvu_lt
              refine ⟨cs, hcs_prop, fun A _ _ T M _ _ τ hT hcyc => ?_⟩
              rw [← hcs_eq A T τ hT hcyc]
              -- Show tailWord n (r + 1) = d' :: tailWord n r!
              have htail : tailWord n (r + 1) = d' :: tailWord n r := by
                unfold tailWord
                have hsub1 : r + 1 - 1 = (r - 1) + 1 := by omega
                have hsub2 : n - (r + 1) = d' := by omega
                have hsub3 : n - r = d' + 1 := by omega
                rw [hsub1, hsub2, hsub3, List.range_succ_eq_map, List.map_cons, List.map_map]
                simp only [add_zero, List.cons.injEq, true_and]
                apply List.map_congr_left
                intro x _
                simp only [Function.comp_apply]
                omega
              have hv_comm : wordProd T v * wordProd T (tailWord n r) =
                  wordProd T (tailWord n r) * wordProd T v := by
                apply wordProd_comm_disjoint hT
                intro a ha b hb
                simp only [tailWord, List.mem_map, List.mem_range] at hb
                rcases hb with ⟨x, hx, rfl⟩
                have ha' := hv_lt' a ha
                omega
              rw [hv_eq, htail, wordProd_append, wordProd_cons, wordProd_append, wordProd_cons]
              calc τ (wordProd T u * (T d' * wordProd T v) * wordProd T (tailWord n r))
                  = τ (wordProd T u * T d' * (wordProd T v * wordProd T (tailWord n r))) := by
                      simp only [mul_assoc]
                _ = τ (wordProd T u * T d' * (wordProd T (tailWord n r) * wordProd T v)) := by
                      rw [hv_comm]
                _ = τ ((wordProd T u * (T d' * wordProd T (tailWord n r))) * wordProd T v) := by
                      simp only [mul_assoc]
                _ = τ (wordProd T v * (wordProd T u * (T d' * wordProd T (tailWord n r)))) := by
                      rw [hcyc]
                _ = τ (wordProd T v * wordProd T u * (T d' * wordProd T (tailWord n r))) := by
                      simp only [mul_assoc]
            · -- d' ∉ p.2: so all elements of p.2 have i < d', hence i + 1 < d' + 1 = n - r!
              -- Apply outer induction hypothesis on n - r < n!
              have hp_lt : ∀ i ∈ p.2, i + 1 < n - r := fun i hi => by
                have := hv_lt i hi
                have : i ≠ d' := fun h => hd_mem (h ▸ hi)
                omega
              obtain ⟨cs0, hcs0_prop, hcs0_eq⟩ := ih_n (n - r) (by omega) p.2 hp_lt
              refine ⟨cs0.map fun q => (q.1, q.2 ++ [r]), ?_, ?_⟩
              · intro q hq
                simp only [List.mem_map] at hq
                rcases hq with ⟨q0, hq0, rfl⟩
                obtain ⟨hpos, hsum⟩ := hcs0_prop q0 hq0
                refine ⟨fun x hx => ?_, by simp [hsum]; omega⟩
                simp only [List.mem_append, List.mem_singleton] at hx
                rcases hx with h | rfl
                · exact hpos x h
                · exact hr
              · intro A _ _ T M _ _ τ hT hcyc
                -- Define τ'(x) = τ(x * wordProd T (tailWord n r)) on the subalgebra generated by T 0..n-r-2!
                -- Wait: we only need τ' to be a trace on the subalgebra H_{n-r} (all elements commuting with tailWord n r)!
                -- Even simpler: define A' = { a : A // a * tail = tail * a } (Subalgebra K A)!
                let tail := wordProd T (tailWord n r)
                let A' : Subalgebra K A :=
                  { carrier := { a : A | a * tail = tail * a }
                    mul_mem' := fun {a b} ha hb => by
                      change a * b * tail = tail * (a * b)
                      rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
                    one_mem' := by change 1 * tail = tail * 1; simp
                    add_mem' := fun {a b} ha hb => by
                      change (a + b) * tail = tail * (a + b)
                      rw [add_mul, mul_add, ha, hb]
                    zero_mem' := by change 0 * tail = tail * 0; simp
                    algebraMap_mem' := fun c => by
                      change algebraMap K A c * tail = tail * algebraMap K A c
                      exact Algebra.commutes c tail }
                let T' : ℕ → A' := fun i =>
                  if h : i + 1 < n - r then
                    ⟨T i, by
                      change T i * tail = tail * T i
                      have hc := wordProd_comm_disjoint hT (u := [i]) (v := tailWord n r) (by
                        intro a ha b hb
                        simp only [List.mem_singleton] at ha; subst ha
                        simp only [tailWord, List.mem_map, List.mem_range] at hb
                        rcases hb with ⟨x, hx, rfl⟩
                        omega)
                      simpa [wordProd, tail] using hc⟩
                  else 0
                have hT' : IsHecke (n - r) T' := by
                  refine ⟨?_, ?_, ?_⟩
                  · intro i hi; apply Subtype.ext
                    simp [T', hi, hT.1 i (by omega)]
                  · intro i hi; apply Subtype.ext
                    simp [T', hi, (by omega : i + 1 < n - r), (by omega : i + 1 + 1 < n - r),
                      hT.2.1 i (by omega)]
                  · intro i j hij hj; apply Subtype.ext
                    simp [T', hj, (by omega : i + 1 < n - r), hT.2.2 i j hij (by omega)]
                let τ' : A' →ₗ[K] M :=
                  { toFun := fun a => τ (a.1 * tail)
                    map_add' := fun a b => by simp [add_mul]
                    map_smul' := fun c a => by simp [Algebra.smul_mul_assoc] }
                have hcyc' : ∀ a b : A', τ' (a * b) = τ' (b * a) := by
                  intro a b
                  change τ (a.1 * b.1 * tail) = τ (b.1 * a.1 * tail)
                  rw [mul_assoc, b.2, ← mul_assoc, hcyc (a.1 * tail) b.1, ← mul_assoc]
                have hwp : (wordProd T' p.2).1 = wordProd T p.2 := by
                  have aux : ∀ u : List ℕ, (∀ i ∈ u, i + 1 < n - r) → (wordProd T' u).1 = wordProd T u := by
                    intro u hu
                    induction u with
                    | nil => rfl
                    | cons a u ih =>
                      have ha : a + 1 < n - r := hu a (by simp)
                      have hu' : ∀ i ∈ u, i + 1 < n - r := fun i hi => hu i (by simp [hi])
                      simp only [wordProd_cons, Subalgebra.coe_mul, ih hu']
                      simp [T', ha]
                  exact aux p.2 hp_lt
                have hbp : ∀ l : List ℕ, ∀ s : ℕ, s + l.sum ≤ n - r →
                    (blockProduct T' l s).1 = blockProduct T l s := by
                  intro l
                  induction l with
                  | nil => intro s _; rfl
                  | cons a l ih =>
                    intro s hs
                    simp only [blockProduct, Subalgebra.coe_mul, ih (s + a) (by simp at hs; omega)]
                    congr 1
                    have aux : ∀ m : ℕ, s + m < n - r →
                        (((List.range m).map fun i => T' (s + i)).prod : A').1 =
                          ((List.range m).map fun i => T (s + i)).prod := by
                      intro m hm
                      induction m with
                      | zero => rfl
                      | succ m ihm =>
                        rw [List.range_succ, List.map_append, List.prod_append,
                            List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
                            List.map_singleton, List.prod_singleton, Subalgebra.coe_mul, ihm (by omega)]
                        congr 1
                        simp only [T', dif_pos (by omega : s + m + 1 < n - r)]
                    by_cases ha : a = 0
                    · subst ha; rfl
                    · exact aux (a - 1) (by simp at hs; omega)
                have hmain := hcs0_eq A' T' τ' hT' hcyc'
                have hlhs : τ' (wordProd T' p.2) = τ (wordProd T p.2 * tail) := by
                  change τ ((wordProd T' p.2).1 * tail) = _; rw [hwp]
                rw [hlhs] at hmain
                rw [hmain, List.map_map]
                congr 1
                apply List.map_congr_left
                intro q0 hq0
                obtain ⟨_, hsum⟩ := hcs0_prop q0 hq0
                simp only [Function.comp_apply, τ', LinearMap.coe_mk, AddHom.coe_mk]
                congr 1
                rw [hbp q0.2 0 (by omega), blockProduct_append_single]
                simp [tail, tailWord, hsum]
          -- Combine all p ∈ Lw!
          have combine : ∀ (L0 : List (K × List ℕ)), (∀ p ∈ L0, p ∈ Lw) →
              ∃ cs : List (K × List ℕ),
                (∀ q ∈ cs, (∀ x ∈ q.2, 0 < x) ∧ q.2.sum = n) ∧
                ∀ (A : Type) [Ring A] [Algebra K A] (T : ℕ → A) {M : Type} [AddCommGroup M] [Module K M]
                  (τ : A →ₗ[K] M), IsHecke n T → (∀ a b : A, τ (a * b) = τ (b * a)) →
                  τ (evalComb T L0 * wordProd T (tailWord n r)) =
                    (cs.map fun q => q.1 • τ (blockProduct T q.2 0)).sum := by
            intro L0 hL0
            induction L0 with
            | nil => exact ⟨[], by simp, fun _ _ _ _ _ _ _ _ _ _ => by simp [evalComb]⟩
            | cons p L0 ih0 =>
              obtain ⟨cs1, hcs1_p, hcs1_e⟩ := step p (hL0 p (by simp))
              obtain ⟨cs2, hcs2_p, hcs2_e⟩ := ih0 (fun x hx => hL0 x (by simp [hx]))
              refine ⟨(cs1.map fun q => (p.1 * q.1, q.2)) ++ cs2, ?_, ?_⟩
              · intro q hq
                simp only [List.mem_append, List.mem_map] at hq
                rcases hq with ⟨q1, hq1, rfl⟩ | hq
                · exact hcs1_p q1 hq1
                · exact hcs2_p q hq
              · intro A _ _ T M _ _ τ hT hcyc
                rw [evalComb_cons, add_mul, map_add, Algebra.smul_mul_assoc, map_smul,
                    List.map_append, List.sum_append, hcs1_e A T τ hT hcyc, hcs2_e A T τ hT hcyc]
                congr 1
                rw [List.smul_sum, List.map_map]
                congr 1
                rw [List.map_map]
                apply List.map_congr_left
                intro q1 _
                simp [mul_smul]
          obtain ⟨cs, hcs_p, hcs_e⟩ := combine Lw (fun _ h => h)
          refine ⟨cs, hcs_p, fun A _ _ T M _ _ τ hT hcyc => ?_⟩
          rw [hLw_eq n (by omega) A T hT, hcs_e A T τ hT hcyc]
      intro w hw
      have hw' : ∀ i ∈ w, i < n - 1 := fun i hi => by have := hw i hi; omega
      obtain ⟨cs, hcs_p, hcs_e⟩ := inner (n - 1) 1 (by omega) one_pos w hw'
      refine ⟨cs, hcs_p, fun A _ _ T M _ _ τ hT hcyc => ?_⟩
      simpa [tailWord, wordProd] using hcs_e A T τ hT hcyc

/-! ### Section 2b: Yang-Baxter braid invariance & Matsumoto theorem -/

lemma endpoint_append (w1 w2 : List ℕ) (σ : ℕ → ℕ) :
    endpoint (w1 ++ w2) σ = endpoint w2 (endpoint w1 σ) := by
  induction w1 generalizing σ with
  | nil => rfl
  | cons i w1 ih => simpa [endpoint] using ih (σ ∘ Equiv.swap i (i + 1))

lemma yangBaxter_append {A : Type} [Ring A] [Algebra K A] (T : ℕ → A) (u : ℕ → K)
    (w1 w2 : List ℕ) (σ : ℕ → ℕ) :
    yangBaxter T u (w1 ++ w2) σ =
      yangBaxter T u w1 σ * yangBaxter T u w2 (endpoint w1 σ) := by
  induction w1 generalizing σ with
  | nil => simp [yangBaxter, endpoint]
  | cons i w1 ih =>
    simp only [List.cons_append, yangBaxter, endpoint, ih, mul_assoc]

lemma yangBaxter_as_evalComb (u : ℕ → K) (w : List ℕ) (σ : ℕ → ℕ) :
    ∃ L : List (K × List ℕ),
      (∀ p ∈ L, ∀ i ∈ p.2, i ∈ w) ∧
      ∀ (A : Type) [Ring A] [Algebra K A] (T : ℕ → A),
        yangBaxter T u w σ = evalComb T L := by
  induction w generalizing σ with
  | nil =>
    exact ⟨[(1, [])], by simp, fun _ _ _ _ => by simp [yangBaxter, evalComb, wordProd]⟩
  | cons i w ih =>
    obtain ⟨L, hL_mem, hL_eq⟩ := ih (σ ∘ Equiv.swap i (i + 1))
    let c := u (σ (i + 1)) / u (σ i) - 1
    refine ⟨(L.map fun p => (c * p.1, i :: p.2)) ++ (L.map fun p => ((q - 1) * p.1, p.2)), ?_, ?_⟩
    · intro p hp
      simp only [List.mem_append, List.mem_map] at hp
      rcases hp with ⟨p0, hp0, rfl⟩ | ⟨p0, hp0, rfl⟩
      · intro j hj
        simp only [List.mem_cons] at hj
        rcases hj with rfl | hj
        · simp
        · exact List.mem_cons_of_mem i (hL_mem p0 hp0 j hj)
      · intro j hj
        exact List.mem_cons_of_mem i (hL_mem p0 hp0 j hj)
    · intro A _ _ T
      rw [yangBaxter, hL_eq A T, add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, one_mul]
      rw [evalComb_append]
      congr 1
      · have h1 : T i * evalComb T L = evalComb T (L.map fun p => (p.1, i :: p.2)) := by
          simpa [wordProd] using evalComb_mul_left T [i] L
        rw [h1, evalComb_smul, List.map_map]
        rfl
      · rw [evalComb_smul]

lemma swap_comm_of_gt {i j : ℕ} (h : i + 1 < j) :
    (Equiv.swap i (i + 1) : ℕ → ℕ) ∘ Equiv.swap j (j + 1) =
      (Equiv.swap j (j + 1) : ℕ → ℕ) ∘ Equiv.swap i (i + 1) := by
  funext k
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs <;> omega

lemma swap_braid (i : ℕ) :
    ((Equiv.swap i (i + 1) : ℕ → ℕ) ∘ Equiv.swap (i + 1) (i + 2)) ∘ Equiv.swap i (i + 1) =
      ((Equiv.swap (i + 1) (i + 2) : ℕ → ℕ) ∘ Equiv.swap i (i + 1)) ∘ Equiv.swap (i + 1) (i + 2) := by
  funext k
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs <;> omega

lemma yangBaxter_comm_step {A : Type} [Ring A] [Algebra K A] {n : ℕ} {T : ℕ → A}
    (hT : IsHecke n T) (u : ℕ → K) (σ : ℕ → ℕ) {i j : ℕ} (hij : i + 1 < j) (hjn : j + 1 < n)
    (w : List ℕ) :
    yangBaxter T u (i :: j :: w) σ = yangBaxter T u (j :: i :: w) σ := by
  simp only [yangBaxter]
  have h1 : (σ ∘ Equiv.swap i (i + 1)) j = σ j := by
    simp [Equiv.swap_apply_of_ne_of_ne (by omega : j ≠ i) (by omega : j ≠ i + 1)]
  have h2 : (σ ∘ Equiv.swap i (i + 1)) (j + 1) = σ (j + 1) := by
    simp [Equiv.swap_apply_of_ne_of_ne (by omega : j + 1 ≠ i) (by omega : j + 1 ≠ i + 1)]
  have h3 : (σ ∘ Equiv.swap j (j + 1)) i = σ i := by
    simp [Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ j) (by omega : i ≠ j + 1)]
  have h4 : (σ ∘ Equiv.swap j (j + 1)) (i + 1) = σ (i + 1) := by
    simp [Equiv.swap_apply_of_ne_of_ne (by omega : i + 1 ≠ j) (by omega : i + 1 ≠ j + 1)]
  have hσ : (σ ∘ Equiv.swap i (i + 1)) ∘ Equiv.swap j (j + 1) =
      (σ ∘ Equiv.swap j (j + 1)) ∘ Equiv.swap i (i + 1) := by
    rw [Function.comp_assoc, Function.comp_assoc, swap_comm_of_gt hij]
  rw [h1, h2, h3, h4, hσ, ← mul_assoc, ← mul_assoc]
  congr 1
  have hcomm : T i * T j = T j * T i := hT.2.2 i j hij hjn
  set ci := u (σ (i + 1)) / u (σ i) - 1
  set cj := u (σ (j + 1)) / u (σ j) - 1
  simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, one_mul,
    smul_add, smul_smul, hcomm]
  rw [mul_comm cj ci, mul_comm cj (q - 1), mul_comm (q - 1) ci]
  abel

lemma yangBaxter_braid_step {A : Type} [Ring A] [Algebra K A] {n : ℕ} {T : ℕ → A}
    (hT : IsHecke n T) (u : ℕ → K) (hu : ∀ k, u k ≠ 0) (σ : ℕ → ℕ) {i : ℕ} (hi : i + 2 < n)
    (w : List ℕ) :
    yangBaxter T u (i :: (i + 1) :: i :: w) σ =
      yangBaxter T u ((i + 1) :: i :: (i + 1) :: w) σ := by
  simp only [yangBaxter]
  have hσ : ((σ ∘ Equiv.swap i (i + 1)) ∘ Equiv.swap (i + 1) (i + 2)) ∘ Equiv.swap i (i + 1) =
      ((σ ∘ Equiv.swap (i + 1) (i + 2)) ∘ Equiv.swap i (i + 1)) ∘ Equiv.swap (i + 1) (i + 2) := by
    funext k
    exact congrArg σ (congrFun (swap_braid i) k)
  rw [hσ, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  congr 1
  set x := u (σ i)
  set y := u (σ (i + 1))
  set z := u (σ (i + 2))
  have hx : x ≠ 0 := hu _
  have hy : y ≠ 0 := hu _
  have h1 : u ((σ ∘ Equiv.swap i (i + 1)) (i + 1)) = x := by simp [x]
  have h2 : u ((σ ∘ Equiv.swap i (i + 1)) (i + 2)) = z := by
    simp [z, Equiv.swap_apply_of_ne_of_ne (by omega : i + 2 ≠ i) (by omega : i + 2 ≠ i + 1)]
  have h3 : u (((σ ∘ Equiv.swap i (i + 1)) ∘ Equiv.swap (i + 1) (i + 2)) i) = y := by
    simp [y, Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ i + 1) (by omega : i ≠ i + 2)]
  have h4 : u (((σ ∘ Equiv.swap i (i + 1)) ∘ Equiv.swap (i + 1) (i + 2)) (i + 1)) = z := by
    simp [z, Equiv.swap_apply_of_ne_of_ne (by omega : i + 2 ≠ i) (by omega : i + 2 ≠ i + 1)]
  have h5 : u ((σ ∘ Equiv.swap (i + 1) (i + 2)) i) = x := by
    simp [x, Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ i + 1) (by omega : i ≠ i + 2)]
  have h6 : u ((σ ∘ Equiv.swap (i + 1) (i + 2)) (i + 1)) = z := by simp [z]
  have h7 : u (((σ ∘ Equiv.swap (i + 1) (i + 2)) ∘ Equiv.swap i (i + 1)) (i + 1)) = x := by
    simp [x, Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ i + 1) (by omega : i ≠ i + 2)]
  have h8 : u (((σ ∘ Equiv.swap (i + 1) (i + 2)) ∘ Equiv.swap i (i + 1)) (i + 2)) = y := by
    simp [y, Equiv.swap_apply_of_ne_of_ne (by omega : i + 2 ≠ i) (by omega : i + 2 ≠ i + 1)]
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  set a := y / x
  set b := z / y
  have hab : z / x = a * b := by
    dsimp [a, b]; field_simp
  rw [hab]
  set X := T i
  set Y := T (i + 1)
  have hX2 : X * X = (q - 1) • X + q • (1 : A) := hT.1 i (by omega)
  have hY2 : Y * Y = (q - 1) • Y + q • (1 : A) := hT.1 (i + 1) (by omega)
  have hbr : X * Y * X = Y * X * Y := hT.2.1 i hi
  -- Expand both sides into the 6 terms X*Y*X, X*Y, Y*X, X, Y, 1!
  have lhs_eq :
      ((a - 1) • X + (q - 1) • (1 : A)) * ((a * b - 1) • Y + (q - 1) • (1 : A)) *
        ((b - 1) • X + (q - 1) • (1 : A)) =
      ((a - 1) * (a * b - 1) * (b - 1)) • (X * (Y * X)) +
      ((a - 1) * (a * b - 1) * (q - 1)) • (X * Y) +
      ((q - 1) * (a * b - 1) * (b - 1)) • (Y * X) +
      ((q - 1) * (a * b - 1) * (q - 1)) • X +
      ((q - 1) * (a * b - 1) * (q - 1)) • Y +
      ((a - 1) * (q - 1) * (b - 1) * q + (q - 1) ^ 3) • (1 : A) := by
    conv_lhs =>
      simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, one_mul,
        smul_add, smul_smul]
      simp only [mul_assoc, ← mul_assoc X X, hX2, add_mul, mul_add, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, mul_one, one_mul, smul_add, smul_smul]
    have hX : ((b - 1) * ((q - 1) * ((a - 1) * (q - 1)))) • X +
        ((q - 1) * ((q - 1) * (a - 1))) • X + ((b - 1) * ((q - 1) * (q - 1))) • X =
        ((q - 1) * (a * b - 1) * (q - 1)) • X := by
      rw [← add_smul, ← add_smul]; congr 1; ring
    have h1 : ((b - 1) * ((q - 1) * ((a - 1) * q))) • (1 : A) +
        ((q - 1) * ((q - 1) * (q - 1))) • (1 : A) =
        ((a - 1) * (q - 1) * (b - 1) * q + (q - 1) ^ 3) • (1 : A) := by
      rw [← add_smul]; congr 1; ring
    have h3 : ((b - 1) * ((a * b - 1) * (a - 1))) • (X * (Y * X)) =
        ((a - 1) * (a * b - 1) * (b - 1)) • (X * (Y * X)) := by congr 1; ring
    have h4 : ((q - 1) * ((a * b - 1) * (a - 1))) • (X * Y) =
        ((a - 1) * (a * b - 1) * (q - 1)) • (X * Y) := by congr 1; ring
    have h5 : ((b - 1) * ((a * b - 1) * (q - 1))) • (Y * X) =
        ((q - 1) * (a * b - 1) * (b - 1)) • (Y * X) := by congr 1; ring
    have h6 : ((q - 1) * ((a * b - 1) * (q - 1))) • Y =
        ((q - 1) * (a * b - 1) * (q - 1)) • Y := by congr 1; ring
    rw [← hX, ← h1, ← h3, ← h4, ← h5, ← h6]; abel
  have rhs_eq :
      ((b - 1) • Y + (q - 1) • (1 : A)) * ((a * b - 1) • X + (q - 1) • (1 : A)) *
        ((a - 1) • Y + (q - 1) • (1 : A)) =
      ((a - 1) * (a * b - 1) * (b - 1)) • (Y * (X * Y)) +
      ((a - 1) * (a * b - 1) * (q - 1)) • (X * Y) +
      ((q - 1) * (a * b - 1) * (b - 1)) • (Y * X) +
      ((q - 1) * (a * b - 1) * (q - 1)) • X +
      ((q - 1) * (a * b - 1) * (q - 1)) • Y +
      ((a - 1) * (q - 1) * (b - 1) * q + (q - 1) ^ 3) • (1 : A) := by
    conv_lhs =>
      simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, one_mul,
        smul_add, smul_smul]
      simp only [mul_assoc, ← mul_assoc Y Y, hY2, add_mul, mul_add, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, mul_one, one_mul, smul_add, smul_smul]
    have hY : ((a - 1) * ((q - 1) * ((b - 1) * (q - 1)))) • Y +
        ((q - 1) * ((q - 1) * (b - 1))) • Y + ((a - 1) * ((q - 1) * (q - 1))) • Y =
        ((q - 1) * (a * b - 1) * (q - 1)) • Y := by
      rw [← add_smul, ← add_smul]; congr 1; ring
    have h1 : ((a - 1) * ((q - 1) * ((b - 1) * q))) • (1 : A) +
        ((q - 1) * ((q - 1) * (q - 1))) • (1 : A) =
        ((a - 1) * (q - 1) * (b - 1) * q + (q - 1) ^ 3) • (1 : A) := by
      rw [← add_smul]; congr 1; ring
    have h3 : ((a - 1) * ((a * b - 1) * (b - 1))) • (Y * (X * Y)) =
        ((a - 1) * (a * b - 1) * (b - 1)) • (Y * (X * Y)) := by congr 1; ring
    have h4 : ((a - 1) * ((a * b - 1) * (q - 1))) • (X * Y) =
        ((a - 1) * (a * b - 1) * (q - 1)) • (X * Y) := by congr 1; ring
    have h5 : ((q - 1) * ((a * b - 1) * (b - 1))) • (Y * X) =
        ((q - 1) * (a * b - 1) * (b - 1)) • (Y * X) := by congr 1; ring
    have h6 : ((q - 1) * ((a * b - 1) * (q - 1))) • X =
        ((q - 1) * (a * b - 1) * (q - 1)) • X := by congr 1; ring
    rw [← hY, ← h1, ← h3, ← h4, ← h5, ← h6]; abel
  have hbr' : X * (Y * X) = Y * (X * Y) := by rw [← mul_assoc, hbr, mul_assoc]
  rw [lhs_eq, rhs_eq, hbr']

/-- Braid equivalence on words in {0, ..., n-2}. -/
inductive BraidEquiv (n : ℕ) : List ℕ → List ℕ → Prop
  | refl (w : List ℕ) : BraidEquiv n w w
  | symm {w1 w2 : List ℕ} : BraidEquiv n w1 w2 → BraidEquiv n w2 w1
  | trans {w1 w2 w3 : List ℕ} : BraidEquiv n w1 w2 → BraidEquiv n w2 w3 → BraidEquiv n w1 w3
  | cons (i : ℕ) {w1 w2 : List ℕ} : BraidEquiv n w1 w2 → BraidEquiv n (i :: w1) (i :: w2)
  | comm (i j : ℕ) (w : List ℕ) : i + 1 < j → j + 1 < n → BraidEquiv n (i :: j :: w) (j :: i :: w)
  | braid (i : ℕ) (w : List ℕ) : i + 2 < n →
      BraidEquiv n (i :: (i + 1) :: i :: w) ((i + 1) :: i :: (i + 1) :: w)

lemma yangBaxter_eq_of_braidEquiv {A : Type} [Ring A] [Algebra K A] {n : ℕ} {T : ℕ → A}
    (hT : IsHecke n T) (u : ℕ → K) (hu : ∀ k, u k ≠ 0) {w1 w2 : List ℕ}
    (heq : BraidEquiv n w1 w2) (σ : ℕ → ℕ) :
    yangBaxter T u w1 σ = yangBaxter T u w2 σ := by
  induction heq generalizing σ with
  | refl _ => rfl
  | symm _ ih => exact (ih σ).symm
  | trans _ _ ih1 ih2 => exact (ih1 σ).trans (ih2 σ)
  | cons i _ ih =>
    simp only [yangBaxter, ih]
  | comm i j w hij hjn => exact yangBaxter_comm_step hT u σ hij hjn w
  | braid i w hi => exact yangBaxter_braid_step hT u hu σ hi w

/-- Inversion count of a function f : ℕ → ℕ on {0, ..., n-1}. -/
def invCount (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ((Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 < p.2 ∧ f p.2 < f p.1)).card

lemma invCount_swap_lt {n : ℕ} {f : ℕ → ℕ} {i : ℕ} (hi : i + 1 < n) (hinv : f (i + 1) < f i) :
    invCount n (f ∘ Equiv.swap i (i + 1)) + 1 = invCount n f := by
  let g := f ∘ Equiv.swap i (i + 1)
  let S := (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 < p.2 ∧ f p.2 < f p.1)
  let T := (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 < p.2 ∧ g p.2 < g p.1)
  have hmem : (i, i + 1) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, hi⟩, Nat.lt_succ_self i, hinv⟩
  have hcard : S.card = (S.erase (i, i + 1)).card + 1 := (Finset.card_erase_add_one hmem).symm
  suffices hbij : T.card = (S.erase (i, i + 1)).card by
    change T.card + 1 = S.card; omega
  let φ : ℕ × ℕ → ℕ × ℕ := fun p => (Equiv.swap i (i + 1) p.1, Equiv.swap i (i + 1) p.2)
  apply Finset.card_bij (fun p _ => φ p)
  · intro p hp
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    rcases hp with ⟨⟨hp1, hp2⟩, hlt, hglt⟩
    simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range, φ]
    have hne : p ≠ (i, i + 1) := by
      intro heq; subst heq
      simp only [g, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hglt
      omega
    have hlt' : Equiv.swap i (i + 1) p.1 < Equiv.swap i (i + 1) p.2 := by
      by_cases h1 : p.1 = i <;> by_cases h2 : p.1 = i + 1 <;>
        by_cases h3 : p.2 = i <;> by_cases h4 : p.2 = i + 1
      all_goals try omega
      · exfalso; exact hne (Prod.ext h1 h4)
      · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h3 h4]; omega
      · rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h3 h4]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, h3, Equiv.swap_apply_left]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, h4, Equiv.swap_apply_right]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]; exact hlt
    have hr1 : Equiv.swap i (i + 1) p.1 < n := by
      by_cases h1 : p.1 = i
      · rw [h1, Equiv.swap_apply_left]; exact hi
      · by_cases h2 : p.1 = i + 1
        · rw [h2, Equiv.swap_apply_right]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hp1
    have hr2 : Equiv.swap i (i + 1) p.2 < n := by
      by_cases h1 : p.2 = i
      · rw [h1, Equiv.swap_apply_left]; exact hi
      · by_cases h2 : p.2 = i + 1
        · rw [h2, Equiv.swap_apply_right]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hp2
    have hne' : (Equiv.swap i (i + 1) p.1, Equiv.swap i (i + 1) p.2) ≠ (i, i + 1) := by
      intro heq
      have e1 : Equiv.swap i (i + 1) p.1 = i := congrArg Prod.fst heq
      have e2 : Equiv.swap i (i + 1) p.2 = i + 1 := congrArg Prod.snd heq
      have p1_eq : p.1 = i + 1 := by
        have := congrArg (Equiv.swap i (i + 1)) e1; simpa using this
      have p2_eq : p.2 = i := by
        have := congrArg (Equiv.swap i (i + 1)) e2; simpa using this
      omega
    exact ⟨hne', ⟨hr1, hr2⟩, hlt', hglt⟩
  · intro p1 _ p2 _ heq
    have e1 := congrArg (fun q => Equiv.swap i (i + 1) q.1) heq
    have e2 := congrArg (fun q => Equiv.swap i (i + 1) q.2) heq
    simp only [φ, Equiv.swap_apply_self] at e1 e2
    exact Prod.ext e1 e2
  · intro q hq
    simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
    rcases hq with ⟨hne, ⟨hq1, hq2⟩, hlt, hflt⟩
    refine ⟨φ q, ?_, ?_⟩
    · simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range, φ, g, Function.comp_apply,
        Equiv.swap_apply_self]
      have hlt' : Equiv.swap i (i + 1) q.1 < Equiv.swap i (i + 1) q.2 := by
        by_cases h1 : q.1 = i <;> by_cases h2 : q.1 = i + 1 <;>
          by_cases h3 : q.2 = i <;> by_cases h4 : q.2 = i + 1
        all_goals try omega
        · exfalso; exact hne (Prod.ext h1 h4)
        · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h3 h4]; omega
        · rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h3 h4]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, h3, Equiv.swap_apply_left]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, h4, Equiv.swap_apply_right]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]; exact hlt
      have hr1 : Equiv.swap i (i + 1) q.1 < n := by
        by_cases h1 : q.1 = i
        · rw [h1, Equiv.swap_apply_left]; exact hi
        · by_cases h2 : q.1 = i + 1
          · rw [h2, Equiv.swap_apply_right]; omega
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hq1
      have hr2 : Equiv.swap i (i + 1) q.2 < n := by
        by_cases h1 : q.2 = i
        · rw [h1, Equiv.swap_apply_left]; exact hi
        · by_cases h2 : q.2 = i + 1
          · rw [h2, Equiv.swap_apply_right]; omega
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hq2
      exact ⟨⟨hr1, hr2⟩, hlt', hflt⟩
    · simp [φ]

lemma invCount_swap_le {n : ℕ} (f : ℕ → ℕ) {i : ℕ} (hi : i + 1 < n) :
    invCount n (f ∘ Equiv.swap i (i + 1)) ≤ invCount n f + 1 := by
  by_cases h : f (i + 1) < f i
  · have := invCount_swap_lt hi h; omega
  · by_cases h2 : f i < f (i + 1)
    · have h' : (f ∘ Equiv.swap i (i + 1)) (i + 1) < (f ∘ Equiv.swap i (i + 1)) i := by
        simpa using h2
      have := invCount_swap_lt hi h'
      have hcomp : (f ∘ Equiv.swap i (i + 1)) ∘ Equiv.swap i (i + 1) = f := by
        funext k; simp
      rw [hcomp] at this; omega
    · have heq : f i = f (i + 1) := by omega
      have hfeq : f ∘ Equiv.swap i (i + 1) = f := by
        funext k
        simp only [Function.comp_apply]
        by_cases h1 : k = i
        · rw [h1, Equiv.swap_apply_left, heq]
        · by_cases h2' : k = i + 1
          · rw [h2', Equiv.swap_apply_right, heq]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2']
      rw [hfeq]; omega

lemma invCount_endpoint_le (n : ℕ) (w : List ℕ) (hw : ∀ i ∈ w, i + 1 < n) (σ : ℕ → ℕ) :
    invCount n (endpoint w σ) ≤ invCount n σ + w.length := by
  induction w generalizing σ with
  | nil => simp [endpoint]
  | cons i w ih =>
    have hi : i + 1 < n := hw i (by simp)
    have hw' : ∀ j ∈ w, j + 1 < n := fun j hj => hw j (by simp [hj])
    have h1 := ih hw' (σ ∘ Equiv.swap i (i + 1))
    have h2 := invCount_swap_le σ hi
    simp only [endpoint, List.length_cons]
    omega

lemma invCount_id (n : ℕ) : invCount n id = 0 := by
  simp only [invCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _; simp; omega

lemma exists_adjacent_descent {n : ℕ} {f : ℕ → ℕ} (hpos : 0 < invCount n f) :
    ∃ i, i + 1 < n ∧ f (i + 1) < f i := by
  by_contra hno
  push_neg at hno
  have hmono : ∀ a b, a ≤ b → b < n → f a ≤ f b := by
    intro a b hab hbn
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact le_rfl
    | succ b ih =>
      by_cases h : a = b + 1
      · subst h; exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hno b hbn)
  have h0 : invCount n f = 0 := by
    simp only [invCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    intro ⟨hlt, hgt⟩
    have := hmono p.1 p.2 (by omega) hp.2
    omega
  omega

/-- Every bijection on {0, ..., n-1} has a reduced word (by bubble sort / strong induction on invCount). -/
lemma exists_reduced_word_of_bij (n : ℕ) :
    ∀ k : ℕ, ∀ f : ℕ → ℕ, (∀ x < n, f x < n) → (∀ x y, x < n → y < n → f x = f y → x = y) →
      invCount n f = k →
      ∃ w : List ℕ, (∀ i ∈ w, i + 1 < n) ∧ (∀ x < n, endpoint w id x = f x) ∧ w.length = k := by
  intro k
  induction k with
  | zero =>
    intro f hlt hinj h0
    -- A strictly increasing injection {0..n-1} -> {0..n-1} is the identity!
    have hno : ∀ i, i + 1 < n → f i ≤ f (i + 1) := by
      intro i hi
      by_contra hgt; push_neg at hgt
      have hmem : (i, i + 1) ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 < p.2 ∧ f p.2 < f p.1) := by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, hi⟩, Nat.lt_succ_self i, hgt⟩
      have hpos : 0 < invCount n f := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    have hstr : ∀ i, i + 1 < n → f i < f (i + 1) := fun i hi =>
      lt_of_le_of_ne (hno i hi) (fun heq => by have := hinj i (i + 1) (by omega) hi heq; omega)
    have hge : ∀ x < n, x ≤ f x := by
      intro x
      induction x with
      | zero => intro _; omega
      | succ x ih => intro hx; have := ih (by omega); have := hstr x hx; omega
    have hle : ∀ d : ℕ, ∀ x < n, n - 1 - x = d → f x ≤ x := by
      intro d
      induction d with
      | zero => intro x hx h; have := hlt x hx; omega
      | succ d ih =>
        intro x hx h
        have hx1 : x + 1 < n := by omega
        have := ih (x + 1) hx1 (by omega)
        have := hstr x hx1
        omega
    refine ⟨[], by simp, fun x hx => ?_, rfl⟩
    have h1 := hge x hx
    have h2 := hle (n - 1 - x) x hx rfl
    simp [endpoint]; omega
  | succ k ih =>
    intro f hlt hinj hk
    obtain ⟨i, hi, hdesc⟩ := exists_adjacent_descent (by omega : 0 < invCount n f)
    let g := f ∘ Equiv.swap i (i + 1)
    have hginv : invCount n g = k := by
      have h1 := invCount_swap_lt hi hdesc
      change invCount n g + 1 = invCount n f at h1
      omega
    have hglt : ∀ x < n, g x < n := fun x hx => by
      apply hlt
      by_cases h1 : x = i
      · rw [h1, Equiv.swap_apply_left]; exact hi
      · by_cases h2 : x = i + 1
        · rw [h2, Equiv.swap_apply_right]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hx
    have hginj : ∀ x y, x < n → y < n → g x = g y → x = y := fun x y hx hy heq => by
      have h1 := hinj _ _ (by
        by_cases c1 : x = i; · rw [c1, Equiv.swap_apply_left]; exact hi
        by_cases c2 : x = i + 1; · rw [c2, Equiv.swap_apply_right]; omega
        rw [Equiv.swap_apply_of_ne_of_ne c1 c2]; exact hx)
        (by
        by_cases c1 : y = i; · rw [c1, Equiv.swap_apply_left]; exact hi
        by_cases c2 : y = i + 1; · rw [c2, Equiv.swap_apply_right]; omega
        rw [Equiv.swap_apply_of_ne_of_ne c1 c2]; exact hy) heq
      exact Equiv.injective _ h1
    obtain ⟨w, hw, hend, hlen⟩ := ih g hglt hginj hginv
    refine ⟨w ++ [i], ?_, ?_, by simp [hlen]⟩
    · intro j hj
      simp only [List.mem_append, List.mem_singleton] at hj
      rcases hj with h | rfl
      · exact hw j h
      · exact hi
    · intro x hx
      rw [endpoint_append, endpoint, endpoint]
      simp only [Function.comp_apply]
      have hsw : Equiv.swap i (i + 1) x < n := by
        by_cases c1 : x = i; · rw [c1, Equiv.swap_apply_left]; exact hi
        by_cases c2 : x = i + 1; · rw [c2, Equiv.swap_apply_right]; omega
        rw [Equiv.swap_apply_of_ne_of_ne c1 c2]; exact hx
      rw [hend _ hsw]
      simp [g]

lemma endpoint_bij (n : ℕ) (w : List ℕ) (hw : ∀ i ∈ w, i + 1 < n) :
    (∀ x < n, endpoint w id x < n) ∧
    (∀ x y, x < n → y < n → endpoint w id x = endpoint w id y → x = y) := by
  have aux : ∀ w : List ℕ, (∀ i ∈ w, i + 1 < n) → ∀ σ : ℕ → ℕ,
      (∀ x < n, σ x < n) → (∀ x y, x < n → y < n → σ x = σ y → x = y) →
      (∀ x < n, endpoint w σ x < n) ∧
      (∀ x y, x < n → y < n → endpoint w σ x = endpoint w σ y → x = y) := by
    intro w
    induction w with
    | nil => intro _ σ h1 h2; exact ⟨h1, h2⟩
    | cons i w ih =>
      intro hw σ h1 h2
      have hi : i + 1 < n := hw i (by simp)
      apply ih (fun j hj => hw j (by simp [hj])) (σ ∘ Equiv.swap i (i + 1))
      · intro x hx
        apply h1
        by_cases c1 : x = i; · rw [c1, Equiv.swap_apply_left]; exact hi
        by_cases c2 : x = i + 1; · rw [c2, Equiv.swap_apply_right]; omega
        rw [Equiv.swap_apply_of_ne_of_ne c1 c2]; exact hx
      · intro x y hx hy heq
        have h' := h2 _ _ (by
          by_cases c1 : x = i; · rw [c1, Equiv.swap_apply_left]; exact hi
          by_cases c2 : x = i + 1; · rw [c2, Equiv.swap_apply_right]; omega
          rw [Equiv.swap_apply_of_ne_of_ne c1 c2]; exact hx)
          (by
          by_cases c1 : y = i; · rw [c1, Equiv.swap_apply_left]; exact hi
          by_cases c2 : y = i + 1; · rw [c2, Equiv.swap_apply_right]; omega
          rw [Equiv.swap_apply_of_ne_of_ne c1 c2]; exact hy) heq
        exact Equiv.injective _ h'
  exact aux w hw id (fun _ h => h) (fun _ _ _ _ h => h)

lemma endpoint_comp_right (w : List ℕ) (σ τ : ℕ → ℕ) :
    endpoint w (σ ∘ τ) = σ ∘ endpoint w τ := by
  induction w generalizing τ with
  | nil => rfl
  | cons i w ih =>
    simp only [endpoint]
    rw [Function.comp_assoc, ih]

lemma endpoint_eq_of_eq_on_range (n : ℕ) (w : List ℕ) (hw : ∀ i ∈ w, i + 1 < n)
    (σ1 σ2 : ℕ → ℕ) (h : ∀ x < n, σ1 x = σ2 x) :
    ∀ x < n, endpoint w σ1 x = endpoint w σ2 x := by
  intro x hx
  have h1 : endpoint w σ1 x = σ1 (endpoint w id x) := by
    have := congrFun (endpoint_comp_right w σ1 id) x; simpa using this
  have h2 : endpoint w σ2 x = σ2 (endpoint w id x) := by
    have := congrFun (endpoint_comp_right w σ2 id) x; simpa using this
  rw [h1, h2]
  exact h _ ((endpoint_bij n w hw).1 x hx)

lemma invCount_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ x < n, f x = g x) :
    invCount n f = invCount n g := by
  unfold invCount
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor <;> rintro ⟨⟨ha, hb⟩, hlt, hgt⟩
  · exact ⟨⟨ha, hb⟩, hlt, by rw [← h a ha, ← h b hb]; exact hgt⟩
  · exact ⟨⟨ha, hb⟩, hlt, by rw [h a ha, h b hb]; exact hgt⟩

/-- For a reduced word i :: v, i is a left descent of its inverse, i.e.,
    the inverse permutation π⁻¹ swaps i and i+1 downward: wait,
    endpoint (i :: v) id = (endpoint v id) ∘ swap i (i+1)? NO!
    endpoint (i :: v) id = endpoint v (swap i (i+1)) = swap i (i+1) ∘ endpoint v id!
    So if w = i :: v is reduced for f = endpoint w id, let f' = endpoint v id = swap i (i+1) ∘ f!
    Wait: swap i (i+1) acts on VALUES (left multiplication!), while right multiplication acts on POSITIONS!
    Check: endpoint (i :: v) id = (swap i (i+1)) ∘ (endpoint v id)!
    So for invCount of f⁻¹, we should work with the LAST letter or with invCount of f⁻¹ = invCount of f! -/
lemma invCount_left_swap_lt {n : ℕ} {f : ℕ → ℕ} (hf_lt : ∀ x < n, f x < n)
    (hf_inj : ∀ x y, x < n → y < n → f x = f y → x = y)
    {i : ℕ} (hi : i + 1 < n)
    (hpos : ∀ a b, a < n → b < n → f a = i → f b = i + 1 → b < a) :
    invCount n ((Equiv.swap i (i + 1) : ℕ → ℕ) ∘ f) + 1 = invCount n f := by
  -- Use symmetry: invCount n f = invCount n f⁻¹!
  -- Actually even simpler: directly biject the inversion sets of f and (swap i (i+1) ∘ f)!
  -- The ONLY pair whose relative order changes under left-composition with swap i (i+1)
  -- is the unique pair (b, a) with f b = i + 1 and f a = i!
  let g := (Equiv.swap i (i + 1) : ℕ → ℕ) ∘ f
  let S := (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 < p.2 ∧ f p.2 < f p.1)
  let T := (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 < p.2 ∧ g p.2 < g p.1)
  -- f is a bijection on Fin n, so it is surjective on {0..n-1}!
  have hsurj : ∀ y < n, ∃ x < n, f x = y := by
    have hcard : (Finset.image f (Finset.range n)).card = n := by
      rw [Finset.card_image_of_injOn (fun x hx y hy heq =>
        hf_inj x y (Finset.mem_range.mp hx) (Finset.mem_range.mp hy) heq), Finset.card_range]
    have hsub : Finset.image f (Finset.range n) ⊆ Finset.range n := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact Finset.mem_range.mpr (hf_lt x (Finset.mem_range.mp hx))
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
    intro y hy
    have hmem : y ∈ Finset.image f (Finset.range n) := by rw [heq]; exact Finset.mem_range.mpr hy
    rcases Finset.mem_image.mp hmem with ⟨x, hx, rfl⟩
    exact ⟨x, Finset.mem_range.mp hx, rfl⟩
  obtain ⟨a, ha, hfa⟩ := hsurj i (by omega)
  obtain ⟨b, hb, hfb⟩ := hsurj (i + 1) hi
  have hba : b < a := hpos a b ha hb hfa hfb
  have hmem : (b, a) ∈ S := by
    simp [S]; exact ⟨⟨hb, ha⟩, hba, by rw [hfa, hfb]; omega⟩
  have hTeq : T = S.erase (b, a) := by
    ext ⟨x, y⟩
    simp only [T, S, Finset.mem_erase, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      g, Function.comp_apply]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy, hglt⟩
      have hne : (x, y) ≠ (b, a) := by
        intro heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        rw [hfa, hfb, Equiv.swap_apply_left, Equiv.swap_apply_right] at hglt; omega
      refine ⟨hne, ⟨hx, hy⟩, hxy, ?_⟩
      by_cases hx1 : f x = i
      · have hxa : x = a := hf_inj x a hx ha (hx1.trans hfa.symm)
        rw [hxa] at hglt hxy ⊢
        by_cases hy1 : f y = i + 1
        · have hyb : y = b := hf_inj y b hy hb (hy1.trans hfb.symm)
          rw [hyb] at hglt hxy ⊢; omega
        · have hy0 : f y ≠ i := fun h => by have := hf_inj y a hy ha (h.trans hfa.symm); omega
          rw [hfa, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hy0 hy1] at hglt
          rw [hfa]; omega
      · by_cases hx2 : f x = i + 1
        · have hxb : x = b := hf_inj x b hx hb (hx2.trans hfb.symm)
          rw [hxb] at hglt hxy ⊢
          have hy0 : f y ≠ i := fun h => hne (Prod.ext hxb (hf_inj y a hy ha (h.trans hfa.symm)))
          have hy1 : f y ≠ i + 1 := fun h => by have := hf_inj y b hy hb (h.trans hfb.symm); omega
          rw [hfb, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hy0 hy1] at hglt
          rw [hfb]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2] at hglt
          by_cases hy1 : f y = i
          · rw [hy1, Equiv.swap_apply_left] at hglt; omega
          · by_cases hy2 : f y = i + 1
            · rw [hy2, Equiv.swap_apply_right] at hglt; omega
            · rw [Equiv.swap_apply_of_ne_of_ne hy1 hy2] at hglt; exact hglt
    · rintro ⟨hne, ⟨hx, hy⟩, hxy, hflt⟩
      refine ⟨⟨hx, hy⟩, hxy, ?_⟩
      by_cases hx1 : f x = i
      · by_cases hy1 : f y = i + 1
        · omega
        · have hy0 : f y ≠ i := by omega
          rw [hx1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hy0 hy1]; omega
      · by_cases hx2 : f x = i + 1
        · have : x = b := hf_inj x b hx hb (hx2.trans hfb.symm); subst this
          have hy0 : f y ≠ i := fun h => hne (Prod.ext rfl (hf_inj y a hy ha (h.trans hfa.symm)))
          have hy1 : f y ≠ i + 1 := by omega
          rw [hfb, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hy0 hy1]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
          by_cases hy1 : f y = i
          · rw [hy1, Equiv.swap_apply_left]; omega
          · by_cases hy2 : f y = i + 1
            · rw [hy2, Equiv.swap_apply_right]; omega
            · rw [Equiv.swap_apply_of_ne_of_ne hy1 hy2]; exact hflt
  change T.card + 1 = S.card
  rw [hTeq, Finset.card_erase_add_one hmem]

lemma invCount_left_swap_le {n : ℕ} {f : ℕ → ℕ} (hf_lt : ∀ x < n, f x < n)
    (hf_inj : ∀ x y, x < n → y < n → f x = f y → x = y) {i : ℕ} (hi : i + 1 < n) :
    invCount n ((Equiv.swap i (i + 1) : ℕ → ℕ) ∘ f) ≤ invCount n f + 1 := by
  by_cases h : ∀ a b, a < n → b < n → f a = i → f b = i + 1 → b < a
  · have := invCount_left_swap_lt hf_lt hf_inj hi h; omega
  · push_neg at h
    rcases h with ⟨a, b, ha, hb, hfa, hfb, hab⟩
    let g := (Equiv.swap i (i + 1) : ℕ → ℕ) ∘ f
    have hg_lt : ∀ x < n, g x < n := fun x hx => by
      dsimp [g]; by_cases h1 : f x = i
      · rw [h1, Equiv.swap_apply_left]; exact hi
      · by_cases h2 : f x = i + 1
        · rw [h2, Equiv.swap_apply_right]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hf_lt x hx
    have hg_inj : ∀ x y, x < n → y < n → g x = g y → x = y := fun x y hx hy heq =>
      hf_inj x y hx hy (Equiv.injective _ heq)
    have hg_pos : ∀ a' b', a' < n → b' < n → g a' = i → g b' = i + 1 → b' < a' := by
      intro a' b' ha' hb' hga' hgb'
      have hfa' : f a' = i + 1 := by
        have := congrArg (Equiv.swap i (i + 1)) hga'; simpa [g] using this
      have hfb' : f b' = i := by
        have := congrArg (Equiv.swap i (i + 1)) hgb'; simpa [g] using this
      have : a' = b := hf_inj a' b ha' hb (hfa'.trans hfb.symm)
      have : b' = a := hf_inj b' a hb' ha (hfb'.trans hfa.symm)
      have hne : a ≠ b := fun h => by rw [h] at hfa; omega
      omega
    have h1 := invCount_left_swap_lt hg_lt hg_inj hi hg_pos
    have hcomp : (Equiv.swap i (i + 1) : ℕ → ℕ) ∘ g = f := by
      funext k; simp [g]
    rw [hcomp] at h1
    change invCount n g ≤ invCount n f + 1
    omega

/-- Matsumoto's theorem for S_n: any two reduced words for the same permutation are braid-equivalent. -/
theorem braidEquiv_of_reduced (n : ℕ) :
    ∀ k : ℕ, ∀ w1 w2 : List ℕ,
      (∀ i ∈ w1, i + 1 < n) → (∀ i ∈ w2, i + 1 < n) →
      (∀ x < n, endpoint w1 id x = endpoint w2 id x) →
      w1.length = k → w2.length = k → invCount n (endpoint w1 id) = k →
      BraidEquiv n w1 w2 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro w1 w2 hw1 hw2 heq hl1 hl2 hinv
    cases w1 with
    | nil =>
      cases w2 with
      | nil => exact BraidEquiv.refl []
      | cons _ _ => simp at hl1 hl2; omega
    | cons i v1 =>
      cases w2 with
      | nil => simp at hl1 hl2; omega
      | cons j v2 =>
        have hi : i + 1 < n := hw1 i (by simp)
        have hj : j + 1 < n := hw2 j (by simp)
        have hv1 : ∀ x ∈ v1, x + 1 < n := fun x hx => hw1 x (by simp [hx])
        have hv2 : ∀ x ∈ v2, x + 1 < n := fun x hx => hw2 x (by simp [hx])
        set f := endpoint (i :: v1) id
        have hf_bij := endpoint_bij n (i :: v1) hw1
        have hf1 : ∀ x < n, endpoint v1 id x = Equiv.swap i (i + 1) (f x) := by
          intro x hx
          have : f x = Equiv.swap i (i + 1) (endpoint v1 id x) := by
            have := congrFun (endpoint_comp_right v1 (Equiv.swap i (i + 1)) id) x
            simpa [f, endpoint] using this
          rw [this, Equiv.swap_apply_self]
        have hf2 : ∀ x < n, endpoint v2 id x = Equiv.swap j (j + 1) (f x) := by
          intro x hx
          have : endpoint (j :: v2) id x = Equiv.swap j (j + 1) (endpoint v2 id x) := by
            have := congrFun (endpoint_comp_right v2 (Equiv.swap j (j + 1)) id) x
            simpa [endpoint] using this
          rw [← heq x hx] at this
          rw [this, Equiv.swap_apply_self]
        have hinv1 : invCount n (endpoint v1 id) = k - 1 := by
          have hle1 : invCount n (endpoint v1 id) ≤ k - 1 := by
            have := invCount_endpoint_le n v1 hv1 id
            rw [invCount_id] at this; simp at hl1; omega
          have hle2 : invCount n f ≤ invCount n (endpoint v1 id) + 1 := by
            have h' := invCount_left_swap_le (endpoint_bij n v1 hv1).1 (endpoint_bij n v1 hv1).2 hi
            have hfe : ∀ x < n, ((Equiv.swap i (i + 1) : ℕ → ℕ) ∘ endpoint v1 id) x = f x := by
              intro x hx; simp [hf1 x hx]
            rw [invCount_congr hfe] at h'; exact h'
          omega
        have hinv2 : invCount n (endpoint v2 id) = k - 1 := by
          have hle1 : invCount n (endpoint v2 id) ≤ k - 1 := by
            have := invCount_endpoint_le n v2 hv2 id
            rw [invCount_id] at this; simp at hl2; omega
          have hle2 : invCount n f ≤ invCount n (endpoint v2 id) + 1 := by
            have h' := invCount_left_swap_le (endpoint_bij n v2 hv2).1 (endpoint_bij n v2 hv2).2 hj
            have hfe : ∀ x < n, ((Equiv.swap j (j + 1) : ℕ → ℕ) ∘ endpoint v2 id) x = f x := by
              intro x hx; simp [hf2 x hx]
            rw [invCount_congr hfe] at h'; exact h'
          omega
        -- Helper: positions of values under f
        have hdesc_of_red : ∀ (m : ℕ) (hm : m + 1 < n),
            invCount n ((Equiv.swap m (m + 1) : ℕ → ℕ) ∘ f) = k - 1 →
            ∀ a b, a < n → b < n → f a = m → f b = m + 1 → b < a := by
          intro m hm hmi a b ha hb hfa hfb
          by_contra hab
          have hne : a ≠ b := fun h => by rw [h] at hfa; omega
          have hlt : a < b := by omega
          let g := (Equiv.swap m (m + 1) : ℕ → ℕ) ∘ f
          have hg_lt : ∀ x < n, g x < n := fun x hx => by
            dsimp [g]; by_cases c1 : f x = m
            · rw [c1, Equiv.swap_apply_left]; exact hm
            · by_cases c2 : f x = m + 1
              · rw [c2, Equiv.swap_apply_right]; omega
              · rw [Equiv.swap_apply_of_ne_of_ne c1 c2]; exact hf_bij.1 x hx
          have hg_inj : ∀ x y, x < n → y < n → g x = g y → x = y := fun x y hx hy heq =>
            hf_bij.2 x y hx hy (Equiv.injective _ heq)
          have hg_pos : ∀ a' b', a' < n → b' < n → g a' = m → g b' = m + 1 → b' < a' := by
            intro a' b' ha' hb' hga' hgb'
            have hfa' : f a' = m + 1 := by
              have := congrArg (Equiv.swap m (m + 1)) hga'; simpa [g] using this
            have hfb' : f b' = m := by
              have := congrArg (Equiv.swap m (m + 1)) hgb'; simpa [g] using this
            have : a' = b := hf_bij.2 a' b ha' hb (hfa'.trans hfb.symm)
            have : b' = a := hf_bij.2 b' a hb' ha (hfb'.trans hfa.symm)
            omega
          have hdrop := invCount_left_swap_lt hg_lt hg_inj hm hg_pos
          have hcomp : (Equiv.swap m (m + 1) : ℕ → ℕ) ∘ g = f := by funext x; simp [g]
          rw [hcomp] at hdrop
          change invCount n g = k - 1 at hmi
          change invCount n f = k at hinv
          omega
        have hdesc_i : ∀ a b, a < n → b < n → f a = i → f b = i + 1 → b < a :=
          hdesc_of_red i hi (by
            have hc := invCount_congr (f := endpoint v1 id) (g := (Equiv.swap i (i + 1) : ℕ → ℕ) ∘ f) hf1
            omega)
        have hdesc_j : ∀ a b, a < n → b < n → f a = j → f b = j + 1 → b < a :=
          hdesc_of_red j hj (by
            have hc := invCount_congr (f := endpoint v2 id) (g := (Equiv.swap j (j + 1) : ℕ → ℕ) ∘ f) hf2
            omega)
        by_cases hij : i = j
        · subst hij
          apply BraidEquiv.cons i
          exact ih (k - 1) (by simp at hl1; omega) v1 v2 hv1 hv2
            (fun x hx => by rw [hf1 x hx, hf2 x hx])
            (by simp at hl1; omega) (by simp at hl2; omega) hinv1
        · by_cases hdist : i + 1 < j ∨ j + 1 < i
          · -- Commuting case!
            have hsw_comm : (Equiv.swap i (i + 1) : ℕ → ℕ) ∘ Equiv.swap j (j + 1) =
                (Equiv.swap j (j + 1) : ℕ → ℕ) ∘ Equiv.swap i (i + 1) := by
              rcases hdist with h | h
              · exact swap_comm_of_gt h
              · exact (swap_comm_of_gt h).symm
            let g := (Equiv.swap j (j + 1) : ℕ → ℕ) ∘ ((Equiv.swap i (i + 1) : ℕ → ℕ) ∘ f)
            have hg1_bij := endpoint_bij n v1 hv1
            have hg_inv : invCount n g = k - 2 := by
              have hdrop := invCount_left_swap_lt hg1_bij.1 hg1_bij.2 hj (by
                intro a b ha hb hga hgb
                rw [hf1 a ha] at hga; rw [hf1 b hb] at hgb
                have hfa : f a = j := by
                  have := congrArg (Equiv.swap i (i + 1)) hga
                  rw [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at this
                  exact this
                have hfb : f b = j + 1 := by
                  have := congrArg (Equiv.swap i (i + 1)) hgb
                  rw [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at this
                  exact this
                exact hdesc_j a b ha hb hfa hfb)
              have hcon : invCount n ((Equiv.swap j (j + 1) : ℕ → ℕ) ∘ endpoint v1 id) = invCount n g :=
                invCount_congr (fun x hx => by simp [g, hf1 x hx])
              rw [hcon, hinv1] at hdrop
              omega
            have hg_lt : ∀ x < n, g x < n := fun x hx => by
              have h1 : Equiv.swap i (i + 1) (f x) < n := by rw [← hf1 x hx]; exact hg1_bij.1 x hx
              dsimp [g]; by_cases c1 : Equiv.swap i (i + 1) (f x) = j
              · rw [c1, Equiv.swap_apply_left]; exact hj
              · by_cases c2 : Equiv.swap i (i + 1) (f x) = j + 1
                · rw [c2, Equiv.swap_apply_right]; omega
                · rw [Equiv.swap_apply_of_ne_of_ne c1 c2]; exact h1
            have hg_inj : ∀ x y, x < n → y < n → g x = g y → x = y := fun x y hx hy heq =>
              hf_bij.2 x y hx hy (Equiv.injective _ (Equiv.injective _ heq))
            have hk2 : 2 ≤ k := by
              have hdrop := invCount_left_swap_lt hg1_bij.1 hg1_bij.2 hj (by
                intro a b ha hb hga hgb
                rw [hf1 a ha] at hga; rw [hf1 b hb] at hgb
                have hfa : f a = j := by
                  have := congrArg (Equiv.swap i (i + 1)) hga
                  rw [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at this
                  exact this
                have hfb : f b = j + 1 := by
                  have := congrArg (Equiv.swap i (i + 1)) hgb
                  rw [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at this
                  exact this
                exact hdesc_j a b ha hb hfa hfb)
              omega
            obtain ⟨v, hv, hvend, hvlen⟩ := exists_reduced_word_of_bij n (k - 2) g hg_lt hg_inj hg_inv
            have h1_eq : BraidEquiv n v1 (j :: v) := by
              apply ih (k - 1) (by simp at hl1; omega) v1 (j :: v) hv1
                (fun x hx => by simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact hj; exact hv x hx)
                (fun x hx => by
                  have h := congrFun (endpoint_comp_right v (Equiv.swap j (j + 1)) id) x
                  simp only [endpoint, Function.comp_apply, Function.id_comp, Function.comp_id] at h ⊢
                  rw [h, hvend x hx, hf1 x hx]
                  simp [g])
                (by simp at hl1; omega) (by simp [hvlen]; omega) hinv1
            have h2_eq : BraidEquiv n (i :: v) v2 := by
              apply ih (k - 1) (by simp at hl1; omega) (i :: v) v2
                (fun x hx => by simp only [List.mem_cons] at hx; rcases hx with rfl | hx; exact hi; exact hv x hx)
                hv2
                (fun x hx => by
                  have h := congrFun (endpoint_comp_right v (Equiv.swap i (i + 1)) id) x
                  simp only [endpoint, Function.comp_apply, Function.id_comp, Function.comp_id] at h ⊢
                  rw [h, hvend x hx, hf2 x hx]
                  have hswx := congrFun hsw_comm (f x)
                  simp only [Function.comp_apply, g] at hswx ⊢
                  rw [← hswx, Equiv.swap_apply_self])
                (by simp [hvlen]; omega) (by simp at hl2; omega)
                (by
                  have hpt : ∀ x < n, endpoint (i :: v) id x = endpoint v2 id x := fun x hx => by
                    have h := congrFun (endpoint_comp_right v (Equiv.swap i (i + 1)) id) x
                    simp only [endpoint, Function.comp_apply, Function.id_comp, Function.comp_id] at h ⊢
                    rw [h, hvend x hx, hf2 x hx]
                    have hswx := congrFun hsw_comm (f x)
                    simp only [Function.comp_apply, g] at hswx ⊢
                    rw [← hswx, Equiv.swap_apply_self]
                  rw [invCount_congr hpt]
                  exact hinv2)
            have hmid : BraidEquiv n (i :: j :: v) (j :: i :: v) := by
              rcases hdist with h | h
              · exact BraidEquiv.comm i j v h hj
              · exact BraidEquiv.symm (BraidEquiv.comm j i v h hi)
            exact (BraidEquiv.cons i h1_eq).trans (hmid.trans (BraidEquiv.cons j h2_eq))
          · -- Adjacent case: j = i + 1 or i = j + 1!
            have hadj : j = i + 1 ∨ i = j + 1 := by omega
            have braid_case : ∀ (m : ℕ) (hm : m + 2 < n) (u1 u2 : List ℕ),
                (∀ x ∈ u1, x + 1 < n) → (∀ x ∈ u2, x + 1 < n) →
                (∀ x < n, endpoint u1 id x = Equiv.swap m (m + 1) (f x)) →
                (∀ x < n, endpoint u2 id x = Equiv.swap (m + 1) (m + 2) (f x)) →
                u1.length = k - 1 → u2.length = k - 1 →
                invCount n (endpoint u1 id) = k - 1 → invCount n (endpoint u2 id) = k - 1 →
                (∀ a b, a < n → b < n → f a = m → f b = m + 1 → b < a) →
                (∀ a b, a < n → b < n → f a = m + 1 → f b = m + 2 → b < a) →
                BraidEquiv n (m :: u1) ((m + 1) :: u2) := by
              intro m hm u1 u2 hu1 hu2 hfu1 hfu2 hlu1 hlu2 hiu1 hiu2 hdm hdm1
              let f1 := (Equiv.swap m (m + 1) : ℕ → ℕ) ∘ f
              let f2 := (Equiv.swap (m + 1) (m + 2) : ℕ → ℕ) ∘ f1
              let g := (Equiv.swap m (m + 1) : ℕ → ℕ) ∘ f2
              have hf1_bij : (∀ x < n, f1 x < n) ∧ (∀ x y, x < n → y < n → f1 x = f1 y → x = y) := by
                have hb := endpoint_bij n u1 hu1
                exact ⟨fun x hx => by change (Equiv.swap m (m + 1)) (f x) < n; rw [← hfu1 x hx]; exact hb.1 x hx,
                       fun x y hx hy h => hb.2 x y hx hy (by rw [hfu1 x hx, hfu1 y hy]; exact h)⟩
              have hf1_inv : invCount n f1 = k - 1 := by
                have hc := invCount_congr (f := endpoint u1 id) (g := f1) hfu1
                omega
              have hdrop1 : invCount n f2 + 1 = invCount n f1 := by
                exact invCount_left_swap_lt hf1_bij.1 hf1_bij.2 (by omega : (m + 1) + 1 < n) (by
                  intro a b ha hb h1 h2
                  have hfa : f a = m := by
                    have := congrArg (Equiv.swap m (m + 1)) h1; simpa [f1] using this
                  have hfb : f b = m + 2 := by
                    have := congrArg (Equiv.swap m (m + 1)) h2
                    simp only [f1, Function.comp_apply, Equiv.swap_apply_self] at this
                    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at this
                    exact this
                  have hsurj : ∀ y < n, ∃ x < n, f x = y := by
                    have hcard : (Finset.image f (Finset.range n)).card = n := by
                      rw [Finset.card_image_of_injOn (fun x hx y hy heq =>
                        hf_bij.2 x y (Finset.mem_range.mp hx) (Finset.mem_range.mp hy) heq), Finset.card_range]
                    have hsub : Finset.image f (Finset.range n) ⊆ Finset.range n := by
                      intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
                      exact Finset.mem_range.mpr (hf_bij.1 x (Finset.mem_range.mp hx))
                    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
                    intro y hy
                    rcases Finset.mem_image.mp (heq ▸ Finset.mem_range.mpr hy) with ⟨x, hx, rfl⟩
                    exact ⟨x, Finset.mem_range.mp hx, rfl⟩
                  obtain ⟨c, hc, hfc⟩ := hsurj (m + 1) (by omega)
                  exact (hdm1 c b hc hb hfc hfb).trans (hdm a c ha hc hfa hfc))
              have hf2_inv : invCount n f2 = k - 2 := by omega
              have hf2_bij : (∀ x < n, f2 x < n) ∧ (∀ x y, x < n → y < n → f2 x = f2 y → x = y) := by
                refine ⟨fun x hx => ?_, fun x y hx hy h => hf1_bij.2 x y hx hy (Equiv.injective _ h)⟩
                dsimp [f2]; by_cases c1 : f1 x = m + 1
                · rw [c1, Equiv.swap_apply_left]; exact hm
                · by_cases c2 : f1 x = m + 2
                  · rw [c2, Equiv.swap_apply_right]; omega
                  · rw [Equiv.swap_apply_of_ne_of_ne c1 c2]; exact hf1_bij.1 x hx
              have hdrop2 : invCount n g + 1 = invCount n f2 := by
                exact invCount_left_swap_lt hf2_bij.1 hf2_bij.2 (by omega : m + 1 < n) (by
                  intro a b ha hb h1 h2
                  have hf1a : f1 a = m := by
                    have := congrArg (Equiv.swap (m + 1) (m + 2)) h1
                    simp only [f2, Function.comp_apply, Equiv.swap_apply_self] at this
                    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at this
                    exact this
                  have hfa : f a = m + 1 := by
                    have := congrArg (Equiv.swap m (m + 1)) hf1a; simpa [f1] using this
                  have hf1b : f1 b = m + 2 := by
                    have := congrArg (Equiv.swap (m + 1) (m + 2)) h2; simpa [f2] using this
                  have hfb : f b = m + 2 := by
                    have := congrArg (Equiv.swap m (m + 1)) hf1b
                    simp only [f1, Function.comp_apply, Equiv.swap_apply_self] at this
                    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at this
                    exact this
                  exact hdm1 a b ha hb hfa hfb)
              have hg_inv : invCount n g = k - 3 := by omega
              have hg_lt : ∀ x < n, g x < n := fun x hx => by
                dsimp [g]; by_cases c1 : f2 x = m
                · rw [c1, Equiv.swap_apply_left]; omega
                · by_cases c2 : f2 x = m + 1
                  · rw [c2, Equiv.swap_apply_right]; omega
                  · rw [Equiv.swap_apply_of_ne_of_ne c1 c2]; exact hf2_bij.1 x hx
              have hg_inj : ∀ x y, x < n → y < n → g x = g y → x = y := fun x y hx hy h =>
                hf2_bij.2 x y hx hy (Equiv.injective _ h)
              have hk3 : 3 ≤ k := by omega
              obtain ⟨v, hv, hvend, hvlen⟩ := exists_reduced_word_of_bij n (k - 3) g hg_lt hg_inj hg_inv
              have heq1 : BraidEquiv n u1 ((m + 1) :: m :: v) := by
                apply ih (k - 1) (by omega) u1 ((m + 1) :: m :: v) hu1
                  (fun x hx => by
                    simp only [List.mem_cons] at hx
                    rcases hx with rfl | rfl | hx
                    · omega
                    · omega
                    · exact hv x hx)
                  (fun x hx => by
                    have h1 := congrFun (endpoint_comp_right (m :: v) (Equiv.swap (m + 1) (m + 2)) id) x
                    have h2 := congrFun (endpoint_comp_right v (Equiv.swap m (m + 1)) id) x
                    simp only [endpoint, Function.comp_apply, Function.id_comp, Function.comp_id] at h1 h2 ⊢
                    rw [show m + 1 + 1 = m + 2 from rfl]
                    rw [h1, h2, hvend x hx, hfu1 x hx]
                    simp [g, f2, f1])
                  hlu1 (by simp [hvlen]; omega) hiu1
              have heq2 : BraidEquiv n (m :: (m + 1) :: v) u2 := by
                have hpt : ∀ x < n, endpoint (m :: (m + 1) :: v) id x = endpoint u2 id x := by
                  intro x hx
                  have h1 := congrFun (endpoint_comp_right ((m + 1) :: v) (Equiv.swap m (m + 1)) id) x
                  have h2 := congrFun (endpoint_comp_right v (Equiv.swap (m + 1) (m + 2)) id) x
                  simp only [endpoint, Function.comp_apply, Function.id_comp, Function.comp_id] at h1 h2 ⊢
                  rw [show m + 1 + 1 = m + 2 from rfl] at h1 ⊢
                  rw [h1, h2, hvend x hx, hfu2 x hx]
                  have hbr := congrFun (swap_braid m) (f x)
                  simp only [Function.comp_apply, g, f2, f1] at hbr ⊢
                  rw [hbr, Equiv.swap_apply_self, Equiv.swap_apply_self]
                apply ih (k - 1) (by omega) (m :: (m + 1) :: v) u2
                  (fun x hx => by
                    simp only [List.mem_cons] at hx
                    rcases hx with rfl | rfl | hx
                    · omega
                    · omega
                    · exact hv x hx)
                  hu2 hpt (by simp [hvlen]; omega) hlu2
                  (by rw [invCount_congr hpt]; exact hiu2)
              exact (BraidEquiv.cons m heq1).trans
                ((BraidEquiv.braid m v hm).trans (BraidEquiv.cons (m + 1) heq2))
            rcases hadj with rfl | rfl
            · exact braid_case i hj v1 v2 hv1 hv2 hf1 hf2 (by simp at hl1; omega)
                (by simp at hl2; omega) hinv1 hinv2 hdesc_i hdesc_j
            · exact BraidEquiv.symm (braid_case j hi v2 v1 hv2 hv1 hf2 hf1 (by simp at hl2; omega)
                (by simp at hl1; omega) hinv2 hinv1 hdesc_j hdesc_i)

/-! ### Section 3: Tensor-power representation WtMat n M and weighted trace tauX -/

open scoped Matrix

abbrev Word (n M : ℕ) : Type := Fin n → Fin M

noncomputable def wordMon {n M : ℕ} (w : Word n M) : MvPolynomial (Fin M) K :=
  ∏ i : Fin n, MvPolynomial.X (w i)

lemma wordMon_comp_equiv {n M : ℕ} (w : Word n M) (e : Fin n ≃ Fin n) :
    wordMon (w ∘ e) = wordMon w := by
  unfold wordMon
  exact Equiv.prod_comp e (fun i => MvPolynomial.X (w i))

def WtMat (n M : ℕ) : Subalgebra K (Matrix (Word n M) (Word n M) K) where
  carrier := { A | ∀ w w', A w w' ≠ 0 → wordMon w = wordMon w' }
  mul_mem' := by
    intro A B hA hB w w' hne
    rw [Matrix.mul_apply] at hne
    obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact (hA w u (left_ne_zero_of_mul hu)).trans (hB u w' (right_ne_zero_of_mul hu))
  one_mem' := by
    intro w w' hne
    by_cases h : w = w'
    · rw [h]
    · simp [Matrix.one_apply, h] at hne
  add_mem' := by
    intro A B hA hB w w' hne
    rw [Matrix.add_apply] at hne
    by_cases h1 : A w w' ≠ 0
    · exact hA w w' h1
    · push_neg at h1
      rw [h1, zero_add] at hne
      exact hB w w' hne
  zero_mem' := by
    intro w w' hne; simp at hne
  algebraMap_mem' := by
    intro c w w' hne
    by_cases h : w = w'
    · rw [h]
    · simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, h] at hne

noncomputable def tauX (n M : ℕ) : WtMat n M →ₗ[K] MvPolynomial (Fin M) K where
  toFun A := ∑ w : Word n M, MvPolynomial.C (A.1 w w) * wordMon w
  map_add' A B := by
    simp only [Subalgebra.coe_add, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Subalgebra.coe_smul, Matrix.smul_apply, smul_eq_mul, map_mul, mul_assoc,
      ← Finset.mul_sum, RingHom.id_apply, MvPolynomial.smul_eq_C_mul]

lemma tauX_mul_comm (n M : ℕ) (A B : WtMat n M) :
    tauX n M (A * B) = tauX n M (B * A) := by
  simp only [tauX, LinearMap.coe_mk, AddHom.coe_mk, Subalgebra.coe_mul, Matrix.mul_apply,
    map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w' _
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : A.1 w w' = 0
  · simp [h]
  · rw [A.2 w w' h, mul_comm (A.1 w w')]

def wtTranspose {n M : ℕ} (A : WtMat n M) : WtMat n M :=
  ⟨A.1ᵀ, fun w w' hne => (A.2 w' w hne).symm⟩

lemma tauX_transpose {n M : ℕ} (A : WtMat n M) :
    tauX n M (wtTranspose A) = tauX n M A := by
  rfl

def swapWord {n M : ℕ} (i : ℕ) (hi : i + 1 < n) (w : Word n M) : Word n M :=
  w ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩

lemma swapWord_invol {n M : ℕ} (i : ℕ) (hi : i + 1 < n) (w : Word n M) :
    swapWord i hi (swapWord i hi w) = w := by
  funext k; simp [swapWord]

lemma swapWord_apply_of_ne {n M : ℕ} {i : ℕ} (hi : i + 1 < n) (w : Word n M)
    (k : Fin n) (h1 : k.1 ≠ i) (h2 : k.1 ≠ i + 1) :
    swapWord i hi w k = w k := by
  have hk1 : k ≠ ⟨i, by omega⟩ := fun h => h1 (congrArg Fin.val h)
  have hk2 : k ≠ ⟨i + 1, hi⟩ := fun h => h2 (congrArg Fin.val h)
  simp [swapWord, Equiv.swap_apply_of_ne_of_ne hk1 hk2]

lemma wordMon_swapWord {n M : ℕ} (i : ℕ) (hi : i + 1 < n) (w : Word n M) :
    wordMon (swapWord i hi w) = wordMon w :=
  wordMon_comp_equiv w _

noncomputable def TmatRaw (n M : ℕ) (i : ℕ) (hi : i + 1 < n) :
    Matrix (Word n M) (Word n M) K :=
  fun w_out w_in =>
    let a := w_in ⟨i, by omega⟩
    let b := w_in ⟨i + 1, hi⟩
    if a = b then
      if w_out = w_in then q else 0
    else if b < a then
      if w_out = swapWord i hi w_in then 1 else 0
    else
      (if w_out = swapWord i hi w_in then q else 0) + (if w_out = w_in then q - 1 else 0)

noncomputable def Tmat (n M : ℕ) (i : ℕ) : WtMat n M :=
  if hi : i + 1 < n then
    ⟨TmatRaw n M i hi, by
      intro w_out w_in hne
      by_cases h1 : w_out = w_in
      · rw [h1]
      · by_cases h2 : w_out = swapWord i hi w_in
        · rw [h2, wordMon_swapWord]
        · exfalso; apply hne
          unfold TmatRaw
          split_ifs <;> simp [h1, h2]⟩
  else 0

noncomputable def TmatOp (n M : ℕ) (i : ℕ) : WtMat n M :=
  wtTranspose (Tmat n M i)

lemma TmatRaw_mulVec_single {n M : ℕ} (i : ℕ) (hi : i + 1 < n) (w : Word n M) :
    TmatRaw n M i hi *ᵥ Pi.single w 1 =
      if w ⟨i, by omega⟩ = w ⟨i + 1, hi⟩ then
        q • Pi.single w 1
      else if w ⟨i + 1, hi⟩ < w ⟨i, by omega⟩ then
        Pi.single (swapWord i hi w) 1
      else
        q • Pi.single (swapWord i hi w) 1 + (q - 1) • Pi.single w 1 := by
  ext u
  rw [Matrix.mulVec_single]
  change TmatRaw n M i hi u w * 1 = _
  rw [mul_one]
  unfold TmatRaw
  have hne_sw : w ⟨i, by omega⟩ ≠ w ⟨i + 1, hi⟩ → swapWord i hi w ≠ w := by
    intro hne heq
    apply hne
    have h0 := congrFun heq ⟨i, by omega⟩
    simp [swapWord] at h0
    exact h0.symm
  by_cases hab : w ⟨i, by omega⟩ = w ⟨i + 1, hi⟩
  · simp only [hab, ↓reduceIte, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp
  · have hsw := hne_sw hab
    by_cases hlt : w ⟨i + 1, hi⟩ < w ⟨i, by omega⟩
    · by_cases huw : u = w
      · subst huw; simp [hab, hlt, hsw.symm]
      · by_cases hus : u = swapWord i hi w
        · subst hus; simp [hab, hlt, huw]
        · simp [hab, hlt, huw, hus]
    · by_cases huw : u = w
      · subst huw; simp [hab, hlt, hsw.symm]
      · by_cases hus : u = swapWord i hi w
        · subst hus; simp [hab, hlt, huw]
        · simp [hab, hlt, huw, hus]

lemma matrix_eq_of_mulVec_single {α : Type} [Fintype α] [DecidableEq α]
    {A B : Matrix α α K} (h : ∀ w : α, A *ᵥ Pi.single w 1 = B *ᵥ Pi.single w 1) :
    A = B := by
  ext u w
  have := congrFun (h w) u
  simpa [Matrix.mulVec_single] using this

lemma Tmat_isHecke (n M : ℕ) : IsHecke n (Tmat n M) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Quadratic relation
    intro i hi
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_smul, OneMemClass.coe_one,
      Tmat, dif_pos hi]
    apply matrix_eq_of_mulVec_single
    intro w
    rw [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, TmatRaw_mulVec_single]
    set a := w ⟨i, by omega⟩
    set b := w ⟨i + 1, hi⟩
    set w' := swapWord i hi w
    have ha' : w' ⟨i, by omega⟩ = b := by simp [w', swapWord, b]
    have hb' : w' ⟨i + 1, hi⟩ = a := by simp [w', swapWord, a]
    have hsw : swapWord i hi w' = w := swapWord_invol i hi w
    by_cases hab : a = b
    · simp only [a, b, if_pos hab, Matrix.mulVec_smul, TmatRaw_mulVec_single, smul_smul]
      ext u; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · by_cases hlt : b < a
      · have hne' : b ≠ a := Ne.symm hab
        have hnotlt' : ¬ a < b := not_lt.mpr (le_of_lt hlt)
        simp only [a, b, if_neg hab, if_pos hlt, TmatRaw_mulVec_single, ha', hb', if_neg hne',
          if_neg hnotlt', hsw]
        ext u; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · have hlt' : a < b := lt_of_le_of_ne (not_lt.mp hlt) hab
        have hne' : b ≠ a := Ne.symm hab
        simp only [a, b, if_neg hab, if_neg hlt, Matrix.mulVec_add, Matrix.mulVec_smul,
          TmatRaw_mulVec_single, ha', hb', if_neg hne', if_pos hlt', hsw, smul_add, smul_smul]
        ext u
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
  · -- Braid relation
    intro i hi
    apply Subtype.ext
    have hi0 : i + 1 < n := by omega
    have hi1 : i + 1 + 1 < n := hi
    simp only [Subalgebra.coe_mul, Tmat, dif_pos hi0, dif_pos hi1]
    apply matrix_eq_of_mulVec_single
    intro w
    simp only [← Matrix.mulVec_mulVec]
    -- Helper: compute T_i and T_{i+1} on any permutation of positions i, i+1, i+2!
    set p0 : Fin n := ⟨i, by omega⟩
    set p1 : Fin n := ⟨i + 1, hi0⟩
    set p2 : Fin n := ⟨i + 2, hi1⟩
    set a := w p0
    set b := w p1
    set c := w p2
    -- Wait: define the 6 permutations of (p0, p1, p2) acting on w:
    -- Let's evaluate both sides cleanly by cases on total order of a, b, c!
    have eval0 : ∀ u : Word n M, TmatRaw n M i hi0 *ᵥ Pi.single u 1 =
        if u p0 = u p1 then q • Pi.single u 1
        else if u p1 < u p0 then Pi.single (swapWord i hi0 u) 1
        else q • Pi.single (swapWord i hi0 u) 1 + (q - 1) • Pi.single u 1 :=
      fun u => TmatRaw_mulVec_single i hi0 u
    have eval1 : ∀ u : Word n M, TmatRaw n M (i + 1) hi1 *ᵥ Pi.single u 1 =
        if u p1 = u p2 then q • Pi.single u 1
        else if u p2 < u p1 then Pi.single (swapWord (i + 1) hi1 u) 1
        else q • Pi.single (swapWord (i + 1) hi1 u) 1 + (q - 1) • Pi.single u 1 :=
      fun u => TmatRaw_mulVec_single (i + 1) hi1 u
    -- Define the 3-tuple of values at (p0, p1, p2) and check swapWord effects:
    have hp01 : p0 ≠ p1 := by simp [Fin.ext_iff, p0, p1]
    have hp02 : p0 ≠ p2 := by simp [Fin.ext_iff, p0, p2]
    have hp12 : p1 ≠ p2 := by simp [Fin.ext_iff, p1, p2]
    have s0_p0 : ∀ u : Word n M, swapWord i hi0 u p0 = u p1 := fun u => by simp [swapWord, p0, p1]
    have s0_p1 : ∀ u : Word n M, swapWord i hi0 u p1 = u p0 := fun u => by simp [swapWord, p0, p1]
    have s0_p2 : ∀ u : Word n M, swapWord i hi0 u p2 = u p2 := fun u => by
      simp [swapWord, p0, p1, p2, Equiv.swap_apply_of_ne_of_ne hp02.symm hp12.symm]
    have s1_p0 : ∀ u : Word n M, swapWord (i + 1) hi1 u p0 = u p0 := fun u => by
      simp [swapWord, p0, p1, p2, Equiv.swap_apply_of_ne_of_ne hp01 hp02]
    have s1_p1 : ∀ u : Word n M, swapWord (i + 1) hi1 u p1 = u p2 := fun u => by simp [swapWord, p1, p2]
    have s1_p2 : ∀ u : Word n M, swapWord (i + 1) hi1 u p2 = u p1 := fun u => by simp [swapWord, p1, p2]
    have s010 : swapWord i hi0 (swapWord (i + 1) hi1 (swapWord i hi0 w)) =
        swapWord (i + 1) hi1 (swapWord i hi0 (swapWord (i + 1) hi1 w)) := by
      funext k
      simp only [swapWord, Function.comp_apply]
      by_cases h0 : k = p0
      · subst h0; simp [p0, p1, p2, Equiv.swap_apply_of_ne_of_ne hp01 hp02,
          Equiv.swap_apply_of_ne_of_ne hp02.symm hp12.symm]
      · by_cases h1 : k = p1
        · subst h1; simp [p0, p1, p2, Equiv.swap_apply_of_ne_of_ne hp01 hp02,
            Equiv.swap_apply_of_ne_of_ne hp02.symm hp12.symm]
        · by_cases h2 : k = p2
          · subst h2; simp [p0, p1, p2, Equiv.swap_apply_of_ne_of_ne hp01 hp02,
              Equiv.swap_apply_of_ne_of_ne hp02.symm hp12.symm]
          · simp [p0, p1, p2, Equiv.swap_apply_of_ne_of_ne h0 h1,
              Equiv.swap_apply_of_ne_of_ne h1 h2]
    have s00 : ∀ u : Word n M, swapWord i hi0 (swapWord i hi0 u) = u := swapWord_invol i hi0
    have s11 : ∀ u : Word n M, swapWord (i + 1) hi1 (swapWord (i + 1) hi1 u) = u := swapWord_invol (i + 1) hi1
    -- Split on the 3 comparisons (a vs b), (b vs c), (a vs c) via lt_trichotomy!
    rcases lt_trichotomy a b with hab | hab | hab <;>
    rcases lt_trichotomy b c with hbc | hbc | hbc <;>
    rcases lt_trichotomy a c with hac | hac | hac
    -- Impossible transitivity branches:
    all_goals try (exfalso; omega)
    all_goals try (exfalso; exact absurd (hab.trans hbc) (not_lt.mpr (le_of_eq hac.symm)))
    all_goals try (exfalso; exact absurd (hab.trans hbc) (not_lt.mpr (le_of_lt hac)))
    all_goals try (exfalso; exact absurd (hab.trans_eq hbc) (ne_of_gt hac))
    all_goals try (exfalso; exact absurd (hab.trans_eq hbc) (ne_of_lt hac).symm)
    all_goals try (exfalso; exact absurd (hbc.trans hab) (not_lt.mpr (le_of_eq hac)))
    all_goals try (exfalso; exact absurd (hbc.trans hab) (not_lt.mpr (le_of_lt hac)))
    -- Remaining 13 valid order types: expand and close by ring!
    all_goals
      simp only [a, b, c] at hab hbc hac
      simp only [eval0, eval1, Matrix.mulVec_add, Matrix.mulVec_smul,
        s0_p0, s0_p1, s0_p2, s1_p0, s1_p1, s1_p2, s00, s11, s010,
        hab, hbc, hac, ne_of_lt, ne_of_gt, not_lt_of_gt, lt_irrefl, ite_true, ite_false]
      try (ext u; try simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
  · -- Distant commutation
    intro i j hij hjn
    apply Subtype.ext
    have hi : i + 1 < n := by omega
    simp only [Subalgebra.coe_mul, Tmat, dif_pos hi, dif_pos hjn]
    apply matrix_eq_of_mulVec_single
    intro w
    simp only [← Matrix.mulVec_mulVec]
    have hsw : swapWord i hi (swapWord j hjn w) = swapWord j hjn (swapWord i hi w) := by
      funext k
      by_cases hk1 : k.1 = i
      · have hk : k = ⟨i, by omega⟩ := Fin.ext hk1
        rw [hk]
        rw [swapWord_apply_of_ne hjn (swapWord i hi w) ⟨i, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
        simp only [swapWord, Function.comp_apply, Equiv.swap_apply_left]
        exact swapWord_apply_of_ne hjn w ⟨i + 1, hi⟩ (by dsimp; omega) (by dsimp; omega)
      · by_cases hk2 : k.1 = i + 1
        · have hk : k = ⟨i + 1, hi⟩ := Fin.ext hk2
          rw [hk]
          rw [swapWord_apply_of_ne hjn (swapWord i hi w) ⟨i + 1, hi⟩ (by dsimp; omega) (by dsimp; omega)]
          simp only [swapWord, Function.comp_apply, Equiv.swap_apply_right]
          exact swapWord_apply_of_ne hjn w ⟨i, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        · rw [swapWord_apply_of_ne hi (swapWord j hjn w) k hk1 hk2]
          by_cases hk3 : k.1 = j
          · have hk : k = ⟨j, by omega⟩ := Fin.ext hk3
            rw [hk]
            simp only [swapWord, Function.comp_apply, Equiv.swap_apply_left]
            exact (swapWord_apply_of_ne hi w ⟨j + 1, hjn⟩ (by dsimp; omega) (by dsimp; omega)).symm
          · by_cases hk4 : k.1 = j + 1
            · have hk : k = ⟨j + 1, hjn⟩ := Fin.ext hk4
              rw [hk]
              simp only [swapWord, Function.comp_apply, Equiv.swap_apply_right]
              exact (swapWord_apply_of_ne hi w ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega)).symm
            · rw [swapWord_apply_of_ne hjn w k hk3 hk4,
                  swapWord_apply_of_ne hjn (swapWord i hi w) k hk3 hk4,
                  swapWord_apply_of_ne hi w k hk1 hk2]
    have hsi_j0 : swapWord i hi w ⟨j, by omega⟩ = w ⟨j, by omega⟩ :=
      swapWord_apply_of_ne hi w ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hsi_j1 : swapWord i hi w ⟨j + 1, hjn⟩ = w ⟨j + 1, hjn⟩ :=
      swapWord_apply_of_ne hi w ⟨j + 1, hjn⟩ (by dsimp; omega) (by dsimp; omega)
    have hsj_i0 : swapWord j hjn w ⟨i, by omega⟩ = w ⟨i, by omega⟩ :=
      swapWord_apply_of_ne hjn w ⟨i, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hsj_i1 : swapWord j hjn w ⟨i + 1, hi⟩ = w ⟨i + 1, hi⟩ :=
      swapWord_apply_of_ne hjn w ⟨i + 1, hi⟩ (by dsimp; omega) (by dsimp; omega)
    rw [TmatRaw_mulVec_single j hjn w, TmatRaw_mulVec_single i hi w]
    by_cases h1 : w ⟨i, by omega⟩ = w ⟨i + 1, hi⟩ <;>
    by_cases h2 : w ⟨j, by omega⟩ = w ⟨j + 1, hjn⟩ <;>
    by_cases h3 : w ⟨i + 1, hi⟩ < w ⟨i, by omega⟩ <;>
    by_cases h4 : w ⟨j + 1, hjn⟩ < w ⟨j, by omega⟩ <;>
    simp only [h1, h2, h3, h4, ite_true, ite_false, Matrix.mulVec_add, Matrix.mulVec_smul,
      TmatRaw_mulVec_single, hsi_j0, hsi_j1, hsj_i0, hsj_i1, hsw]
    all_goals ext u; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma TmatOp_isHecke (n M : ℕ) : IsHecke n (TmatOp n M) := by
  have h := Tmat_isHecke n M
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    apply Subtype.ext
    change (Tmat n M i).1ᵀ * (Tmat n M i).1ᵀ =
      (q - 1) • (Tmat n M i).1ᵀ + q • (1 : Matrix (Word n M) (Word n M) K)
    rw [← Matrix.transpose_mul]
    have h1 := congrArg Subtype.val (h.1 i hi)
    simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_smul, OneMemClass.coe_one] at h1
    rw [h1, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one]
  · intro i hi
    apply Subtype.ext
    change (Tmat n M i).1ᵀ * (Tmat n M (i + 1)).1ᵀ * (Tmat n M i).1ᵀ =
      (Tmat n M (i + 1)).1ᵀ * (Tmat n M i).1ᵀ * (Tmat n M (i + 1)).1ᵀ
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.transpose_mul]
    have h1 := congrArg Subtype.val (h.2.1 i hi)
    simp only [Subalgebra.coe_mul] at h1
    rw [← mul_assoc, h1, mul_assoc]
  · intro i j hij hjn
    apply Subtype.ext
    change (Tmat n M i).1ᵀ * (Tmat n M j).1ᵀ = (Tmat n M j).1ᵀ * (Tmat n M i).1ᵀ
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul]
    have h1 := congrArg Subtype.val (h.2.2 i j hij hjn)
    simp only [Subalgebra.coe_mul] at h1
    rw [h1]

/-- The block trace polynomial thetaX M r = sum over weakly increasing w : Fin r -> Fin M. -/
noncomputable def thetaX (M r : ℕ) : MvPolynomial (Fin M) K :=
  if r = 0 then 1
  else
    ∑ w : Word r M,
      if ∀ i : Fin (r - 1), w ⟨i.1, by omega⟩ ≤ w ⟨i.1 + 1, by omega⟩ then
        MvPolynomial.C (∏ i : Fin (r - 1),
          if w ⟨i.1, by omega⟩ = w ⟨i.1 + 1, by omega⟩ then q else q - 1) * wordMon w
      else 0

/-- Diagonal entry of a single ascending block (TmatOp s * ... * TmatOp (s + r - 2))
    = (Tmat (s + r - 2) * ... * Tmat s)ᵀ! -/
lemma desc_Tmat_diag {n M : ℕ} (s m : ℕ) (hsm : s + m < n) (w : Word n M) :
    (((((List.range m).map fun i => TmatOp n M (s + i)).prod : WtMat n M).1) w w) =
      if ∀ i : Fin m, w ⟨s + i.1, by omega⟩ ≤ w ⟨s + i.1 + 1, by omega⟩ then
        ∏ i : Fin m, if w ⟨s + i.1, by omega⟩ = w ⟨s + i.1 + 1, by omega⟩ then q else q - 1
      else 0 := by
  -- More general: for any u : Word n M that agrees with w outside [s, s + m], compute the (u, w) entry?
  -- Wait: for (A_0 * ... * A_{m-1}) w w where A_i = (Tmat (s + i))ᵀ,
  -- A_0 = TmatOp s is on the LEFT, so in matrix multiplication (A_0 * B) w w = ∑ v, (Tmat s) v w * B v w!
  -- Look at (Tmat s) v w: it is nonzero ONLY when v = w or v = swapWord s w!
  -- And B = TmatOp (s + 1) * ... * TmatOp (s + m - 1) NEVER changes slot s!
  -- So B v w = 0 unless v s = w s!
  -- If w s ≠ w (s + 1), then (swapWord s w) s = w (s + 1) ≠ w s, so B (swapWord s w) w = 0!
  -- Therefore ONLY v = w contributes!!
  -- THAT'S A 10-LINE INDUCTION ON m!!
  have hfix : ∀ (s0 m0 : ℕ) (h : s0 + m0 < n) (v u : Word n M),
      (((((List.range m0).map fun i => TmatOp n M (s0 + i)).prod : WtMat n M).1) v u) ≠ 0 →
      ∀ k : Fin n, (k.1 < s0 ∨ s0 + m0 < k.1) → v k = u k := by
    intro s0 m0
    induction m0 generalizing s0 with
    | zero =>
      intro _ v u hne k _
      simp only [List.range_zero, List.map_nil, List.prod_nil, OneMemClass.coe_one,
        Matrix.one_apply] at hne
      by_contra h
      exact hne (if_neg (fun heq => h (congrFun heq k)))
    | succ m0 ih =>
      intro h v u hne k hk
      rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, Subalgebra.coe_mul,
          Matrix.mul_apply] at hne
      obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have h1 : (TmatOp n M (s0 + 0)).1 v z ≠ 0 := left_ne_zero_of_mul hz
      have h2 : ((((List.range m0).map fun i => TmatOp n M (s0 + 1 + i)).prod : WtMat n M).1) z u ≠ 0 := by
        have hright := right_ne_zero_of_mul hz
        simpa [List.map_map, Function.comp_def, add_assoc, add_comm, add_left_comm] using hright
      have hvk : v k = z k := by
        have hs01 : s0 + 1 < n := by omega
        have h1' : TmatRaw n M s0 hs01 z v ≠ 0 := by
          simpa [TmatOp, wtTranspose, Tmat, add_zero, dif_pos hs01] using h1
        unfold TmatRaw at h1'
        have hk1 : k.1 ≠ s0 := by omega
        have hk2 : k.1 ≠ s0 + 1 := by omega
        by_cases c1 : v ⟨s0, by omega⟩ = v ⟨s0 + 1, hs01⟩
        · rw [if_pos c1] at h1'
          by_cases c2 : z = v
          · rw [c2]
          · rw [if_neg c2] at h1'; exact absurd rfl h1'
        · rw [if_neg c1] at h1'
          by_cases c3 : v ⟨s0 + 1, hs01⟩ < v ⟨s0, by omega⟩
          · rw [if_pos c3] at h1'
            by_cases c4 : z = swapWord s0 hs01 v
            · rw [c4, swapWord_apply_of_ne hs01 v k hk1 hk2]
            · rw [if_neg c4] at h1'; exact absurd rfl h1'
          · rw [if_neg c3] at h1'
            by_cases c5 : z = swapWord s0 hs01 v
            · rw [c5, swapWord_apply_of_ne hs01 v k hk1 hk2]
            · by_cases c6 : z = v
              · rw [c6]
              · simp [c5, c6] at h1'
      have hzk : z k = u k := ih (s0 + 1) (by omega) z u h2 k (by omega)
      exact hvk.trans hzk
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, Subalgebra.coe_mul,
        Matrix.mul_apply]
    have hrest_eq : (((List.range m).map (fun i => TmatOp n M (s + (i + 1)))).prod : WtMat n M) =
        (((List.range m).map (fun i => TmatOp n M ((s + 1) + i))).prod : WtMat n M) := by
      congr 1; apply List.map_congr_left; intro x _; congr 1; omega
    have hmap : ((List.range m).map Nat.succ).map (fun i => TmatOp n M (s + i)) =
        (List.range m).map (fun i => TmatOp n M ((s + 1) + i)) := by
      rw [List.map_map]; apply List.map_congr_left; intro x _; simp only [Function.comp_apply]
      congr 1; omega
    rw [hmap]
    -- In the sum over z, only z = w can have BOTH factors nonzero!
    have honly : ∀ z : Word n M, z ≠ w →
        (TmatOp n M (s + 0)).1 w z *
          ((((List.range m).map fun i => TmatOp n M (s + 1 + i)).prod : WtMat n M).1 z w) = 0 := by
      intro z hzw
      by_contra hne
      have h1 : (TmatOp n M (s + 0)).1 w z ≠ 0 := left_ne_zero_of_mul hne
      have h2 : ((((List.range m).map fun i => TmatOp n M (s + 1 + i)).prod : WtMat n M).1) z w ≠ 0 :=
        right_ne_zero_of_mul hne
      have hzs : z ⟨s, by omega⟩ = w ⟨s, by omega⟩ :=
        hfix (s + 1) m (by omega) z w h2 ⟨s, by omega⟩ (Or.inl (by simp))
      have hs1 : s + 1 < n := by omega
      have h1' : TmatRaw n M s hs1 z w ≠ 0 := by
        simpa [TmatOp, wtTranspose, Tmat, add_zero, dif_pos hs1] using h1
      unfold TmatRaw at h1'
      have hws_of_sw : z = swapWord s hs1 w → w ⟨s, by omega⟩ = w ⟨s + 1, hs1⟩ := by
        intro hsw
        have hzs' : z ⟨s, by omega⟩ = w ⟨s + 1, hs1⟩ := by
          have := congrFun hsw ⟨s, by omega⟩; simpa [swapWord] using this
        exact hzs.symm.trans hzs'
      by_cases c1 : w ⟨s, by omega⟩ = w ⟨s + 1, hs1⟩
      · rw [if_pos c1] at h1'
        by_cases c2 : z = w
        · exact hzw c2
        · rw [if_neg c2] at h1'; exact absurd rfl h1'
      · rw [if_neg c1] at h1'
        by_cases c3 : w ⟨s + 1, hs1⟩ < w ⟨s, by omega⟩
        · rw [if_pos c3] at h1'
          by_cases c4 : z = swapWord s hs1 w
          · exact c1 (hws_of_sw c4)
          · rw [if_neg c4] at h1'; exact absurd rfl h1'
        · rw [if_neg c3] at h1'
          by_cases c5 : z = swapWord s hs1 w
          · exact c1 (hws_of_sw c5)
          · by_cases c6 : z = w
            · exact hzw c6
            · simp [c5, c6] at h1'
    rw [Finset.sum_eq_single w (fun z _ hzw => honly z hzw) (by simp)]
    rw [ih (s + 1) (by omega)]
    -- Compute (TmatOp s) w w:
    have hdiag0 : (TmatOp n M (s + 0)).1 w w =
        if w ⟨s, by omega⟩ = w ⟨s + 1, by omega⟩ then q
        else if w ⟨s, by omega⟩ < w ⟨s + 1, by omega⟩ then q - 1
        else 0 := by
      simp only [TmatOp, wtTranspose, Tmat, add_zero, dif_pos (by omega : s + 1 < n),
        Matrix.transpose_apply, TmatRaw]
      by_cases heq : w ⟨s, by omega⟩ = w ⟨s + 1, by omega⟩
      · simp [heq]
      · have hne_sw : w ≠ swapWord s (by omega) w := by
          intro h; have := congrFun h ⟨s, by omega⟩; simp [swapWord] at this; exact heq this
        by_cases hgt : w ⟨s + 1, by omega⟩ < w ⟨s, by omega⟩
        · have hnotlt : ¬ w ⟨s, by omega⟩ < w ⟨s + 1, by omega⟩ := not_lt.mpr (le_of_lt hgt)
          simp [heq, hgt, hnotlt, hne_sw]
        · have hlt : w ⟨s, by omega⟩ < w ⟨s + 1, by omega⟩ := lt_of_le_of_ne (not_lt.mp hgt) heq
          simp [heq, hgt, hlt, hne_sw]
    rw [hdiag0]
    by_cases h0 : w ⟨s, by omega⟩ ≤ w ⟨s + 1, by omega⟩
    · by_cases hrest : ∀ i : Fin m, w ⟨s + 1 + i.1, by omega⟩ ≤ w ⟨s + 1 + i.1 + 1, by omega⟩
      · have hall : ∀ i : Fin (m + 1), w ⟨s + i.1, by omega⟩ ≤ w ⟨s + i.1 + 1, by omega⟩ := by
          intro ⟨k, hk⟩
          cases k with
          | zero => simpa using h0
          | succ k =>
            have h := hrest ⟨k, by omega⟩
            have e1 : (⟨s + (k + 1), by omega⟩ : Fin n) = ⟨s + 1 + k, by omega⟩ := Fin.ext (by dsimp; omega)
            have e2 : (⟨s + (k + 1) + 1, by omega⟩ : Fin n) = ⟨s + 1 + k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [e1, e2]; exact h
        rw [if_pos hrest, if_pos hall, Fin.prod_univ_succ]
        congr 1
        · by_cases heq : w ⟨s, by omega⟩ = w ⟨s + 1, by omega⟩
          · simp [heq]
          · have hlt : w ⟨s, by omega⟩ < w ⟨s + 1, by omega⟩ := lt_of_le_of_ne h0 heq
            simp [heq, hlt]
        · apply Finset.prod_congr rfl
          intro ⟨k, hk⟩ _
          have e1 : (⟨s + (k + 1), by omega⟩ : Fin n) = ⟨s + 1 + k, by omega⟩ := Fin.ext (by dsimp; omega)
          have e2 : (⟨s + (k + 1) + 1, by omega⟩ : Fin n) = ⟨s + 1 + k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          simp only [Fin.val_succ, e1, e2]
      · have hnotall : ¬ ∀ i : Fin (m + 1), w ⟨s + i.1, by omega⟩ ≤ w ⟨s + i.1 + 1, by omega⟩ := by
          intro hall; apply hrest; intro ⟨k, hk⟩
          have h := hall ⟨k + 1, by omega⟩
          have e1 : (⟨s + 1 + k, by omega⟩ : Fin n) = ⟨s + (k + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          have e2 : (⟨s + 1 + k + 1, by omega⟩ : Fin n) = ⟨s + (k + 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [e1, e2]; exact h
        rw [if_neg hrest, if_neg hnotall, mul_zero]
    · have hnotall : ¬ ∀ i : Fin (m + 1), w ⟨s + i.1, by omega⟩ ≤ w ⟨s + i.1 + 1, by omega⟩ := by
        intro hall; exact h0 (by simpa using hall ⟨0, by omega⟩)
      have hne : w ⟨s, by omega⟩ ≠ w ⟨s + 1, by omega⟩ := fun h => h0 (le_of_eq h)
      have hnotlt : ¬ w ⟨s, by omega⟩ < w ⟨s + 1, by omega⟩ := fun h => h0 (le_of_lt h)
      rw [if_neg hne, if_neg hnotlt, zero_mul, if_neg hnotall]

lemma TmatOp_block_fixes {n M : ℕ} (s m : ℕ) (hsm : s + m < n) (v u : Word n M)
    (hne : (((((List.range m).map fun i => TmatOp n M (s + i)).prod : WtMat n M).1) v u) ≠ 0) :
    ∀ k : Fin n, (k.1 < s ∨ s + m < k.1) → v k = u k := by
  induction m generalizing s v u with
  | zero =>
    intro k _
    simp only [List.range_zero, List.map_nil, List.prod_nil, OneMemClass.coe_one,
      Matrix.one_apply] at hne
    by_contra h
    exact hne (if_neg (fun heq => h (congrFun heq k)))
  | succ m ih =>
    intro k hk
    rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, Subalgebra.coe_mul,
        Matrix.mul_apply] at hne
    obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 : (TmatOp n M (s + 0)).1 v z ≠ 0 := left_ne_zero_of_mul hz
    have h2 : ((((List.range m).map fun i => TmatOp n M (s + 1 + i)).prod : WtMat n M).1) z u ≠ 0 := by
      have hright := right_ne_zero_of_mul hz
      simpa [List.map_map, Function.comp_def, add_assoc, add_comm, add_left_comm] using hright
    have hvk : v k = z k := by
      have hs1 : s + 1 < n := by omega
      have h1' : TmatRaw n M s hs1 z v ≠ 0 := by
        simpa [TmatOp, wtTranspose, Tmat, add_zero, dif_pos hs1] using h1
      unfold TmatRaw at h1'
      have hk1 : k.1 ≠ s := by omega
      have hk2 : k.1 ≠ s + 1 := by omega
      by_cases c1 : v ⟨s, by omega⟩ = v ⟨s + 1, hs1⟩
      · rw [if_pos c1] at h1'
        by_cases c2 : z = v
        · rw [c2]
        · rw [if_neg c2] at h1'; exact absurd rfl h1'
      · rw [if_neg c1] at h1'
        by_cases c3 : v ⟨s + 1, hs1⟩ < v ⟨s, by omega⟩
        · rw [if_pos c3] at h1'
          by_cases c4 : z = swapWord s hs1 v
          · rw [c4, swapWord_apply_of_ne hs1 v k hk1 hk2]
          · rw [if_neg c4] at h1'; exact absurd rfl h1'
        · rw [if_neg c3] at h1'
          by_cases c5 : z = swapWord s hs1 v
          · rw [c5, swapWord_apply_of_ne hs1 v k hk1 hk2]
          · by_cases c6 : z = v
            · rw [c6]
            · simp [c5, c6] at h1'
    exact hvk.trans (ih (s + 1) (by omega) z u h2 k (by omega))

lemma blockProduct_fixes_lt {n M : ℕ} (l : List ℕ) (s : ℕ) (hpos : ∀ r ∈ l, 0 < r) (hs : s + l.sum ≤ n)
    (v u : Word n M) (hne : (blockProduct (TmatOp n M) l s).1 v u ≠ 0) :
    ∀ k : Fin n, k.1 < s → v k = u k := by
  induction l generalizing s v u with
  | nil =>
    intro k _
    simp only [blockProduct, OneMemClass.coe_one, Matrix.one_apply] at hne
    by_contra h; exact hne (if_neg (fun heq => h (congrFun heq k)))
  | cons r l ih =>
    intro k hk
    simp only [blockProduct, Subalgebra.coe_mul, Matrix.mul_apply] at hne
    obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hr : 0 < r := hpos r (by simp)
    have h1 := TmatOp_block_fixes s (r - 1) (by simp at hs; omega) v z (left_ne_zero_of_mul hz) k (Or.inl hk)
    have h2 := ih (s + r) (fun x hx => hpos x (by simp [hx])) (by simp at hs; omega) z u
      (right_ne_zero_of_mul hz) k (by omega)
    exact h1.trans h2

noncomputable def blockDiag {n M : ℕ} (w : Word n M) : List ℕ → ℕ → K
  | [], _ => 1
  | r :: l, s =>
    (if h : s + (r - 1) < n then
      if ∀ i : Fin (r - 1), w ⟨s + i.1, by omega⟩ ≤ w ⟨s + i.1 + 1, by omega⟩ then
        ∏ i : Fin (r - 1), if w ⟨s + i.1, by omega⟩ = w ⟨s + i.1 + 1, by omega⟩ then q else q - 1
      else 0
     else 0) * blockDiag w l (s + r)

lemma blockProduct_diag {n M : ℕ} (l : List ℕ) (s : ℕ) (hpos : ∀ r ∈ l, 0 < r) (hs : s + l.sum ≤ n)
    (w : Word n M) :
    (blockProduct (TmatOp n M) l s).1 w w = blockDiag w l s := by
  induction l generalizing s with
  | nil => simp [blockProduct, blockDiag]
  | cons r l ih =>
    have hr : 0 < r := hpos r (by simp)
    have hsm : s + (r - 1) < n := by simp at hs; omega
    simp only [blockProduct, blockDiag, Subalgebra.coe_mul, Matrix.mul_apply, dif_pos hsm]
    have honly : ∀ z : Word n M, z ≠ w →
        ((((List.range (r - 1)).map fun i => TmatOp n M (s + i)).prod : WtMat n M).1 w z) *
          (blockProduct (TmatOp n M) l (s + r)).1 z w = 0 := by
      intro z hzw
      by_contra hne
      apply hzw
      funext k
      by_cases hk : k.1 < s + r
      · exact blockProduct_fixes_lt l (s + r) (fun x hx => hpos x (by simp [hx]))
          (by simp at hs; omega) z w (right_ne_zero_of_mul hne) k hk
      · exact (TmatOp_block_fixes s (r - 1) hsm w z (left_ne_zero_of_mul hne) k
          (Or.inr (by omega))).symm
    rw [Finset.sum_eq_single w (fun z _ hzw => honly z hzw) (by simp)]
    rw [desc_Tmat_diag s (r - 1) hsm w, ih (s + r) (fun x hx => hpos x (by simp [hx])) (by simp at hs; omega)]

/-- tauX of blockProduct TmatOp l 0 equals the product of thetaX M r! -/
theorem tauX_blockProduct (n M : ℕ) (l : List ℕ) (hpos : ∀ r ∈ l, 0 < r) (hsum : l.sum = n) :
    tauX n M (blockProduct (TmatOp n M) l 0) = (l.map (thetaX M)).prod := by
  simp only [tauX, LinearMap.coe_mk, AddHom.coe_mk]
  have hrew : ∑ w : Word n M, MvPolynomial.C ((blockProduct (TmatOp n M) l 0).1 w w) * wordMon w =
      ∑ w : Word n M, MvPolynomial.C (blockDiag w l 0) * wordMon w := by
    apply Finset.sum_congr rfl
    intro w _
    rw [blockProduct_diag l 0 hpos (by omega) w]
  rw [hrew]
  clear hrew
  -- Prove by induction on l generalizing n!
  induction l generalizing n with
  | nil =>
    simp at hsum; subst hsum
    have hu : (Finset.univ : Finset (Word 0 M)) = {Fin.elim0} := by
      ext w; simp [funext_iff]
    rw [hu, Finset.sum_singleton]
    simp [blockDiag, wordMon]
  | cons r l ih =>
    have hr : 0 < r := hpos r (by simp)
    have hlpos : ∀ x ∈ l, 0 < x := fun x hx => hpos x (by simp [hx])
    simp only [List.sum_cons] at hsum
    subst hsum
    rw [List.map_cons, List.prod_cons, ← ih l.sum hlpos rfl]
    -- Reindex Word (r + l.sum) M ≃ Word r M × Word l.sum M via finSumFinEquiv!
    let e : Word r M × Word l.sum M ≃ Word (r + l.sum) M :=
      (Equiv.sumArrowEquivProdArrow (Fin r) (Fin l.sum) (Fin M)).symm.trans
        (Equiv.arrowCongr finSumFinEquiv (Equiv.refl (Fin M)))
    rw [← Equiv.sum_comp e]
    rw [Fintype.sum_prod_type]
    have htheta : thetaX M r =
        ∑ w : Word r M,
          if ∀ i : Fin (r - 1), w ⟨i.1, by omega⟩ ≤ w ⟨i.1 + 1, by omega⟩ then
            MvPolynomial.C (∏ i : Fin (r - 1),
              if w ⟨i.1, by omega⟩ = w ⟨i.1 + 1, by omega⟩ then q else q - 1) * wordMon w
          else 0 := by
      simp [thetaX, hr.ne']
    rw [htheta, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w1 _
    rw [Finset.mul_sum]
    have hshift : ∀ (l' : List ℕ) (s : ℕ) (w2 : Word l.sum M), s + l'.sum ≤ l.sum →
        blockDiag (e (w1, w2)) l' (r + s) = blockDiag w2 l' s := by
      intro l'
      induction l' with
      | nil => intro _ _ _; rfl
      | cons a l' ih' =>
        intro s w2 hs'
        simp only [blockDiag]
        have h1 : r + s + (a - 1) < r + l.sum ↔ s + (a - 1) < l.sum := by omega
        by_cases hlt : s + (a - 1) < l.sum
        · rw [dif_pos (h1.mpr hlt), dif_pos hlt]
          have hval : ∀ (t : ℕ) (ht : t < l.sum),
              e (w1, w2) ⟨r + t, Nat.add_lt_add_left ht r⟩ = w2 ⟨t, ht⟩ := by
            intro t ht
            dsimp [e]
            have hinv : finSumFinEquiv.symm ⟨r + t, Nat.add_lt_add_left ht r⟩ = Sum.inr ⟨t, ht⟩ := by
              apply finSumFinEquiv.injective
              simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right, Fin.natAdd]
            simp [Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow, hinv]
          have hval_add : ∀ (t : ℕ) (ht : s + t < l.sum),
              e (w1, w2) ⟨r + s + t, by omega⟩ = w2 ⟨s + t, ht⟩ := by
            intro t ht
            have he : (⟨r + s + t, by omega⟩ : Fin (r + l.sum)) =
                ⟨r + (s + t), Nat.add_lt_add_left ht r⟩ :=
              Fin.ext (by dsimp; omega)
            rw [he, hval (s + t) ht]
          congr 1
          · have hcond : (∀ i : Fin (a - 1), e (w1, w2) ⟨r + s + i.1, by omega⟩ ≤ e (w1, w2) ⟨r + s + i.1 + 1, by omega⟩) ↔
                (∀ i : Fin (a - 1), w2 ⟨s + i.1, by omega⟩ ≤ w2 ⟨s + i.1 + 1, by omega⟩) := by
              constructor <;> intro hc i
              · have := hc i
                have e2 : (⟨r + s + i.1 + 1, by omega⟩ : Fin (r + l.sum)) = ⟨r + s + (i.1 + 1), by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hval_add i.1 (by omega), e2, hval_add (i.1 + 1) (by omega)] at this
                exact this
              · have e2 : (⟨r + s + i.1 + 1, by omega⟩ : Fin (r + l.sum)) = ⟨r + s + (i.1 + 1), by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hval_add i.1 (by omega), e2, hval_add (i.1 + 1) (by omega)]
                exact hc i
            by_cases hc : ∀ i : Fin (a - 1), w2 ⟨s + i.1, by omega⟩ ≤ w2 ⟨s + i.1 + 1, by omega⟩
            · rw [if_pos (hcond.mpr hc), if_pos hc]
              apply Finset.prod_congr rfl
              intro i _
              have e2 : (⟨r + s + i.1 + 1, by omega⟩ : Fin (r + l.sum)) = ⟨r + s + (i.1 + 1), by omega⟩ :=
                Fin.ext (by dsimp; omega)
              have e3 : (⟨s + i.1 + 1, by omega⟩ : Fin l.sum) = ⟨s + (i.1 + 1), by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hval_add i.1 (by omega), e2, hval_add (i.1 + 1) (by omega), e3]
            · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]
          · rw [show r + s + a = r + (s + a) by omega]
            exact ih' (s + a) w2 (by simp at hs'; omega)
        · rw [dif_neg (fun h => hlt (h1.mp h)), dif_neg hlt]; simp
    have hval1 : ∀ (w2 : Word l.sum M) (t : ℕ) (ht : t < r),
        e (w1, w2) ⟨t, by omega⟩ = w1 ⟨t, ht⟩ := by
      intro w2 t ht
      dsimp [e]
      have hinv : (finSumFinEquiv (m := r) (n := l.sum)).symm ⟨t, by omega⟩ = Sum.inl ⟨t, ht⟩ := by
        apply finSumFinEquiv.injective
        simp [finSumFinEquiv_apply_left]
      simp [Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow, hinv]
    have hmon : ∀ w2 : Word l.sum M, wordMon (e (w1, w2)) = wordMon w1 * wordMon w2 := by
      intro w2
      unfold wordMon
      rw [← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
      congr 1
      · apply Finset.prod_congr rfl; intro i _; dsimp [e]; simp [Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]
      · apply Finset.prod_congr rfl; intro i _; dsimp [e]; simp [Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]
    apply Finset.sum_congr rfl
    intro w2 _
    simp only [blockDiag, zero_add, dif_pos (by omega : r - 1 < r + l.sum)]
    have hsh := hshift l 0 w2 (by omega)
    rw [add_zero] at hsh
    rw [hsh, hmon w2]
    have hcond1 : (∀ i : Fin (r - 1), e (w1, w2) ⟨i.1, by omega⟩ ≤ e (w1, w2) ⟨i.1 + 1, by omega⟩) ↔
        (∀ i : Fin (r - 1), w1 ⟨i.1, by omega⟩ ≤ w1 ⟨i.1 + 1, by omega⟩) := by
      constructor <;> intro hc i
      · have := hc i; rwa [hval1 w2 _ (by omega), hval1 w2 _ (by omega)] at this
      · rw [hval1 w2 _ (by omega), hval1 w2 _ (by omega)]; exact hc i
    by_cases hc : ∀ i : Fin (r - 1), w1 ⟨i.1, by omega⟩ ≤ w1 ⟨i.1 + 1, by omega⟩
    · rw [if_pos (hcond1.mpr hc), if_pos hc, map_mul]
      have hprod : (∏ i : Fin (r - 1),
          if e (w1, w2) ⟨i.1, by omega⟩ = e (w1, w2) ⟨i.1 + 1, by omega⟩ then q else q - 1) =
          (∏ i : Fin (r - 1),
            if w1 ⟨i.1, by omega⟩ = w1 ⟨i.1 + 1, by omega⟩ then q else q - 1) := by
        apply Finset.prod_congr rfl; intro i _
        rw [hval1 w2 _ (by omega), hval1 w2 _ (by omega)]
      rw [hprod]; ring
    · rw [if_neg (fun h => hc (hcond1.mp h)), if_neg hc]; simp


def attackedBy (μ : YoungDiagram) (u : μ.cells) : Finset μ.cells :=
  Finset.univ.filter fun w : μ.cells =>
    (u.1.1 = w.1.1 ∧ u.1.2 < w.1.2) ∨ (u.1.1 = w.1.1 + 1 ∧ w.1.2 < u.1.2)

noncomputable def cellWt (μ : YoungDiagram) (weight : μ.cells → K) {M : ℕ}
    (c : μ.cells → Fin M) (u : μ.cells) : K :=
  let s_gt := ((attackedBy μ u).filter (fun w => c w < c u)).card
  let s_eq := ((attackedBy μ u).filter (fun w => c w = c u)).card
  let W := weight u * (q ^ (μ.rowLen u.1.1 - u.1.2 - 1))⁻¹
  if h : u.1.1 = 0 then
    q ^ s_gt * (1 - q ^ (1 + s_eq))
  else
    let w_mem : (u.1.1 - 1, u.1.2) ∈ μ :=
      μ.up_left_mem (Nat.sub_le _ _) le_rfl u.2
    let b := c ⟨(u.1.1 - 1, u.1.2), w_mem⟩
    if c u < b then
      q ^ s_gt * (1 - q ^ (1 + s_eq))
    else if b < c u then
      q ^ s_gt * W * (1 - q ^ (1 + s_eq))
    else
      q ^ s_gt * (1 - q ^ (1 + s_eq) * W)

noncomputable def cellProdHHL (μ : YoungDiagram) (weight : μ.cells → K) (M : ℕ) :
    MvPolynomial (Fin M) K :=
  ∑ c : μ.cells → Fin M,
    MvPolynomial.C (∏ u : μ.cells, cellWt μ weight c u) *
      ∏ u : μ.cells, MvPolynomial.X (c u)

open Classical in
noncomputable def weightedHHL (μ : YoungDiagram) (weight : μ.cells → K) (N : ℕ) :
    MvPolynomial (Fin N) K :=
  ∑ f : μ.cells → Fin N,
    MvPolynomial.C
      (q ^ (Finset.univ.filter (fun p : μ.cells × μ.cells => IsInversion f p)).card *
        ∏ u ∈ Finset.univ.filter (fun u : μ.cells => IsDescent f u),
          weight u * (q ^ (μ.rowLen u.1.1 - u.1.2 - 1))⁻¹) *
      ∏ u : μ.cells, MvPolynomial.X (f u)

noncomputable def ratio (μ : YoungDiagram) (c : ℕ → K) (u : μ.cells) : K :=
  c (μ.colLen u.1.2 - 1) / c (u.1.1 - 1)

def superGt {M : ℕ} (a b : Fin M × Bool) : Prop :=
  b.1 < a.1 ∨ (a.1 = b.1 ∧ a.2 = true)

instance {M : ℕ} (a b : Fin M × Bool) : Decidable (superGt a b) :=
  inferInstanceAs (Decidable (b.1 < a.1 ∨ (a.1 = b.1 ∧ a.2 = true)))

def SuperDescent {μ : YoungDiagram} {M : ℕ} (f : μ.cells → Fin M × Bool) (u : μ.cells) : Prop :=
  ∃ w : μ.cells, u.1.1 = w.1.1 + 1 ∧ u.1.2 = w.1.2 ∧ superGt (f u) (f w)

def SuperInversion {μ : YoungDiagram} {M : ℕ} (f : μ.cells → Fin M × Bool)
    (p : μ.cells × μ.cells) : Prop :=
  ((p.1.1.1 = p.2.1.1 ∧ p.1.1.2 < p.2.1.2) ∨ (p.1.1.1 = p.2.1.1 + 1 ∧ p.2.1.2 < p.1.1.2)) ∧
    superGt (f p.1) (f p.2)

open Classical in
noncomputable def superHHL (μ : YoungDiagram) (weight : μ.cells → K) (M : ℕ) :
    MvPolynomial (Fin M) K :=
  ∑ f : μ.cells → Fin M × Bool,
    MvPolynomial.C
      ((-q) ^ (Finset.univ.filter (fun u : μ.cells => (f u).2 = true)).card *
        q ^ (Finset.univ.filter (fun p : μ.cells × μ.cells => SuperInversion f p)).card *
        ∏ u ∈ Finset.univ.filter (fun u : μ.cells => SuperDescent f u),
          weight u * (q ^ (μ.rowLen u.1.1 - u.1.2 - 1))⁻¹) *
      ∏ u : μ.cells, MvPolynomial.X (f u).1

/-- Summing superHHL over all parities factors cell-by-cell into cellProdHHL! -/
theorem superHHL_eq_cellProd (μ : YoungDiagram) (weight : μ.cells → K) (M : ℕ) :
    superHHL μ weight M = cellProdHHL μ weight M := by
  classical
  unfold superHHL cellProdHHL
  -- Split f : μ.cells → Fin M × Bool into (c : μ.cells → Fin M, ε : μ.cells → Bool)
  let e : (μ.cells → Fin M) × (μ.cells → Bool) ≃ (μ.cells → Fin M × Bool) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  -- Factor out ∏ u, X (c u) and sum the C-coefficients over ε : μ.cells → Bool!
  have hmon : ∀ ε : μ.cells → Bool,
      (∏ u : μ.cells, (MvPolynomial.X ((e (c, ε) u).1) : MvPolynomial (Fin M) K)) =
        ∏ u : μ.cells, MvPolynomial.X (c u) := by
    intro ε; rfl
  simp only [hmon, ← Finset.sum_mul, ← map_sum]
  congr 2
  -- For each ε, express the scalar weight as ∏ u : μ.cells, factor c u (ε u)!
  let fac : μ.cells → Bool → K := fun u b =>
    let s_gt := ((attackedBy μ u).filter (fun w => c w < c u)).card
    let s_eq := ((attackedBy μ u).filter (fun w => c w = c u)).card
    let W := weight u * (q ^ (μ.rowLen u.1.1 - u.1.2 - 1))⁻¹
    let s_inv := if b = true then s_gt + s_eq else s_gt
    let base := (if b = true then (-q) else 1) * q ^ s_inv
    if h : u.1.1 = 0 then base
    else
      let w_mem : (u.1.1 - 1, u.1.2) ∈ μ := μ.up_left_mem (Nat.sub_le _ _) le_rfl u.2
      let below := c ⟨(u.1.1 - 1, u.1.2), w_mem⟩
      if below < c u ∨ (c u = below ∧ b = true) then base * W else base
  have hterm : ∀ ε : μ.cells → Bool,
      (-q) ^ (Finset.univ.filter (fun u : μ.cells => (e (c, ε) u).2 = true)).card *
        q ^ (Finset.univ.filter (fun p : μ.cells × μ.cells => SuperInversion (e (c, ε)) p)).card *
        (∏ u ∈ Finset.univ.filter (fun u : μ.cells => SuperDescent (e (c, ε)) u),
          weight u * (q ^ (μ.rowLen u.1.1 - u.1.2 - 1))⁻¹) =
      ∏ u : μ.cells, fac u (ε u) := by
    intro ε
    -- 1. odd count product
    have hodd : (-q) ^ (Finset.univ.filter (fun u : μ.cells => (e (c, ε) u).2 = true)).card =
        ∏ u : μ.cells, if ε u = true then (-q) else 1 := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]; rfl
    -- 2. inversion count splits as sum over u : μ.cells of (attackedBy μ u).filter (superGt)
    have hinv_card : (Finset.univ.filter (fun p : μ.cells × μ.cells => SuperInversion (e (c, ε)) p)).card =
        ∑ u : μ.cells,
          if ε u = true then
            ((attackedBy μ u).filter (fun w => c w < c u)).card +
            ((attackedBy μ u).filter (fun w => c w = c u)).card
          else ((attackedBy μ u).filter (fun w => c w < c u)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro u _
      have heq_f : (∑ w : μ.cells, if SuperInversion (e (c, ε)) (u, w) then 1 else 0) =
          ((attackedBy μ u).filter (fun w => superGt (c u, ε u) (c w, ε w))).card := by
        rw [Finset.card_filter]
        rw [← Finset.sum_subset (Finset.subset_univ (attackedBy μ u))]
        · apply Finset.sum_congr rfl
          intro w hw
          simp only [SuperInversion, attackedBy, Finset.mem_filter, Finset.mem_univ, true_and, e] at hw ⊢
          simp [hw]
        · intro w _ hnw
          simp only [SuperInversion, attackedBy, Finset.mem_filter, Finset.mem_univ, true_and, e] at hnw ⊢
          simp [hnw]
      rw [heq_f]
      by_cases hε : ε u = true
      · rw [if_pos hε]
        have hdisj : Disjoint ((attackedBy μ u).filter (fun w => c w < c u))
            ((attackedBy μ u).filter (fun w => c w = c u)) := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          simp only [Finset.mem_filter] at hw1 hw2
          omega
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1; ext w
        simp only [Finset.mem_filter, Finset.mem_union, superGt, hε, and_true]
        constructor
        · rintro ⟨hw, h1 | h2⟩
          · exact Or.inl ⟨hw, h1⟩
          · exact Or.inr ⟨hw, h2.symm⟩
        · rintro (⟨hw, h1⟩ | ⟨hw, h2⟩)
          · exact ⟨hw, Or.inl h1⟩
          · exact ⟨hw, Or.inr h2.symm⟩
      · rw [if_neg hε]
        have hεf : ε u = false := Bool.eq_false_iff.mpr hε
        congr 1; ext w
        simp only [Finset.mem_filter, superGt, hεf, Bool.false_eq_true, and_false, or_false]
    have hinv : q ^ (Finset.univ.filter (fun p : μ.cells × μ.cells => SuperInversion (e (c, ε)) p)).card =
        ∏ u : μ.cells,
          q ^ (if ε u = true then
            ((attackedBy μ u).filter (fun w => c w < c u)).card +
            ((attackedBy μ u).filter (fun w => c w = c u)).card
          else ((attackedBy μ u).filter (fun w => c w < c u)).card) := by
      rw [hinv_card, Finset.prod_pow_eq_pow_sum]
    -- 3. descent product
    have hdesc : (∏ u ∈ Finset.univ.filter (fun u : μ.cells => SuperDescent (e (c, ε)) u),
          weight u * (q ^ (μ.rowLen u.1.1 - u.1.2 - 1))⁻¹) =
        ∏ u : μ.cells,
          if h : u.1.1 = 0 then 1
          else
            let w_mem : (u.1.1 - 1, u.1.2) ∈ μ := μ.up_left_mem (Nat.sub_le _ _) le_rfl u.2
            let below := c ⟨(u.1.1 - 1, u.1.2), w_mem⟩
            if below < c u ∨ (c u = below ∧ ε u = true) then
              weight u * (q ^ (μ.rowLen u.1.1 - u.1.2 - 1))⁻¹
            else 1 := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro u _
      by_cases hu0 : u.1.1 = 0
      · rw [dif_pos hu0, if_neg]
        rintro ⟨w, hw, _, _⟩; omega
      · rw [dif_neg hu0]
        have hiff : SuperDescent (e (c, ε)) u ↔
            (c ⟨(u.1.1 - 1, u.1.2), μ.up_left_mem (Nat.sub_le _ _) le_rfl u.2⟩ < c u ∨
             (c u = c ⟨(u.1.1 - 1, u.1.2), μ.up_left_mem (Nat.sub_le _ _) le_rfl u.2⟩ ∧ ε u = true)) := by
          constructor
          · rintro ⟨w, hw1, hw2, hgt⟩
            have hweq : w = ⟨(u.1.1 - 1, u.1.2), μ.up_left_mem (Nat.sub_le _ _) le_rfl u.2⟩ := by
              apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
            subst hweq; exact hgt
          · intro hgt
            exact ⟨⟨(u.1.1 - 1, u.1.2), μ.up_left_mem (Nat.sub_le _ _) le_rfl u.2⟩,
              by dsimp; omega, rfl, hgt⟩
        by_cases h : SuperDescent (e (c, ε)) u
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
    rw [hodd, hinv, hdesc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro u _
    dsimp only [fac]
    split_ifs <;> ring
  simp only [hterm]
  rw [← Fintype.prod_sum]
  apply Finset.prod_congr rfl
  intro u _
  rw [Fintype.sum_bool]
  dsimp only [fac, cellWt]
  have hpow : ∀ a b : ℕ, (-q : K) * q ^ (a + b) = -(q ^ a * q ^ (1 + b)) := by
    intro a b; rw [pow_add, pow_add, pow_one]; ring
  by_cases hu0 : u.1.1 = 0
  · simp only [dif_pos hu0, Bool.false_eq_true, ite_false, ite_true, one_mul, hpow]
    ring
  · simp only [dif_neg hu0, Bool.false_eq_true, ite_false, ite_true, and_false, or_false, and_true,
      one_mul, hpow]
    set below := c ⟨(u.1.1 - 1, u.1.2), μ.up_left_mem (Nat.sub_le _ _) le_rfl u.2⟩
    rcases lt_trichotomy (c u) below with hlt | heq | hgt
    · simp [hlt, ne_of_lt hlt, not_lt_of_gt hlt]; ring
    · simp [heq, lt_irrefl]; ring
    · simp [hgt, ne_of_gt hgt, not_lt_of_gt hgt]; ring

/-- Reading order key on cells of μ: top-to-bottom (decreasing row), left-to-right (increasing col). -/
def readKey (μ : YoungDiagram) (u : μ.cells) : ℕ :=
  (μ.colLen 0 - u.1.1) * (μ.rowLen 0 + 1) + u.1.2

lemma readKey_lt_of_inv (μ : YoungDiagram) {u w : μ.cells}
    (h : (u.1.1 = w.1.1 ∧ u.1.2 < w.1.2) ∨ (u.1.1 = w.1.1 + 1 ∧ w.1.2 < u.1.2)) :
    readKey μ u < readKey μ w := by
  unfold readKey
  have hu1 : u.1.1 < μ.colLen 0 :=
    (YoungDiagram.mem_iff_lt_colLen.mp u.2).trans_le (μ.colLen_anti 0 u.1.2 (Nat.zero_le _))
  have hw1 : w.1.1 < μ.colLen 0 :=
    (YoungDiagram.mem_iff_lt_colLen.mp w.2).trans_le (μ.colLen_anti 0 w.1.2 (Nat.zero_le _))
  have hu2 : u.1.2 < μ.rowLen 0 :=
    (YoungDiagram.mem_iff_lt_rowLen.mp u.2).trans_le (μ.rowLen_anti 0 u.1.1 (Nat.zero_le _))
  have hw2 : w.1.2 < μ.rowLen 0 :=
    (YoungDiagram.mem_iff_lt_rowLen.mp w.2).trans_le (μ.rowLen_anti 0 w.1.1 (Nat.zero_le _))
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]; omega
  · have hsub : μ.colLen 0 - w.1.1 = (μ.colLen 0 - u.1.1) + 1 := by omega
    rw [hsub, add_mul, one_mul]
    omega

lemma readKey_lt_of_desc (μ : YoungDiagram) {u w : μ.cells}
    (h1 : u.1.1 = w.1.1 + 1) (h2 : u.1.2 = w.1.2) :
    readKey μ u < readKey μ w := by
  unfold readKey
  have hu1 : u.1.1 < μ.colLen 0 :=
    (YoungDiagram.mem_iff_lt_colLen.mp u.2).trans_le (μ.colLen_anti 0 u.1.2 (Nat.zero_le _))
  have hsub : μ.colLen 0 - w.1.1 = (μ.colLen 0 - u.1.1) + 1 := by omega
  rw [hsub, add_mul, one_mul, h2]
  omega

lemma readKey_inj (μ : YoungDiagram) {u w : μ.cells} (h : readKey μ u = readKey μ w) : u = w := by
  unfold readKey at h
  have hu1 : u.1.1 < μ.colLen 0 :=
    (YoungDiagram.mem_iff_lt_colLen.mp u.2).trans_le (μ.colLen_anti 0 u.1.2 (Nat.zero_le _))
  have hw1 : w.1.1 < μ.colLen 0 :=
    (YoungDiagram.mem_iff_lt_colLen.mp w.2).trans_le (μ.colLen_anti 0 w.1.2 (Nat.zero_le _))
  have hu2 : u.1.2 < μ.rowLen 0 :=
    (YoungDiagram.mem_iff_lt_rowLen.mp u.2).trans_le (μ.rowLen_anti 0 u.1.1 (Nat.zero_le _))
  have hw2 : w.1.2 < μ.rowLen 0 :=
    (YoungDiagram.mem_iff_lt_rowLen.mp w.2).trans_le (μ.rowLen_anti 0 w.1.1 (Nat.zero_le _))
  have hq := congrArg (· / (μ.rowLen 0 + 1)) h
  have hr := congrArg (· % (μ.rowLen 0 + 1)) h
  have hpos : 0 < μ.rowLen 0 + 1 := Nat.succ_pos _
  rw [mul_comm (μ.colLen 0 - u.1.1), mul_comm (μ.colLen 0 - w.1.1),
      Nat.mul_add_div hpos, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega),
      Nat.div_eq_of_lt (by omega), add_zero, add_zero] at hq
  rw [mul_comm (μ.colLen 0 - u.1.1), mul_comm (μ.colLen 0 - w.1.1),
      Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hr
  apply Subtype.ext; apply Prod.ext <;> omega

lemma div_lt_of_lt_mul_right {a N D : ℕ} (h : a < N * D) : a / D < N :=
  Nat.div_lt_of_lt_mul (mul_comm N D ▸ h)

/-- Specialization homomorphism X (a * D + m) ↦ C (q ^ m) * X a! -/
noncomputable def specHom (N D : ℕ) (hD : 0 < D) :
    MvPolynomial (Fin (N * D)) K →+* MvPolynomial (Fin N) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun idx =>
    MvPolynomial.C (q ^ (idx.1 % D)) * MvPolynomial.X ⟨idx.1 / D, div_lt_of_lt_mul_right idx.2⟩)

def isBadLetter (N D : ℕ) (x : Fin (N * D) × Bool) : Prop :=
  (x.2 = true ∧ x.1.1 % D + 1 < D) ∨ (x.2 = false ∧ 0 < x.1.1 % D)

instance (N D : ℕ) (x : Fin (N * D) × Bool) : Decidable (isBadLetter N D x) :=
  inferInstanceAs (Decidable ((x.2 = true ∧ x.1.1 % D + 1 < D) ∨ (x.2 = false ∧ 0 < x.1.1 % D)))

def flipLetter (N D : ℕ) (x : Fin (N * D) × Bool) : Fin (N * D) × Bool :=
  if h1 : x.2 = true ∧ x.1.1 % D + 1 < D then
    (⟨x.1.1 + 1, by
      have hdiv := Nat.div_add_mod x.1.1 D
      have hlt : x.1.1 / D < N := div_lt_of_lt_mul_right x.1.2
      nlinarith⟩, false)
  else if h2 : x.2 = false ∧ 0 < x.1.1 % D then
    (⟨x.1.1 - 1, by omega⟩, true)
  else x

lemma flipLetter_invol (N D : ℕ) (hD : 0 < D) (x : Fin (N * D) × Bool) :
    flipLetter N D (flipLetter N D x) = x := by
  unfold flipLetter
  by_cases h1 : x.2 = true ∧ x.1.1 % D + 1 < D
  · rw [dif_pos h1]
    have hnot1 : ¬ (false = true ∧ (x.1.1 + 1) % D + 1 < D) := by simp
    have hmod : (x.1.1 + 1) % D = x.1.1 % D + 1 := by
      have hdiv := Nat.div_add_mod x.1.1 D
      have hrew : x.1.1 + 1 = D * (x.1.1 / D) + (x.1.1 % D + 1) := by omega
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt h1.2]
    have h2 : false = false ∧ 0 < (x.1.1 + 1) % D := ⟨rfl, by omega⟩
    rw [dif_neg hnot1, dif_pos h2]
    apply Prod.ext
    · apply Fin.ext; dsimp
    · exact h1.1.symm
  · rw [dif_neg h1]
    by_cases h2 : x.2 = false ∧ 0 < x.1.1 % D
    · rw [dif_pos h2]
      have hlt : x.1.1 % D < D := Nat.mod_lt _ hD
      have hmod : (x.1.1 - 1) % D = x.1.1 % D - 1 := by
        have hdiv := Nat.div_add_mod x.1.1 D
        have hrew : x.1.1 - 1 = D * (x.1.1 / D) + (x.1.1 % D - 1) := by omega
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have h1' : true = true ∧ (x.1.1 - 1) % D + 1 < D := ⟨rfl, by omega⟩
      rw [dif_pos h1']
      apply Prod.ext
      · apply Fin.ext; dsimp
        have hdiv := Nat.div_add_mod x.1.1 D; omega
      · exact h2.1.symm
    · rw [dif_neg h2, dif_neg h1, dif_neg h2]

lemma flipLetter_bad_iff (N D : ℕ) (hD : 0 < D) (x : Fin (N * D) × Bool) :
    isBadLetter N D (flipLetter N D x) ↔ isBadLetter N D x := by
  constructor
  · intro h
    by_contra hnb
    have : flipLetter N D x = x := by
      unfold flipLetter
      have h1 : ¬ (x.2 = true ∧ x.1.1 % D + 1 < D) := fun hc => hnb (Or.inl hc)
      have h2 : ¬ (x.2 = false ∧ 0 < x.1.1 % D) := fun hc => hnb (Or.inr hc)
      rw [dif_neg h1, dif_neg h2]
    rw [this] at h; exact hnb h
  · intro hb
    unfold flipLetter
    rcases hb with h1 | h2
    · rw [dif_pos h1]
      right; refine ⟨rfl, ?_⟩
      have hdiv := Nat.div_add_mod x.1.1 D
      have hrew : x.1.1 + 1 = D * (x.1.1 / D) + (x.1.1 % D + 1) := by omega
      have hmod : (x.1.1 + 1) % D = x.1.1 % D + 1 := by
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt h1.2]
      dsimp; omega
    · have h1 : ¬ (x.2 = true ∧ x.1.1 % D + 1 < D) := by rw [h2.1]; simp
      rw [dif_neg h1, dif_pos h2]
      left; refine ⟨rfl, ?_⟩
      have hlt : x.1.1 % D < D := Nat.mod_lt _ hD
      have hmod : (x.1.1 - 1) % D = x.1.1 % D - 1 := by
        have hdiv := Nat.div_add_mod x.1.1 D
        have hrew : x.1.1 - 1 = D * (x.1.1 / D) + (x.1.1 % D - 1) := by omega
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      dsimp; omega

lemma flipLetter_ne_of_bad (N D : ℕ) {x : Fin (N * D) × Bool} (hb : isBadLetter N D x) :
    flipLetter N D x ≠ x := by
  intro heq
  have h2 := congrArg Prod.snd heq
  unfold flipLetter at h2
  rcases hb with h1 | h2'
  · rw [dif_pos h1] at h2; simp [h1.1] at h2
  · have h1 : ¬ (x.2 = true ∧ x.1.1 % D + 1 < D) := by rw [h2'.1]; simp
    rw [dif_neg h1, dif_pos h2'] at h2; simp [h2'.1] at h2

/-- Key order invariance of flipLetter:
    1. superGt (flipLetter x) y ↔ superGt x y for ALL y!
    2. superGt y (flipLetter x) ↔ superGt y x whenever y is NOT bad! -/
lemma superGt_flip_left (N D : ℕ) (x y : Fin (N * D) × Bool) :
    superGt (flipLetter N D x) y ↔ superGt x y := by
  unfold flipLetter superGt
  split_ifs with h1 h2
  · simp only [Bool.false_eq_true, and_false, or_false, Fin.lt_def, Fin.ext_iff, h1.1, and_true]
    omega
  · simp only [Bool.false_eq_true, and_false, or_false, Fin.lt_def, Fin.ext_iff, h2.1, and_true]
    have hpos : 0 < x.1.1 := by
      have := Nat.div_add_mod x.1.1 D; omega
    omega
  · rfl

lemma superGt_flip_right (N D : ℕ) (hD : 0 < D) (x y : Fin (N * D) × Bool) (hy : ¬ isBadLetter N D y) :
    superGt y (flipLetter N D x) ↔ superGt y x := by
  unfold flipLetter superGt
  have hy_cases : (y.2 = false ∧ y.1.1 % D = 0) ∨ (y.2 = true ∧ y.1.1 % D + 1 = D) := by
    cases hb : y.2
    · left; refine ⟨rfl, ?_⟩
      by_contra hne; exact hy (Or.inr ⟨hb, Nat.pos_of_ne_zero hne⟩)
    · right; refine ⟨rfl, ?_⟩
      have hlt : y.1.1 % D < D := Nat.mod_lt _ hD
      by_contra hne; exact hy (Or.inl ⟨hb, by omega⟩)
  split_ifs with h1 h2
  · simp only [Fin.lt_def, Fin.ext_iff]
    rcases hy_cases with ⟨hy2, hym⟩ | ⟨hy2, hym⟩
    · simp only [hy2, Bool.false_eq_true, and_false, or_false]
      have hne : y.1.1 ≠ x.1.1 + 1 := by
        intro heq
        have hdiv := Nat.div_add_mod x.1.1 D
        have hrew : x.1.1 + 1 = D * (x.1.1 / D) + (x.1.1 % D + 1) := by omega
        have hmod : (x.1.1 + 1) % D = x.1.1 % D + 1 := by
          rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt h1.2]
        rw [heq, hmod] at hym; omega
      omega
    · simp only [hy2, and_true]
      have hne : y.1.1 ≠ x.1.1 := by
        intro heq; rw [heq] at hym; omega
      omega
  · simp only [Fin.lt_def, Fin.ext_iff]
    have hpos : 0 < x.1.1 := by have := Nat.div_add_mod x.1.1 D; omega
    rcases hy_cases with ⟨hy2, hym⟩ | ⟨hy2, hym⟩
    · simp only [hy2, Bool.false_eq_true, and_false, or_false]
      have hne : y.1.1 ≠ x.1.1 := by intro heq; rw [heq] at hym; omega
      omega
    · simp only [hy2, and_true]
      have hne : y.1.1 ≠ x.1.1 - 1 := by
        intro heq
        have hlt : x.1.1 % D < D := Nat.mod_lt _ hD
        have hmod : (x.1.1 - 1) % D = x.1.1 % D - 1 := by
          have hdiv := Nat.div_add_mod x.1.1 D
          have hrew : x.1.1 - 1 = D * (x.1.1 / D) + (x.1.1 % D - 1) := by omega
          rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [heq, hmod] at hym; omega
      omega
  · rfl

open Classical in
/-- Specializing superHHL at x_{a, m} = q^m * y_a cancels all bad letters,
    leaving only ((a, 0), false) and ((a, D-1), true)! -/
theorem specHom_superHHL (μ : YoungDiagram) (weight : μ.cells → K) (N D : ℕ) (hD : 0 < D) :
    specHom N D hD (superHHL μ weight (N * D)) =
      ∑ f ∈ Finset.univ.filter (fun f : μ.cells → Fin (N * D) × Bool =>
          ∀ u : μ.cells, ¬ isBadLetter N D (f u)),
        MvPolynomial.C
          ((-q) ^ (Finset.univ.filter (fun u : μ.cells => (f u).2 = true)).card *
            q ^ (Finset.univ.filter (fun p : μ.cells × μ.cells => SuperInversion f p)).card *
            ∏ u ∈ Finset.univ.filter (fun u : μ.cells => SuperDescent f u),
              weight u * (q ^ (μ.rowLen u.1.1 - u.1.2 - 1))⁻¹) *
          ∏ u : μ.cells,
            (MvPolynomial.C (q ^ ((f u).1.1 % D)) *
              MvPolynomial.X ⟨(f u).1.1 / D, div_lt_of_lt_mul_right (f u).1.2⟩) := by
  unfold superHHL
  rw [map_sum]
  let term : (μ.cells → Fin (N * D) × Bool) → MvPolynomial (Fin N) K := fun f =>
    MvPolynomial.C
      ((-q) ^ (Finset.univ.filter (fun u : μ.cells => (f u).2 = true)).card *
        q ^ (Finset.univ.filter (fun p : μ.cells × μ.cells => SuperInversion f p)).card *
        ∏ u ∈ Finset.univ.filter (fun u : μ.cells => SuperDescent f u),
          weight u * (q ^ (μ.rowLen u.1.1 - u.1.2 - 1))⁻¹) *
      ∏ u : μ.cells,
        (MvPolynomial.C (q ^ ((f u).1.1 % D)) *
          MvPolynomial.X ⟨(f u).1.1 / D, div_lt_of_lt_mul_right (f u).1.2⟩)
  have hmap : ∀ f, specHom N D hD
      (MvPolynomial.C
        ((-q) ^ (Finset.univ.filter (fun u : μ.cells => (f u).2 = true)).card *
          q ^ (Finset.univ.filter (fun p : μ.cells × μ.cells => SuperInversion f p)).card *
          ∏ u ∈ Finset.univ.filter (fun u : μ.cells => SuperDescent f u),
            weight u * (q ^ (μ.rowLen u.1.1 - u.1.2 - 1))⁻¹) *
        ∏ u : μ.cells, MvPolynomial.X (f u).1) = term f := by
    intro f
    simp only [term, map_mul, map_prod, specHom, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
  simp only [hmap]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun f : μ.cells → Fin (N * D) × Bool => ∀ u : μ.cells, ¬ isBadLetter N D (f u))]
  suffices hbad : ∑ f ∈ Finset.univ.filter (fun f : μ.cells → Fin (N * D) × Bool =>
      ¬ ∀ u : μ.cells, ¬ isBadLetter N D (f u)), term f = 0 by
    rw [hbad, add_zero]
  -- Define sign-reversing involution on bad fillings!
  let badSet := Finset.univ.filter (fun f : μ.cells → Fin (N * D) × Bool =>
      ¬ ∀ u : μ.cells, ¬ isBadLetter N D (f u))
  let badCells : (μ.cells → Fin (N * D) × Bool) → Finset μ.cells :=
    fun f => Finset.univ.filter (fun u => isBadLetter N D (f u))
  have hbad_ne : ∀ f ∈ badSet, (badCells f).Nonempty := by
    intro f hf
    simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
      Classical.not_not] at hf
    rcases hf with ⟨u, hu⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  let firstBad : ∀ f, (badCells f).Nonempty → μ.cells := fun f hne =>
    Classical.choose (Finset.exists_min_image (badCells f) (readKey μ) hne)
  have hfirst_spec : ∀ f (hne : (badCells f).Nonempty),
      firstBad f hne ∈ badCells f ∧
      ∀ v ∈ badCells f, readKey μ (firstBad f hne) ≤ readKey μ v := fun f hne =>
    Classical.choose_spec (Finset.exists_min_image (badCells f) (readKey μ) hne)
  let g : ∀ f ∈ badSet, μ.cells → Fin (N * D) × Bool := fun f hf =>
    let u0 := firstBad f (hbad_ne f hf)
    Function.update f u0 (flipLetter N D (f u0))
  have hg_badCells : ∀ f (hf : f ∈ badSet), badCells (g f hf) = badCells f := by
    intro f hf
    ext v
    simp only [badCells, Finset.mem_filter, Finset.mem_univ, true_and, g]
    by_cases hv : v = firstBad f (hbad_ne f hf)
    · subst hv; rw [Function.update_self, flipLetter_bad_iff N D hD]
    · rw [Function.update_of_ne hv]
  have hg_mem : ∀ f (hf : f ∈ badSet), g f hf ∈ badSet := by
    intro f hf
    have hne : (badCells (g f hf)).Nonempty := by rw [hg_badCells f hf]; exact hbad_ne f hf
    rcases hne with ⟨u, hu⟩
    simp only [badCells, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, Classical.not_not]
    exact ⟨u, hu⟩
  have hg_first : ∀ f (hf : f ∈ badSet),
      firstBad (g f hf) (hbad_ne (g f hf) (hg_mem f hf)) = firstBad f (hbad_ne f hf) := by
    intro f hf
    set u1 := firstBad (g f hf) (hbad_ne (g f hf) (hg_mem f hf))
    set u0 := firstBad f (hbad_ne f hf)
    have h1 := hfirst_spec (g f hf) (hbad_ne (g f hf) (hg_mem f hf))
    have h0 := hfirst_spec f (hbad_ne f hf)
    rw [hg_badCells f hf] at h1
    apply readKey_inj μ
    exact le_antisymm (h1.2 u0 h0.1) (h0.2 u1 h1.1)
  apply Finset.sum_involution g
  · -- term f + term (g f hf) = 0
    intro f hf
    set u0 := firstBad f (hbad_ne f hf)
    set f' := g f hf
    have hu0_bad : isBadLetter N D (f u0) :=
      (Finset.mem_filter.mp (hfirst_spec f (hbad_ne f hf)).1).2
    have hbefore_good : ∀ v : μ.cells, readKey μ v < readKey μ u0 → ¬ isBadLetter N D (f v) := by
      intro v hlt hbadv
      have hle : readKey μ u0 ≤ readKey μ v :=
        (hfirst_spec f (hbad_ne f hf)).2 v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hbadv⟩)
      omega
    -- Same superGt for all ordered pairs (u, w) with readKey u < readKey w!
    have hgt_eq : ∀ u w : μ.cells, readKey μ u < readKey μ w →
        (superGt (f' u) (f' w) ↔ superGt (f u) (f w)) := by
      intro u w hlt
      by_cases hu : u = u0
      · subst hu
        have hw : w ≠ u0 := fun h => by rw [h] at hlt; omega
        have hf'u : f' u0 = flipLetter N D (f u0) := by
          change Function.update f u0 (flipLetter N D (f u0)) u0 = _
          exact Function.update_self _ _ _
        have hf'w : f' w = f w := by
          change Function.update f u0 (flipLetter N D (f u0)) w = _
          exact Function.update_of_ne hw _ _
        rw [hf'u, hf'w]
        exact superGt_flip_left N D (f u0) (f w)
      · by_cases hw : w = u0
        · subst hw
          have hf'u : f' u = f u := by
            change Function.update f u0 (flipLetter N D (f u0)) u = _
            exact Function.update_of_ne hu _ _
          have hf'w : f' u0 = flipLetter N D (f u0) := by
            change Function.update f u0 (flipLetter N D (f u0)) u0 = _
            exact Function.update_self _ _ _
          rw [hf'u, hf'w]
          exact superGt_flip_right N D hD (f u0) (f u) (hbefore_good u hlt)
        · have hf'u : f' u = f u := by
            change Function.update f u0 (flipLetter N D (f u0)) u = _
            exact Function.update_of_ne hu _ _
          have hf'w : f' w = f w := by
            change Function.update f u0 (flipLetter N D (f u0)) w = _
            exact Function.update_of_ne hw _ _
          rw [hf'u, hf'w]
    have hinv_eq : Finset.univ.filter (fun p : μ.cells × μ.cells => SuperInversion f' p) =
        Finset.univ.filter (fun p : μ.cells × μ.cells => SuperInversion f p) := by
      apply Finset.filter_congr
      rintro ⟨u, w⟩ _
      exact and_congr_right fun hgeom => hgt_eq u w (readKey_lt_of_inv μ hgeom)
    have hdesc_eq : Finset.univ.filter (fun u : μ.cells => SuperDescent f' u) =
        Finset.univ.filter (fun u : μ.cells => SuperDescent f u) := by
      apply Finset.filter_congr
      intro u _
      exact exists_congr fun w => and_congr_right fun h1 => and_congr_right fun h2 =>
        hgt_eq u w (readKey_lt_of_desc μ h1 h2)
    -- Compare the product of odd-weight * specialized monomial!
    have hprod_neg :
        MvPolynomial.C ((-q) ^ (Finset.univ.filter (fun u : μ.cells => (f' u).2 = true)).card) *
          (∏ u : μ.cells,
            MvPolynomial.C (q ^ ((f' u).1.1 % D)) *
              (MvPolynomial.X (⟨(f' u).1.1 / D, div_lt_of_lt_mul_right (f' u).1.2⟩ : Fin N) : MvPolynomial (Fin N) K)) =
        -(MvPolynomial.C ((-q) ^ (Finset.univ.filter (fun u : μ.cells => (f u).2 = true)).card) *
          (∏ u : μ.cells,
            MvPolynomial.C (q ^ ((f u).1.1 % D)) *
              (MvPolynomial.X (⟨(f u).1.1 / D, div_lt_of_lt_mul_right (f u).1.2⟩ : Fin N) : MvPolynomial (Fin N) K))) := by
      have hodd_prod : ∀ h : μ.cells → Fin (N * D) × Bool,
          (MvPolynomial.C ((-q) ^ (Finset.univ.filter (fun u : μ.cells => (h u).2 = true)).card) : MvPolynomial (Fin N) K) =
          ∏ u : μ.cells, (MvPolynomial.C (if (h u).2 = true then -q else 1) : MvPolynomial (Fin N) K) := by
        intro h
        rw [← map_prod, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      rw [hodd_prod f', hodd_prod f, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u0),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ u0)]
      have hrest : ∏ u ∈ Finset.univ.erase u0,
            (MvPolynomial.C (if (f' u).2 = true then -q else 1) *
              (MvPolynomial.C (q ^ ((f' u).1.1 % D)) *
                (MvPolynomial.X (⟨(f' u).1.1 / D, div_lt_of_lt_mul_right (f' u).1.2⟩ : Fin N) : MvPolynomial (Fin N) K))) =
          ∏ u ∈ Finset.univ.erase u0,
            (MvPolynomial.C (if (f u).2 = true then -q else 1) *
              (MvPolynomial.C (q ^ ((f u).1.1 % D)) *
                (MvPolynomial.X (⟨(f u).1.1 / D, div_lt_of_lt_mul_right (f u).1.2⟩ : Fin N) : MvPolynomial (Fin N) K))) := by
        apply Finset.prod_congr rfl
        intro u hu
        have hne : u ≠ u0 := Finset.ne_of_mem_erase hu
        have hf'u : f' u = f u := by
          change Function.update f u0 (flipLetter N D (f u0)) u = f u
          exact Function.update_of_ne hne _ _
        rw [hf'u]
      rw [hrest]
      set Rprod := ∏ u ∈ Finset.univ.erase u0,
        (MvPolynomial.C (if (f u).2 = true then -q else 1) *
          (MvPolynomial.C (q ^ ((f u).1.1 % D)) *
            (MvPolynomial.X (⟨(f u).1.1 / D, div_lt_of_lt_mul_right (f u).1.2⟩ : Fin N) : MvPolynomial (Fin N) K)))
      have hu0_neg :
          MvPolynomial.C (if (f' u0).2 = true then -q else 1) *
            (MvPolynomial.C (q ^ ((f' u0).1.1 % D)) *
              (MvPolynomial.X (⟨(f' u0).1.1 / D, div_lt_of_lt_mul_right (f' u0).1.2⟩ : Fin N) : MvPolynomial (Fin N) K)) =
          -(MvPolynomial.C (if (f u0).2 = true then -q else 1) *
            (MvPolynomial.C (q ^ ((f u0).1.1 % D)) *
              (MvPolynomial.X (⟨(f u0).1.1 / D, div_lt_of_lt_mul_right (f u0).1.2⟩ : Fin N) : MvPolynomial (Fin N) K))) := by
        have hf'u0 : f' u0 = flipLetter N D (f u0) := by
          change Function.update f u0 (flipLetter N D (f u0)) u0 = _
          exact Function.update_self _ _ _
        rw [hf'u0]
        unfold flipLetter
        rcases hu0_bad with h1 | h2
        · rw [dif_pos h1]
          have hdiv : ((f u0).1.1 + 1) / D = (f u0).1.1 / D := by
            have hd := Nat.div_add_mod (f u0).1.1 D
            have hrew : (f u0).1.1 + 1 = D * ((f u0).1.1 / D) + ((f u0).1.1 % D + 1) := by omega
            rw [hrew, Nat.mul_add_div hD, Nat.div_eq_of_lt h1.2, add_zero]
          have hmod : ((f u0).1.1 + 1) % D = (f u0).1.1 % D + 1 := by
            have hd := Nat.div_add_mod (f u0).1.1 D
            have hrew : (f u0).1.1 + 1 = D * ((f u0).1.1 / D) + ((f u0).1.1 % D + 1) := by omega
            rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt h1.2]
          have hfin : (⟨((f u0).1.1 + 1) / D, by
              have := Nat.div_add_mod (f u0).1.1 D
              have hlt : (f u0).1.1 / D < N := div_lt_of_lt_mul_right (f u0).1.2
              omega⟩ : Fin N) =
              ⟨(f u0).1.1 / D, div_lt_of_lt_mul_right (f u0).1.2⟩ :=
            Fin.ext hdiv
          simp only [Bool.false_eq_true, ite_false, h1.1, ite_true, hmod, hfin, map_one, one_mul,
            pow_succ, ← mul_assoc, map_mul, map_neg]
          ring
        · have hnot1 : ¬ ((f u0).2 = true ∧ (f u0).1.1 % D + 1 < D) := by rw [h2.1]; simp
          rw [dif_neg hnot1, dif_pos h2]
          have hlt : (f u0).1.1 % D < D := Nat.mod_lt _ hD
          have h2pos : 0 < (f u0).1.1 % D := h2.2
          have hdiv : ((f u0).1.1 - 1) / D = (f u0).1.1 / D := by
            have hd := Nat.div_add_mod (f u0).1.1 D
            have hrew : (f u0).1.1 - 1 = D * ((f u0).1.1 / D) + ((f u0).1.1 % D - 1) := by omega
            have hlt1 : (f u0).1.1 % D - 1 < D := by omega
            rw [hrew, Nat.mul_add_div hD, Nat.div_eq_of_lt hlt1, add_zero]
          have hmod : ((f u0).1.1 - 1) % D = (f u0).1.1 % D - 1 := by
            have hd := Nat.div_add_mod (f u0).1.1 D
            have hrew : (f u0).1.1 - 1 = D * ((f u0).1.1 / D) + ((f u0).1.1 % D - 1) := by omega
            have hlt1 : (f u0).1.1 % D - 1 < D := by omega
            rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1]
          have hfin : (⟨((f u0).1.1 - 1) / D, by
              rw [hdiv]; exact div_lt_of_lt_mul_right (f u0).1.2⟩ : Fin N) =
              ⟨(f u0).1.1 / D, div_lt_of_lt_mul_right (f u0).1.2⟩ :=
            Fin.ext hdiv
          have hpow : (f u0).1.1 % D = ((f u0).1.1 % D - 1) + 1 := by omega
          simp only [ite_true, h2.1, Bool.false_eq_true, ite_false, hmod, hfin, map_one, one_mul,
            ← mul_assoc, ← map_mul]
          conv_rhs => rw [hpow, pow_succ]
          rw [show -q * q ^ ((f u0).1.1 % D - 1) = -(q ^ ((f u0).1.1 % D - 1) * q) by ring, map_neg]
          ring
      rw [hu0_neg]; ring
    -- Put hinv_eq, hdesc_eq, hprod_neg together!
    dsimp only [term]
    rw [hinv_eq, hdesc_eq]
    simp only [map_mul]
    set Pinv := MvPolynomial.C (q ^ (Finset.univ.filter (fun p : μ.cells × μ.cells => SuperInversion f p)).card)
    set Pdesc := MvPolynomial.C (∏ u ∈ Finset.univ.filter (fun u : μ.cells => SuperDescent f u),
      weight u * (q ^ (μ.rowLen u.1.1 - u.1.2 - 1))⁻¹)
    set Podd : MvPolynomial (Fin N) K := MvPolynomial.C ((-q) ^ (Finset.univ.filter (fun u : μ.cells => (f u).2 = true)).card)
    set Podd' : MvPolynomial (Fin N) K := MvPolynomial.C ((-q) ^ (Finset.univ.filter (fun u : μ.cells => (f' u).2 = true)).card)
    set Pmon : MvPolynomial (Fin N) K := ∏ u : μ.cells,
      MvPolynomial.C (q ^ ((f u).1.1 % D)) * MvPolynomial.X ⟨(f u).1.1 / D, div_lt_of_lt_mul_right (f u).1.2⟩
    set Pmon' : MvPolynomial (Fin N) K := ∏ u : μ.cells,
      MvPolynomial.C (q ^ ((f' u).1.1 % D)) * MvPolynomial.X ⟨(f' u).1.1 / D, div_lt_of_lt_mul_right (f' u).1.2⟩
    have hpn : Podd' * Pmon' = -(Podd * Pmon) := hprod_neg
    calc Podd * Pinv * Pdesc * Pmon + Podd' * Pinv * Pdesc * Pmon'
        = (Pinv * Pdesc) * (Podd * Pmon + Podd' * Pmon') := by ring
      _ = 0 := by rw [hpn, add_neg_cancel, mul_zero]
  · -- g f hf ≠ f
    intro f hf _
    intro heq
    set u0 := firstBad f (hbad_ne f hf)
    have hval := congrFun heq u0
    dsimp only [g] at hval
    change Function.update f u0 (flipLetter N D (f u0)) u0 = f u0 at hval
    rw [Function.update_self] at hval
    exact flipLetter_ne_of_bad N D (Finset.mem_filter.mp (hfirst_spec f (hbad_ne f hf)).1).2 hval
  · -- g (g f hf) _ = f
    intro f hf
    dsimp only [g]
    rw [hg_first f hf]
    funext v
    by_cases hv : v = firstBad f (hbad_ne f hf)
    · subst hv; simp [flipLetter_invol N D hD]
    · simp [Function.update_of_ne hv]
  · exact hg_mem

/-! ### Section 5b: X_0^D divisibility and thetaX specialization -/

/-- A polynomial P ∈ (Fin N → K) has integral numerator after multiplying by algebraMap G. -/
def IsIntegralPart {N : ℕ} (G : MvPolynomial ℕ ℚ) (P : MvPolynomial (Fin N) K) : Prop :=
  ∃ Q : MvPolynomial (Fin N) (MvPolynomial ℕ ℚ),
    MvPolynomial.C (algebraMap (MvPolynomial ℕ ℚ) K G) * P =
      MvPolynomial.map (algebraMap (MvPolynomial ℕ ℚ) K) Q

/-- A polynomial P is divisible by q^D after clearing denominators by G. -/
def IsDvdByQPow {N : ℕ} (G : MvPolynomial ℕ ℚ) (D : ℕ) (P : MvPolynomial (Fin N) K) : Prop :=
  ∃ Q : MvPolynomial (Fin N) (MvPolynomial ℕ ℚ),
    MvPolynomial.C (algebraMap (MvPolynomial ℕ ℚ) K G) * P =
      MvPolynomial.C (q ^ D) * MvPolynomial.map (algebraMap (MvPolynomial ℕ ℚ) K) Q

lemma isIntegralPart_C_q_pow {N : ℕ} (k : ℕ) :
    IsIntegralPart (N := N) 1 (MvPolynomial.C (q ^ k)) :=
  ⟨MvPolynomial.C (MvPolynomial.X 0 ^ k), by simp [q, var]⟩

lemma isIntegralPart_X {N : ℕ} (a : Fin N) :
    IsIntegralPart (N := N) 1 (MvPolynomial.X a) :=
  ⟨MvPolynomial.X a, by simp⟩

lemma isIntegralPart_add {N : ℕ} {G : MvPolynomial ℕ ℚ} {P1 P2 : MvPolynomial (Fin N) K}
    (h1 : IsIntegralPart G P1) (h2 : IsIntegralPart G P2) :
    IsIntegralPart G (P1 + P2) := by
  rcases h1 with ⟨Q1, hQ1⟩; rcases h2 with ⟨Q2, hQ2⟩
  exact ⟨Q1 + Q2, by rw [mul_add, hQ1, hQ2, map_add]⟩

lemma isIntegralPart_mul {N : ℕ} {G1 G2 : MvPolynomial ℕ ℚ} {P1 P2 : MvPolynomial (Fin N) K}
    (h1 : IsIntegralPart G1 P1) (h2 : IsIntegralPart G2 P2) :
    IsIntegralPart (G1 * G2) (P1 * P2) := by
  rcases h1 with ⟨Q1, hQ1⟩; rcases h2 with ⟨Q2, hQ2⟩
  refine ⟨Q1 * Q2, ?_⟩
  rw [map_mul, map_mul, map_mul]
  calc MvPolynomial.C (algebraMap _ K G1) * MvPolynomial.C (algebraMap _ K G2) * (P1 * P2)
      = (MvPolynomial.C (algebraMap _ K G1) * P1) * (MvPolynomial.C (algebraMap _ K G2) * P2) := by ring
    _ = _ := by rw [hQ1, hQ2]

lemma isIntegralPart_mul_denom {N : ℕ} {G H : MvPolynomial ℕ ℚ} {P : MvPolynomial (Fin N) K}
    (h : IsIntegralPart G P) : IsIntegralPart (H * G) P := by
  rcases h with ⟨Q, hQ⟩
  refine ⟨MvPolynomial.C H * Q, ?_⟩
  rw [map_mul, map_mul, map_mul, MvPolynomial.map_C, mul_assoc, hQ]

lemma isDvdByQPow_add {N : ℕ} {G : MvPolynomial ℕ ℚ} {D : ℕ} {P1 P2 : MvPolynomial (Fin N) K}
    (h1 : IsDvdByQPow G D P1) (h2 : IsDvdByQPow G D P2) :
    IsDvdByQPow G D (P1 + P2) := by
  rcases h1 with ⟨Q1, hQ1⟩; rcases h2 with ⟨Q2, hQ2⟩
  exact ⟨Q1 + Q2, by rw [mul_add, hQ1, hQ2, map_add, mul_add]⟩

lemma isDvdByQPow_sub {N : ℕ} {G : MvPolynomial ℕ ℚ} {D : ℕ} {P1 P2 : MvPolynomial (Fin N) K}
    (h1 : IsDvdByQPow G D P1) (h2 : IsDvdByQPow G D P2) :
    IsDvdByQPow G D (P1 - P2) := by
  rcases h1 with ⟨Q1, hQ1⟩; rcases h2 with ⟨Q2, hQ2⟩
  exact ⟨Q1 - Q2, by rw [mul_sub, hQ1, hQ2, map_sub, mul_sub]⟩

lemma isDvdByQPow_mul_left {N : ℕ} {G1 G2 : MvPolynomial ℕ ℚ} {D : ℕ} {P1 P2 : MvPolynomial (Fin N) K}
    (h1 : IsIntegralPart G1 P1) (h2 : IsDvdByQPow G2 D P2) :
    IsDvdByQPow (G1 * G2) D (P1 * P2) := by
  rcases h1 with ⟨Q1, hQ1⟩; rcases h2 with ⟨Q2, hQ2⟩
  refine ⟨Q1 * Q2, ?_⟩
  rw [map_mul, map_mul, map_mul]
  calc MvPolynomial.C (algebraMap _ K G1) * MvPolynomial.C (algebraMap _ K G2) * (P1 * P2)
      = (MvPolynomial.C (algebraMap _ K G1) * P1) * (MvPolynomial.C (algebraMap _ K G2) * P2) := by ring
    _ = MvPolynomial.map (algebraMap _ K) Q1 * (MvPolynomial.C (q ^ D) * MvPolynomial.map (algebraMap _ K) Q2) := by
        rw [hQ1, hQ2]
    _ = _ := by ring

lemma isDvdByQPow_mul_denom {N : ℕ} {G H : MvPolynomial ℕ ℚ} {D : ℕ} {P : MvPolynomial (Fin N) K}
    (h : IsDvdByQPow G D P) : IsDvdByQPow (H * G) D P := by
  rcases h with ⟨Q, hQ⟩
  refine ⟨MvPolynomial.C H * Q, ?_⟩
  rw [map_mul, map_mul, map_mul, MvPolynomial.map_C, mul_assoc, hQ]; ring

lemma isDvdByQPow_sum {ι : Type*} {s : Finset ι} {N : ℕ} {G : MvPolynomial ℕ ℚ} {D : ℕ}
    {f : ι → MvPolynomial (Fin N) K} (hf : ∀ i ∈ s, IsDvdByQPow G D (f i)) :
    IsDvdByQPow G D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isDvdByQPow_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma exists_integral_denom_K (x : K) :
    ∃ G : MvPolynomial ℕ ℚ, G ≠ 0 ∧ ∃ N : MvPolynomial ℕ ℚ,
      algebraMap (MvPolynomial ℕ ℚ) K G * x = algebraMap (MvPolynomial ℕ ℚ) K N := by
  obtain ⟨num, den, hden, hx⟩ := IsFractionRing.div_surjective (A := MvPolynomial ℕ ℚ) x
  have hne : den ≠ 0 := nonZeroDivisors.ne_zero hden
  refine ⟨den, hne, num, ?_⟩
  rw [← hx]
  have hmap : algebraMap (MvPolynomial ℕ ℚ) K den ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial ℕ ℚ) K)).2 hne
  exact mul_div_cancel₀ _ hmap

/-- Core X_0^D vanishing lemma: if G ≠ 0 and G * P is divisible by q^D for all D ≥ 1, then P = 0! -/
theorem eq_zero_of_isDvdByQPow {N : ℕ} {G : MvPolynomial ℕ ℚ} (hG : G ≠ 0)
    {P : MvPolynomial (Fin N) K} (h : ∀ D : ℕ, 1 ≤ D → IsDvdByQPow G D P) :
    P = 0 := by
  ext m
  rw [MvPolynomial.coeff_zero]
  obtain ⟨Q1, hQ1⟩ := h 1 le_rfl
  let f : MvPolynomial ℕ ℚ := MvPolynomial.X 0 ^ 1 * Q1.coeff m
  have hf : algebraMap (MvPolynomial ℕ ℚ) K G * P.coeff m = algebraMap (MvPolynomial ℕ ℚ) K f := by
    have hc := congrArg (MvPolynomial.coeff m) hQ1
    simpa [f, q, var, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] using hc
  let D := f.totalDegree + 1
  obtain ⟨QD, hQD⟩ := h D (by omega)
  have hD_eq : algebraMap (MvPolynomial ℕ ℚ) K G * P.coeff m =
      algebraMap (MvPolynomial ℕ ℚ) K (MvPolynomial.X 0 ^ D * QD.coeff m) := by
    have hc := congrArg (MvPolynomial.coeff m) hQD
    simp only [q, var, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at hc
    rw [map_mul, map_pow]
    exact hc
  have hpoly : f = MvPolynomial.X 0 ^ D * QD.coeff m :=
    IsFractionRing.injective (MvPolynomial ℕ ℚ) K (hf.symm.trans hD_eq)
  have hQD0 : QD.coeff m = 0 := by
    by_contra hne
    have hsupp : (QD.coeff m).support.Nonempty := MvPolynomial.support_nonempty.mpr hne
    obtain ⟨s, hs⟩ := hsupp
    have hcoeff_ne : (MvPolynomial.X 0 ^ D * QD.coeff m).coeff (Finsupp.single 0 D + s) ≠ 0 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul, one_mul]
      exact MvPolynomial.mem_support_iff.mp hs
    rw [← hpoly] at hcoeff_ne
    have hmem : Finsupp.single 0 D + s ∈ f.support := MvPolynomial.mem_support_iff.mpr hcoeff_ne
    have hle : (Finsupp.single 0 D + s).sum (fun _ v => v) ≤ f.totalDegree :=
      Finset.le_sup (f := fun s : ℕ →₀ ℕ => s.sum fun _ e => e) hmem
    have hge : D ≤ (Finsupp.single 0 D + s).sum (fun _ v => v) := by
      let t : ℕ →₀ ℕ := Finsupp.single 0 D + s
      have h0 : D ≤ t 0 := by simp [t]
      have h0mem : (0 : ℕ) ∈ t.support := by
        rw [Finsupp.mem_support_iff]; omega
      exact h0.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0mem)
    omega
  rw [hQD0, mul_zero] at hpoly
  rw [hpoly, map_zero] at hf
  have hG_map : algebraMap (MvPolynomial ℕ ℚ) K G ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial ℕ ℚ) K)).2 hG
  exact (mul_eq_zero.mp hf).resolve_left hG_map

/-- Generating power series for one variable x: 1 + (q - 1) ∑_{k≥1} q^{k-1} x^k u^k. -/
noncomputable def geomPS {N : ℕ} (x : MvPolynomial (Fin N) K) : PowerSeries (MvPolynomial (Fin N) K) :=
  PowerSeries.mk fun k =>
    if k = 0 then 1 else MvPolynomial.C (q - 1) * MvPolynomial.C (q ^ (k - 1)) * x ^ k

private lemma geomPS_mul_lin {N : ℕ} (x : MvPolynomial (Fin N) K) :
    (1 - PowerSeries.C (MvPolynomial.C q * x) * PowerSeries.X) * geomPS x =
      1 - PowerSeries.C x * PowerSeries.X := by
  apply PowerSeries.ext
  intro k
  have hre : (1 - PowerSeries.C (MvPolynomial.C q * x) * PowerSeries.X) * geomPS x =
      geomPS x - PowerSeries.C (MvPolynomial.C q * x) * (geomPS x * PowerSeries.X) := by ring
  rw [hre]
  cases k with
  | zero => simp [geomPS]
  | succ k =>
    cases k with
    | zero =>
      rw [map_sub, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_one, PowerSeries.coeff_X]
      simp only [geomPS, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte,
        Nat.sub_self, pow_zero, map_one, mul_one, pow_one, map_sub, zero_add]
      ring
    | succ k =>
      rw [map_sub, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_one, PowerSeries.coeff_X]
      simp only [geomPS, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel, map_sub, map_one, pow_succ, map_mul,
        show k + 1 + 1 ≠ 1 by omega]
      ring

private lemma powerSeries_geom_prod_coeff {N : ℕ} (M : ℕ) (x : Fin M → MvPolynomial (Fin N) K) (m : ℕ) :
    PowerSeries.coeff m (∏ idx : Fin M, geomPS (x idx)) =
      if m = 0 then 1
      else MvPolynomial.C (q - 1) *
        ∑ w : Word m M,
          if ∀ i : Fin (m - 1), w ⟨i.1, by omega⟩ ≤ w ⟨i.1 + 1, by omega⟩ then
            MvPolynomial.C (∏ i : Fin (m - 1),
              if w ⟨i.1, by omega⟩ = w ⟨i.1 + 1, by omega⟩ then q else q - 1) *
              ∏ i : Fin m, x (w i)
          else 0 := by
  induction M generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, Nat.succ_ne_zero, ↓reduceIte]
      rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m')]
      have hempty : IsEmpty (Word (m' + 1) 0) := ⟨fun w => Fin.elim0 (w 0)⟩
      simp
  | succ M ihM =>
    rw [Fin.prod_univ_castSucc, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
          PowerSeries.coeff a (∏ i : Fin M, geomPS (x i.castSucc)) * PowerSeries.coeff b (geomPS (x (Fin.last M))))]
    cases m with
    | zero => simp [geomPS]
    | succ m' =>
      set m := m' + 1
      rw [if_neg (Nat.succ_ne_zero m')]
      have hpart :
          (∑ w : Word m (M + 1),
            if ∀ i : Fin (m - 1), w ⟨i.1, by omega⟩ ≤ w ⟨i.1 + 1, by omega⟩ then
              MvPolynomial.C (∏ i : Fin (m - 1),
                if w ⟨i.1, by omega⟩ = w ⟨i.1 + 1, by omega⟩ then q else q - 1) *
                ∏ i : Fin m, x (w i)
            else 0) =
          ∑ j ∈ Finset.range (m + 1),
            ∑ w ∈ Finset.univ.filter (fun w : Word m (M + 1) =>
                (Finset.univ.filter (fun i : Fin m => w i ≠ Fin.last M)).card = j),
              if ∀ i : Fin (m - 1), w ⟨i.1, by omega⟩ ≤ w ⟨i.1 + 1, by omega⟩ then
                MvPolynomial.C (∏ i : Fin (m - 1),
                  if w ⟨i.1, by omega⟩ = w ⟨i.1 + 1, by omega⟩ then q else q - 1) *
                  ∏ i : Fin m, x (w i)
              else 0 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun w : Word m (M + 1) =>
            (Finset.univ.filter (fun i : Fin m => w i ≠ Fin.last M)).card)
            (fun w _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
              have := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun i : Fin m => w i ≠ Fin.last M)
              simpa using this)))]
      rw [hpart, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [ihM (fun a => x a.castSucc) j]
      simp only [geomPS, PowerSeries.coeff_mk]
      have hbi : ∀ (w : Word m (M + 1)),
          (∀ i : Fin (m - 1), w ⟨i.1, by omega⟩ ≤ w ⟨i.1 + 1, by omega⟩) →
          (Finset.univ.filter (fun i : Fin m => w i ≠ Fin.last M)).card = j →
          (∀ i : Fin m, i.1 < j → w i ≠ Fin.last M) ∧ (∀ i : Fin m, j ≤ i.1 → w i = Fin.last M) := by
        intro w hmono hcard
        have hmono' : Monotone w := by
          intro a b hab
          have aux : ∀ d : ℕ, ∀ (a b : Fin m), b.1 = a.1 + d → w a ≤ w b := by
            intro d
            induction d with
            | zero => intro a b h; have : a = b := Fin.ext (by omega); subst this; exact le_rfl
            | succ d ihd =>
              intro a b h
              have ha1 : a.1 + d < m := by omega
              have h1 := ihd a ⟨a.1 + d, ha1⟩ rfl
              have h2 := hmono ⟨a.1 + d, by omega⟩
              have hb : (⟨a.1 + d + 1, by omega⟩ : Fin m) = b := Fin.ext (by dsimp; omega)
              rw [hb] at h2
              exact h1.trans h2
          exact aux (b.1 - a.1) a b (by omega)
        have hS : Finset.univ.filter (fun i : Fin m => w i ≠ Fin.last M) =
            Finset.univ.filter (fun i : Fin m => i.1 < j) := by
          by_contra hne
          have hdown : ∀ a b : Fin m, a ≤ b → w b ≠ Fin.last M → w a ≠ Fin.last M := by
            intro a b hab hnb ha
            apply hnb
            exact le_antisymm (Fin.le_last _) (ha ▸ hmono' hab)
          have hcard2 : (Finset.univ.filter (fun i : Fin m => i.1 < j)).card = j := by
            have hbij : (Finset.univ.filter (fun i : Fin m => i.1 < j)).card = (Finset.univ : Finset (Fin j)).card := by
              apply Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
              · intro _ _; exact Finset.mem_univ _
              · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
              · intro b _; exact ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, Fin.ext rfl⟩
            simpa using hbij
          have hnot_sub : ¬ (Finset.univ.filter (fun i : Fin m => w i ≠ Fin.last M) ⊆
              Finset.univ.filter (fun i : Fin m => i.1 < j)) := fun hsub =>
            hne (Finset.eq_of_subset_of_card_le hsub (by omega))
          rw [Finset.not_subset] at hnot_sub
          obtain ⟨b, hbS, hbT⟩ := hnot_sub
          have hnot_sub2 : ¬ (Finset.univ.filter (fun i : Fin m => i.1 < j) ⊆
              Finset.univ.filter (fun i : Fin m => w i ≠ Fin.last M)) := fun hsub =>
            hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          rw [Finset.not_subset] at hnot_sub2
          obtain ⟨a, haT, haS⟩ := hnot_sub2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, not_not] at hbS hbT haT haS
          exact hbS (hdown a b (show a.1 ≤ b.1 by omega) hbS |> fun h => absurd haS h)
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · have : i ∈ Finset.univ.filter (fun i : Fin m => w i ≠ Fin.last M) := by
            rw [hS]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          exact (Finset.mem_filter.mp this).2
        · by_contra hne'
          have : i ∈ Finset.univ.filter (fun i : Fin m => i.1 < j) := by
            rw [← hS]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩
          have := (Finset.mem_filter.mp this).2; omega
      let extW : Word j M → Word m (M + 1) := fun u i =>
        if h : i.1 < j then (u ⟨i.1, h⟩).castSucc else Fin.last M
      have hextW_inj : Function.Injective extW := by
        intro u1 u2 heq
        funext ⟨t, ht⟩
        have h := congrFun heq ⟨t, by omega⟩
        simp only [extW, dif_pos ht] at h
        exact Fin.castSucc_injective M h
      have hextW_card : ∀ u : Word j M,
          (Finset.univ.filter (fun i : Fin m => extW u i ≠ Fin.last M)).card = j := by
        intro u
        have hf : Finset.univ.filter (fun i : Fin m => extW u i ≠ Fin.last M) =
            Finset.univ.filter (fun i : Fin m => i.1 < j) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, extW]
          by_cases h : i.1 < j <;> simp [h, Fin.castSucc_ne_last]
        rw [hf]
        have hbij : (Finset.univ.filter (fun i : Fin m => i.1 < j)).card = (Finset.univ : Finset (Fin j)).card := by
          apply Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
          · intro b _; exact ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, Fin.ext rfl⟩
        simpa using hbij
      have hsum_eq :
          (∑ w ∈ Finset.univ.filter (fun w : Word m (M + 1) =>
              (Finset.univ.filter (fun i : Fin m => w i ≠ Fin.last M)).card = j),
            if ∀ i : Fin (m - 1), w ⟨i.1, by omega⟩ ≤ w ⟨i.1 + 1, by omega⟩ then
              MvPolynomial.C (∏ i : Fin (m - 1),
                if w ⟨i.1, by omega⟩ = w ⟨i.1 + 1, by omega⟩ then q else q - 1) *
                ∏ i : Fin m, x (w i)
            else 0) =
          ∑ u : Word j M,
            if ∀ i : Fin (j - 1), u ⟨i.1, by omega⟩ ≤ u ⟨i.1 + 1, by omega⟩ then
              MvPolynomial.C (∏ i : Fin (m - 1),
                if extW u ⟨i.1, by omega⟩ = extW u ⟨i.1 + 1, by omega⟩ then q else q - 1) *
                ∏ i : Fin m, x (extW u i)
            else 0 := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        symm
        apply Finset.sum_bij (fun u _ => extW u)
        · intro u hu
          have hmu := (Finset.mem_filter.mp hu).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hextW_card u⟩, ?_⟩
          intro ⟨i, hi⟩
          dsimp only [extW]
          by_cases h1 : i + 1 < j
          · rw [dif_pos (by omega : i < j), dif_pos h1]
            exact Fin.castSucc_le_castSucc_iff.mpr (hmu ⟨i, by omega⟩)
          · rw [dif_neg h1]; exact Fin.le_last _
        · intro u1 _ u2 _ h; exact hextW_inj h
        · intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hw1, hmw⟩
          have hcw := (Finset.mem_filter.mp hw1).2
          obtain ⟨hlt, hge⟩ := hbi w hmw hcw
          let u : Word j M := fun t =>
            (w ⟨t.1, by omega⟩).castPred (hlt ⟨t.1, by omega⟩ t.2)
          refine ⟨u, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            intro ⟨i, hi⟩
            have h := hmw ⟨i, by omega⟩
            dsimp only [u]
            rw [← Fin.castSucc_le_castSucc_iff, Fin.castSucc_castPred, Fin.castSucc_castPred]
            exact h
          · funext i
            dsimp only [extW, u]
            split_ifs with hi
            · exact Fin.castSucc_castPred _ _
            · exact (hge i (by omega)).symm
        · intro _ _; rfl
      rw [hsum_eq]
      have hprod_x : ∀ u : Word j M,
          (∏ i : Fin m, x (extW u i)) = (∏ i : Fin j, x (u i).castSucc) * x (Fin.last M) ^ (m - j) := by
        intro u
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => i.1 < j)]
        congr 1
        · apply Finset.prod_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
          · intro b _; exact ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, Fin.ext rfl⟩
          · intro i hi; simp [extW, (Finset.mem_filter.mp hi).2]
        · have hcard : (Finset.univ.filter (fun i : Fin m => ¬ i.1 < j)).card = m - j := by
            have hbij : (Finset.univ.filter (fun i : Fin m => ¬ i.1 < j)).card =
                (Finset.univ : Finset (Fin (m - j))).card := by
              apply Finset.card_bij (fun i hi => ⟨i.1 - j, by have := (Finset.mem_filter.mp hi).2; omega⟩)
              · intro _ _; exact Finset.mem_univ _
              · intro a ha b hb h
                have ha' := (Finset.mem_filter.mp ha).2
                have hb' := (Finset.mem_filter.mp hb).2
                have hv := congrArg Fin.val h; dsimp at hv
                exact Fin.ext (by omega)
              · intro b _
                exact ⟨⟨j + b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
                  Fin.ext (by dsimp; omega)⟩
            simpa using hbij
          rw [← hcard, ← Finset.prod_const]
          apply Finset.prod_congr rfl
          intro i hi
          simp [extW, (Finset.mem_filter.mp hi).2]
      by_cases hj0 : j = 0
      · subst hj0
        rw [if_pos rfl, if_neg (by omega : m - 0 ≠ 0), one_mul]
        have hu : (Finset.univ : Finset (Word 0 M)) = {Fin.elim0} := by
          ext u; simp [funext_iff]
        rw [hu, Finset.sum_singleton, if_pos (fun i => Fin.elim0 i), hprod_x]
        have hqprod : (∏ i : Fin (m - 1),
            if extW Fin.elim0 ⟨i.1, by omega⟩ = extW Fin.elim0 ⟨i.1 + 1, by omega⟩
            then q else q - 1) = q ^ (m - 1) := by
          have heq : ∀ i : Fin (m - 1),
              (if extW Fin.elim0 ⟨i.1, by omega⟩ = extW Fin.elim0 ⟨i.1 + 1, by omega⟩
               then q else q - 1) = q := by
            intro i; simp [extW]
          simp [heq]
        rw [hqprod, Nat.sub_zero]; ring
      · by_cases hjm' : j = m
        · subst hjm'
          rw [if_neg hj0, Nat.sub_self, if_pos rfl, mul_one]
          congr 1
          apply Finset.sum_congr rfl
          intro u _
          split_ifs with hmu
          · rw [hprod_x, Nat.sub_self, pow_zero, mul_one]
            congr 2
            apply Finset.prod_congr rfl
            intro ⟨i, hi⟩ _
            simp [extW, (by omega : i < m), (by omega : i + 1 < m), Fin.castSucc_inj]
          · rfl
        · rw [if_neg hj0, if_neg (by omega : m - j ≠ 0)]
          have hprod_q : ∀ u : Word j M,
              (∏ i : Fin (m - 1),
                if extW u ⟨i.1, by omega⟩ = extW u ⟨i.1 + 1, by omega⟩ then q else q - 1) =
              (∏ i : Fin (j - 1), if u ⟨i.1, by omega⟩ = u ⟨i.1 + 1, by omega⟩ then q else q - 1) *
                (q - 1) * q ^ (m - j - 1) := by
            intro u
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (m - 1) => i.1 < j - 1)]
            have hleft : (∏ i ∈ Finset.univ.filter (fun i : Fin (m - 1) => i.1 < j - 1),
                  if extW u ⟨i.1, by omega⟩ = extW u ⟨i.1 + 1, by omega⟩ then q else q - 1) =
                ∏ i : Fin (j - 1), if u ⟨i.1, by omega⟩ = u ⟨i.1 + 1, by omega⟩ then q else q - 1 := by
              apply Finset.prod_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
              · intro _ _; exact Finset.mem_univ _
              · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
              · intro b _; exact ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, Fin.ext rfl⟩
              · intro i hi
                have hi' := (Finset.mem_filter.mp hi).2
                simp [extW, (by omega : i.1 < j), (by omega : i.1 + 1 < j), Fin.castSucc_inj]
            rw [hleft, mul_assoc]
            congr 1
            let p : Fin (m - 1) := ⟨j - 1, by omega⟩
            have hp_mem : p ∈ Finset.univ.filter (fun i : Fin (m - 1) => ¬ i.1 < j - 1) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, p]; omega
            rw [← Finset.mul_prod_erase _ _ hp_mem]
            congr 1
            · simp only [p, extW, dif_pos (by omega : j - 1 < j),
                dif_neg (by omega : ¬ j - 1 + 1 < j), Fin.castSucc_ne_last, ite_false]
            · have hcard : ((Finset.univ.filter (fun i : Fin (m - 1) => ¬ i.1 < j - 1)).erase p).card =
                  m - j - 1 := by
                have hbij : ((Finset.univ.filter (fun i : Fin (m - 1) => ¬ i.1 < j - 1)).erase p).card =
                    (Finset.univ : Finset (Fin (m - j - 1))).card := by
                  apply Finset.card_bij (fun i hi => ⟨i.1 - j, by
                    have h1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
                    have hne := Finset.ne_of_mem_erase hi
                    have : i.1 ≠ j - 1 := fun h => hne (Fin.ext h)
                    omega⟩)
                  · intro _ _; exact Finset.mem_univ _
                  · intro a ha b hb h
                    have ha1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2
                    have hane : a.1 ≠ j - 1 := fun e => Finset.ne_of_mem_erase ha (Fin.ext e)
                    have hb1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2
                    have hbne : b.1 ≠ j - 1 := fun e => Finset.ne_of_mem_erase hb (Fin.ext e)
                    have hv := congrArg Fin.val h; dsimp at hv
                    exact Fin.ext (by omega)
                  · intro b _
                    refine ⟨⟨j + b.1, by omega⟩, Finset.mem_erase.mpr ⟨?_,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩, Fin.ext (by dsimp; omega)⟩
                    intro h; have := congrArg Fin.val h; dsimp [p] at this; omega
                simpa using hbij
              rw [← hcard, ← Finset.prod_const]
              apply Finset.prod_congr rfl
              intro i hi
              have h1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
              have hne : i.1 ≠ j - 1 := fun e => Finset.ne_of_mem_erase hi (Fin.ext e)
              have e1 : extW u ⟨i.1, by omega⟩ = Fin.last M := dif_neg (by dsimp; omega)
              have e2 : extW u ⟨i.1 + 1, by omega⟩ = Fin.last M := dif_neg (by dsimp; omega)
              rw [e1, e2, if_pos rfl]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro u _
          split_ifs with hmu
          · rw [hprod_q u, hprod_x u]
            simp only [map_mul]
            ring
          · ring

/-- Telescoping generating function for thetaX:
    (q - 1) * specHom N D hD (thetaX (N * D) r) - (-1)^r * esymm (Fin N) K r is divisible by q^D! -/
theorem specHom_thetaX_dvd (N D : ℕ) (hD : 0 < D) (r : ℕ) (hr : 0 < r) :
    IsDvdByQPow (MvPolynomial.X 0 - 1) D
      (specHom N D hD (thetaX (N * D) r) - theta N r) := by
  let R := MvPolynomial (Fin N) K
  have htele : ∀ y : R,
      (1 - PowerSeries.C (MvPolynomial.C (q ^ D) * y) * PowerSeries.X) *
        (∏ m ∈ Finset.range D, geomPS (MvPolynomial.C (q ^ m) * y)) =
      1 - PowerSeries.C y * PowerSeries.X := by
    intro y
    clear hD
    induction D with
    | zero => simp
    | succ d ih =>
      rw [Finset.prod_range_succ, mul_comm (∏ m ∈ Finset.range d, _), ← mul_assoc]
      have hstep := geomPS_mul_lin (MvPolynomial.C (q ^ d) * y)
      have hqpow : MvPolynomial.C q * (MvPolynomial.C (q ^ d) * y) =
          MvPolynomial.C (q ^ (d + 1)) * y := by
        rw [pow_succ, map_mul]; ring
      rw [hqpow] at hstep
      rw [hstep, ih]
  have hprod_all :
      (∏ a : Fin N, (1 - PowerSeries.C (MvPolynomial.C (q ^ D) * MvPolynomial.X a) * PowerSeries.X)) *
        (∏ a : Fin N, ∏ m ∈ Finset.range D, geomPS (MvPolynomial.C (q ^ m) * MvPolynomial.X a)) =
      ∏ a : Fin N, (1 - PowerSeries.C (MvPolynomial.X a) * PowerSeries.X) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro a _
    exact htele (MvPolynomial.X a)
  have hrhs_coeff : ∀ (c : K) (k : ℕ),
      PowerSeries.coeff k (∏ a : Fin N, (1 - PowerSeries.C (MvPolynomial.C c * MvPolynomial.X a) * PowerSeries.X)) =
        MvPolynomial.C ((-c) ^ k) * MvPolynomial.esymm (Fin N) K k := by
    intro c k
    have h1 : (∏ a : Fin N, (1 - PowerSeries.C (MvPolynomial.C c * MvPolynomial.X a) * PowerSeries.X)) =
        ∏ a : Fin N, ((1 : PowerSeries R) + PowerSeries.C (MvPolynomial.C (-c) * MvPolynomial.X a) * PowerSeries.X) := by
      apply Finset.prod_congr rfl; intro a _
      have hneg : PowerSeries.C (MvPolynomial.C (-c) * MvPolynomial.X a) * PowerSeries.X =
          -(PowerSeries.C (MvPolynomial.C c * MvPolynomial.X a) * PowerSeries.X) := by
        have h1' : (MvPolynomial.C (-c) * MvPolynomial.X a : R) = -(MvPolynomial.C c * MvPolynomial.X a) := by
          rw [map_neg]; ring
        rw [h1', map_neg]; ring
      rw [hneg, ← sub_eq_add_neg]
    rw [h1, Finset.prod_one_add, map_sum]
    have hterm : ∀ s : Finset (Fin N),
        PowerSeries.coeff k (∏ a ∈ s, (PowerSeries.C (MvPolynomial.C (-c) * MvPolynomial.X a) * PowerSeries.X)) =
          if s.card = k then MvPolynomial.C ((-c) ^ k) * ∏ a ∈ s, MvPolynomial.X a else 0 := by
      intro s
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_X_pow]
      by_cases hsk : k = s.card
      · subst hsk
        rw [if_pos rfl, if_pos rfl, mul_one, Finset.prod_mul_distrib, Finset.prod_const, ← map_pow]
      · rw [if_neg hsk, if_neg (Ne.symm hsk), mul_zero]
    simp only [hterm, ← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    rw [MvPolynomial.esymm_eq_sum_subtype]
    have hfilt : (Finset.univ : Finset (Fin N)).powerset.filter (fun s => s.card = k) =
        Finset.powersetCard k Finset.univ := by
      ext s; simp [Finset.mem_powersetCard]
    rw [hfilt]
    apply Finset.sum_bij (fun s hs => ⟨s, (Finset.mem_powersetCard.mp hs).2⟩)
    · intro _ _; exact Finset.mem_univ _
    · intro s1 _ s2 _ h; exact congrArg Subtype.val h
    · intro t _; exact ⟨t.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, t.2⟩, Subtype.ext rfl⟩
    · intro _ _; rfl
  let Gprod : PowerSeries R :=
    ∏ a : Fin N, ∏ m ∈ Finset.range D, geomPS (MvPolynomial.C (q ^ m) * MvPolynomial.X a)
  have hGprod_coeff : ∀ k : ℕ,
      PowerSeries.coeff k Gprod =
        if k = 0 then 1 else MvPolynomial.C (q - 1) * specHom N D hD (thetaX (N * D) k) := by
    intro k
    have hprod_eq : Gprod =
        ∏ idx : Fin (N * D), geomPS (specHom N D hD (MvPolynomial.X idx)) := by
      dsimp only [Gprod]
      let e : Fin N × Fin D ≃ Fin (N * D) := finProdFinEquiv
      rw [← Equiv.prod_comp e]
      rw [Fintype.prod_prod_type]
      apply Finset.prod_congr rfl; intro a _
      rw [← Fin.prod_univ_eq_prod_range (fun m => geomPS (MvPolynomial.C (q ^ m) * MvPolynomial.X a))]
      apply Finset.prod_congr rfl; intro m _
      congr 1
      simp only [specHom, MvPolynomial.eval₂Hom_X', e]
      have hval : (finProdFinEquiv (a, m)).1 = m.1 + D * a.1 := by
        simp [finProdFinEquiv]; try ring
      have hdiv : (m.1 + D * a.1) / D = a.1 := by
        rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt m.2, zero_add]
      have hmod : (m.1 + D * a.1) % D = m.1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt m.2]
      rw [show (finProdFinEquiv (a, m)).1 % D = m.1 by rw [hval, hmod]]
      congr 1
      exact congrArg MvPolynomial.X (Fin.ext (by dsimp; rw [hval, hdiv]))
    rw [hprod_eq]
    cases k with
    | zero =>
      simp only [↓reduceIte, PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
      apply Finset.prod_eq_one; intro idx _; simp [geomPS]
    | succ k' =>
      set k := k' + 1
      rw [if_neg (Nat.succ_ne_zero k')]
      have hres := powerSeries_geom_prod_coeff (N * D) (fun idx => specHom N D hD (MvPolynomial.X idx)) k
      rw [if_neg (Nat.succ_ne_zero k')] at hres
      rw [hres]
      congr 1
      unfold thetaX
      rw [if_neg (show k ≠ 0 from Nat.succ_ne_zero k'), map_sum]
      apply Finset.sum_congr rfl
      intro w _
      split_ifs
      · simp only [map_mul, MvPolynomial.eval₂Hom_C, specHom, wordMon, map_prod]
      · simp
  -- Extract coeff r of hprod_all!
  have hcr := congrArg (PowerSeries.coeff r) hprod_all
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
    PowerSeries.coeff a (∏ a : Fin N, (1 - PowerSeries.C (MvPolynomial.C (q ^ D) * MvPolynomial.X a) * PowerSeries.X)) *
    PowerSeries.coeff b Gprod)] at hcr
  have hrhs1 := hrhs_coeff 1 r
  simp only [one_mul, map_one] at hrhs1
  rw [hrhs1] at hcr
  -- Split off j = 0 from the sum over j ∈ range (r + 1)!
  rw [Finset.sum_range_succ'] at hcr
  have h0_left : PowerSeries.coeff 0 (∏ a : Fin N, (1 - PowerSeries.C (MvPolynomial.C (q ^ D) * MvPolynomial.X a) * PowerSeries.X)) = 1 := by
    have := hrhs_coeff (q ^ D) 0
    simpa using this
  rw [h0_left, one_mul, Nat.sub_zero, hGprod_coeff r, if_neg hr.ne'] at hcr
  -- Now C (q - 1) * specHom (thetaX) - C ((-1)^r) * esymm = - ∑_{j=0}^{r-1} coeff(j+1) * coeff(Gprod, r - (j+1))!
  have hdiff : MvPolynomial.C (q - 1) * (specHom N D hD (thetaX (N * D) r) - theta N r) =
      -(∑ j ∈ Finset.range r,
          PowerSeries.coeff (j + 1) (∏ a : Fin N, (1 - PowerSeries.C (MvPolynomial.C (q ^ D) * MvPolynomial.X a) * PowerSeries.X)) *
          PowerSeries.coeff (r - (j + 1)) Gprod) := by
    have hth : MvPolynomial.C (q - 1) * theta N r = MvPolynomial.C ((-1) ^ r) * MvPolynomial.esymm (Fin N) K r := by
      unfold theta
      rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ q_sub_one_ne_zero]
    rw [mul_sub, hth, ← hcr]
    ring
  -- Show every term in the sum on RHS is divisible by q^D with integral numerator (G = 1)!
  have hGint : ∀ k : ℕ, IsIntegralPart (N := N) 1 (PowerSeries.coeff k Gprod) := by
    intro k
    rw [hGprod_coeff k]
    by_cases hk0 : k = 0
    · rw [if_pos hk0]; exact ⟨1, by simp⟩
    · rw [if_neg hk0]
      have h1 : IsIntegralPart (N := N) 1 (MvPolynomial.C (q - 1)) :=
        ⟨MvPolynomial.C (MvPolynomial.X 0 - 1), by simp [q, var]⟩
      have h2 : IsIntegralPart (N := N) 1 (specHom N D hD (thetaX (N * D) k)) := by
        unfold thetaX
        rw [if_neg hk0, map_sum]
        have hsum : ∀ (s : Finset (Word k (N * D))),
            IsIntegralPart (N := N) 1 (∑ w ∈ s, specHom N D hD
              (if ∀ i : Fin (k - 1), w ⟨i.1, by omega⟩ ≤ w ⟨i.1 + 1, by omega⟩ then
                MvPolynomial.C (∏ i : Fin (k - 1),
                  if w ⟨i.1, by omega⟩ = w ⟨i.1 + 1, by omega⟩ then q else q - 1) * wordMon w
              else 0)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => exact ⟨0, by simp⟩
          | insert w s hw ih =>
            rw [Finset.sum_insert hw]
            apply isIntegralPart_add _ ih
            split_ifs
            · simp only [map_mul, specHom, MvPolynomial.eval₂Hom_C, wordMon, map_prod,
                MvPolynomial.eval₂Hom_X']
              have ha : IsIntegralPart (N := N) 1
                  (MvPolynomial.C (∏ i : Fin (k - 1),
                    if w ⟨i.1, by omega⟩ = w ⟨i.1 + 1, by omega⟩ then q else q - 1)) := by
                refine ⟨MvPolynomial.C (∏ i : Fin (k - 1),
                  if w ⟨i.1, by omega⟩ = w ⟨i.1 + 1, by omega⟩ then MvPolynomial.X 0 else MvPolynomial.X 0 - 1), ?_⟩
                simp only [map_one, one_mul, MvPolynomial.map_C, map_prod]
                congr 1; funext i; split_ifs <;> simp [q, var]
              have hb : IsIntegralPart (N := N) 1
                  (∏ i : Fin k, MvPolynomial.C (q ^ ((w i).1 % D)) *
                    MvPolynomial.X ⟨(w i).1 / D, div_lt_of_lt_mul_right (w i).2⟩) := by
                refine ⟨∏ i : Fin k, MvPolynomial.C (MvPolynomial.X 0 ^ ((w i).1 % D)) *
                    MvPolynomial.X ⟨(w i).1 / D, div_lt_of_lt_mul_right (w i).2⟩, ?_⟩
                simp [q, var]
              simpa using isIntegralPart_mul ha hb
            · exact ⟨0, by simp⟩
        exact hsum Finset.univ
      simpa using isIntegralPart_mul h1 h2
  have hsum_dvd : IsDvdByQPow (N := N) 1 D
      (-(∑ j ∈ Finset.range r,
          PowerSeries.coeff (j + 1) (∏ a : Fin N, (1 - PowerSeries.C (MvPolynomial.C (q ^ D) * MvPolynomial.X a) * PowerSeries.X)) *
          PowerSeries.coeff (r - (j + 1)) Gprod)) := by
    have hpos_sum : IsDvdByQPow (N := N) 1 D
        (∑ j ∈ Finset.range r,
          PowerSeries.coeff (j + 1) (∏ a : Fin N, (1 - PowerSeries.C (MvPolynomial.C (q ^ D) * MvPolynomial.X a) * PowerSeries.X)) *
          PowerSeries.coeff (r - (j + 1)) Gprod) := by
      apply isDvdByQPow_sum
      intro j _
      rw [hrhs_coeff (q ^ D) (j + 1)]
      have hc_dvd : IsDvdByQPow (N := N) 1 D
          (MvPolynomial.C ((-(q ^ D)) ^ (j + 1)) * MvPolynomial.esymm (Fin N) K (j + 1)) := by
        refine ⟨MvPolynomial.C (((-1 : MvPolynomial ℕ ℚ) ^ (j + 1)) * (MvPolynomial.X 0 ^ (D * j))) *
            MvPolynomial.esymm (Fin N) (MvPolynomial ℕ ℚ) (j + 1), ?_⟩
        simp only [map_one, one_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_esymm,
          q, var, ← mul_assoc]
        congr 1
        rw [← map_mul, ← map_mul]
        congr 1
        rw [neg_pow, ← pow_mul, map_pow, map_pow, map_neg, map_one,
            show D * (j + 1) = D + D * j by ring, pow_add]
        ring
      have hterm_dvd := isDvdByQPow_mul_left (hGint (r - (j + 1))) hc_dvd
      simpa [mul_comm] using hterm_dvd
    rcases hpos_sum with ⟨Q, hQ⟩
    refine ⟨-Q, ?_⟩
    rw [map_neg]
    calc MvPolynomial.C (algebraMap (MvPolynomial ℕ ℚ) K 1) *
          -(∑ j ∈ Finset.range r,
              PowerSeries.coeff (j + 1) (∏ a : Fin N, (1 - PowerSeries.C (MvPolynomial.C (q ^ D) * MvPolynomial.X a) * PowerSeries.X)) *
              PowerSeries.coeff (r - (j + 1)) Gprod)
        = -(MvPolynomial.C (algebraMap (MvPolynomial ℕ ℚ) K 1) *
          (∑ j ∈ Finset.range r,
              PowerSeries.coeff (j + 1) (∏ a : Fin N, (1 - PowerSeries.C (MvPolynomial.C (q ^ D) * MvPolynomial.X a) * PowerSeries.X)) *
              PowerSeries.coeff (r - (j + 1)) Gprod)) := by ring
      _ = -(MvPolynomial.C (q ^ D) * MvPolynomial.map (algebraMap (MvPolynomial ℕ ℚ) K) Q) := by rw [hQ]
      _ = MvPolynomial.C (q ^ D) * -MvPolynomial.map (algebraMap (MvPolynomial ℕ ℚ) K) Q := by ring
  rcases hsum_dvd with ⟨Q, hQ⟩
  refine ⟨Q, ?_⟩
  have hG : algebraMap (MvPolynomial ℕ ℚ) K (MvPolynomial.X 0 - 1) = q - 1 := by simp [q, var]
  rw [hG, hdiff]
  simpa using hQ


/-! ### Section 5c: Lifting from tensor trace identity (all M) to Macdonald (all N) -/

private lemma X0_sub_one_ne_zero : (MvPolynomial.X 0 - 1 : MvPolynomial ℕ ℚ) ≠ 0 := by
  intro h
  have h0 := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h
  simp at h0

private lemma specHom_thetaX_integral (N D : ℕ) (hD : 0 < D) (r : ℕ) :
    IsIntegralPart (N := N) 1 (specHom N D hD (thetaX (N * D) r)) := by
  unfold thetaX
  by_cases hr : r = 0
  · rw [if_pos hr]; exact ⟨1, by simp⟩
  · rw [if_neg hr, map_sum]
    have hsum : ∀ (s : Finset (Word r (N * D))),
        IsIntegralPart (N := N) 1 (∑ w ∈ s, specHom N D hD
          (if ∀ i : Fin (r - 1), w ⟨i.1, by omega⟩ ≤ w ⟨i.1 + 1, by omega⟩ then
            MvPolynomial.C (∏ i : Fin (r - 1),
              if w ⟨i.1, by omega⟩ = w ⟨i.1 + 1, by omega⟩ then q else q - 1) * wordMon w
          else 0)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert w s hw ih =>
        rw [Finset.sum_insert hw]
        apply isIntegralPart_add _ ih
        split_ifs
        · simp only [map_mul, specHom, MvPolynomial.eval₂Hom_C, wordMon, map_prod,
            MvPolynomial.eval₂Hom_X']
          have ha : IsIntegralPart (N := N) 1
              (MvPolynomial.C (∏ i : Fin (r - 1),
                if w ⟨i.1, by omega⟩ = w ⟨i.1 + 1, by omega⟩ then q else q - 1)) := by
            refine ⟨MvPolynomial.C (∏ i : Fin (r - 1),
              if w ⟨i.1, by omega⟩ = w ⟨i.1 + 1, by omega⟩ then MvPolynomial.X 0 else MvPolynomial.X 0 - 1), ?_⟩
            simp only [map_one, one_mul, MvPolynomial.map_C, map_prod]
            congr 1; funext i; split_ifs <;> simp [q, var]
          have hb : IsIntegralPart (N := N) 1
              (∏ i : Fin r, MvPolynomial.C (q ^ ((w i).1 % D)) *
                MvPolynomial.X ⟨(w i).1 / D, div_lt_of_lt_mul_right (w i).2⟩) := by
            refine ⟨∏ i : Fin r, MvPolynomial.C (MvPolynomial.X 0 ^ ((w i).1 % D)) *
                MvPolynomial.X ⟨(w i).1 / D, div_lt_of_lt_mul_right (w i).2⟩, ?_⟩
            simp [q, var]
          simpa using isIntegralPart_mul ha hb
        · exact ⟨0, by simp⟩
    exact hsum Finset.univ

private lemma theta_integral (N r : ℕ) :
    IsIntegralPart (N := N) (MvPolynomial.X 0 - 1) (theta N r) := by
  refine ⟨MvPolynomial.C ((-1 : MvPolynomial ℕ ℚ) ^ r) *
      MvPolynomial.esymm (Fin N) (MvPolynomial ℕ ℚ) r, ?_⟩
  unfold theta
  rw [map_mul, MvPolynomial.map_C, MvPolynomial.map_esymm, ← mul_assoc, ← map_mul]
  congr 1
  have h1 : algebraMap (MvPolynomial ℕ ℚ) K (MvPolynomial.X 0 - 1) = q - 1 := by simp [q, var]
  have h2 : algebraMap (MvPolynomial ℕ ℚ) K ((-1 : MvPolynomial ℕ ℚ) ^ r) = (-1 : K) ^ r := by simp
  rw [h1, h2, mul_div_cancel₀ _ q_sub_one_ne_zero]

private lemma specHom_thetaX_prod_dvd (N D : ℕ) (hD : 0 < D) (l : List ℕ)
    (hl : ∀ r ∈ l, 0 < r) :
    IsIntegralPart (N := N) 1 ((l.map fun r => specHom N D hD (thetaX (N * D) r)).prod) ∧
    IsIntegralPart (N := N) ((MvPolynomial.X 0 - 1) ^ l.length) ((l.map (theta N)).prod) ∧
    IsDvdByQPow (N := N) ((MvPolynomial.X 0 - 1) ^ l.length) D
      ((l.map fun r => specHom N D hD (thetaX (N * D) r)).prod - (l.map (theta N)).prod) := by
  induction l with
  | nil =>
    refine ⟨⟨1, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩⟩
  | cons r l ih =>
    have hr : 0 < r := hl r (by simp)
    have hl' : ∀ x ∈ l, 0 < x := fun x hx => hl x (by simp [hx])
    obtain ⟨h1, h2, h3⟩ := ih hl'
    have ha1 := specHom_thetaX_integral N D hD r
    have ha2 := theta_integral N r
    have ha3 := specHom_thetaX_dvd N D hD r hr
    refine ⟨?_, ?_, ?_⟩
    · simpa [List.map_cons, List.prod_cons] using isIntegralPart_mul ha1 h1
    · simpa [List.map_cons, List.prod_cons, pow_succ, mul_comm] using isIntegralPart_mul ha2 h2
    · simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      set A := specHom N D hD (thetaX (N * D) r)
      set B := (l.map fun x => specHom N D hD (thetaX (N * D) x)).prod
      set A' := theta N r
      set B' := (l.map (theta N)).prod
      have hsplit : A * B - A' * B' = (A - A') * B + A' * (B - B') := by ring
      rw [hsplit]
      have ht1 : IsDvdByQPow (N := N) ((MvPolynomial.X 0 - 1) * (MvPolynomial.X 0 - 1) ^ l.length) D
          ((A - A') * B) := by
        have h := isDvdByQPow_mul_left h1 ha3
        rw [mul_comm] at h
        have h' := isDvdByQPow_mul_denom (H := (MvPolynomial.X 0 - 1) ^ l.length) h
        simpa [mul_comm, mul_assoc] using h'
      have ht2 : IsDvdByQPow (N := N) ((MvPolynomial.X 0 - 1) * (MvPolynomial.X 0 - 1) ^ l.length) D
          (A' * (B - B')) := isDvdByQPow_mul_left ha2 h3
      exact isDvdByQPow_add ht1 ht2

private lemma exists_denom_cs (N : ℕ) (cs : List (K × List ℕ))
    (hcs : ∀ p ∈ cs, ∀ r ∈ p.2, 0 < r) :
    ∃ G : MvPolynomial ℕ ℚ, G ≠ 0 ∧ ∀ (D : ℕ) (hD : 0 < D),
      IsDvdByQPow (N := N) G D
        (specHom N D hD ((cs.map fun p => MvPolynomial.C p.1 * (p.2.map (thetaX (N * D))).prod).sum) -
          (cs.map fun p => MvPolynomial.C p.1 * (p.2.map (theta N)).prod).sum) := by
  induction cs with
  | nil =>
    exact ⟨1, one_ne_zero, fun D _ => ⟨0, by simp⟩⟩
  | cons p cs ih =>
    have hp : ∀ r ∈ p.2, 0 < r := hcs p (by simp)
    have hcs' : ∀ q ∈ cs, ∀ r ∈ q.2, 0 < r := fun q hq => hcs q (by simp [hq])
    obtain ⟨G2, hG2, hih⟩ := ih hcs'
    obtain ⟨g1, hg1, n1, hn1⟩ := exists_integral_denom_K p.1
    let g_p : MvPolynomial ℕ ℚ := g1 * (MvPolynomial.X 0 - 1) ^ p.2.length
    have hgp : g_p ≠ 0 := mul_ne_zero hg1 (pow_ne_zero _ X0_sub_one_ne_zero)
    refine ⟨g_p * G2, mul_ne_zero hgp hG2, fun D hD => ?_⟩
    simp only [List.map_cons, List.sum_cons, map_add, map_mul, MvPolynomial.eval₂Hom_C,
      map_list_prod, List.map_map]
    have hC : specHom N D hD (MvPolynomial.C p.1) = MvPolynomial.C p.1 := by simp [specHom]
    rw [hC]
    have hrew :
        (MvPolynomial.C p.1 * (List.map (specHom N D hD ∘ thetaX (N * D)) p.2).prod +
            specHom N D hD (List.map (fun p => MvPolynomial.C p.1 * (List.map (thetaX (N * D)) p.2).prod) cs).sum) -
          (MvPolynomial.C p.1 * (List.map (theta N) p.2).prod +
            (List.map (fun p => MvPolynomial.C p.1 * (List.map (theta N) p.2).prod) cs).sum) =
        MvPolynomial.C p.1 * ((List.map (fun r => specHom N D hD (thetaX (N * D) r)) p.2).prod -
            (List.map (theta N) p.2).prod) +
          (specHom N D hD (List.map (fun p => MvPolynomial.C p.1 * (List.map (thetaX (N * D)) p.2).prod) cs).sum -
            (List.map (fun p => MvPolynomial.C p.1 * (List.map (theta N) p.2).prod) cs).sum) := by
      simp only [Function.comp_def]; ring
    rw [hrew]
    have hp_int : IsIntegralPart (N := N) g1 (MvPolynomial.C p.1) :=
      ⟨MvPolynomial.C n1, by rw [MvPolynomial.map_C, ← map_mul, hn1]⟩
    have h1 := isDvdByQPow_mul_left hp_int (specHom_thetaX_prod_dvd N D hD p.2 hp).2.2
    have h1' : IsDvdByQPow (N := N) (g_p * G2) D
        (MvPolynomial.C p.1 * ((List.map (fun r => specHom N D hD (thetaX (N * D) r)) p.2).prod -
          (List.map (theta N) p.2).prod)) := by
      have := isDvdByQPow_mul_denom (H := G2) h1
      simpa [g_p, mul_comm, mul_assoc] using this
    have h2' := isDvdByQPow_mul_denom (H := g_p) (hih D hD)
    exact isDvdByQPow_add h1' h2'

open Classical in
private lemma exists_denom_hhl (μ : YoungDiagram) (weight : μ.cells → K) (N : ℕ) :
    ∃ G : MvPolynomial ℕ ℚ, G ≠ 0 ∧ ∀ (D : ℕ) (hD : 0 < D),
      IsDvdByQPow (N := N) G D (specHom N D hD (cellProdHHL μ weight (N * D)) - weightedHHL μ weight N) := by
  -- Choose one integral denominator g_u ≠ 0 for each cell weight weight u!
  have hcell_den : ∀ u : μ.cells, ∃ gu : MvPolynomial ℕ ℚ, gu ≠ 0 ∧
      ∃ nu : MvPolynomial ℕ ℚ, algebraMap (MvPolynomial ℕ ℚ) K gu * weight u = algebraMap (MvPolynomial ℕ ℚ) K nu :=
    fun u => exists_integral_denom_K (weight u)
  choose gu hgu nu hnu using hcell_den
  let G : MvPolynomial ℕ ℚ := ∏ u : μ.cells, (gu u * MvPolynomial.X 0 ^ (μ.rowLen u.1.1 - u.1.2 - 1))
  have hG : G ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro u _
    exact mul_ne_zero (hgu u) (pow_ne_zero _ (MvPolynomial.X_ne_zero 0))
  refine ⟨G, hG, fun D hD => ?_⟩
  rw [← superHHL_eq_cellProd, specHom_superHHL μ weight N D hD]
  -- Split the good fillings into all-even (∀ u, (f u).2 = false) and has-odd (∃ u, (f u).2 = true)!
  let goodSet := Finset.univ.filter (fun f : μ.cells → Fin (N * D) × Bool =>
      ∀ u : μ.cells, ¬ isBadLetter N D (f u))
  rw [← Finset.sum_filter_add_sum_filter_not goodSet (fun f => ∀ u : μ.cells, (f u).2 = false)]
  -- Part 1: the all-even good fillings equal weightedHHL μ weight N!
  have heven :
      (∑ f ∈ goodSet.filter (fun f => ∀ u : μ.cells, (f u).2 = false),
        MvPolynomial.C
          ((-q) ^ (Finset.univ.filter (fun u : μ.cells => (f u).2 = true)).card *
            q ^ (Finset.univ.filter (fun p : μ.cells × μ.cells => SuperInversion f p)).card *
            ∏ u ∈ Finset.univ.filter (fun u : μ.cells => SuperDescent f u),
              weight u * (q ^ (μ.rowLen u.1.1 - u.1.2 - 1))⁻¹) *
          ∏ u : μ.cells,
            (MvPolynomial.C (q ^ ((f u).1.1 % D)) *
              MvPolynomial.X ⟨(f u).1.1 / D, div_lt_of_lt_mul_right (f u).1.2⟩)) =
      weightedHHL μ weight N := by
    unfold weightedHHL
    symm
    let emb : (μ.cells → Fin N) → (μ.cells → Fin (N * D) × Bool) := fun g u =>
      (⟨(g u).1 * D, Nat.mul_lt_mul_of_pos_right (g u).2 hD⟩, false)
    apply Finset.sum_bij (fun g _ => emb g)
    · intro g _
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u => ?_⟩, fun _ => rfl⟩
      simp [isBadLetter, emb]
    · intro g1 _ g2 _ heq
      funext u
      have hu := congrArg (fun x => x.1.1) (congrFun heq u)
      dsimp [emb] at hu
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hD hu)
    · intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hfg, hfe⟩
      have hnb := (Finset.mem_filter.mp hfg).2
      let g : μ.cells → Fin N := fun u => ⟨(f u).1.1 / D, div_lt_of_lt_mul_right (f u).1.2⟩
      refine ⟨g, Finset.mem_univ _, ?_⟩
      funext u
      have hbu := hnb u
      have heu := hfe u
      have hmod0 : (f u).1.1 % D = 0 := by
        by_contra hne
        exact hbu (Or.inr ⟨heu, Nat.pos_of_ne_zero hne⟩)
      apply Prod.ext
      · apply Fin.ext
        dsimp [emb, g]
        have hdm := Nat.div_add_mod (f u).1.1 D
        rw [hmod0, add_zero] at hdm
        linarith
      · exact heu.symm
    · intro g _
      have hodd0 : (Finset.univ.filter (fun u : μ.cells => (emb g u).2 = true)).card = 0 := by
        simp [emb]
      have hgt : ∀ u w : μ.cells, superGt (emb g u) (emb g w) ↔ g w < g u := by
        intro u w
        simp only [superGt, emb, Bool.false_eq_true, and_false, or_false, Fin.lt_def]
        exact ⟨fun h => Nat.lt_of_mul_lt_mul_right h, fun h => Nat.mul_lt_mul_of_pos_right h hD⟩
      have hinv : Finset.univ.filter (fun p : μ.cells × μ.cells => SuperInversion (emb g) p) =
          Finset.univ.filter (fun p : μ.cells × μ.cells => IsInversion g p) := by
        apply Finset.filter_congr
        rintro ⟨u, w⟩ _
        exact and_congr_right fun _ => hgt u w
      have hdesc : Finset.univ.filter (fun u : μ.cells => SuperDescent (emb g) u) =
          Finset.univ.filter (fun u : μ.cells => IsDescent g u) := by
        apply Finset.filter_congr
        intro u _
        exact exists_congr fun w => and_congr_right fun _ => and_congr_right fun _ => hgt u w
      have hmon : (∏ u : μ.cells,
          (MvPolynomial.C (q ^ ((emb g u).1.1 % D)) *
            MvPolynomial.X ⟨(emb g u).1.1 / D, div_lt_of_lt_mul_right (emb g u).1.2⟩)) =
          ∏ u : μ.cells, MvPolynomial.X (g u) := by
        apply Finset.prod_congr rfl; intro u _
        have hmod : (emb g u).1.1 % D = 0 := by simp [emb]
        have hdiv : (emb g u).1.1 / D = (g u).1 := by simp [emb, Nat.mul_div_cancel _ hD]
        rw [hmod, pow_zero, map_one, one_mul]
        congr 1; exact Fin.ext hdiv
      rw [hodd0, pow_zero, one_mul, hinv, hdesc, hmon]
  rw [heven, add_sub_cancel_left]
  -- Part 2: every term in the has-odd sum is divisible by q^D after multiplying by G!
  apply isDvdByQPow_sum
  intro f hf
  rcases Finset.mem_filter.mp hf with ⟨hfg, hnot_even⟩
  have hnb := (Finset.mem_filter.mp hfg).2
  simp only [not_forall] at hnot_even
  rcases hnot_even with ⟨u0, hu0⟩
  have hu0_true : (f u0).2 = true := by cases h : (f u0).2 <;> simp_all
  have hu0_mod : (f u0).1.1 % D = D - 1 := by
    have h1 := hnb u0
    have hlt := Nat.mod_lt (f u0).1.1 hD
    simp only [isBadLetter, hu0_true, true_and, Bool.true_eq_false, false_and, or_false] at h1
    omega
  -- Total power of q in (-q)^odd * ∏ q^((f u).1.1 % D) is ≥ 1 + (D - 1) = D!
  have hodd_pos : 1 ≤ (Finset.univ.filter (fun u : μ.cells => (f u).2 = true)).card :=
    Finset.one_le_card.mpr ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0_true⟩⟩
  have hmod_ge : D - 1 ≤ ∑ u : μ.cells, (f u).1.1 % D := by
    rw [← hu0_mod]
    exact Finset.single_le_sum (f := fun u : μ.cells => (f u).1.1 % D)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ u0)
  let oddC := (Finset.univ.filter (fun u : μ.cells => (f u).2 = true)).card
  let invC := (Finset.univ.filter (fun p : μ.cells × μ.cells => SuperInversion f p)).card
  let modS := ∑ u : μ.cells, (f u).1.1 % D
  have hpow_ge : D ≤ oddC + modS := by omega
  -- Pull C (q^((f u).1.1 % D)) out of the monomial product!
  have hmon_split : (∏ u : μ.cells,
      (MvPolynomial.C (q ^ ((f u).1.1 % D)) *
        (MvPolynomial.X (⟨(f u).1.1 / D, div_lt_of_lt_mul_right (f u).1.2⟩ : Fin N) : MvPolynomial (Fin N) K))) =
      MvPolynomial.C (q ^ modS) *
        ∏ u : μ.cells, (MvPolynomial.X (⟨(f u).1.1 / D, div_lt_of_lt_mul_right (f u).1.2⟩ : Fin N) : MvPolynomial (Fin N) K) := by
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
  rw [hmon_split]
  -- Integral numerator of G * ∏_{u ∈ desc} (weight u * (q ^ arm u)⁻¹)!
  have hdesc_int : ∃ Pdesc : MvPolynomial ℕ ℚ,
      algebraMap (MvPolynomial ℕ ℚ) K G *
        (∏ u ∈ Finset.univ.filter (fun u : μ.cells => SuperDescent f u),
          weight u * (q ^ (μ.rowLen u.1.1 - u.1.2 - 1))⁻¹) =
      algebraMap (MvPolynomial ℕ ℚ) K Pdesc := by
    let descF := Finset.univ.filter (fun u : μ.cells => SuperDescent f u)
    refine ⟨(∏ u ∈ descF, nu u) *
        (∏ u ∈ Finset.univ.filter (fun u : μ.cells => ¬ SuperDescent f u),
          (gu u * MvPolynomial.X 0 ^ (μ.rowLen u.1.1 - u.1.2 - 1))), ?_⟩
    dsimp only [G]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u : μ.cells => SuperDescent f u),
        map_mul, mul_right_comm, map_prod, ← Finset.prod_mul_distrib, map_mul, map_prod]
    congr 1
    rw [map_prod]
    dsimp only [descF]
    apply Finset.prod_congr rfl
    intro u _
    simp only [map_mul, map_pow, ← mul_assoc]
    have hq0 : q ^ (μ.rowLen u.1.1 - u.1.2 - 1) ≠ 0 :=
      pow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial ℕ ℚ) K)).2 (MvPolynomial.X_ne_zero 0))
    calc algebraMap (MvPolynomial ℕ ℚ) K (gu u) * algebraMap (MvPolynomial ℕ ℚ) K (MvPolynomial.X 0) ^ (μ.rowLen u.1.1 - u.1.2 - 1) *
            weight u * (q ^ (μ.rowLen u.1.1 - u.1.2 - 1))⁻¹
        = (algebraMap (MvPolynomial ℕ ℚ) K (gu u) * weight u) *
            (q ^ (μ.rowLen u.1.1 - u.1.2 - 1) * (q ^ (μ.rowLen u.1.1 - u.1.2 - 1))⁻¹) := by
          simp only [q, var]; ring
      _ = algebraMap (MvPolynomial ℕ ℚ) K (nu u) := by
          rw [hnu u, mul_inv_cancel₀ hq0, mul_one]
  rcases hdesc_int with ⟨Pdesc, hPdesc⟩
  refine ⟨MvPolynomial.C (((-1 : MvPolynomial ℕ ℚ) ^ oddC) *
      MvPolynomial.X 0 ^ (oddC + modS - D + invC) * Pdesc) *
      ∏ u : μ.cells, MvPolynomial.X ⟨(f u).1.1 / D, div_lt_of_lt_mul_right (f u).1.2⟩, ?_⟩
  conv_rhs =>
    rw [map_mul, MvPolynomial.map_C, map_prod]
    simp only [MvPolynomial.map_X]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul]
  congr 1
  congr 1
  simp only [map_mul, map_pow, map_neg, map_one]
  rw [neg_pow, ← hPdesc]
  have hqexp : q ^ D * q ^ (oddC + modS - D + invC) = q ^ oddC * q ^ invC * q ^ modS := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1; omega
  calc algebraMap (MvPolynomial ℕ ℚ) K G *
        ((-1) ^ oddC * q ^ oddC * q ^ invC *
          ∏ u ∈ Finset.univ.filter (fun u : μ.cells => SuperDescent f u),
            weight u * (q ^ (μ.rowLen u.1.1 - u.1.2 - 1))⁻¹) * q ^ modS
      = (-1) ^ oddC * (q ^ oddC * q ^ invC * q ^ modS) *
          (algebraMap (MvPolynomial ℕ ℚ) K G *
            ∏ u ∈ Finset.univ.filter (fun u : μ.cells => SuperDescent f u),
              weight u * (q ^ (μ.rowLen u.1.1 - u.1.2 - 1))⁻¹) := by ring
    _ = q ^ D * ((-1) ^ oddC * q ^ (oddC + modS - D + invC) *
          (algebraMap (MvPolynomial ℕ ℚ) K G *
            ∏ u ∈ Finset.univ.filter (fun u : μ.cells => SuperDescent f u),
              weight u * (q ^ (μ.rowLen u.1.1 - u.1.2 - 1))⁻¹)) := by
          rw [← hqexp]; ring
    _ = q ^ D * ((-1) ^ oddC * algebraMap (MvPolynomial ℕ ℚ) K (MvPolynomial.X 0) ^ (oddC + modS - D + invC) *
          (algebraMap (MvPolynomial ℕ ℚ) K G *
            ∏ u ∈ Finset.univ.filter (fun u : μ.cells => SuperDescent f u),
              weight u * (q ^ (μ.rowLen u.1.1 - u.1.2 - 1))⁻¹)) := by
          simp only [q, var]

/-- Master lifting theorem (H3):
    If a universal block-product expansion matches s * cellProdHHL for all M,
    then the corresponding equivariant-trace expansion matches s * weightedHHL for all N! -/
theorem lift_tensor_to_macdonald (μ : YoungDiagram) (weight : μ.cells → K)
    (cs : List (K × List ℕ)) (hcs : ∀ p ∈ cs, ∀ r ∈ p.2, 0 < r) (s : K)
    (hM : ∀ M : ℕ,
      (cs.map fun p => MvPolynomial.C p.1 * (p.2.map (thetaX M)).prod).sum =
        MvPolynomial.C s * cellProdHHL μ weight M) :
    ∀ N : ℕ,
      (cs.map fun p => MvPolynomial.C p.1 * (p.2.map (theta N)).prod).sum =
        MvPolynomial.C s * weightedHHL μ weight N := by
  intro N
  apply sub_eq_zero.mp
  obtain ⟨G1, hG1, h1⟩ := exists_denom_cs N cs hcs
  obtain ⟨G2, hG2, h2⟩ := exists_denom_hhl μ weight N
  obtain ⟨gs, hgs, ns, hns⟩ := exists_integral_denom_K s
  have hG : G1 * (gs * G2) ≠ 0 := mul_ne_zero hG1 (mul_ne_zero hgs hG2)
  apply eq_zero_of_isDvdByQPow hG
  intro D hD
  have hs_int : IsIntegralPart (N := N) gs (MvPolynomial.C s) :=
    ⟨MvPolynomial.C ns, by rw [MvPolynomial.map_C, ← map_mul, hns]⟩
  have hd1 := isDvdByQPow_mul_denom (H := gs * G2) (h1 D hD)
  have hd2_raw := isDvdByQPow_mul_left hs_int (h2 D hD)
  have hd2 := isDvdByQPow_mul_denom (H := G1) hd2_raw
  have hd1' : IsDvdByQPow (N := N) (G1 * (gs * G2)) D
      (specHom N D hD ((cs.map fun p => MvPolynomial.C p.1 * (p.2.map (thetaX (N * D))).prod).sum) -
        (cs.map fun p => MvPolynomial.C p.1 * (p.2.map (theta N)).prod).sum) := by
    rw [mul_comm (gs * G2) G1] at hd1
    exact hd1
  have hsub := isDvdByQPow_sub hd2 hd1'
  set A := (cs.map fun p => MvPolynomial.C p.1 * (p.2.map (theta N)).prod).sum
  set B := MvPolynomial.C s * weightedHHL μ weight N
  set C1 := specHom N D hD ((cs.map fun p => MvPolynomial.C p.1 * (p.2.map (thetaX (N * D))).prod).sum)
  set C2 := specHom N D hD (cellProdHHL μ weight (N * D))
  have hspec_eq : C1 = MvPolynomial.C s * C2 := by
    dsimp only [C1, C2]
    rw [hM (N * D), map_mul]
    simp [specHom]
  have hgoal : A - B = MvPolynomial.C s * (C2 - weightedHHL μ weight N) - (C1 - A) := by
    rw [hspec_eq]
    dsimp only [B]
    ring
  rw [hgoal]
  exact hsub



private lemma smul_list_sum_k {M : Type} [AddCommGroup M] [Module K M] (c : K) (l : List M) :
    c • l.sum = (l.map (c • ·)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private lemma evalComb_trace_reduction (n : ℕ) (L : List (K × List ℕ))
    (hL : ∀ p ∈ L, ∀ i ∈ p.2, i + 1 < n) :
    ∃ cs : List (K × List ℕ),
      (∀ p ∈ cs, (∀ r ∈ p.2, 0 < r) ∧ p.2.sum = n) ∧
      ∀ (A : Type) [Ring A] [Algebra K A] (T : ℕ → A)
        {M : Type} [AddCommGroup M] [Module K M] (τ : A →ₗ[K] M),
        IsHecke n T → (∀ a b : A, τ (a * b) = τ (b * a)) →
        τ (evalComb T L) = (cs.map fun p => p.1 • τ (blockProduct T p.2 0)).sum := by
  induction L with
  | nil =>
    exact ⟨[], by simp, fun A _ _ T _ _ _ τ _ _ => by simp [evalComb]⟩
  | cons p L ih =>
    have hp : ∀ i ∈ p.2, i + 1 < n := hL p (by simp)
    have hL2 : ∀ q ∈ L, ∀ i ∈ q.2, i + 1 < n := fun q hq => hL q (by simp [hq])
    obtain ⟨cs1, hcs1_p, hcs1_e⟩ := hecke_trace_reduction n p.2 hp
    obtain ⟨cs2, hcs2_p, hcs2_e⟩ := ih hL2
    refine ⟨cs1.map (fun r => (p.1 * r.1, r.2)) ++ cs2, ?_, ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with hq1 | hq2
      · rcases List.mem_map.mp hq1 with ⟨r, hr, rfl⟩
        exact hcs1_p r hr
      · exact hcs2_p q hq2
    · intro A _ _ T _ _ _ τ hT hcyc
      simp only [evalComb_cons, map_add, map_smul, List.map_append, List.sum_append,
        List.map_map, Function.comp_def, mul_smul]
      rw [hcs1_e A T τ hT hcyc, hcs2_e A T τ hT hcyc, smul_list_sum_k]
      congr 1
      rw [List.map_map]
      rfl

private lemma parameters_ne_zero (μ : YoungDiagram) (c : ℕ → K) (hc : ∀ i, c i ≠ 0) (k : ℕ) :
    parameters μ c k ≠ 0 := by
  unfold parameters
  set L := (List.range (μ.colLen 0)).flatMap fun i =>
    (List.range (μ.rowLen i)).map fun j => q ^ j * c i
  by_cases hk : k < L.length
  · rw [List.getD_eq_getElem _ _ hk]
    have hmem : L[k] ∈ L := List.getElem_mem hk
    simp only [L, List.mem_flatMap, List.mem_map, List.mem_range] at hmem
    rcases hmem with ⟨i, _, j, _, heq⟩
    rw [← heq]
    exact mul_ne_zero (pow_ne_zero _ q_ne_zero) (hc i)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]
    exact one_ne_zero

private lemma yangBaxter_subalgebra_val {n M : ℕ} (T : ℕ → WtMat n M) (u : ℕ → K)
    (w : List ℕ) (σ : ℕ → ℕ) :
    (yangBaxter T u w σ).1 = yangBaxter (fun i => (T i).1) u w σ := by
  induction w generalizing σ with
  | nil => rfl
  | cons i w ih =>
    simp only [yangBaxter, Subalgebra.coe_mul, Subalgebra.coe_add, Subalgebra.coe_smul,
      OneMemClass.coe_one, ih]

private lemma TmatOp_val_eq (n M i : ℕ) :
    (TmatOp n M i).1 =
      (if hi : i + 1 < n then Matrix.of fun w1 w2 =>
        let a := w1 ⟨i, by omega⟩; let b := w1 ⟨i + 1, hi⟩
        let sw : Fin n → Fin M := w1 ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩
        if a = b then (if w2 = w1 then q else 0)
        else if b < a then (if w2 = sw then 1 else 0)
        else (if w2 = sw then q else 0) + (if w2 = w1 then q - 1 else 0)
      else (0 : Matrix (Fin n → Fin M) (Fin n → Fin M) K)) := by
  ext w1 w2
  by_cases hi : i + 1 < n
  · simp only [TmatOp, wtTranspose, Tmat, dif_pos hi, Matrix.transpose_apply, TmatRaw, swapWord,
      Matrix.of_apply]
    rfl
  · simp only [TmatOp, wtTranspose, Tmat, dif_neg hi, Matrix.transpose_apply, ZeroMemClass.coe_zero,
      Matrix.zero_apply]

private lemma weightedHHL_to_macdonald (μ : YoungDiagram) (weight : μ.cells → K)
    (t : ℕ → K) (N : ℕ)
    (h : ∀ (f : μ.cells → Fin N) (u : μ.cells), IsDescent f u →
      weight u = t (μ.colLen u.1.2 - u.1.1)) :
    weightedHHL μ weight N = macdonald μ t N := by
  classical
  unfold weightedHHL macdonald
  apply Finset.sum_congr rfl
  intro f _
  congr 2
  congr 1
  apply Finset.prod_congr rfl
  intro u hu
  rw [h f u (Finset.mem_filter.mp hu).2]

theorem h1_main : OMA.R_arxiv_2502_09072_c2_R1.H1 := by
  intro μ c t hc hratio hmat
  rcases hmat with ⟨s, hs, w0, hw0, hM⟩
  obtain ⟨L_yb, hL_yb, hL_eq⟩ := yangBaxter_as_evalComb (parameters μ c) w0 id
  obtain ⟨cs, hcs_p, hcs_e⟩ := evalComb_trace_reduction μ.card L_yb (fun p hp i hi => hw0.1 i (hL_yb p hp i hi))
  have hM_cs : ∀ M : ℕ, (cs.map fun p => MvPolynomial.C p.1 * (p.2.map (thetaX M)).prod).sum =
      MvPolynomial.C s * cellProdHHL μ (ratio μ c) M := by
    intro M
    have htauX : tauX μ.card M (yangBaxter (TmatOp μ.card M) (parameters μ c) w0 id) =
        (cs.map fun p => MvPolynomial.C p.1 * (p.2.map (thetaX M)).prod).sum := by
      rw [hL_eq (WtMat μ.card M) (TmatOp μ.card M),
          hcs_e (WtMat μ.card M) (TmatOp μ.card M) (tauX μ.card M) (TmatOp_isHecke μ.card M) (tauX_mul_comm μ.card M)]
      congr 1
      apply List.map_congr_left
      intro p hp
      obtain ⟨hpos, hsum⟩ := hcs_p p hp
      rw [tauX_blockProduct μ.card M p.2 hpos hsum, MvPolynomial.smul_eq_C_mul]
    rw [← htauX]
    have hlhs : tauX μ.card M (yangBaxter (TmatOp μ.card M) (parameters μ c) w0 id) =
        ∑ w : Fin μ.card → Fin M,
          MvPolynomial.C (yangBaxter (A := Matrix (Fin μ.card → Fin M) (Fin μ.card → Fin M) K)
            (fun i => if hi : i + 1 < μ.card then Matrix.of fun w1 w2 =>
              let a := w1 ⟨i, by omega⟩; let b := w1 ⟨i + 1, hi⟩
              let sw : Fin μ.card → Fin M := w1 ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩
              if a = b then (if w2 = w1 then q else 0)
              else if b < a then (if w2 = sw then 1 else 0)
              else (if w2 = sw then q else 0) + (if w2 = w1 then q - 1 else 0)
            else 0) (parameters μ c) w0 id w w) * ∏ i : Fin μ.card, MvPolynomial.X (w i) := by
      simp only [tauX, LinearMap.coe_mk, AddHom.coe_mk, yangBaxter_subalgebra_val, wordMon]
      have hTfun : (fun i => (TmatOp μ.card M i).1) = fun i =>
          if hi : i + 1 < μ.card then Matrix.of fun w1 w2 =>
            let a := w1 ⟨i, by omega⟩; let b := w1 ⟨i + 1, hi⟩
            let sw : Fin μ.card → Fin M := w1 ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩
            if a = b then (if w2 = w1 then q else 0)
            else if b < a then (if w2 = sw then 1 else 0)
            else (if w2 = sw then q else 0) + (if w2 = w1 then q - 1 else 0)
          else (0 : Matrix (Fin μ.card → Fin M) (Fin μ.card → Fin M) K) :=
        funext (TmatOp_val_eq μ.card M)
      rw [hTfun]
    rw [hlhs, hM M]
    rfl
  have hN := lift_tensor_to_macdonald μ (ratio μ c) cs (fun p hp => (hcs_p p hp).1) s hM_cs
  refine ⟨s, hs, fun N A _ _ T τ hT hτ w hw => ?_⟩
  have hinv_eq : invCount μ.card (endpoint w id) = w0.length := by
    unfold invCount
    rw [hw0.2.2]
    apply congrArg Finset.card
    apply Finset.filter_congr
    rintro ⟨a, b⟩ hab
    simp only [Finset.mem_product, Finset.mem_range] at hab
    rw [hw.2.1 a hab.1, hw.2.1 b hab.2]
  have hbraid := braidEquiv_of_reduced μ.card w0.length w w0 hw.1 hw0.1
    (fun x hx => (hw.2.1 x hx).trans (hw0.2.1 x hx).symm)
    (hw.2.2.trans hw0.2.2.symm) rfl hinv_eq
  rw [yangBaxter_eq_of_braidEquiv hT (parameters μ c) (parameters_ne_zero μ c hc) hbraid id,
      hL_eq A T, hcs_e A T τ hT hτ.1]
  have htau_eq : (cs.map fun p => p.1 • τ (blockProduct T p.2 0)).sum =
      (cs.map fun p => MvPolynomial.C p.1 * (p.2.map (theta N)).prod).sum := by
    congr 1
    apply List.map_congr_left
    intro p hp
    obtain ⟨hpos, hsum⟩ := hcs_p p hp
    rw [hτ.2 p.2 hpos hsum, MvPolynomial.smul_eq_C_mul]
  rw [htau_eq, hN N]
  congr 1
  exact weightedHHL_to_macdonald μ (ratio μ c) t N (hratio N)

end OMA.P_arxiv_2502_09072_c2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2502_09072_c2_R1.H1 :=
  OMA.P_arxiv_2502_09072_c2_R1_H1.h1_main
