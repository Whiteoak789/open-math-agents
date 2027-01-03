import OMAReductions.R_Erdos86_erdos_86_R4_H2_R1
import Mathlib

/-!
Proves the high-density regime `1 / 4 ≤ ε` of `Erdos86.erdos_86.R4.H2.R1.H1`:
for any subgraph `H ≤ hypercube n`, summing the pointwise coordinate-face bound over all
`(v, i, j)` with `i ≠ j` and using the coordinate-flip involution gives
`T + 4 * (n - 1) * |E(H)| ≤ 2 * n * (n - 1) * 2 ^ n`.
Combining this with Cauchy-Schwarz on the degree sequence contradicts the hypothesis
`∑ v, (H.degree v) ^ 2 ≤ 2 * |E(H)| + T` for every `n ≥ 5` whenever `|E(H)| ≥ (3 / 4) * n * 2^(n-1)`.
-/

namespace Erdos86HighDensity

open SimpleGraph Finset
open scoped Classical

private def flipVec {n : ℕ} (v : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update v i (!v i)

private lemma flipVec_invol {n : ℕ} (v : Fin n → Bool) (j : Fin n) :
    flipVec (flipVec v j) j = v := by
  funext k
  by_cases hk : k = j
  · subst hk
    simp [flipVec]
  · simp [flipVec, hk]

private def flipEquiv (n : ℕ) (j : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun v := flipVec v j
  invFun v := flipVec v j
  left_inv v := flipVec_invol v j
  right_inv v := flipVec_invol v j

private lemma degree_eq_sum_flip {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    [DecidableRel H.Adj] (hH : H ≤ hypercube n) (v : Fin n → Bool) :
    H.degree v = ∑ i : Fin n, if H.Adj v (flipVec v i) then 1 else 0 := by
  rw [← Finset.card_filter, ← H.card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun i _ => flipVec v i) ?_ ?_ ?_).symm
  · intro i hi
    exact (H.mem_neighborFinset v (flipVec v i)).mpr (Finset.mem_filter.mp hi).2
  · intro i₁ _ i₂ _ heq
    by_contra hne
    have hval := congrFun heq i₁
    simp only [flipVec, Function.update_self, Function.update_of_ne hne] at hval
    cases v i₁ <;> simp at hval
  · intro u hu
    have hadj : H.Adj v u := (H.mem_neighborFinset v u).mp hu
    have hq : (hypercube n).Adj v u := hH hadj
    rw [hypercube_adj] at hq
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hq
    have hflip : flipVec v i = u := by
      funext k
      by_cases hk : k = i
      · subst hk
        have hmem : k ∈ Finset.univ.filter (fun m : Fin n => v m ≠ u m) := by
          rw [hi]
          exact Finset.mem_singleton_self k
        have hne : v k ≠ u k := (Finset.mem_filter.mp hmem).2
        simp only [flipVec, Function.update_self]
        cases hvk : v k <;> cases huk : u k <;> simp_all
      · have hnmem : k ∉ Finset.univ.filter (fun m : Fin n => v m ≠ u m) := by
          rw [hi]
          exact Finset.notMem_singleton.mpr hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnmem
        simp [flipVec, Function.update_of_ne hk, hnmem]
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, hflip⟩
    rwa [hflip]

private lemma sum_degree_eq_two_ncard {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    [DecidableRel H.Adj] :
    ∑ v : Fin n → Bool, H.degree v = 2 * H.edgeSet.ncard := by
  have h := H.sum_degrees_eq_twice_card_edges
  have hc : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hc]
  exact h

private lemma sum_ne_const {n : ℕ} (i : Fin n) (c : ℕ) :
    (∑ j : Fin n, if i ≠ j then c else 0) = (n - 1) * c := by
  have hf : Finset.univ.filter (fun j : Fin n => i ≠ j) = Finset.univ.erase i := by
    ext j
    simp [ne_comm]
  rw [← Finset.sum_filter, hf, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_fin, smul_eq_mul]

private lemma pointwise_face_bound (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R] :
    (if P ∧ (Q ↔ ¬ R) then 1 else 0) +
      (if P then (if Q then 1 else 0) else 0) +
      (if P then (if R then 1 else 0) else 0) ≤ if P then 2 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp [hP, hQ, hR]

private lemma triple_bound {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    [DecidableRel H.Adj] (hH : H ≤ hypercube n) :
    (∑ v : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n,
      if i ≠ j ∧ (H.Adj v (flipVec v i) ↔ ¬ H.Adj (flipVec v j) (flipVec (flipVec v j) i))
      then 1 else 0) +
      4 * (n - 1) * H.edgeSet.ncard ≤ 2 * n * (n - 1) * 2 ^ n := by
  let T : ℕ := ∑ v : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n,
    if i ≠ j ∧ (H.Adj v (flipVec v i) ↔ ¬ H.Adj (flipVec v j) (flipVec (flipVec v j) i))
    then 1 else 0
  let Qsum : ℕ := ∑ v : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n,
    if i ≠ j then (if H.Adj v (flipVec v i) then 1 else 0) else 0
  let Rsum : ℕ := ∑ v : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n,
    if i ≠ j then (if H.Adj (flipVec v j) (flipVec (flipVec v j) i) then 1 else 0) else 0
  have hsum_le : T + Qsum + Rsum ≤
      ∑ _v : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then 2 else 0 := by
    have h1 : T + Qsum + Rsum =
        ∑ v : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n,
          ((if i ≠ j ∧ (H.Adj v (flipVec v i) ↔ ¬ H.Adj (flipVec v j) (flipVec (flipVec v j) i))
            then 1 else 0) +
            (if i ≠ j then (if H.Adj v (flipVec v i) then 1 else 0) else 0) +
            (if i ≠ j then (if H.Adj (flipVec v j) (flipVec (flipVec v j) i) then 1 else 0) else 0)) := by
      simp only [T, Qsum, Rsum, Finset.sum_add_distrib]
    rw [h1]
    refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact pointwise_face_bound _ _ _
  have hQeq : Qsum = (n - 1) * (2 * H.edgeSet.ncard) := by
    calc
      Qsum = ∑ v : Fin n → Bool, ∑ i : Fin n,
          (n - 1) * (if H.Adj v (flipVec v i) then 1 else 0) := by
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun i _ => ?_
        exact sum_ne_const i _
      _ = (n - 1) * ∑ v : Fin n → Bool, ∑ i : Fin n,
          if H.Adj v (flipVec v i) then 1 else 0 := by
        simp_rw [← Finset.mul_sum]
      _ = (n - 1) * ∑ v : Fin n → Bool, H.degree v := by
        congr 1
        exact Finset.sum_congr rfl fun v _ => (degree_eq_sum_flip H hH v).symm
      _ = (n - 1) * (2 * H.edgeSet.ncard) := by
        rw [sum_degree_eq_two_ncard H]
  have hReq : Rsum = Qsum := by
    calc
      Rsum = ∑ i : Fin n, ∑ v : Fin n → Bool, ∑ j : Fin n,
          if i ≠ j then (if H.Adj (flipVec v j) (flipVec (flipVec v j) i) then 1 else 0) else 0 :=
        Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ v : Fin n → Bool,
          if i ≠ j then (if H.Adj (flipVec v j) (flipVec (flipVec v j) i) then 1 else 0) else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ v : Fin n → Bool,
          if i ≠ j then (if H.Adj v (flipVec v i) then 1 else 0) else 0 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        exact Equiv.sum_comp (flipEquiv n j)
          (fun u => if i ≠ j then (if H.Adj u (flipVec u i) then 1 else 0) else 0)
      _ = ∑ i : Fin n, ∑ v : Fin n → Bool, ∑ j : Fin n,
          if i ≠ j then (if H.Adj v (flipVec v i) then 1 else 0) else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = Qsum := Finset.sum_comm
  have hRHS : (∑ _v : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then 2 else 0) =
      2 * n * (n - 1) * 2 ^ n := by
    simp_rw [sum_ne_const _ 2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, smul_eq_mul]
    ring
  rw [hRHS, hReq, hQeq] at hsum_le
  have h4 : 4 * (n - 1) * H.edgeSet.ncard =
      (n - 1) * (2 * H.edgeSet.ncard) + (n - 1) * (2 * H.edgeSet.ncard) := by ring
  rw [h4, ← add_assoc]
  exact hsum_le

end Erdos86HighDensity

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R4_H2_R1.H1 := by
  classical
  intro ε hε
  refine Filter.eventually_atTop.mpr ⟨5, fun n hn H hH hdense hdeg2 => ?_⟩
  let flip (v : Fin n → Bool) (i : Fin n) := Function.update v i (!v i)
  let T : ℕ := ∑ v : Fin n → Bool, ∑ i : Fin n, ∑ j : Fin n,
    if i ≠ j ∧ (H.Adj v (flip v i) ↔ ¬ H.Adj (flip v j) (flip (flip v j) i)) then 1 else 0
  have hcs_nat := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n → Bool)))
    (f := fun v : Fin n → Bool => (H.degree v : ℝ))
  have hcard_univ : ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) = (2 : ℝ) ^ n := by
    norm_cast
    simp
  have hsum_deg : ∑ v : Fin n → Bool, (H.degree v : ℝ) = 2 * (H.edgeSet.ncard : ℝ) := by
    exact_mod_cast Erdos86HighDensity.sum_degree_eq_two_ncard H
  have hdeg2_r : (∑ v : Fin n → Bool, (H.degree v : ℝ) ^ 2) ≤
      2 * (H.edgeSet.ncard : ℝ) + (T : ℝ) := by
    exact_mod_cast hdeg2
  have htrip_r : (T : ℝ) + 4 * ((n : ℝ) - 1) * (H.edgeSet.ncard : ℝ) ≤
      2 * (n : ℝ) * ((n : ℝ) - 1) * (2 : ℝ) ^ n := by
    have ht := Erdos86HighDensity.triple_bound H hH
    have hcast : ((T + 4 * (n - 1) * H.edgeSet.ncard : ℕ) : ℝ) ≤
        ((2 * n * (n - 1) * 2 ^ n : ℕ) : ℝ) := by exact_mod_cast ht
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    push_cast at hcast
    rwa [hn1] at hcast
  have hpow_half : 2 * (2 : ℝ) ^ (n - 1 : ℕ) = (2 : ℝ) ^ n := by
    have hn_eq : n = (n - 1) + 1 := by omega
    conv_rhs => rw [hn_eq, pow_succ]
    ring
  have he_lo : (3 / 4 : ℝ) * (n : ℝ) * (2 : ℝ) ^ n ≤ 2 * (H.edgeSet.ncard : ℝ) := by
    have h1 : (3 / 4 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ) ≤ (H.edgeSet.ncard : ℝ) := by
      have hpos : (0 : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ) := by positivity
      calc
        (3 / 4 : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ)
          ≤ (1 / 2 + ε) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ) := by nlinarith
        _ ≤ (H.edgeSet.ncard : ℝ) := hdense
    nlinarith [hpow_half]
  set P : ℝ := (2 : ℝ) ^ n with hP_def
  set E : ℝ := (H.edgeSet.ncard : ℝ) with hE_def
  set nr : ℝ := (n : ℝ) with hnr_def
  have hP_pos : 0 < P := by positivity
  have hnr_ge5 : (5 : ℝ) ≤ nr := by rw [hnr_def]; exact_mod_cast hn
  have hcs_comb : (2 * E) ^ 2 ≤ P * (2 * E + (T : ℝ)) := by
    rw [hcard_univ, hsum_deg] at hcs_nat
    exact hcs_nat.trans (mul_le_mul_of_nonneg_left hdeg2_r hP_pos.le)
  have hT_le : (T : ℝ) ≤ 2 * nr * (nr - 1) * P - 4 * (nr - 1) * E := by linarith
  have hquad : (2 * E) ^ 2 ≤ P * (2 * nr * (nr - 1) * P - (2 * nr - 3) * (2 * E)) := by
    nlinarith [hcs_comb, hT_le, hP_pos]
  set x : ℝ := 2 * E / P with hx_def
  have hx_eq : 2 * E = x * P := by rw [hx_def]; field_simp [hP_pos.ne']
  have hx_lo : (3 / 4 : ℝ) * nr ≤ x := by
    rw [hx_def, le_div_iff₀ hP_pos]
    exact he_lo
  have hquad_x : x ^ 2 + (2 * nr - 3) * x ≤ 2 * nr * (nr - 1) := by
    have hmul : P ^ 2 * (x ^ 2 + (2 * nr - 3) * x) ≤ P ^ 2 * (2 * nr * (nr - 1)) := by
      nlinarith [hquad, hx_eq]
    exact le_of_mul_le_mul_left hmul (sq_pos_of_pos hP_pos)
  exact False.elim (by nlinarith [hquad_x, hx_lo, hnr_ge5])
