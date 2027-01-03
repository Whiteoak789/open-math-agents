import OMAStatements.S_oeis_a286667
import Mathlib

/-!
Proof of the A286667 conjecture: a(n)/n tends to 1 + sqrt(1/2).

Each letter of the Pell word gives exactly one 1 in A286665 (0 -> 01, 1 -> 1), so the n-th 1 sits
at position n + Z(n), where Z(n) counts the zeros among the first n letters of the Pell word.
A prefix of length m of the Pell word is the image of a prefix of length j plus at most two
zeros, which gives E(m) = (1 - sqrt 2) (E(j) + r) for E(m) = m - sqrt 2 Z(m) and r at most 2.
Since |1 - sqrt 2| < 1/2, induction gives |E(m)| ≤ 2, so Z(n)/n tends to 1/sqrt 2.
-/

namespace OMA.P286667

open OMA.S_oeis_a286667

lemma counts (l : List ℕ) :
    (l.flatMap pellMorph).length = l.length + 2 * l.count 0 ∧
    (l.flatMap psi).length = l.length + l.count 0 ∧
    (l.flatMap psi).count 1 = l.length := by
  induction l with
  | nil => simp
  | cons b t ih => cases b <;> simp [pellMorph, psi, ih] <;> omega

lemma pellIter_prefix {j k : ℕ} (h : j ≤ k) : pellIter j <+: pellIter k := by
  refine Nat.rel_of_forall_rel_succ_of_le (· <+: ·) (fun n => ?_) h
  induction n with
  | zero => exact ⟨[0, 1], rfl⟩
  | succ n ih => exact ih.flatMap _

lemma pellIter_length (k : ℕ) : k + 1 ≤ (pellIter k).length := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have : 0 < (pellIter k).count 0 := (pellIter_prefix k.zero_le).count_le 0
    rw [pellIter, (counts _).1]
    omega

lemma w_eq {V : List ℕ} {k i : ℕ} (hV : V <+: wIter k) (hi : i < V.length) : w i = V[i] := by
  have h : i < (wIter (i + 1)).length := by
    have := pellIter_length (i + 1)
    rw [wIter, (counts _).2.1]
    omega
  rw [w, List.getD_eq_getElem _ _ h, hV.getElem hi]
  rcases le_total (i + 1) k with hk | hk
  · exact ((pellIter_prefix hk).flatMap psi).getElem h
  · exact (((pellIter_prefix hk).flatMap psi).getElem (hi.trans_le hV.length_le)).symm

lemma decomp (l : List ℕ) : ∀ m ≤ (l.flatMap pellMorph).length,
    ∃ j ≤ l.length, ∃ r ≤ 2, m = j + 2 * (l.take j).count 0 + r ∧
      ((l.flatMap pellMorph).take m).count 0 = j + (l.take j).count 0 + r := by
  induction l with
  | nil => simp
  | cons b t ih =>
    intro m hm
    by_cases hlt : m < (pellMorph b).length
    · refine ⟨0, Nat.zero_le _, m, ?_, by simp, ?_⟩ <;>
        rcases m with _ | _ | _ | m <;> cases b <;> simp [pellMorph] at hlt ⊢ <;> omega
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hlt)
      obtain ⟨j, hj, r, hr, h1, h2⟩ := ih k (by simp at hm ⊢; omega)
      refine ⟨j + 1, by simpa using hj, r, hr, ?_⟩
      rw [List.flatMap_cons, List.take_length_add_append, List.take_succ_cons, List.count_append]
      cases b <;> simp [pellMorph, h2] <;> omega

lemma bound (K : ℕ) : ∀ m ≤ (pellIter K).length,
    |(m : ℝ) - √2 * ((pellIter K).take m).count 0| ≤ 2 := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hs1 := Real.one_lt_sqrt_two
  have hs2 := Real.sqrt_two_lt_three_halves
  induction K with
  | zero =>
    intro m hm
    simp [pellIter] at hm ⊢
    interval_cases m <;> norm_num
    rw [abs_le]
    constructor <;> linarith
  | succ K ih =>
    intro m hm
    obtain ⟨j, hj, r, hr, h1, h2⟩ := decomp _ m hm
    have h := abs_le.1 (ih j hj)
    have hr' : (r : ℝ) ≤ 2 := by exact_mod_cast hr
    have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
    rw [pellIter, h2, h1]
    set c := ((pellIter K).take j).count 0
    push_cast
    rw [show (j : ℝ) + 2 * c + r - √2 * (j + c + r) = (1 - √2) * (j - √2 * c + r) by
      linear_combination (-(c : ℝ)) * hs, abs_le]
    constructor <;> nlinarith

lemma a_eq (n : ℕ) (hn : 1 ≤ n) : a n = n + ((pellIter n).take n).count 0 := by
  set u := (pellIter n).take n with hu
  have hul : u.length = n := by
    have := pellIter_length n
    simp [u]
    omega
  obtain ⟨t, b, h⟩ := u.eq_nil_or_concat.resolve_left (by rintro h; simp [h] at hul; omega)
  obtain ⟨X, hX⟩ : ∃ X, u.flatMap psi = X ++ [1] :=
    ⟨t.flatMap psi ++ (psi b).dropLast, by rw [h]; cases b <;> simp [psi]⟩
  have hV : (List.range (X.length + 1)).map w = X ++ [1] := by
    have hp := (List.take_prefix n (pellIter n)).flatMap psi
    rw [← hu, hX] at hp
    exact List.ext_getElem (by simp) fun i _ hi => by simpa using w_eq hp hi
  have hwX : w X.length = 1 := by
    rw [List.range_succ, List.map_append] at hV
    simpa using (List.append_inj hV (by simp)).2
  have h1 : Nat.count (fun i => w i = 1) (X.length + 1) = n := by
    rw [← hul, ← (counts u).2.2, hX, ← hV, List.count, List.countP_map]
    rfl
  have h2 := (counts u).2.1
  rw [hX, hul] at h2
  rw [Nat.count_succ, if_pos hwX] at h1
  unfold a
  rw [show n - 1 = Nat.count (fun i => w i = 1) X.length by omega, Nat.nth_count (p := (w · = 1)) hwX]
  simpa using h2

theorem sol : type_of% @OMA.S_oeis_a286667.main := by
  refine tendsto_sub_nhds_zero_iff.1
    (squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat 2))
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [a_eq n hn, one_div, Real.sqrt_inv, Real.norm_eq_abs]
  set Z := ((pellIter n).take n).count 0 with hZ
  rw [show ((n + Z : ℕ) : ℝ) / n - (1 + (√2)⁻¹) = -(n - √2 * Z) / (√2 * n) by
    push_cast; field_simp; ring, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < √2 * n)]
  exact div_le_div₀ zero_le_two (bound n n (n.le_succ.trans (pellIter_length n))) hn0
    (le_mul_of_one_le_left hn0.le Real.one_lt_sqrt_two.le)

end OMA.P286667

theorem OMA.solution : type_of% @OMA.S_oeis_a286667.main := OMA.P286667.sol
