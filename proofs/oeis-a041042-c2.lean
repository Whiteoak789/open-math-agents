import OMAStatements.S_oeis_a041042_c2
-- Problem: oeis-a041042-c2
-- Upstream: open-math-agents statements/oeis-a041042-c2.lean (declaration OMA.S_oeis_a041042_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
/-! Period-2 continued fraction [5; 5, 10, ...] of sqrt(27) via GenContFract.IntFractPair.stream and nums_recurrence, matching all four mod-4 residue classes of numerators to |beta m|. -/
namespace OMA.P1
open OMA.S_oeis_a041042_c2

private lemma sqrt27_bounds : (5 : ℝ) < Real.sqrt 27 ∧ Real.sqrt 27 < 6 := by
  constructor
  · have h : (5 : ℝ) ^ 2 < 27 := by norm_num
    calc (5 : ℝ) = Real.sqrt (5 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 27 := Real.sqrt_lt_sqrt (by norm_num) h
  · have h : (27 : ℝ) < 6 ^ 2 := by norm_num
    calc Real.sqrt 27 < Real.sqrt (6 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h
      _ = 6 := Real.sqrt_sq (by norm_num)

private lemma sqrt27_gt_five_one : (5.1 : ℝ) < Real.sqrt 27 ∧ Real.sqrt 27 < 5.2 := by
  constructor
  · have h : (5.1 : ℝ) ^ 2 < 27 := by norm_num
    calc (5.1 : ℝ) = Real.sqrt ((5.1 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 27 := Real.sqrt_lt_sqrt (by norm_num) h
  · have h : (27 : ℝ) < (5.2 : ℝ) ^ 2 := by norm_num
    calc Real.sqrt 27 < Real.sqrt ((5.2 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) h
      _ = 5.2 := Real.sqrt_sq (by norm_num)

private lemma floor_sqrt27 : ⌊Real.sqrt 27⌋ = 5 := by
  rw [Int.floor_eq_iff]
  norm_num
  exact ⟨le_of_lt sqrt27_bounds.1, sqrt27_bounds.2⟩

private lemma floor_half_sqrt27_add_five : ⌊(Real.sqrt 27 + 5) / 2⌋ = 5 := by
  rw [Int.floor_eq_iff]
  norm_num
  constructor <;> linarith [sqrt27_bounds.1, sqrt27_bounds.2]

private lemma floor_sqrt27_add_five : ⌊Real.sqrt 27 + 5⌋ = 10 := by
  rw [Int.floor_eq_iff]
  norm_num
  constructor <;> linarith [sqrt27_bounds.1, sqrt27_bounds.2]

private lemma inv_sqrt27_sub_five : (Real.sqrt 27 - 5)⁻¹ = (Real.sqrt 27 + 5) / 2 := by
  have hne : Real.sqrt 27 - 5 ≠ 0 := by linarith [sqrt27_bounds.1]
  have hsq : Real.sqrt 27 ^ 2 = 27 := Real.sq_sqrt (by norm_num)
  apply inv_eq_of_mul_eq_one_right
  calc (Real.sqrt 27 - 5) * ((Real.sqrt 27 + 5) / 2)
      = (Real.sqrt 27 ^ 2 - 25) / 2 := by ring
    _ = (27 - 25) / 2 := by rw [hsq]
    _ = 1 := by norm_num

private lemma inv_half_sqrt27_sub_five : ((Real.sqrt 27 - 5) / 2)⁻¹ = Real.sqrt 27 + 5 := by
  rw [inv_div, div_eq_mul_inv, inv_sqrt27_sub_five]
  ring

private lemma stream_sqrt27 :
    ∀ n : ℕ,
      GenContFract.IntFractPair.stream (Real.sqrt 27) n =
        if n = 0 then some ⟨5, Real.sqrt 27 - 5⟩
        else if n % 2 = 1 then some ⟨5, (Real.sqrt 27 - 5) / 2⟩
        else some ⟨10, Real.sqrt 27 - 5⟩ := by
  intro n
  induction n with
  | zero =>
    simp only [GenContFract.IntFractPair.stream, GenContFract.IntFractPair.of, if_true]
    congr 1
    simp [floor_sqrt27, Int.fract]
  | succ n ih =>
    rw [GenContFract.IntFractPair.stream, ih]
    by_cases hn0 : n = 0
    · subst hn0
      have hne : Real.sqrt 27 - 5 ≠ 0 := by linarith [sqrt27_bounds.1]
      simp only [if_true, Nat.zero_add, one_ne_zero, if_false, Option.bind_some, hne,
        GenContFract.IntFractPair.of, inv_sqrt27_sub_five, floor_half_sqrt27_add_five, Int.fract]
      congr 2
      push_cast; ring
    · by_cases hodd : n % 2 = 1
      · have hsucc_even : (n + 1) % 2 ≠ 1 := by omega
        have hne : (Real.sqrt 27 - 5) / 2 ≠ 0 := by linarith [sqrt27_bounds.1]
        simp only [hn0, hodd, if_false, if_true, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          hsucc_even, Option.bind_some, hne, GenContFract.IntFractPair.of,
          inv_half_sqrt27_sub_five, floor_sqrt27_add_five, Int.fract]
        congr 2
        push_cast; ring
      · have hsucc_odd : (n + 1) % 2 = 1 := by omega
        have hne : Real.sqrt 27 - 5 ≠ 0 := by linarith [sqrt27_bounds.1]
        simp only [hn0, hodd, if_false, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          hsucc_odd, if_true, Option.bind_some, hne, GenContFract.IntFractPair.of,
          inv_sqrt27_sub_five, floor_half_sqrt27_add_five, Int.fract]
        congr 2
        push_cast; ring

private lemma of_sqrt27_s (n : ℕ) :
    (GenContFract.of (Real.sqrt 27)).s.get? n =
      some ⟨1, if n % 2 = 0 then (5 : ℝ) else (10 : ℝ)⟩ := by
  unfold GenContFract.of GenContFract.IntFractPair.seq1
  simp only [Stream'.Seq.map_get?, Stream'.Seq.get?_tail]
  have h := stream_sqrt27 (n + 1)
  have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
  simp only [hne, if_false] at h
  change Option.map (fun p : GenContFract.IntFractPair ℝ => GenContFract.Pair.mk (1 : ℝ) (p.b : ℝ))
      (GenContFract.IntFractPair.stream (Real.sqrt 27) (n + 1)) = _
  rw [h]
  by_cases hn : n % 2 = 0
  · have h1 : (n + 1) % 2 = 1 := by omega
    simp [hn, h1]
  · have h1 : (n + 1) % 2 ≠ 1 := by omega
    simp [hn, h1]

private def pseq : ℕ → ℤ
  | 0 => 5
  | 1 => 26
  | n + 2 => (if n % 2 = 0 then 10 else 5) * pseq (n + 1) + pseq n

private lemma nums_sqrt27_eq (n : ℕ) :
    (GenContFract.of (Real.sqrt 27)).nums n = (pseq n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      rw [GenContFract.zeroth_num_eq_h, GenContFract.of_h_eq_floor, floor_sqrt27]
      norm_num [pseq]
    | 1 =>
      rw [GenContFract.first_num_eq (of_sqrt27_s 0), GenContFract.of_h_eq_floor, floor_sqrt27]
      norm_num [pseq]
    | n + 2 =>
      have hs := of_sqrt27_s (n + 1)
      have hrec := GenContFract.nums_recurrence hs (ih n (by omega)) (ih (n + 1) (by omega))
      rw [hrec]
      simp only [pseq]
      by_cases hn : n % 2 = 0
      · have h1 : (n + 1) % 2 ≠ 0 := by omega
        simp [hn, h1]
      · have h1 : (n + 1) % 2 = 0 := by omega
        simp [hn, h1]

private lemma numerator_eq_pseq (n : ℕ) : numerator n = pseq n := by
  unfold numerator
  rw [nums_sqrt27_eq, Int.floor_intCast]

private lemma pseq_nonneg (n : ℕ) : 0 ≤ pseq n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [pseq]
    | 1 => simp [pseq]
    | n + 2 =>
      simp only [pseq]
      have h0 := ih n (by omega)
      have h1 := ih (n + 1) (by omega)
      split_ifs <;> linarith

private lemma pseq_step4 (n : ℕ) : pseq (n + 4) = 52 * pseq (n + 2) - pseq n := by
  have h2 : pseq (n + 2) = (if n % 2 = 0 then 10 else 5) * pseq (n + 1) + pseq n := rfl
  have h3 : pseq (n + 3) = (if (n + 1) % 2 = 0 then 10 else 5) * pseq (n + 2) + pseq (n + 1) := rfl
  have h4 : pseq (n + 4) = (if (n + 2) % 2 = 0 then 10 else 5) * pseq (n + 3) + pseq (n + 2) := rfl
  by_cases hn : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    have h2' : (n + 2) % 2 = 0 := by omega
    simp only [hn, h1, h2', if_true, if_false] at h2 h3 h4
    linarith
  · have h1 : (n + 1) % 2 = 0 := by omega
    have h2' : (n + 2) % 2 ≠ 0 := by omega
    simp only [hn, h1, h2', if_true, if_false] at h2 h3 h4
    linarith

private lemma pseq_step8 (n : ℕ) : pseq (n + 8) = 2702 * pseq (n + 4) - pseq n := by
  have h1 := pseq_step4 (n + 4)
  have h2 := pseq_step4 (n + 2)
  have h3 := pseq_step4 n
  linarith

private lemma beta_match_aux (off r : ℕ)
    (h0 : beta off = pseq r ∨ beta off = -pseq r)
    (h1 : beta (off + 6) = -pseq (r + 4) ∨ beta (off + 6) = pseq (r + 4))
    (hsgn : (beta off = pseq r ∧ beta (off + 6) = -pseq (r + 4)) ∨
            (beta off = -pseq r ∧ beta (off + 6) = pseq (r + 4))) :
    ∀ q : ℕ, |beta (6 * q + off)| = pseq (4 * q + r) := by
  have hpair : ∀ q : ℕ,
      (beta (6 * q + off) = (-1 : ℤ) ^ q * pseq (4 * q + r) ∧
       beta (6 * (q + 1) + off) = (-1 : ℤ) ^ (q + 1) * pseq (4 * (q + 1) + r)) ∨
      (beta (6 * q + off) = -((-1 : ℤ) ^ q * pseq (4 * q + r)) ∧
       beta (6 * (q + 1) + off) = -((-1 : ℤ) ^ (q + 1) * pseq (4 * (q + 1) + r))) := by
    intro q
    induction q with
    | zero =>
      rcases hsgn with ⟨a, b⟩ | ⟨a, b⟩
      · left; simp [a, b, add_comm]
      · right; simp [a, b, add_comm]
    | succ q ih =>
      have hbrec : beta (6 * (q + 2) + off) =
          -2702 * beta (6 * (q + 1) + off) - beta (6 * q + off) := by
        have heq1 : 6 * (q + 2) + off = (6 * q + off) + 12 := by omega
        have heq2 : 6 * (q + 1) + off = (6 * q + off) + 6 := by omega
        rw [heq1, heq2]; rfl
      have hprec : pseq (4 * (q + 2) + r) =
          2702 * pseq (4 * (q + 1) + r) - pseq (4 * q + r) := by
        have heq1 : 4 * (q + 2) + r = (4 * q + r) + 8 := by omega
        have heq2 : 4 * (q + 1) + r = (4 * q + r) + 4 := by omega
        rw [heq1, heq2]; exact pseq_step8 (4 * q + r)
      rcases ih with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left
        refine ⟨hb, ?_⟩
        rw [hbrec, hb, ha, hprec, pow_succ, pow_succ]
        ring
      · right
        refine ⟨hb, ?_⟩
        rw [hbrec, hb, ha, hprec, pow_succ, pow_succ]
        ring
  intro q
  rcases hpair q with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (pseq_nonneg _)]
  · rw [h, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (pseq_nonneg _)]

theorem sol_aux : ∀ n : ℕ, ∃ m : ℕ, numerator n = |beta m| := by
  intro n
  rw [numerator_eq_pseq]
  let q := n / 4
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with hr | hr | hr | hr
  · have hn : n = 4 * q + 0 := by omega
    rw [hn]
    refine ⟨6 * q + 1, (beta_match_aux 1 0 (Or.inl (by decide)) (Or.inl (by decide))
      (Or.inl ⟨by decide, by decide⟩) q).symm⟩
  · have hn : n = 4 * q + 1 := by omega
    rw [hn]
    refine ⟨6 * q + 2, (beta_match_aux 2 1 (Or.inl (by decide)) (Or.inl (by decide))
      (Or.inl ⟨by decide, by decide⟩) q).symm⟩
  · have hn : n = 4 * q + 2 := by omega
    rw [hn]
    refine ⟨6 * q + 4, (beta_match_aux 4 2 (Or.inl (by decide)) (Or.inl (by decide))
      (Or.inl ⟨by decide, by decide⟩) q).symm⟩
  · have hn : n = 4 * q + 3 := by omega
    rw [hn]
    refine ⟨6 * q + 6, (beta_match_aux 6 3 (Or.inr (by decide)) (Or.inr (by decide))
      (Or.inr ⟨by decide, by decide⟩) q).symm⟩


end OMA.P1

theorem OMA.solution : type_of% @OMA.S_oeis_a041042_c2.main := OMA.P1.sol_aux
