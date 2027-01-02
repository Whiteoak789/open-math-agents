import OMAStatements.S_oeis_a337212
import Mathlib

/-!
# OEIS A337212: the r-bonacci sequence mod 3 has least period 3^(2k) - 1 for r = 3^k - 1 and 3^k(3^k+1) + 1 for r = 3^k

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Let C be the shift-and-sum operator on blocks and v the initial block; v, Cv, ..., C^(r-1)v is a
basis and f_r(C) = 0 for f_r = X^r - (1 + X + ... + X^(r-1)), so T is a period iff f_r divides X^T -
1 over F_3. In characteristic 3, (X-1) f_r = X^(r+1) + X^r + 1. Put q = 3^k. For r = q the
polynomial P = X^(q+1) + X^q + 1 has q+1 distinct roots z in an algebraic closure, with z^q =
-1/(z+1), hence z^(q^2) = -(z+1)/z and z^(q^2+q+1) = 1: M = q^2+q+1 is a period. The ratios x/y of
distinct roots are pairwise different (the ratio determines y), giving with 1 exactly M elements
killed by X^M - 1, so they are all its roots; if T is a period, they all satisfy z^T = 1, and
writing T = hM + s forces s = 0. For r = q-1 the polynomial Q = X^q + X^(q-1) + 1 has q distinct
roots with z^q = -z/(z+1), z^(q^2) = z, so M = q^2 - 1 is a period; the q^2-q+1 ratios of roots
satisfy z^g = 1 for g = gcd(M,T), so g >= q^2-q+1 > M/2 and g = M.
-/

open OMA.S_oeis_a337212

namespace OMA.A337212Proof

open Polynomial

variable {K : Type*} [Field K] [Algebra (ZMod 3) K]

noncomputable def characteristic (r : ℕ) : (ZMod 3)[X] := X ^ r * (X + 1) + 1

noncomputable def blockForm {r : ℕ} (v : Fin r → ZMod 3) : (ZMod 3)[X] :=
  ∑ i, C (v i) * characteristic i.rev

lemma blockForm_step (n : ℕ) (v : Fin (n + 1) → ZMod 3) :
    blockForm (step v) = X * blockForm v - C (v 0) * characteristic (n + 1) := by
  have h : ∀ m, X * characteristic m = characteristic (m + 1) + characteristic 0 := fun m => by
    unfold characteristic
    linear_combination -CharP.ofNat_eq_zero (ZMod 3)[X] 3
  have hs : ∀ i : Fin n, step v i.castSucc = v i.succ := fun i => by simp [step, Fin.succ]
  have hl : step v (Fin.last n) = ∑ i, v i := by simp [step]
  rw [blockForm, blockForm, Fin.sum_univ_castSucc, Fin.sum_univ_succ, hl, Fin.sum_univ_succ v]
  simp [hs, Fin.rev_castSucc, Fin.rev_succ, mul_add, Finset.mul_sum, mul_left_comm X, h,
    Finset.sum_add_distrib]
  rw [← Finset.sum_mul]
  ring

lemma blockForm_initial (n : ℕ) : blockForm (state (n + 1) 0) = X - 1 := by
  simp [blockForm, characteristic, state, Fin.sum_univ_castSucc, (Fin.is_lt _).ne]
  linear_combination CharP.ofNat_eq_zero (ZMod 3)[X] 3

lemma blockForm_injective {r : ℕ} : Function.Injective (@blockForm r) := by
  intro v w h
  have h2 : ∀ u : Fin r → ZMod 3,
      blockForm u = (X + 1) * (∑ i, C (u i) * X ^ (i.rev : ℕ)) + C (∑ i, u i) := fun u => by
    rw [blockForm, Finset.mul_sum, map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold characteristic; ring
  rw [h2, h2] at h
  have hs : ∑ i, v i = ∑ i, w i := by simpa [eval_finsetSum] using congrArg (eval (-1)) h
  rw [hs] at h
  have hp := mul_left_cancel₀ (X_add_C_ne_zero 1) (add_right_cancel h)
  funext j
  simpa [-Fin.val_rev, Fin.val_inj] using congrArg (coeff · j.rev) hp

lemma blockForm_degree {r : ℕ} (v : Fin r → ZMod 3) : (blockForm v).natDegree ≤ r :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans <| by
    have := i.rev.isLt
    unfold characteristic
    compute_degree
    omega

lemma eval_block_state (n t : ℕ) (z : K) (hz : z ^ (n + 1) * (z + 1) + 1 = 0) :
    aeval z (blockForm (state (n + 1) t)) = z ^ t * (z - 1) := by
  induction t with
  | zero => simp [blockForm_initial]
  | succ t ih =>
    have h : aeval z (characteristic (n + 1)) = 0 := by simpa [characteristic] using hz
    rw [state, blockForm_step]
    simp [h, ih]
    ring

lemma period_roots (n T : ℕ) (hT : IsPeriod (n + 1) T) (z : K)
    (hz : z ^ (n + 1) * (z + 1) + 1 = 0) : z ^ T = 1 := by
  have he := eval_block_state n T z hz
  rw [show state (n + 1) T = state (n + 1) 0 by simpa using hT.2 0, blockForm_initial] at he
  obtain rfl | h := eq_or_ne z 1
  · exact one_pow T
  · exact mul_right_cancel₀ (sub_ne_zero.mpr h) (by simpa using he.symm)

lemma roots_period (n T : ℕ) (hT : 0 < T) (s : Finset K) (hc : s.card = n + 2)
    (hs : ∀ z ∈ s, z ^ (n + 1) * (z + 1) + 1 = 0) (hp : ∀ z ∈ s, z ^ T = 1) :
    IsPeriod (n + 1) T := by
  have h : state (n + 1) T = state (n + 1) 0 := by
    apply blockForm_injective
    apply map_injective _ (algebraMap (ZMod 3) K).injective
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ s
    · intro z hz
      simp only [eval_map_algebraMap, eval_block_state n _ z (hs z hz), hp z hz, pow_zero]
    · simp only [natDegree_map, hc]
      exact (max_le (blockForm_degree _) (blockForm_degree _)).trans_lt (by omega)
  refine ⟨hT, fun t => ?_⟩
  induction t with
  | zero => simpa using h
  | succ t ih => simp [Nat.succ_add, state, ih]

lemma ratio_count_bound (s : Finset K) (r T : ℕ) (hr : r ≠ 0) (hc : s.card = r + 1)
    (hs : ∀ z ∈ s, z ^ r * (z + 1) + 1 = 0) (hT : 0 < T) (hp : ∀ z ∈ s, z ^ T = 1) :
    (r + 1) * r < T := by
  classical
  have hn : ∀ z ∈ s, z ≠ 0 := fun z hz h => by simpa [h, hr] using hs z hz
  have key : ∀ x ∈ s, ∀ y ∈ s, (x / y) ^ r * (x + 1) = y + 1 := fun x hx y hy => by
    rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ (hn y hy))]
    linear_combination hs x hx - hs y hy
  have hd : (s.offDiag.image fun p => p.1 / p.2).card = (r + 1) * r := by
    rw [Finset.card_image_of_injOn, Finset.offDiag_card, hc, ← Nat.mul_sub_one,
      Nat.add_sub_cancel]
    rintro ⟨x, y⟩ hxy ⟨u, v⟩ huv (h : x / y = u / v)
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
    obtain ⟨hu, hv, -⟩ := Finset.mem_offDiag.mp huv
    have h2 := key u hu v hv
    rw [← h] at h2
    have hc : x * v = u * y := (div_eq_div_iff (hn y hy) (hn v hv)).mp h
    have he : (x - y) * (v - y) = 0 := by
      linear_combination hc - y * ((u + 1) * key x hx y hy - (x + 1) * h2 - hc)
    have hvy := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne))
    rw [hvy] at hc ⊢
    rw [mul_right_cancel₀ (hn y hy) hc]
  have h1 : 1 ∉ s.offDiag.image fun p => p.1 / p.2 := fun h => by
    obtain ⟨⟨x, y⟩, hxy, he⟩ := Finset.mem_image.mp h
    obtain ⟨-, hy, hne⟩ := Finset.mem_offDiag.mp hxy
    exact hne ((div_eq_one_iff_eq (hn y hy)).mp he)
  rw [← hd, Nat.lt_iff_add_one_le, ← Finset.card_insert_of_notMem h1]
  refine (Finset.card_le_card (t := (nthRoots T 1).toFinset) fun z hz => ?_).trans
    ((Multiset.toFinset_card_le _).trans (card_nthRoots _ _))
  rw [Multiset.mem_toFinset, mem_nthRoots hT]
  obtain rfl | hz := Finset.mem_insert.mp hz
  · exact one_pow _
  · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hx, hy, -⟩ := Finset.mem_offDiag.mp hxy
    rw [div_pow, hp x hx, hp y hy, div_one]

lemma root_finset (r : ℕ) (hsep : (characteristic r).Separable) :
    ∃ s : Finset (AlgebraicClosure (ZMod 3)),
      s.card = r + 1 ∧ ∀ z ∈ s, z ^ r * (z + 1) + 1 = 0 := by
  refine ⟨((characteristic r).rootSet _).toFinset, ?_, fun z hz => ?_⟩
  · rw [Set.toFinset_card, card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)]
    unfold characteristic
    compute_degree!
  · simpa [characteristic] using (mem_rootSet.mp (Set.mem_toFinset.mp hz)).2

lemma least_power (k : ℕ) (hk : 0 < k) :
    IsLeast {T : ℕ | IsPeriod (3 ^ k) T} (3 ^ k * (3 ^ k + 1) + 1) := by
  have h0 : ((3 ^ k : ℕ) : ZMod 3) = 0 :=
    (CharP.cast_eq_zero_iff _ 3 _).2 (dvd_pow_self 3 hk.ne')
  have hsep : (characteristic (3 ^ k)).Separable := by
    have hd : derivative (characteristic (3 ^ k)) = X ^ 3 ^ k := by
      simp [characteristic, derivative_X_pow, h0]
    rw [separable_def, hd]
    exact ⟨1, -(X + 1), by unfold characteristic; ring⟩
  obtain ⟨s, hc, hs⟩ := root_finset _ hsep
  have hp : ∀ z ∈ s, z ^ (3 ^ k * (3 ^ k + 1) + 1) = 1 := fun z hz => by
    have hf := congrArg (· ^ 3 ^ k) (hs z hz)
    simp only [add_pow_char_pow, mul_pow, one_pow, zero_pow (by positivity : 3 ^ k ≠ 0),
      ← pow_mul] at hf
    rw [pow_succ, mul_add, mul_one, pow_add]
    linear_combination z ^ (3 ^ k * 3 ^ k) * hs z hz - hf
  obtain ⟨n, hn⟩ : ∃ n, 3 ^ k = n + 1 := Nat.exists_eq_add_one.mpr (by positivity)
  rw [hn] at hc hs hp ⊢
  refine ⟨roots_period n _ (by positivity) s hc hs hp, fun T hT => ?_⟩
  have := ratio_count_bound s (n + 1) T (by positivity) hc hs hT.1
    fun z hz => period_roots n T hT z (hs z hz)
  linarith

lemma least_pred (k : ℕ) (hk : 0 < k) :
    IsLeast {T : ℕ | IsPeriod (3 ^ k - 1) T} (3 ^ (2 * k) - 1) := by
  obtain ⟨m, hm⟩ : ∃ m, 3 ^ k = m + 2 :=
    Nat.exists_eq_add_of_le' ((Nat.le_succ 2).trans (Nat.le_pow hk))
  have h0 : ((3 ^ k : ℕ) : ZMod 3) = 0 :=
    (CharP.cast_eq_zero_iff _ 3 _).2 (dvd_pow_self 3 hk.ne')
  rw [hm] at h0
  push_cast at h0
  have h3 : (m : ZMod 3) = 1 := by linear_combination h0 - CharP.ofNat_eq_zero (ZMod 3) 3
  have hsep : (characteristic (m + 1)).Separable := by
    have hd : derivative (characteristic (m + 1)) = -X ^ m := by
      simp [characteristic, h3]
      linear_combination (X ^ (m + 1) + X ^ m) * CharP.ofNat_eq_zero (ZMod 3)[X] 3
    rw [separable_def, hd]
    exact ⟨1, X ^ 2 + X, by unfold characteristic; ring⟩
  obtain ⟨s, hc, hs⟩ := root_finset _ hsep
  rw [two_mul, pow_add, show 3 ^ k - 1 = m + 1 by omega, hm]
  have hp : ∀ z ∈ s, z ^ ((m + 2) * (m + 2) - 1) = 1 := fun z hz => by
    have hf := congrArg (· ^ 3 ^ k) (hs z hz)
    simp only [add_pow_char_pow, mul_pow, one_pow, zero_pow (by positivity : 3 ^ k ≠ 0),
      ← pow_mul] at hf
    rw [hm] at hf
    rw [show (m + 2) * (m + 2) - 1 = (m + 1) * (m + 2) + (m + 1) from
      Nat.sub_eq_of_eq_add (by ring), pow_add]
    linear_combination z ^ ((m + 1) * (m + 2)) * hs z hz - hf
  have hM : 0 < (m + 2) * (m + 2) - 1 := Nat.sub_pos_of_lt (by nlinarith)
  refine ⟨roots_period m _ hM s hc hs hp, fun T hT => ?_⟩
  have := ratio_count_bound s (m + 1) _ (by positivity) hc hs (Nat.gcd_pos_of_pos_left T hM)
    fun z hz => pow_gcd_eq_one.mpr ⟨hp z hz, period_roots m T hT z (hs z hz)⟩
  refine (Nat.eq_of_dvd_of_lt_two_mul hM.ne' (Nat.gcd_dvd_left _ T) ?_).trans_le
    (Nat.gcd_le_right _ hT.1)
  exact (Nat.sub_le _ _).trans_lt (by nlinarith)

end OMA.A337212Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a337212.main := by
  exact fun k hk => ⟨OMA.A337212Proof.least_pred k hk, OMA.A337212Proof.least_power k hk⟩
