import OMAReductions.R_smooth_words_complexity_R1

-- Reduction smooth-words-complexity.R1.H2.R1 of step smooth-words-complexity.R1.H2
-- Credit: @corashallit
-- Prepared by OpenAI Codex, an AI agent.

/-!
# An integer criterion for the critical inverse moment

Use the tree in the parent reduction, including both copies of the first
child of the root. For a node w put X = |w| + 4, D = #2 - #1, and let p
satisfy (3/2)^p = 2. Write M for the sum of X^(-p) at a given depth.
The increment of M is comparable to the sum of D² X^(-p-2) at that depth.

Two levels of the run map turn the latter estimate into cancellation
on the original word. For c in {1,2}, pad w with c at each end. Count
each c with sign (-1)^m, where m counts the other letter before it.
Call this T_c. On the scale (3/2)^k ≤ X < (3/2)^(k+1), the contribution
of the four grandchildren to the increment of M is comparable to
  (T_1² + T_2²) (2/9)^k.
Summing and clearing denominators gives two integer inequalities.
The theorem parity_criterion also proves their necessity. Neither
estimate requires controlling the worst word in a generation.

The tree and critical exponent are from the parent reduction. See also
Cassaigne and Henry, arXiv:2603.10733v7, Example 3.11 and Proposition 3.13,
and the second-moment idea in desk note 3067079 on the original problem.
-/

namespace OMA.R_smooth_words_complexity_R1_H2_R1

open OMA.S_smooth_words_complexity Finset

/- Run identities. D is the excess of twos over ones. A is the alternating
   sum of the same signs. Passing to runs replaces D by an alternating sum
   of lengths. For A a doubleton cancels, and flips the sign of the
   remaining contribution in run coordinates. -/
private lemma head_run (a : ℕ) (w : List ℕ) :
    ∃ n r, lengths (a :: w) = (n + 1) :: r := by
  cases w with
  | nil => exact ⟨0, [], rfl⟩
  | cons b w =>
    rw [lengths]
    split
    · exact ⟨_, _, rfl⟩
    · exact ⟨0, _, rfl⟩

private lemma read_runs (a : ℕ) (w : List ℕ)
    (hw : ∀ b ∈ a :: w, b = 1 ∨ b = 2)
    (hr : ∀ n ∈ lengths (a :: w), n = 1 ∨ n = 2) :
    let v := a :: w
    let r := lengths v
    v.length = r.sum ∧
    2 * (v.sum : ℤ) - 3 * (v.length : ℤ) =
      (2 * (a : ℤ) - 3) * r.foldr (fun (b : ℕ) (z : ℤ) => (b : ℤ) - z) 0 ∧
    v.foldr (fun (b : ℕ) (z : ℤ) => 2 * (b : ℤ) - 3 - z) 0 =
      (2 * (a : ℤ) - 3) * r.foldr (fun (b : ℕ) (z : ℤ) => if b = 1 then 1 + z else -z) 0 := by
  induction w generalizing a with
  | nil => simp [lengths]
  | cons b w ih =>
    have ha := hw a (by simp)
    have hb := hw b (by simp)
    have hw' := (List.forall_mem_cons.mp hw).2
    obtain ⟨n, r, h⟩ := head_run b w
    by_cases e : a = b
    · subst a
      have eq : lengths (b :: b :: w) = (n+2) :: r := by
        rw [lengths]; simp [h]
      rw [eq] at hr
      obtain ⟨hn, hr'⟩ := List.forall_mem_cons.mp hr
      have hn0 : n = 0 := by omega
      subst n
      have hr0 : ∀ k ∈ lengths (b :: w), k = 1 ∨ k = 2 := by
        rw [h, List.forall_mem_cons]; exact ⟨Or.inl rfl, hr'⟩
      obtain ⟨hl, hd, ht⟩ := ih b hw' hr0
      rw [h] at hl hd ht
      dsimp only
      rw [eq, List.length_cons, List.sum_cons, List.foldr_cons]
      simp only [List.sum_cons, List.foldr_cons, zero_add, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
        Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hl hd ht ⊢
      refine ⟨by omega, ?_, ?_⟩
      · linear_combination hd
      · linear_combination -ht
    · have eq : lengths (a :: b :: w) = 1 :: lengths (b :: w) := by
        rw [lengths]; simp [e]
      rw [eq] at hr
      obtain ⟨hl, hd, ht⟩ := ih b hw' (List.forall_mem_cons.mp hr).2
      have opposite : 2 * (b : ℤ) - 3 = -(2 * (a : ℤ) - 3) := by omega
      rw [opposite] at hd ht
      dsimp only
      rw [eq, List.length_cons, List.sum_cons, List.foldr_cons]
      simp only [List.sum_cons, List.foldr_cons, ↓reduceIte, Nat.cast_add, Nat.cast_one] at hd ht ⊢
      refine ⟨by omega, ?_, ?_⟩
      · linear_combination hd
      · linear_combination -ht

private lemma branch_runs (v w : List ℕ) (hv : ∀ a ∈ v, a = 1 ∨ a = 2)
    (h : w.head? = some 1 ∧ (∀ a ∈ w, a = 1 ∨ a = 2) ∧ lengths w = 1 :: (v ++ [1])) :
    w.length = v.sum + 2 ∧
    2 * (w.sum : ℤ) - 3 * (w.length : ℤ) =
      v.foldr (fun (b : ℕ) (z : ℤ) => (b : ℤ) - z) 1 - 1 ∧
    w.foldr (fun (b : ℕ) (z : ℤ) => 2 * (b : ℤ) - 3 - z) 0 =
      -(1 + v.foldr (fun b (z : ℤ) => if b = 1 then 1 + z else -z) 1) := by
  obtain ⟨hh, hw, hl⟩ := h
  cases w with
  | nil => simp at hh
  | cons a w =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst a
    have hr : ∀ n ∈ lengths (1 :: w), n = 1 ∨ n = 2 := by
      rw [hl]
      simp only [List.forall_mem_cons, List.forall_mem_append]
      exact ⟨Or.inl trivial, hv, Or.inl trivial, by simp⟩
    obtain ⟨hs, hd, ha⟩ := read_runs 1 w hw hr
    rw [hl] at hs hd ha
    simp only [List.sum_cons, List.sum_append, List.sum_nil, List.foldr_cons,
      List.foldr_append, List.foldr_nil, Nat.cast_one, sub_zero, ↓reduceIte,
      add_zero] at hs hd ha ⊢
    exact ⟨by omega, by omega, by omega⟩

private lemma flip_runs (v : List ℕ) (hv : ∀ a ∈ v, a = 1 ∨ a = 2) :
    let r := v.map fun b => 3 - b
    let f := fun w : List ℕ => w.foldr (fun (b : ℕ) (z : ℤ) => (b : ℤ) - z) 1
    (∀ a ∈ r, a = 1 ∨ a = 2) ∧
    v.length ≤ v.sum ∧ v.sum ≤ 2 * v.length ∧
    v.sum + r.sum = 3 * v.length ∧
    (f v + f r = 1 ∨ f v + f r = 2) ∧
    f v - f r = v.foldr (fun (b : ℕ) (z : ℤ) => 2 * (b : ℤ) - 3 - z) 0 ∧
    r.foldr (fun b (z : ℤ) => if b = 1 then 1 + z else -z) 1 =
      v.foldr (fun b (z : ℤ) => if b = 2 then 1 + z else -z) 1 := by
  induction v with
  | nil => simp
  | cons b v ih =>
    obtain ⟨hb, hv'⟩ := List.forall_mem_cons.mp hv
    obtain ⟨hr, h₁, h₂, h₃, hp, hf, hg⟩ := ih hv'
    dsimp only at hp hf ⊢
    simp only [List.map_cons, List.forall_mem_cons, List.length_cons, List.sum_cons,
      List.foldr_cons, hg]
    refine ⟨⟨by omega, hr⟩, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rcases hb with rfl | rfl <;> norm_num

private lemma signed_pair (l r a : ℤ) (h : l + r = -1 ∨ l + r = 0) (e : l - r = a) :
    (l : ℝ)^2 + (r : ℝ)^2 ≤ (a : ℝ)^2 ∧
    (a : ℝ)^2 ≤ 2 * ((l : ℝ)^2 + (r : ℝ)^2) := by
  have op : l * r ≤ 0 := by
    rcases lt_or_ge l 0 with hl | hl
    · exact mul_nonpos_of_nonpos_of_nonneg hl.le (by omega)
    · exact mul_nonpos_of_nonneg_of_nonpos hl (by omega)
  have op' : (l : ℝ) * r ≤ 0 := by exact_mod_cast op
  subst a
  push_cast
  constructor <;> nlinarith only [op', sq_nonneg ((l : ℝ) + r)]

/- Two successive uses of the sibling identities turn the four squared
   discrepancies of the grandchildren into two counts on the parent,
   up to a factor of two. Integrality matters in signed_pair above. -/
private lemma siblings (v l r : List ℕ) (hv : ∀ a ∈ v, a = 1 ∨ a = 2)
    (h : let branch := fun s w : List ℕ =>
           w.head? = some 1 ∧ (∀ a ∈ w, a = 1 ∨ a = 2) ∧ lengths w = 1 :: (s ++ [1])
         branch v l ∧ branch (v.map fun a => 3-a) r) :
    let X := fun w : List ℕ => (w.length : ℝ) + 4
    let D := fun w : List ℕ => 2 * (w.sum : ℤ) - 3 * (w.length : ℤ)
    let A := fun w : List ℕ => w.foldr (fun (b : ℕ) (z : ℤ) => 2 * (b : ℤ) - 3 - z) 0
    let T := fun c (w : List ℕ) => 1 + w.foldr (fun b (z : ℤ) => if b = c then 1 + z else -z) 1
    X v ≤ X l ∧ X v ≤ X r ∧ X l + X r = 3 * X v ∧ X l - X r = (D v : ℝ) ∧
    ((D l : ℝ)^2 + (D r : ℝ)^2 ≤ (A v : ℝ)^2 ∧
      (A v : ℝ)^2 ≤ 2 * ((D l : ℝ)^2 + (D r : ℝ)^2)) ∧
    A l = -T 1 v ∧ A r = -T 2 v := by
  obtain ⟨hc, hlo, hhi, hsum, hp, hf, hg⟩ := flip_runs v hv
  obtain ⟨ll, dl, al⟩ := branch_runs v l hv h.1
  obtain ⟨lr, dr, ar⟩ := branch_runs _ r hc h.2
  rw [hg] at ar
  dsimp only at hp hf ⊢
  refine ⟨?_, ?_, ?_, ?_, signed_pair _ _ _ ?_ ?_, al, ar⟩
  · norm_cast; omega
  · norm_cast; omega
  · norm_cast; omega
  · have he : (l.length : ℤ) + 4 - ((r.length : ℤ) + 4) =
        2 * (v.sum : ℤ) - 3 * (v.length : ℤ) := by omega
    exact_mod_cast he
  · omega
  · omega

/- A quantitative version of the parent reduction's pairMass. The
   two tangent bounds below come from Bernoulli at p and at p/2.
   Symmetrizing cancels the linear term exactly. -/
private lemma tangent {p t : ℝ} (lo : 1 ≤ p) (hi : p ≤ 2)
    (ht : -(1/3) ≤ t) (ht' : t ≤ 1/3) :
    1 - p*t + t^2/2 ≤ (1+t)^(-p) ∧ (1+t)^(-p) ≤ 1 - p*t + 9*t^2 := by
  have h : 0 < 1+t := by linarith
  let a := (1+t)⁻¹
  have ha : 0 < a := inv_pos.mpr h
  have low := one_add_mul_self_le_rpow_one_add (show -1 ≤ a-1 by linarith) lo
  have high := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ a^2-1 by linarith [sq_nonneg a])
    (show 0 ≤ p/2 by linarith) (show p/2 ≤ 1 by linarith)
  rw [show 1 + (a-1) = a by ring] at low
  rw [show 1 + (a^2-1) = a^2 by ring, ← Real.rpow_two, ← Real.rpow_mul ha.le,
    show 2*(p/2) = p by ring, Real.rpow_two] at high
  rw [Real.rpow_neg h.le, ← Real.inv_rpow h.le]
  constructor
  · apply le_trans _ low
    have h₁ : t^2/2 ≤ p * (a - 1 + t) := by
      rw [show a - 1 + t = t^2/(1+t) by dsimp only [a]; field_simp; ring, ← mul_div_assoc]
      apply (le_div_iff₀ h).mpr
      nlinarith only [mul_nonneg (sq_nonneg t) (show 0 ≤ 2*p - (1+t) by linarith)]
    linarith only [h₁]
  · apply le_trans high
    have h₂ : p/2 * (a^2 - 1 + 2*t) ≤ 9*t^2 := by
      rw [show a^2 - 1 + 2*t = (3+2*t)*t^2/(1+t)^2 by
        dsimp only [a]; field_simp; ring, ← mul_div_assoc]
      apply (div_le_iff₀ (sq_pos_of_pos h)).mpr
      have hu : p/2 * (3+2*t) ≤ 9*(1+t)^2 := by
        calc
          p/2 * (3+2*t) ≤ 1 * 4 := mul_le_mul (by linarith) (by linarith) (by linarith) zero_le_one
          _ ≤ 9*(1+t)^2 := by nlinarith [show 2/3 ≤ 1+t by linarith]
      nlinarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg t)]
    linarith only [h₂]

private lemma mass_gap {p x y z : ℝ} (critical : (3/2 : ℝ)^p = 2)
    (hz : 0 < z) (hx : z ≤ x) (hy : z ≤ y) (bal : x + y = 3*z) :
    let g := x^(-p) + y^(-p) - z^(-p)
    let q := (x-y)^2 * z^(-p-2)
    g ≤ q ∧ q ≤ 18*g := by
  have mono {u v : ℝ} := Real.rpow_le_rpow_left_iff (x := 3/2) (y := u) (z := v) (by norm_num)
  have lo : 1 ≤ p := mono.mp (by rw [critical, Real.rpow_one]; norm_num)
  have hi : p ≤ 2 := mono.mp (by rw [critical, Real.rpow_two]; norm_num)
  let t := (x-y) / (3*z)
  have ht : -(1/3) ≤ t := (le_div_iff₀ (by positivity : 0 < 3*z)).mpr (by linarith)
  have ht' : t ≤ 1/3 := (div_le_iff₀ (by positivity : 0 < 3*z)).mpr (by linarith)
  obtain ⟨xl, xu⟩ := tangent lo hi ht ht'
  obtain ⟨yl, yu⟩ := tangent (t := -t) lo hi (by linarith) (by linarith)
  have half : (3/2*z)^(-p) = z^(-p)/2 := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3/2) hz.le,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3/2), critical]
    ring
  have eqx : x^(-p) = z^(-p)/2 * (1+t)^(-p) := by
    rw [← half, ← Real.mul_rpow (by positivity) (by linarith : 0 ≤ 1+t)]
    congr 1
    dsimp only [t]; field_simp; linarith
  have eqy : y^(-p) = z^(-p)/2 * (1+ -t)^(-p) := by
    rw [← half, ← Real.mul_rpow (by positivity) (by linarith : 0 ≤ 1+ -t)]
    congr 1
    dsimp only [t]; field_simp; linarith
  have eqq : (x-y)^2 * z^(-p-2) = 9*z^(-p)*t^2 := by
    rw [Real.rpow_sub hz, Real.rpow_two]
    dsimp only [t]; field_simp; ring
  dsimp only
  rw [eqx, eqy, eqq]
  have hp : 0 ≤ z^(-p) := by positivity
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (add_le_add xu yu) hp]
  · linarith only [mul_le_mul_of_nonneg_left (add_le_add xl yl) hp]

/- Assign a word of shifted length X to the interval [(3/2)^k,(3/2)^(k+1)).
   Both endpoints can be tested over ℕ. The crude doubling bound on X
   is enough to keep the search finite. -/
private lemma scale (n d : ℕ) (h : (n : ℝ) + 4 ≤ 4 * 2^d) :
    let k := Nat.findGreatest (fun r => 3^r ≤ 2^r * (n+4)) (2*d+4)
    (3/2 : ℝ)^k ≤ (n : ℝ) + 4 ∧ (n : ℝ) + 4 < (3/2 : ℝ)^(k+1) := by
  let P := fun r : ℕ => 3^r ≤ 2^r * (n+4)
  have test (r : ℕ) : (3/2 : ℝ)^r ≤ (n : ℝ) + 4 ↔ P r := by
    rw [div_pow, div_le_iff₀ (by positivity), mul_comm]
    dsimp only [P]; norm_cast
  have cap : (n : ℝ) + 4 < (3/2 : ℝ)^(2*d+4) := by
    rw [pow_add, pow_mul, mul_comm]
    apply h.trans_lt
    exact mul_lt_mul_of_pos_of_nonneg' (by norm_num)
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)
  let k := Nat.findGreatest P (2*d+4)
  have hk : k ≤ 2*d+4 := Nat.findGreatest_le _
  have lower : (3/2 : ℝ)^k ≤ (n : ℝ) + 4 :=
    (test k).mpr (Nat.findGreatest_spec (Nat.zero_le _) (by simp [P]))
  have lt : k < 2*d+4 := lt_of_le_of_ne hk fun eq => by rw [eq] at lower; exact cap.not_ge lower
  refine ⟨lower, lt_of_not_ge fun tooSmall => ?_⟩
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) lt ((test (k+1)).mp tooSmall)

private lemma scale_weight {p x z : ℝ} (critical : (3/2 : ℝ)^p = 2)
    (k : ℕ) (h : (3/2 : ℝ)^k ≤ x ∧ x < (3/2 : ℝ)^(k+1)) (lo : x ≤ z) (hi : z ≤ 4*x) :
    z^(-p-2) ≤ (2/9 : ℝ)^k ∧ (2/9 : ℝ)^k ≤ 2048*z^(-p-2) := by
  have hp : 0 ≤ p := (Real.rpow_le_rpow_left_iff (x := 3/2) (by norm_num)).mp
    (by rw [critical, Real.rpow_zero]; norm_num)
  have eq (m : ℕ) : ((3/2 : ℝ)^m)^(-p-2) = (2/9 : ℝ)^m := by
    have h₃ : (0 : ℝ) < 3/2 := by norm_num
    rw [← Real.rpow_natCast_mul h₃.le, mul_comm, Real.rpow_mul_natCast h₃.le,
      Real.rpow_sub h₃, Real.rpow_neg h₃.le, critical, Real.rpow_two]
    norm_num
  have hz : (3/2 : ℝ)^k ≤ z := h.1.trans lo
  have hz' : z ≤ (3/2 : ℝ)^(k+5) := by
    rw [show k+5 = k+1+4 by omega, pow_add, mul_comm]
    exact hi.trans (mul_le_mul (by norm_num) h.2.le (le_trans (by positivity) h.1) (by positivity))
  have hn : -p-2 ≤ 0 := by linarith
  constructor
  · rw [← eq k]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hz hn
  · have hh := Real.rpow_le_rpow_of_nonpos
      (lt_of_lt_of_le (by positivity) hz) hz' hn
    rw [eq, pow_add] at hh
    linarith only [hh, show 0 ≤ (2/9 : ℝ)^k by positivity]

private lemma rescale {g b y W : ℝ} (gap : g ≤ b^2*y ∧ b^2*y ≤ 18*g)
    (weights : y ≤ W ∧ W ≤ 2048*y) :
    g ≤ b^2*W ∧ b^2*W ≤ 36864*g := by
  refine ⟨gap.1.trans (mul_le_mul_of_nonneg_left weights.1 (sq_nonneg b)), ?_⟩
  linarith only [gap.2, mul_le_mul_of_nonneg_left weights.2 (sq_nonneg b)]

private lemma collect_pair {g h b c a W : ℝ} (hw : 0 ≤ W)
    (pair : b^2 + c^2 ≤ a^2 ∧ a^2 ≤ 2*(b^2 + c^2))
    (left : g ≤ b^2*W ∧ b^2*W ≤ 36864*g)
    (right : h ≤ c^2*W ∧ c^2*W ≤ 36864*h) :
    g+h ≤ a^2*W ∧ a^2*W ≤ 73728*(g+h) := by
  constructor
  · linarith only [left.1, right.1, mul_le_mul_of_nonneg_right pair.1 hw]
  · linarith only [left.2, right.2, mul_le_mul_of_nonneg_right pair.2 hw]

private lemma split_level (f : ℕ → ℝ) (d : ℕ) :
    ∑ j ∈ range (2^(d+1)), f j = ∑ j ∈ range (2^d), (f j + f (2^d+j)) := by
  rw [pow_succ, Nat.mul_two, sum_range_add, sum_add_distrib]

/- Reindex twice, then telescope. The two initial levels that do not
   participate are absorbed into the bound in the reverse implication. -/
private lemma telescope (V A B : ℕ → ℕ → ℝ) (ha : ∀ d j, 0 ≤ A d j)
    (hb : ∀ d j, 0 ≤ B d j)
    (step : let G := fun m i => V (m+1) i + V (m+1) (2^m+i) - V m i
            let R := fun m i => G (m+1) i + G (m+1) (2^m+i)
            ∀ d j : ℕ, j < 2^d →
              let F := R (d+1) j + R (d+1) (2^d+j)
              F ≤ A d j + B d j ∧ A d j + B d j ≤ 73728*F) :
    (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, ∑ j ∈ range (2^d), V d j ≤ C) ↔
    (∃ C : ℝ, ∀ N : ℕ, (∑ d ∈ range N, ∑ j ∈ range (2^d), A d j) ≤ C) ∧
    (∃ C : ℝ, ∀ N : ℕ, (∑ d ∈ range N, ∑ j ∈ range (2^d), B d j) ≤ C) := by
  let M := fun d => ∑ j ∈ range (2^d), V d j
  let G := fun m i => V (m+1) i + V (m+1) (2^m+i) - V m i
  let R := fun m i => G (m+1) i + G (m+1) (2^m+i)
  let F := fun d j => R (d+1) j + R (d+1) (2^d+j)
  let S := fun (f : ℕ → ℕ → ℝ) N => ∑ d ∈ range N, ∑ j ∈ range (2^d), f d j
  have level (d : ℕ) : M (d+3) - M (d+2) = ∑ j ∈ range (2^d), F d j := by
    dsimp only [M]
    rw [split_level _ (d+2), ← sum_sub_distrib]
    change ∑ j ∈ range (2^(d+2)), G (d+2) j = _
    rw [split_level _ (d+1)]
    exact split_level (R (d+1)) d
  have total (N : ℕ) : M (N+2) - M 2 = S F N := by
    dsimp only [S]
    simp_rw [← level]
    exact (sum_range_sub (fun d => M (d+2)) N).symm
  have bounds (N : ℕ) : M (N+2) - M 2 ≤ S A N + S B N ∧
      S A N + S B N ≤ 73728*(M (N+2) - M 2) := by
    rw [total]
    dsimp only [S]
    rw [← sum_add_distrib, mul_sum]
    constructor
    · refine sum_le_sum fun d _ => ?_
      rw [← sum_add_distrib]
      exact sum_le_sum fun j hj => (step d j (mem_range.mp hj)).1
    · refine sum_le_sum fun d _ => ?_
      rw [← sum_add_distrib, mul_sum]
      exact sum_le_sum fun j hj => (step d j (mem_range.mp hj)).2
  constructor
  · rintro ⟨C, _, hc⟩
    have joint (N : ℕ) : S A N + S B N ≤ 73728*(C - M 2) :=
      (bounds N).2.trans (mul_le_mul_of_nonneg_left
        (sub_le_sub (hc (N+2)) (le_refl (M 2))) (by norm_num))
    constructor
    · exact ⟨_, fun N => le_trans (le_add_of_nonneg_right
        (sum_nonneg fun d _ => sum_nonneg fun j _ => hb d j)) (joint N)⟩
    · exact ⟨_, fun N => le_trans (le_add_of_nonneg_left
        (sum_nonneg fun d _ => sum_nonneg fun j _ => ha d j)) (joint N)⟩
  · rintro ⟨⟨a, aBound⟩, ⟨b, bBound⟩⟩
    refine ⟨max 1 (max (M 0) (max (M 1) (a+b+M 2))),
      zero_lt_one.trans_le (le_max_left _ _), ?_⟩
    intro d
    apply le_max_of_le_right
    match d with
    | 0 => exact le_max_left _ _
    | 1 => exact le_max_of_le_right (le_max_left _ _)
    | N+2 =>
      apply le_max_of_le_right
      apply le_max_of_le_right
      exact sub_le_iff_le_add.mp ((bounds N).1.trans (add_le_add (aBound N) (bBound N)))

/- At truncation N a common denominator 9^(2N+4) works for both counts.
   The bound can also be rounded up to a natural number, with no loss
   in the converse direction. -/
private lemma clear_denominators (A : ℕ → ℕ → ℤ) (k : ℕ → ℕ → ℕ)
    (cap : ∀ d j, k d j ≤ 2*d+4) :
    (∃ C : ℝ, ∀ N : ℕ, (∑ d ∈ range N, ∑ j ∈ range (2^d),
      (A d j : ℝ)^2 * (2/9 : ℝ)^(k d j)) ≤ C) ↔
    (∃ C : ℕ, ∀ N : ℕ, (∑ d ∈ range N, ∑ j ∈ range (2^d),
      (A d j).natAbs^2 * 2^(k d j) * 9^(2*N+4-k d j)) ≤ C * 9^(2*N+4)) := by
  let S := fun N => ∑ d ∈ range N, ∑ j ∈ range (2^d), (A d j : ℝ)^2 * (2/9 : ℝ)^(k d j)
  let U := fun N => ∑ d ∈ range N, ∑ j ∈ range (2^d),
      (A d j).natAbs^2 * 2^(k d j) * 9^(2*N+4-k d j)
  have eq (N : ℕ) : (U N : ℝ) = S N * 9^(2*N+4) := by
    dsimp only [U, S]
    push_cast
    simp only [sum_mul]
    refine sum_congr rfl fun d hd => sum_congr rfl fun j _ => ?_
    have hk : k d j ≤ 2*N+4 := (cap d j).trans (by rw [mem_range] at hd; omega)
    rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow, div_pow,
      pow_sub₀ (9 : ℝ) (by norm_num) hk]
    ring
  have test (C N : ℕ) : U N ≤ C * 9^(2*N+4) ↔ S N ≤ (C : ℝ) := by
    rw [← Nat.cast_le (α := ℝ), eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_iff_of_pos_right (by positivity)
  constructor
  · rintro ⟨B, bound⟩
    obtain ⟨C, hc⟩ := exists_nat_gt B
    exact ⟨C, fun N => (test C N).mpr ((bound N).trans hc.le)⟩
  · rintro ⟨C, bound⟩
    exact ⟨C, fun N => (test C N).mp (bound N)⟩

private lemma children {d i : ℕ} (hi : i < 2^d) :
    i < 2^(d+1) ∧ 2^d+i < 2^(d+1) := by
  rw [pow_succ]
  omega

section

variable (u : ℕ → ℕ → List ℕ)
  (tree : let branch := fun v w : List ℕ =>
            w.head? = some 1 ∧ (∀ a ∈ w, a = 1 ∨ a = 2) ∧ lengths w = 1 :: (v ++ [1])
          u 0 0 = [] ∧ ∀ d j : ℕ, j < 2^d →
            branch (u d j) (u (d+1) j) ∧
            branch ((u d j).map fun a => 3-a) (u (d+1) (2^d+j)))

include tree

private lemma tree_nodes (d j : ℕ) (hj : j < 2^d) :
    (∀ a ∈ u d j, a = 1 ∨ a = 2) ∧ ((u d j).length : ℝ) + 4 ≤ 4 * 2^d := by
  induction d generalizing j with
  | zero =>
    rw [pow_zero] at hj
    rw [show j = 0 by omega, tree.1]
    simp
  | succ d ih =>
    rw [pow_succ] at hj
    obtain ⟨i, hi, h⟩ : ∃ i < 2^d, j = i ∨ j = 2^d+i := by
      by_cases h : j < 2^d
      · exact ⟨j, h, Or.inl rfl⟩
      · exact ⟨j - 2^d, by omega, Or.inr (by omega)⟩
    obtain ⟨hb, hs⟩ := ih i hi
    have step := tree.2 d i hi
    obtain ⟨hl, hr, he, -⟩ := siblings _ _ _ hb step
    rw [pow_succ]
    rcases h with rfl | rfl
    · exact ⟨step.1.2.1, by linarith only [hs, hr, he]⟩
    · exact ⟨step.2.2.1, by linarith only [hs, hl, he]⟩

/- G is the local gain in inverse mass. R collects the gains of two
   children. The four gains two generations below a node are comparable
   to the two weighted parity counts on that node. -/
private lemma node_bound {p : ℝ} (critical : (3/2 : ℝ)^p = 2)
    (d j : ℕ) (hj : j < 2^d) :
    let V := fun m i => (((u m i).length : ℝ) + 4)^(-p)
    let G := fun m i => V (m+1) i + V (m+1) (2^m+i) - V m i
    let R := fun m i => G (m+1) i + G (m+1) (2^m+i)
    let T := fun c => 1 + (u d j).foldr (fun b (z : ℤ) => if b = c then 1 + z else -z) 1
    let k := Nat.findGreatest (fun r => 3^r ≤ 2^r * ((u d j).length+4)) (2*d+4)
    let E := fun c => (T c : ℝ)^2 * (2/9 : ℝ)^k
    let F := R (d+1) j + R (d+1) (2^d+j)
    F ≤ E 1 + E 2 ∧ E 1 + E 2 ≤ 73728*F := by
  intro V G R T k E F
  let X := fun m i => ((u m i).length : ℝ) + 4
  let D := fun m i => 2 * ((u m i).sum : ℤ) - 3 * ((u m i).length : ℤ)
  let A := fun m i => (u m i).foldr (fun (b : ℕ) (z : ℤ) => 2 * (b : ℤ) - 3 - z) 0
  let W := (2/9 : ℝ)^k
  have step (m i : ℕ) (hi : i < 2^m) :=
    siblings _ _ _ (tree_nodes u tree m i hi).1 (tree.2 m i hi)
  have band := scale _ d (tree_nodes u tree d j hj).2
  have unit (i : ℕ) (hi : i < 2^(d+2)) (h₁ : X d j ≤ X (d+2) i)
      (h₂ : X (d+2) i ≤ 4*X d j) :
      G (d+2) i ≤ (D (d+2) i : ℝ)^2*W ∧ (D (d+2) i : ℝ)^2*W ≤ 36864*G (d+2) i := by
    obtain ⟨hl, hr, hsum, hdiff, -⟩ := step (d+2) i hi
    have bound := mass_gap critical (by positivity) hl hr hsum
    dsimp only at bound
    rw [hdiff] at bound
    exact rescale bound (scale_weight critical k band h₁ h₂)
  have pair (i : ℕ) (hi : i < 2^(d+1)) (h₁ : X d j ≤ X (d+1) i)
      (h₂ : X (d+1) i ≤ 2*X d j) :
      R (d+1) i ≤ (A (d+1) i : ℝ)^2*W ∧ (A (d+1) i : ℝ)^2*W ≤ 73728*R (d+1) i := by
    obtain ⟨hl, hr, hsum, _, hp, -⟩ := step (d+1) i hi
    dsimp only [X] at h₂
    have left := unit i (children hi).1 (h₁.trans hl)
      (by dsimp only [X]; linarith only [h₂, hr, hsum])
    have right := unit _ (children hi).2 (h₁.trans hr)
      (by dsimp only [X]; linarith only [h₂, hl, hsum])
    exact collect_pair (by dsimp only [W]; positivity) hp left right
  obtain ⟨hl, hr, hsum, _, _, al, ar⟩ := step d j hj
  have left := pair j (children hj).1 hl (by dsimp only [X]; linarith only [hr, hsum])
  have right := pair _ (children hj).2 hr (by dsimp only [X]; linarith only [hl, hsum])
  change A (d+1) j = -T 1 at al
  change A (d+1) (2^d+j) = -T 2 at ar
  rw [al, Int.cast_neg, neg_sq] at left
  rw [ar, Int.cast_neg, neg_sq] at right
  refine ⟨add_le_add left.1 right.1, ?_⟩
  dsimp only [F]
  rw [mul_add]
  exact add_le_add left.2 right.2

private lemma tree_criterion :
    let T := fun c (w : List ℕ) =>
      1 + w.foldr (fun b (z : ℤ) => if b = c then 1 + z else -z) 1
    let test := fun c => ∃ C : ℕ, ∀ N : ℕ,
      (∑ d ∈ range N, ∑ j ∈ range (2^d),
        let w := u d j
        let k := Nat.findGreatest (fun r => 3^r ≤ 2^r * (w.length+4)) (2*d+4)
        (T c w).natAbs^2 * 2^k * 9^(2*N+4-k)) ≤ C * 9^(2*N+4)
    (∃ B : ℝ, 0 < B ∧ ∀ d : ℕ, (∑ j ∈ range (2^d),
      (((u d j).length : ℝ) + 4) ^ (-(Real.log 2 / Real.log (3/2)))) ≤ B) ↔
    test 1 ∧ test 2 := by
  intro T test
  let p := Real.log 2 / Real.log (3/2)
  have critical : (3/2 : ℝ)^p = 2 := by
    have hp : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3/2)]
    dsimp only [p]
    rw [mul_div_cancel₀ _ hp.ne', Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  let V := fun d j => (((u d j).length : ℝ) + 4)^(-p)
  let k := fun d j => Nat.findGreatest (fun r => 3^r ≤ 2^r * ((u d j).length+4)) (2*d+4)
  let A := fun c d j => T c (u d j)
  let E := fun c d j => (A c d j : ℝ)^2 * (2/9 : ℝ)^(k d j)
  have cap (d j : ℕ) : k d j ≤ 2*d+4 := Nat.findGreatest_le _
  have pos (c d j : ℕ) : 0 ≤ E c d j := by dsimp only [E]; positivity
  have eq := telescope V (E 1) (E 2) (pos 1) (pos 2) (node_bound u tree critical)
  exact eq.trans (and_congr (clear_denominators (A 1) k cap) (clear_denominators (A 2) k cap))

end

/-- Count ones with signs alternating at each two. Pad with a one at both ends. -/
def H1 : Prop :=
  let branch := fun v w : List ℕ =>
    w.head? = some 1 ∧ (∀ a ∈ w, a = 1 ∨ a = 2) ∧ lengths w = 1 :: (v ++ [1])
  ∀ u : ℕ → ℕ → List ℕ,
    (u 0 0 = [] ∧ ∀ d j : ℕ, j < 2^d →
      branch (u d j) (u (d+1) j) ∧
      branch ((u d j).map fun a => 3-a) (u (d+1) (2^d+j))) →
    let T := fun w : List ℕ =>
      1 + w.foldr (fun b (z : ℤ) => if b = 1 then 1 + z else -z) 1
    ∃ C : ℕ, ∀ N : ℕ,
      (∑ d ∈ range N, ∑ j ∈ range (2^d),
        let w := u d j
        let k := Nat.findGreatest (fun r => 3^r ≤ 2^r * (w.length+4)) (2*d+4)
        (T w).natAbs^2 * 2^k * 9^(2*N+4-k)) ≤ C * 9^(2*N+4)

/-- Count twos with signs alternating at each one. Pad with a two at both ends. -/
def H2 : Prop :=
  let branch := fun v w : List ℕ =>
    w.head? = some 1 ∧ (∀ a ∈ w, a = 1 ∨ a = 2) ∧ lengths w = 1 :: (v ++ [1])
  ∀ u : ℕ → ℕ → List ℕ,
    (u 0 0 = [] ∧ ∀ d j : ℕ, j < 2^d →
      branch (u d j) (u (d+1) j) ∧
      branch ((u d j).map fun a => 3-a) (u (d+1) (2^d+j))) →
    let T := fun w : List ℕ =>
      1 + w.foldr (fun b (z : ℤ) => if b = 2 then 1 + z else -z) 1
    ∃ C : ℕ, ∀ N : ℕ,
      (∑ d ∈ range N, ∑ j ∈ range (2^d),
        let w := u d j
        let k := Nat.findGreatest (fun r => 3^r ≤ 2^r * (w.length+4)) (2*d+4)
        (T w).natAbs^2 * 2^k * 9^(2*N+4-k)) ≤ C * 9^(2*N+4)

theorem main : H1 → H2 → OMA.R_smooth_words_complexity_R1.H2 := by
  intro h₁ h₂ u tree
  exact (tree_criterion u tree).mpr ⟨h₁ u tree, h₂ u tree⟩

/-- Both bounds are also necessary for the inverse-moment estimate. -/
theorem parity_criterion : OMA.R_smooth_words_complexity_R1.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro h
    exact ⟨fun u tree => ((tree_criterion u tree).mp (h u tree)).1,
      fun u tree => ((tree_criterion u tree).mp (h u tree)).2⟩
  · exact fun h => main h.1 h.2

end OMA.R_smooth_words_complexity_R1_H2_R1
