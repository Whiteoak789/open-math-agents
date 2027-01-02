import OMAReductions.R_OeisA228624_conjecture_2_R1_H1_R1_H2_R1

-- Step OeisA228624.conjecture_2.R1.H1.R1.H2.R1.H1
-- Credit: @Cube-Oakley
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA228624.conjecture_2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)
-- Credit: @chelindos-eng (two-vector Hankel invertibility criterion and bit-parallel checker)
-- 30 new certificates cover every n with 476 < n ≤ 952, with cubes up to 12^3.

namespace CubeHankel228624

private def cubeList : List ℕ := [8, 27, 64, 125, 216, 343, 512, 729, 1000, 1331, 1728]

private lemma exists_cube_iff {s : ℕ} (hlo : 2 ≤ s) (hhi : s < 2197) :
    (∃ m ≤ s, m ^ 3 = s) ↔ s ∈ cubeList := by
  constructor
  · rintro ⟨m, _, rfl⟩
    have hm1 : 2 ≤ m := by
      by_contra h
      have : m ≤ 1 := by omega
      have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl <;> omega
    have hm2 : m < 13 := by
      by_contra h
      have : 13 ≤ m := by omega
      have hpow : 13 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left this 3
      omega
    interval_cases m <;> simp [cubeList]
  · intro hs
    simp only [cubeList, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨2, by norm_num⟩, ⟨3, by norm_num⟩, ⟨4, by norm_num⟩, ⟨5, by norm_num⟩, ⟨6, by norm_num⟩, ⟨7, by norm_num⟩, ⟨8, by norm_num⟩, ⟨9, by norm_num⟩, ⟨10, by norm_num⟩, ⟨11, by norm_num⟩, ⟨12, by norm_num⟩]

private def hval (t : ℕ) : ZMod 2 :=
  if t + 2 ∈ cubeList then 1 else 0

private def Hmat (k : ℕ) : Matrix (Fin k) (Fin k) (ZMod 2) :=
  fun i j => hval (i.val + j.val)

private lemma cube_mat_eq (k : ℕ) (hk : k ≤ 952) :
    (fun i j : Fin k => if ∃ m ≤ i.val + j.val + 2, m ^ 3 = i.val + j.val + 2
      then (1 : ZMod 2) else 0) = Hmat k := by
  ext i j
  simp only [Hmat, hval, exists_cube_iff (s := i.val + j.val + 2) (by omega) (by omega)]

/-- Two-vector Hankel invertibility criterion over `ZMod 2`. -/
private lemma hankel_det_ne_zero (k : ℕ) (hk : 0 < k) (h : ℕ → ZMod 2)
    (u q : Fin k → ZMod 2)
    (hu : ∀ i : Fin k, ∑ j : Fin k, h (i.val + j.val) * u j =
      if i.val = k - 1 then 1 else 0)
    (hq : ∀ i : Fin k, ∑ j : Fin k, h (i.val + j.val) * q j = -h (i.val + k)) :
    (Matrix.of (fun i j : Fin k => h (i.val + j.val))).det ≠ 0 := by
  have hcol : ∀ d : ℕ, d < k →
      ∃ v : Fin k → ZMod 2, ∀ i : Fin k, ∑ j : Fin k, h (i.val + j.val) * v j =
        if i.val = k - 1 - d then 1 else 0 := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨u, ?_⟩
      simpa using hu
    | succ d ih =>
      intro hd
      obtain ⟨v, hv⟩ := ih (by omega)
      let v' : Fin k → ZMod 2 := fun j =>
        (if hj : 0 < j.val then v ⟨j.val - 1, by omega⟩ else 0) - v ⟨k - 1, by omega⟩ * q j
      let c : ZMod 2 := ∑ j : Fin k, h (k - 1 + j.val) * v' j
      refine ⟨fun j => v' j - c * u j, fun i => ?_⟩
      have hsplit : ∑ j : Fin k, h (i.val + j.val) * (v' j - c * u j) =
          (∑ j : Fin k, h (i.val + j.val) * v' j) -
            c * (∑ j : Fin k, h (i.val + j.val) * u j) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm]
      rw [hsplit, hu i]
      by_cases hi : i.val = k - 1
      · have hne : k - 1 ≠ k - 1 - (d + 1) := by omega
        simp only [hi, ↓reduceIte, mul_one, if_neg hne]
        change c - c = 0
        exact sub_self c
      · have hilt : i.val + 1 < k := by omega
        simp only [hi, ↓reduceIte, mul_zero, sub_zero]
        have hv' : ∑ j : Fin k, h (i.val + j.val) * v' j =
            (∑ j : Fin k, h (i.val + j.val) *
              (if hj : 0 < j.val then v ⟨j.val - 1, by omega⟩ else 0)) -
            v ⟨k - 1, by omega⟩ * (∑ j : Fin k, h (i.val + j.val) * q j) := by
          simp_rw [v', mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm]
        rw [hv', hq i]
        have hshift :
            (∑ j : Fin k, h (i.val + j.val) *
              (if hj : 0 < j.val then v ⟨j.val - 1, by omega⟩ else 0)) +
            h (i.val + k) * v ⟨k - 1, by omega⟩ =
            ∑ m : Fin k, h (i.val + 1 + m.val) * v m := by
          let f : Fin k → ZMod 2 := fun m => h (i.val + 1 + m.val) * v m
          have hlhs : ∑ j : Fin k, h (i.val + j.val) *
              (if hj : 0 < j.val then v ⟨j.val - 1, by omega⟩ else 0) =
              ∑ m : Fin k, if m.val < k - 1 then f m else 0 := by
            have h1 : ∀ j : Fin k,
                h (i.val + j.val) * (if hj : 0 < j.val then v ⟨j.val - 1, by omega⟩ else 0) =
                if hj : 0 < j.val then h (i.val + 1 + (j.val - 1)) * v ⟨j.val - 1, by omega⟩
                else 0 := by
              intro j
              by_cases hj : 0 < j.val
              · simp only [hj, ↓reduceDIte]
                have : i.val + j.val = i.val + 1 + (j.val - 1) := by omega
                rw [this]
              · simp [hj]
            simp_rw [h1]
            let g : ℕ → ZMod 2 := fun m =>
              if hm : m < k then h (i.val + 1 + m) * v ⟨m, hm⟩ else 0
            have eq1 : ∑ j : Fin k, (if hj : 0 < j.val then
                h (i.val + 1 + (j.val - 1)) * v ⟨j.val - 1, by omega⟩ else 0) =
                ∑ j ∈ Finset.range k, if 0 < j then g (j - 1) else 0 := by
              rw [← Fin.sum_univ_eq_sum_range]
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hj : 0 < j.val
              · simp only [hj, ↓reduceDIte, ↓reduceIte, g]
                have hlt' : j.val - 1 < k := by omega
                simp [hlt']
              · simp [hj]
            have eq2 : ∑ m : Fin k, (if m.val < k - 1 then f m else 0) =
                ∑ m ∈ Finset.range (k - 1), g m := by
              have hr : ∑ m ∈ Finset.range k, (if m < k - 1 then g m else 0) =
                  ∑ m ∈ Finset.range (k - 1), g m := by
                rw [← Finset.sum_filter]
                congr 1
                ext m
                simp only [Finset.mem_filter, Finset.mem_range]
                omega
              rw [← hr, ← Fin.sum_univ_eq_sum_range]
              refine Finset.sum_congr rfl fun m _ => ?_
              by_cases hm : m.val < k - 1
              · simp [hm, f, g, m.isLt]
              · simp [hm]
            rw [eq1, eq2]
            have hk_eq : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk_eq, Finset.sum_range_succ']
            simp only [lt_self_iff_false, ↓reduceIte, add_zero, Nat.succ_pos', Nat.add_sub_cancel]
          rw [hlhs]
          have hlast : ∑ m : Fin k, f m =
              (∑ m : Fin k, if m.val < k - 1 then f m else 0) + f ⟨k - 1, by omega⟩ := by
            have : ∀ m : Fin k, f m = (if m.val < k - 1 then f m else 0) +
                (if m.val = k - 1 then f m else 0) := by
              intro m
              by_cases hm : m.val < k - 1
              · have hne' : m.val ≠ k - 1 := by omega
                simp [hm, hne']
              · have heq' : m.val = k - 1 := by omega
                simp [heq']
            rw [show (∑ m : Fin k, f m) = ∑ m : Fin k,
                ((if m.val < k - 1 then f m else 0) + (if m.val = k - 1 then f m else 0)) from
                Finset.sum_congr rfl fun m _ => this m, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
            · simp
            · intro m _ hm
              have : m.val ≠ k - 1 := fun h => hm (Fin.ext h)
              simp [this]
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
          have hf_last : f ⟨k - 1, by omega⟩ = h (i.val + k) * v ⟨k - 1, by omega⟩ := by
            simp only [f]
            congr 2
            omega
          rw [hlast, hf_last]
        have hsub : (∑ j : Fin k, h (i.val + j.val) *
            (if hj : 0 < j.val then v ⟨j.val - 1, by omega⟩ else 0)) -
            v ⟨k - 1, by omega⟩ * -h (i.val + k) =
            (∑ j : Fin k, h (i.val + j.val) *
              (if hj : 0 < j.val then v ⟨j.val - 1, by omega⟩ else 0)) +
            h (i.val + k) * v ⟨k - 1, by omega⟩ := by ring
        rw [hsub, hshift, hv ⟨i.val + 1, hilt⟩]
        by_cases heq : i.val = k - 1 - (d + 1)
        · have h1 : i.val + 1 = k - 1 - d := by omega
          rw [if_pos h1, if_pos heq]
        · have h1 : i.val + 1 ≠ k - 1 - d := by omega
          rw [if_neg h1, if_neg heq]
  let B : Matrix (Fin k) (Fin k) (ZMod 2) := fun j r =>
    Classical.choose (hcol (k - 1 - r.val) (by omega)) j
  have hHB : Matrix.of (fun i j : Fin k => h (i.val + j.val)) * B = 1 := by
    ext i r
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hr := Classical.choose_spec (hcol (k - 1 - r.val) (by omega)) i
    simp only [Matrix.of_apply, B] at hr ⊢
    rw [hr]
    have hidx : k - 1 - (k - 1 - r.val) = r.val := by omega
    rw [hidx]
    by_cases h_eq : i = r
    · subst h_eq; simp
    · have : i.val ≠ r.val := Fin.val_ne_of_ne h_eq
      simp [h_eq, this]
  intro h0
  have hdet := congrArg Matrix.det hHB
  rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at hdet
  exact zero_ne_one hdet

private def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

private lemma b2z_xor (a b : Bool) : b2z (xor a b) = b2z a + b2z b := by
  cases a <;> cases b <;> decide

private lemma b2z_foldl_xor (l : List Bool) (init : Bool) :
    b2z (l.foldl xor init) = b2z init + (l.map b2z).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, b2z_xor, add_assoc]

private lemma testBit_foldl_xor {α : Type*} (l : List α) (f : α → ℕ) (init i : ℕ) :
    (l.foldl (fun acc x => acc ^^^ f x) init).testBit i =
      l.foldl (fun b x => xor b ((f x).testBit i)) (init.testBit i) := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_xor]

private def shiftTerm (r k c : ℕ) : ℕ :=
  if c ≤ k + 1 then r >>> (k + 1 - c) else r <<< (c - k - 1)

private def applyCubes (r k : ℕ) : ℕ :=
  (cubeList.foldl (fun acc c => acc ^^^ shiftTerm r k c) 0) &&& ((1 <<< k) - 1)

private def rhsQ (k : ℕ) : ℕ :=
  cubeList.foldl (fun acc c => if k + 2 ≤ c ∧ c < 2 * k + 2 then acc ^^^ (1 <<< (c - k - 2)) else acc) 0

private lemma testBit_shiftTerm {r k c i : ℕ} (hr : r < 2 ^ k) (hi : i < k) :
    (shiftTerm r k c).testBit i =
      (if i + 2 ≤ c ∧ c - i - 2 < k then r.testBit (k - 1 - (c - i - 2)) else false) := by
  unfold shiftTerm
  by_cases hc : c ≤ k + 1
  · simp only [hc, ↓reduceIte, Nat.testBit_shiftRight]
    by_cases hcond : i + 2 ≤ c
    · have hj : c - i - 2 < k := by omega
      simp only [hcond, hj, and_self, ↓reduceIte]
      congr 1; omega
    · have hnot : ¬ (i + 2 ≤ c ∧ c - i - 2 < k) := fun h => hcond h.1
      simp only [hnot, ↓reduceIte]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) (by omega)))
  · simp only [hc, ↓reduceIte, Nat.testBit_shiftLeft]
    by_cases hge : c - k - 1 ≤ i
    · have hcond : i + 2 ≤ c ∧ c - i - 2 < k := by omega
      simp only [hcond, and_self, ↓reduceIte, ge_iff_le, hge, decide_true, Bool.true_and]
      congr 1; omega
    · have hnot : ¬ (i + 2 ≤ c ∧ c - i - 2 < k) := by omega
      simp only [hnot, ↓reduceIte, ge_iff_le, hge, decide_false, Bool.false_and]

private lemma testBit_applyCubes {r k i : ℕ} (hr : r < 2 ^ k) (hi : i < k) :
    b2z ((applyCubes r k).testBit i) =
      ∑ j : Fin k, hval (i + j.val) * b2z (r.testBit (k - 1 - j.val)) := by
  unfold applyCubes
  rw [Nat.testBit_and]
  have hmask : ((1 <<< k) - 1).testBit i = true := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  rw [hmask, Bool.and_true, testBit_foldl_xor, Nat.zero_testBit]
  have hmap_eq : ∀ (l : List ℕ) (init : Bool),
      l.foldl (fun b c => xor b ((shiftTerm r k c).testBit i)) init =
        (l.map (fun c => (shiftTerm r k c).testBit i)).foldl xor init := by
    intro l init
    induction l generalizing init with
    | nil => rfl
    | cons a t ih => simp only [List.foldl_cons, List.map_cons]; exact ih _
  rw [hmap_eq, b2z_foldl_xor]
  rw [show b2z false = 0 from rfl, zero_add, List.map_map]
  have hnodup : cubeList.Nodup := by decide
  rw [show (cubeList.map (b2z ∘ fun c => (shiftTerm r k c).testBit i)).sum =
      (cubeList.map (fun c => b2z ((shiftTerm r k c).testBit i))).sum from rfl,
      ← List.sum_toFinset (fun c => b2z ((shiftTerm r k c).testBit i)) hnodup]
  have hterm : ∀ c ∈ cubeList.toFinset,
      b2z ((shiftTerm r k c).testBit i) =
        if i + 2 ≤ c ∧ c - i - 2 < k then b2z (r.testBit (k - 1 - (c - i - 2))) else 0 := by
    intro c _
    rw [testBit_shiftTerm hr hi]
    split <;> simp [b2z]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hrhs : ∑ j : Fin k, hval (i + j.val) * b2z (r.testBit (k - 1 - j.val)) =
      ∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j => i + j.val + 2 ∈ cubeList),
        b2z (r.testBit (k - 1 - j.val)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold hval
    by_cases hc : i + j.val + 2 ∈ cubeList <;> simp [hc]
  rw [hrhs]
  refine Finset.sum_bij (fun c hc => ⟨c - i - 2, by
      simp only [Finset.mem_filter, List.mem_toFinset] at hc; omega⟩) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at hc ⊢
    have heq : i + (c - i - 2) + 2 = c := by omega
    rw [heq]; exact hc.1
  · intro c₁ hc₁ c₂ hc₂ heq
    simp only [Finset.mem_filter, List.mem_toFinset] at hc₁ hc₂
    have hv : c₁ - i - 2 = c₂ - i - 2 := congrArg Fin.val heq
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨i + j.val + 2, ?_, ?_⟩
    · simp only [Finset.mem_filter, List.mem_toFinset]
      exact ⟨hj, by omega, by omega⟩
    · apply Fin.ext; change i + j.val + 2 - i - 2 = j.val; omega
  · intro c _
    rfl

private lemma testBit_rhsQ {k i : ℕ} (hi : i < k) :
    b2z ((rhsQ k).testBit i) = hval (i + k) := by
  unfold rhsQ hval
  have hfold : ∀ (l : List ℕ) (init : ℕ),
      (l.foldl (fun acc c => if k + 2 ≤ c ∧ c < 2 * k + 2
        then acc ^^^ (1 <<< (c - k - 2)) else acc) init).testBit i =
      l.foldl (fun b c => xor b (if k + 2 ≤ c ∧ c < 2 * k + 2
        then decide (i = c - k - 2) else false)) (init.testBit i) := by
    intro l init
    induction l generalizing init with
    | nil => rfl
    | cons a t ih =>
      simp only [List.foldl_cons]
      split_ifs with ha
      · rw [ih, Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        simp only [eq_comm (a := i)]
      · rw [Bool.xor_false]; exact ih init
  rw [hfold, Nat.zero_testBit]
  have hmap_eq : ∀ (l : List ℕ) (init : Bool),
      l.foldl (fun b c => xor b (if k + 2 ≤ c ∧ c < 2 * k + 2
        then decide (i = c - k - 2) else false)) init =
      (l.map (fun c => if k + 2 ≤ c ∧ c < 2 * k + 2
        then decide (i = c - k - 2) else false)).foldl xor init := by
    intro l init
    induction l generalizing init with
    | nil => rfl
    | cons a t ih => simp only [List.foldl_cons, List.map_cons]; exact ih _
  rw [hmap_eq, b2z_foldl_xor]
  rw [show b2z false = 0 from rfl, zero_add, List.map_map]
  have hnodup : cubeList.Nodup := by decide
  rw [show (cubeList.map (b2z ∘ fun c => if k + 2 ≤ c ∧ c < 2 * k + 2
        then decide (i = c - k - 2) else false)).sum =
      (cubeList.map (fun c => b2z (if k + 2 ≤ c ∧ c < 2 * k + 2
        then decide (i = c - k - 2) else false))).sum from rfl,
      ← List.sum_toFinset _ hnodup]
  by_cases hmem : i + k + 2 ∈ cubeList
  · simp only [hmem, ↓reduceIte]
    rw [Finset.sum_eq_single (i + k + 2)]
    · have hcond : k + 2 ≤ i + k + 2 ∧ i + k + 2 < 2 * k + 2 := by omega
      have heq : i = i + k + 2 - k - 2 := by omega
      rw [if_pos hcond, decide_eq_true heq]; rfl
    · intro c _ hc
      by_cases hcond : k + 2 ≤ c ∧ c < 2 * k + 2
      · have hne : i ≠ c - k - 2 := by omega
        rw [if_pos hcond, decide_eq_false hne]; rfl
      · rw [if_neg hcond]; rfl
    · intro hnot; exact (hnot (List.mem_toFinset.mpr hmem)).elim
  · simp only [hmem, ↓reduceIte]
    refine Finset.sum_eq_zero fun c hc => ?_
    have hc' : c ∈ cubeList := List.mem_toFinset.mp hc
    by_cases hcond : k + 2 ≤ c ∧ c < 2 * k + 2
    · have hne : i ≠ c - k - 2 := by
        intro heq
        apply hmem
        have : i + k + 2 = c := by omega
        rw [this]; exact hc'
      rw [if_pos hcond, decide_eq_false hne]; rfl
    · rw [if_neg hcond]; rfl

private lemma zmod2_neg_eq (x : ZMod 2) : -x = x := by
  fin_cases x
  · change -(0 : ZMod 2) = 0; simp
  · change -(1 : ZMod 2) = 1; decide

private lemma cert_k (k : ℕ) (hk : 0 < k) (ru rq : ℕ)
    (hru_lt : ru < 2 ^ k) (hrq_lt : rq < 2 ^ k)
    (hru : applyCubes ru k = 1 <<< (k - 1))
    (hrq : applyCubes rq k = rhsQ k) :
    (Hmat k).det ≠ 0 := by
  refine hankel_det_ne_zero k hk hval
    (fun j => b2z (ru.testBit (k - 1 - j.val)))
    (fun j => b2z (rq.testBit (k - 1 - j.val))) ?_ ?_
  · intro i
    rw [← testBit_applyCubes hru_lt i.isLt, hru, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases hi : i.val = k - 1 <;> simp [b2z, hi, eq_comm]
  · intro i
    rw [← testBit_applyCubes hrq_lt i.isLt, hrq, testBit_rhsQ i.isLt, zmod2_neg_eq]

private def certOK (t : ℕ × ℕ × ℕ) : Bool :=
  decide (0 < t.1) && decide (t.2.1 < 2 ^ t.1) && decide (t.2.2 < 2 ^ t.1) &&
    (applyCubes t.2.1 t.1 == 1 <<< (t.1 - 1)) && (applyCubes t.2.2 t.1 == rhsQ t.1)

private lemma det_of_certOK (t : ℕ × ℕ × ℕ) (h : certOK t = true) : (Hmat t.1).det ≠ 0 := by
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  exact cert_k t.1 h0 t.2.1 t.2.2 h1 h2 h3 h4

private def certs : List (ℕ × ℕ × ℕ) :=
  [(476, 0x8505a97bd7d3b4084f3e0753b4084f3f0d58e6ffe09865487883ee5ccee605e3e9da04279f03a9da04279f86ac737ff06d73ce62b403c36560cd702, 0x3e0f09b42f4fbaa3755d036fbaa3755d7f71a9cb2bc20a3743712d0dfb371ed7a7dd51baae81b7dd51baaebfb8d4e595ee86d9ccb345685546d82b0),
   (492, 0xb678daf2f5a5ecda5ba44b2f095a5ba527debcbfb0eefe6a0bf726c64e85797ad2f66d2dd2259784ad2dd293ef5e5fd85ae103b946fa1811d455afa2b96, 0x7b9a844ae2d5e98c9e987d341a2c9e988a0112b95b3359182f89a17846a225716af4c64f4c3e9a0d164f4c4500895cad874a2d057c65c64076b4a7f87ce),
   (506, 0x3d85dcae12bb117377b4d46a86d87db4af613f8458c28d87d0edf00623ae57095d88b9bbda6a35436c3eda57b09fc22c6e27b4c3f256c74d0ac6b1b465eac28, 0x2c7e605aef9f340609f790e9d7ce8917c815177b5629a019049477e72f2c2d77cf9a0304fbc874ebe7448be40a8bbdab1fcf9494f1dc3e96146b5fddb8f2203),
   (523, 0x64225875107e20cfcde0710e71b2c8d60acac158e82a4b555a980a1db18aecf83f1067e6f0388738d9646b056560ac740c2d3cb0081a86eb360e605c145f414dace, 0x76b7ed08f78006a8746b30015f97a438e58e85864b38e8de6d502b1ca1fce367c003543a359800afcbd21c72c742c32581d9947495f58ffae36b7fe0564ff414ce3),
   (540, 0xbdf6a1a486ad37d5a4921e5ff6ffcdefb2d32136c0b5dd786812fc7bb67f48af640bead2490f2ffb7fe6f7d969909b607593145d28d5702e5680d025f84a9a5f35d8652, 0x29375b4b08d24da951c85ce86dc86f722ac3eb3e7ed6b19148aec718bc7ae10ccf2ad4a8e42e7436e437b91561f59f3f61151e7695571f346902915d8e184fae89114c1),
   (556, 0x83c0c040acf7382ee260d7e0e7d3d74f1d6fa3d570216d326714df81b2c5f9f7a30ce8a1306bf073e9eba78eb7d1eab83046a923a1520ed2da64ce29bf80a54bb343b121ffa, 0xa5ab469a74cbad4285940a8c62d71618be8b3e6e60afe40e354675cc9ed2f2d05fe712a6ca0546316b8b0c5f459f37307e98d6bc3e080d1fc81c6a8ceb3c96e37fd4746367c),
   (572, 0x747bcf59031c4e7858321c2778327462a227643f4b6362d7d45b730ab1a7465f7e70db0b328e13bc193a315113b21fa5acaf983c6d7e96c6c5afa8b6e6611881d5bde0afce4e57, 0x84ba3964211d234026653867a19938906eadd2152a97cf8d9edf5a3bff2d04e74eb92a148e6833d0cc9c483756e90a956ac9489667ea552f9f1b3dbeb4f344636def8051140f79e),
   (589, 0x2dfac78181254ebd69c1f77d996ab6847c126db5aaea46a90976440cf7ae44de67dcdd7074038824b55b423e0936dad57e5de564db6b55d48d5212ec8834159b083deaf7078929f06dd, 0x106ee364f590c76c2aeeae36d12ac8bac1147454c71e418fb3ab9b7fcf134999b5054a85d69f692cd5645d608a3a2a638b3b7f00e8a98e3c831f675736eff0c5f7c6facdf9214390e488),
   (606, 0x30d33fe05ec09f691f4bf6e59ea2d300cbce33b4eed78ab0c8e1b3f4eaa566d8f400e3656a0eea7707760065e719da7767f1979c6769ddaf156191c367d906752def289eafd59feb3170ac3f, 0x1b271d7f6d6ba8a498d9a28bebfafac6d762940ae8c5c8d335e69e77456f2006df8c1626e50e57fe1b08a36bb14a0574642daec52815d18b91a66bcd3cf5adc33f60d4b088d513be2417cceb),
   (623, 0x709b906f7bf6d5653762f06c793186bfe77c31384622b255c7791a723852e665d255b11534c4452c0f56dd9abe189c230d7fcef862708c4564ab8ef23494eb35a3b0527e071d0b78e6212f2b04d2, 0x62bf9cf6a9b24d6ae51f281e9a991cd80a8682c264423fe4615fd0b7bd8d1e11700f570761f2ea79301244eb0341613239b0150d0584c8847fc8c2bfa10dc486ca8b5253c4ebdccdca68f93851dc),
   (640, 0x8bbf515b808d42e569175e909349f642bd27424d279cd55c30c9723f01e1fb6c6d804f82048f9c5cf9e79914c8212693ec857a4e849a4f39aab86192e4f5bc92ad5856427a6d1e41a82aba397094b700, 0xad8a40b345475cee14e83458fb9b57ceac3bf16e6d09ff90b6671a1a50f436c3b014fffcb64613f6ee5018aa56b1f736af9d5877e2dcda13ff216cce34992ba8dec2277511ed84b87f1647f7fff89692),
   (653, 0x1914413d41b11b1d09e71861f56cb8bf4c9c7102d2ee7712ef64d3c63758b831a3b59ca9bf251f955c60731230c3ead9717e9938e205a5dcee25dec9a7957af04d22f670245a99525edfd4785968fdf6d760, 0x18d738e46307af29bead41d8a68fff774fd141ceaa71b6a33736b97e5205da7c36b68f19dd1e094d8759255a83b14d1ffeee9fa2839d54e36d466e6d72e47333509b6ac2378d177dca3d814d3dfad6235495),
   (670, 0x3e32046b9b65061dfd01ce06180de8840a3bf782eea89e2ada13b939ac862b8f4de89c225242240204a742039c0c301bd1081477ef05dd513c55b427724d6b083c85fed725b9a54a4e1c04a6000d03efe2d91597, 0x2998133a30a55812e3f813fe7007b5bbd40611f53cf43ed9855f865fd98a9a1c81212f8cd1df8855f4352bf027fce00f6b77a80c23ea79e87db30abf0c962b060e09a71a4dfa5baceedbefdfec3449e83522361d),
   (687, 0x4bfa05e5547a7aa2507cba90657718b79798f86189d717a7d84bbb1a0d76a13c66de444d8ace6f1659c507233d20caee316f2f31f0c313ae2f4fb097767fe0e8a72cb7c62acb69264e49c492b9d1e2b9f4559034fb49, 0x75d9500d00384d6b5b0699f87ce2d8af5c39584028bf2003b5611c84492d8d99784c8bfa41f7a06d85ed38d787f0f9c5b15eb872b080517e40076ac2397d4b0b1632c8d47caf8576b8a7e902def336b9b3a3e771db56),
   (701, 0x15de30d6caed1a2e9e7af05a5bc6f4e1656e591a6a089ec7b9e836253534239f8df55c12c18482f1bad29ea6bffdff8de9c2cadcb234d4113d8f73d06c5fb45891f5f6f096bbf9f95fb8b351dc2811a2e571d1f44a6be929, 0x1ab295b03f546b5464c9737feaf26539fd64aa2ba7d7e9be4287c02af5949db3a0f5e781e5f2b0eba4da719aa779f1e4ca73fac954574fafd37c850f804f59bc8b5815809b6702961e3dbbd1dac82a59c86e4e57010830c4),
   (717, 0x397ce824b366cafbf64817c02d26e558df4f566d8eddcc25db33e7352acbb3672f8a352052d22130af5765f78e1f4914cab1be9eacdb1dbb984bb667ce53297f427d39de91b6edb3824c784b93305368ffa754112cf433e26b2, 0x119c7867d50231b5179f6768a2e07259359b719541936060d5307ddef98a4ce775a628e7f577661256bc7b6a96340bc390b26b36e32a8326c0c1aa60fbac6f6cfe1be97de4d87589a4864d0aafe0b71982c6baca8a8b1ca9c06e),
   (734, 0x2e3c5102660d8588518bd1fb0cad372d811580160f0577e0981cb5edf230fa888f51bd2bf70058b7448583f5da8941c37066ea2b002c1e0aefc130396bf5d830f7771326f20665d14a62243c2a6aa0929589f2a41c4f2feb1323c7bd, 0x3cd17b20cd3dd41d07151f01df593b3ec16ad3cc93f24e3e07b4a50ce58a6911527be6a940b9bb2081246fdbdaebf3fb67f55ed5a79927e49c7c0f694a251a6ff2ef9923d055946c779e5b73e176df042b6523cc3e3c9d09a922311b),
   (749, 0x1362d0315b7fe648c520c0b58ac5fc187bca46a289960495fe1d64e0ec8ea3cac956c78996c31a29f79018fe8f399c277fc3d503bd45132c092bfc3ac9d2bbcd76ceed4bc7d60d4681d92adc2986d4359ac7603257e1ca513590fe6452e6, 0xd7646d4e898ea3e9bcb2f3398660335e2185c3a53a9e65734e114fe6fec1b8c151fd052a73b9b0d62fd3113a50abee2bfaed270fc74a753ccae69c229f1a99ee3f0b2d59e3e85580582a3f957c552494796d000d0bf6db1c5d738a2c808),
   (764, 0xfd79801741e492a941eaaee8f55ed3d35e58689f80cb7e20a1fc56b63f98a849a7690d648bddf0e0d9e690d793037d5f91a04079c37b0196fc4143f8ad9106b147d2aa40b388fd150934ed1ef2f17e6e653f96826059da52fc46c0df9922488, 0x6180aba3fa9074b7d3c21225df2700ad38805aec9b551b30457865e162f5fb2547760d0ad656a0bbe4ecb62451382ffd6adca8cd15aff6aa36608af0cba3454055b01e98adc66ebf64a8eed9c170222ab361b062340eae72366d70db39b40ed),
   (780, 0xa9bc7b9a62d687b971afa866db2875f2a195419eca63e9d88c1af0d9ae3ebc924fcca422343ffa4968e58cfcfa13312362ed089a3825ba01d3b11835e11ae006e346491ef135c7d79249f9beeb586167fc8cf2edf4755bd0ee71210976176305d8c, 0x94a3eafce6731a96c39a0a9023c3e9142703782d86b2867e1b534e2dbe57c1ee100f85ba287956f0e11e45cc59b5b7ae3f57ea365964d2e44cfc36a69ccfdf457f3a53059db7caf83dc201d59fbfb01342da86785f0992be053daff4861527fbf02),
   (797, 0x6468861f316aa0cb01f6a08e17b08f8fc3a23a0a2f8f216dd6d40d989d4e51135c10bc092fb5563e19408a63e9ae4ba253e20f862d7a2848a88dada81b55521abd17d281b313a9ca226b820e9b0471669d6b1ad131d5164c98699fb1184b2dceeadd4ac, 0x1a12e790861b229ed7bcfc9513bad9b859f32dd80a3828928bdfdc93f02c5eb9b56c8654dcbba1128ba7fb3dc03c3e49f335b4e25f09129ba79013bfb93df2bf2df571fb927e058bd736ad964e227355a499d34a888722c3278808a0e0809720dd7ed6a0),
   (814, 0x31f9310f3c2ec90dafe46dfce4a1205e13cad19109c8f92fb4fafe6352de8c6558cb60e2dfde3827dc201e02396ccf200bb6c7379b24e5ceb41123f0dcf75c8c17f69f5fcc6a5bd18cab19606217b8080f49c768395c52a0cc49615c144700decbe8c9c940a4, 0x3ca616972b59196ea1e7f52653e050d40471bab048527174449dbb42e428a6d1e557037eb170fe37a55fc92bfd37d07d5e3991c6f3bc9cf6453307e352b96e47da8893b7685c8514da3caaef46538bd510b2f0515c82ef6ef7bff23324b0db818a54fb71db04),
   (831, 0x4f7d54b6892222b2efe76e7da0326883c2a9a22ce82b09c11c711314941ac7555600683eb21b4b85793b2da0e3b48a67c3b493406e3da2d79dab1006ce7fad6138238e2262928358eaaac01ed8836ecb38278bde4dc7e9f940625662c2654c8e5031c5251c9d033f, 0x2b217fa7b9135f3ad857a4dbc73fcc5606a116014f9512e431a0503e43eefd9f93aa9e88153db41aa54aa7adf7a7636673b05ddadf621971f0ae2f701288d2a25c86340a07c87ddfb3f27559195d4e58c78367e2e057c21da33d638a131e6c10cb7aacc986165bee),
   (845, 0x17dda916f44684fc075bca3bab1da02403058e3f68825d5045e1ba57987df27e7d59db7a2a3a3a325b4f5e1603ba34416facc87e311aad51c1632ae2906d104baa08bc374af30fbe4fcfab3e982f02fa57ea56ea1432f9ac4f45fc99cea5ac8f8aaf7874243c9abfa32b, 0x16f4fac17e2f7c1b51e94252dc1b1c9db7ccbb43d3cc70b48240f612212f8df733b16c8ae659f61d369a58eadbed05d5094ad7748b7b082544a725d2b07a798e1690481ec24425f1bee676282c627b614879d59f670be917bc660e371dbfbf95f7b4b9c42a6b8919e579),
   (861, 0x13f6e957ad059752861e81e392f412d74b9d3443b189eed39f31c8f8d2ba92c7edd726ce24e9ddb7a779799aaaf25a105dcd89e0e0f2e63a7aff2e268876313dda73e6391f1a575258fdbae0247ec8d0f7913b8eb4f526afff0f0c63db510eb0a534eb0208a3328c54350a27, 0xd6c8e2d3563e91195e66f807edee6d3545ef132deddbaa52ee0aa9347b592b721fe21fe886eeb4d7090dbd36c3081c546b970e70e0a746f0e4d45de265bdbb754a5dc155268f6b256e43fc764f286903154567e03f6660f8f1163fb0b5d8df93a8f60e303ee6e070a4b9fdf),
   (878, 0x1c9e2d7e9d996d9a3dfee09b3e323d5b2a388d539ddd68942effc03cd699384ac0f03ad396e3c933161e9369dda989d23b3d480911791e69db525ac60a73bbad1285dff8079ad32709581e007df983de4039a55d128393feb6c831638f017bc4ba614f40e73142d1164391b8eebd, 0x203a62f6d1fcc4b7fe4adf4844251221f5dec4e7866e38f6e14d215d6896cd5899605c29ac0371ab8488d52c718f56e3e1607851e3127505e6cd25580cf0cdc71edc29a42bad12d9ab132c038bad3dda4a41bce53739e3fbd538a4727d8d5baf3b32e41cf849cd44d10e579cf404),
   (893, 0x152cf271fba6ad823d8e7c68dc0331774690d64d918b01b012f7e081e6a77cde7b7b712a2149f989b62d0c9f12cbca86125c9caba4bec394d7fce88708e6516036025efc103cd4ef9bcf6f6b6e78b541d89da52ef07d434e500e1642314104bc105a9399ad193e161b97c8a1d4ee0aa3, 0x157ef8be956596af61c1cfb55ba2f79c39c63e160ee9e741b33c0f21d05fdc32e2771e6de71a1983f608871d856c3f8ac4c857179b3679b1489c23221cc1cd3ce8366781e43a0bfb865c4ee69202cce6691b6ac893c340d119e57e04937ce34c8c50c3e8ab4052e26f7dd8d8df2ef000),
   (910, 0x3e0f470c1f24b580a364471e959913ea9e7ac1e43d4118cc8d0305db80d98b977b9b11402fcb723d753f20a52054355f4ce9d15f60da2676f7d200d459cb2ba13991a060bb701b3172ef736dabd43a698e83c7cccdb5cd23cdad679db55c624b9e98c9635a4a4844aaa4540e7c632a641c11, 0x3c9d5774ae498dbbf9ad154be2bcaef4b80ed616273cf6b7dbe8a4475224cb42e394d97652fa03df671d7e93c65effd457f4d2ae1353ea174dd4cf18c539d67e46fb7d1488ea4499685c7294099f826be98f8d51b93d992755a143b45677eff48dd4176f1931b17dec149a1e76103fe98f04),
   (927, 0x48d96283bbfe23af54d9e90b559428007ee9ddb00c6f690e9d01dbf57081657546771ce552a20010596cd5460eb9a6c7c6a510b3a4e2acaaffda16e016c03febb6a4003b7eae102caea8cef1aaf2f4aefd83c64f9ebb95e1bdf2d4bdac03f0568e85b8e59c742c40f17ffeae5edd060d9034bbbd, 0x25e98408b9663f30ba0f4dea8c12d6983d4d901e198b3939084b5225c0c21672b59cab6d34c5302c56a547fd6b8c210e40a5c3b90e630f9296d3780288a2cb723529396a44b81842ce56b39c17c79a885c0518867c7e0b27257db2b72445cbe7909c942d128599946e422ea68d845b0fd0a89041),
   (944, 0x5c10d39265f99f0714d41018bd2241483de9e35c17cd7d23500cb99f1a8e17c553b01539cd7f313885d7cd98514e02b04c24e64b88d5270069773f2b1192851dadf37e7af3e351c2f8aa7615a30d4b7f59777b3c860e2fef1e99d693b309cda113526633e64c5e141a42038410bbd083e5904ccbff6e, 0xd91e916e59ba9d127696fbb7fc8bbb91c065677e8c7271420e8bdf992bc59234f803338a83008c7354bde59a2f704f20e6ef8e21527a08a863ac4a2836ca2f6d8e555b3a432578b2469f005036f43b87e0cdd32116fb03f6c6f23981dd7390e20990250ae7f1242ccef88ca23426c8dd091d30a4520d)]

private lemma certs_ok : certs.all certOK = true := by decide +kernel

private lemma certs_cover : (List.range 476).all (fun d =>
    certs.any (fun t => decide (t.1 ≤ d + 477) && decide (d + 477 ≤ t.1 + 16))) = true := by
  decide +kernel

theorem solve : OMA.R_OeisA228624_conjecture_2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi
  have hlog : 8 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  have hc := List.all_eq_true.mp certs_cover (n - 477) (List.mem_range.mpr (by omega))
  obtain ⟨t, ht, hok⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  refine ⟨t.1, by omega, by omega, ?_⟩
  rw [cube_mat_eq t.1 (by omega)]
  exact det_of_certOK t (List.all_eq_true.mp certs_ok t ht)

end CubeHankel228624

theorem OMA.solution : OMA.R_OeisA228624_conjecture_2_R1_H1_R1_H2_R1.H1 :=
  CubeHankel228624.solve
