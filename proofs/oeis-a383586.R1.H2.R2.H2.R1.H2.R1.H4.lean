import OMAReductions.R_oeis_a383586_R1_H2_R2_H2_R1_H2_R1

/-!
# Resistance to ten pours on 53884 ≤ S < 147964 with S % 3 = 0

Every S in [53884, 147964) with S % 3 = 0 has the form S = 53886 + 3 * t
with 0 ≤ t < 31360. For each shift (A0, B0) with A0 + B0 = 53765, the initial
state ![51, 70, t + A0, 2 * t + B0] has total sum S.

We combine:
1. An analytic induction lemma (`analytic_sound`) tracking U ≥ max(x, y) and
   V ≥ max(|B - 2A|, 2U), which prunes ~95% of the depth-8 game tree for all
   t : ℕ simultaneously using `dfs2 8 51 70 = true`.
2. An exact pure-Nat symbolic tree verifier (`checkTree`) over the remaining
   depth-8 leaves, checking that no leaf collision falls on a bit t set in the
   shift's 31360-bit mask M.
3. Six shifts (d ∈ {-1, 7, -10, 5, -11, -9}) whose bitmasks cover every
   t < 31360.
-/

namespace OMA.PourTenH4
open OMA.S_oeis_a383586
open OMA.R_oeis_a383586_R1_H2_R2_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a383586.R1.H2.R2.H2.R1.H2.R1.lean (via LTS Wiki)
private def can2_2v (x y : ℕ) : Bool :=
  let a := min x y
  let b := max x y
  (a == 0) || (a == b) || (2 * a == b) || (3 * a == b)

private def dfs2 : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun x y => !(can2_2v x y))
    (fun _ rec x y =>
      let a := min x y
      let b := max x y
      !(can2_2v a b) && rec (2 * a) (b - a) && rec (2 * a) b && rec a (2 * b))

private lemma ds0 (x y : ℕ) : dfs2 0 x y = !(can2_2v x y) := rfl

private lemma ds1 (k x y : ℕ) : dfs2 (k + 1) x y =
    (let a := min x y
     let b := max x y
     !(can2_2v a b) && dfs2 k (2 * a) (b - a) && dfs2 k (2 * a) b && dfs2 k a (2 * b)) := rfl

private lemma dfs2_comm (k x y : ℕ) : dfs2 k x y = dfs2 k y x := by
  cases k <;> simp [ds0, ds1, can2_2v, Nat.min_comm, Nat.max_comm]

private lemma dfs2_mono (k : ℕ) : ∀ x y, dfs2 (k + 1) x y = true → dfs2 k x y = true := by
  induction k with
  | zero =>
    intro x y h
    simp only [ds0, ds1, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    have h0 := h.1.1.1
    unfold can2_2v at h0 ⊢
    rw [show min (min x y) (max x y) = min x y by omega,
        show max (min x y) (max x y) = max x y by omega] at h0
    exact h0
  | succ k ih =>
    intro x y h
    simp only [ds1 (k + 1), Bool.and_eq_true] at h
    simp only [ds1 k, Bool.and_eq_true]
    exact ⟨⟨⟨h.1.1.1, ih _ _ h.1.1.2⟩, ih _ _ h.1.2⟩, ih _ _ h.2⟩

private lemma dfs2_51_70 : dfs2 8 51 70 = true := by
  unfold dfs2 can2_2v; decide +kernel

private lemma perm_swap01 {d : ℕ} {x y A B : ℕ} :
    canEmptyWithin d ![x, y, A, B] ↔ canEmptyWithin d ![y, x, A, B] := by
  constructor
  · intro h
    convert perm_ce d ![x, y, A, B] (Equiv.swap 0 1) h using 1
    ext i; fin_cases i <;> rfl
  · intro h
    convert perm_ce d ![y, x, A, B] (Equiv.swap 0 1) h using 1
    ext i; fin_cases i <;> rfl

private lemma can2_2v_false_props {x y : ℕ} (h : can2_2v x y = false) :
    0 < x ∧ 0 < y ∧ x ≠ y ∧ 2 * x ≠ y ∧ 2 * y ≠ x ∧ 3 * x ≠ y ∧ 3 * y ≠ x := by
  simp only [can2_2v, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  omega

private lemma not_can2_fast {x y A B : ℕ}
    (h2v : can2_2v x y = false)
    (hxy : x ≤ y)
    (h1 : 3 * y < A)
    (h2 : A + y < B)
    (h3 : B < 3 * A) :
    ¬ canEmptyWithin 2 ![x, y, A, B] := by
  have hp := can2_2v_false_props h2v
  apply not_can2_of
  · intro i; fin_cases i <;> simp <;> omega
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
  · intro i j k hij hik hjk hlt; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp at hij hik hjk hlt ⊢ <;> omega
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
  · intro i j k hij hik hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp at hij hik hjk ⊢ <;> omega

private lemma analytic_sound (k : ℕ) : ∀ (x y A B U V : ℕ),
    dfs2 k x y = true →
    x ≤ U → y ≤ U →
    2 * U ≤ V →
    B ≤ 2 * A + V → 2 * A ≤ B + V →
    9 * (2 ^ k * U) + (2 ^ k - 1) * U + 2 ^ k * V < A + B →
    3 * (2 ^ k * U) + (2 ^ k - 1) * U + 2 * (2 ^ k * V) < A + B →
    (2 ^ k - 1) * U + 4 * (2 ^ k * V) < A + B →
    ¬ canEmptyWithin (k + 2) ![x, y, A, B] := by
  induction k with
  | zero =>
    intro x y A B U V hdfs hxU hyU _hUV hB1 hB2 hc1 hc2 hc3
    simp only [pow_zero, one_mul, Nat.sub_self, zero_mul, Nat.add_zero, Nat.zero_add] at hc1 hc2 hc3
    simp only [ds0, Bool.not_eq_true'] at hdfs
    have hp := can2_2v_false_props hdfs
    apply not_can2_of
    · intro i; fin_cases i <;> simp <;> omega
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
    · intro i j k hij hik hjk hlt; fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp at hij hik hjk hlt ⊢ <;> omega
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
    · intro i j k hij hik hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp at hij hik hjk ⊢ <;> omega
  | succ k ih =>
    intro x y A B U V hdfs hxU hyU hUV hB1 hB2 hc1 hc2 hc3
    have h1pow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have hmulU : 2 ^ (k + 1) * U = 2 ^ k * (2 * U) := by rw [hpow]; ring
    have hmulV : 2 ^ (k + 1) * V = 2 ^ k * (2 * V) := by rw [hpow]; ring
    have hdrain2 : (2 ^ k - 1) * (2 * U) + U = (2 ^ (k + 1) - 1) * U := by
      have hsub1 : (2 ^ k - 1) * (2 * U) + 2 * U = 2 ^ k * (2 * U) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel h1pow]
      have hsub2 : (2 ^ (k + 1) - 1) * U + U = 2 ^ (k + 1) * U := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ (k + 1))]
      omega
    have hdrain1 : (2 ^ k - 1) * U ≤ (2 ^ (k + 1) - 1) * U :=
      Nat.mul_le_mul_right U (by omega)
    have hUle : 2 ^ k * U ≤ 2 ^ (k + 1) * U :=
      Nat.mul_le_mul_right U (by omega)
    have hA_lo : 3 * U < A := by
      have h9 : 9 * U + V ≤ 9 * (2 ^ (k + 1) * U) + (2 ^ (k + 1) - 1) * U + 2 ^ (k + 1) * V := by
        nlinarith
      omega
    have hBA_lo : U < B - A := by
      have h3 : 3 * U + 2 * V ≤ 3 * (2 ^ (k + 1) * U) + (2 ^ (k + 1) - 1) * U + 2 * (2 ^ (k + 1) * V) := by
        nlinarith
      omega
    have hAB_lt : A < B := by omega
    simp only [ds1, Bool.and_eq_true, Bool.not_eq_true'] at hdfs
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hdfs
    have hp := can2_2v_false_props h0
    rintro (⟨i, hi⟩ | ⟨b, ⟨i, j, hij, hle, rfl⟩, hb⟩)
    · fin_cases i <;> simp at hi <;> omega
    · fin_cases i <;> fin_cases j <;> first | contradiction | skip
      · change x ≤ y at hle
        change canEmptyWithin (k + 2) (Function.update (Function.update ![x, y, A, B] 0 (2 * x)) 1 (y - x)) at hb
        have heq : (![2 * x, y - x, A, B] : State) =
            Function.update (Function.update ![x, y, A, B] 0 (2 * x)) 1 (y - x) := by
          ext m; fin_cases m <;> rfl
        rw [← heq] at hb
        have hd' : dfs2 k (2 * x) (y - x) = true := by simpa [min_eq_left hle, max_eq_right hle] using h1
        exact ih (2 * x) (y - x) A B (2 * U) (2 * V) hd' (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) hb
      · change canEmptyWithin (k + 2) (Function.update (Function.update ![x, y, A, B] 0 (2 * x)) 2 (A - x)) at hb
        have heq : (![2 * x, y, A - x, B] : State) =
            Function.update (Function.update ![x, y, A, B] 0 (2 * x)) 2 (A - x) := by
          ext m; fin_cases m <;> rfl
        rw [← heq] at hb
        have hd' : dfs2 k (2 * x) y = true := by
          by_cases hxy : x ≤ y
          · simpa [min_eq_left hxy, max_eq_right hxy] using h2
          · rw [dfs2_comm]; simpa [min_eq_right (le_of_not_ge hxy), max_eq_left (le_of_not_ge hxy)] using h3
        exact ih (2 * x) y (A - x) B (2 * U) (2 * V) hd' (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) hb
      · change canEmptyWithin (k + 2) (Function.update (Function.update ![x, y, A, B] 0 (2 * x)) 3 (B - x)) at hb
        have heq : (![2 * x, y, A, B - x] : State) =
            Function.update (Function.update ![x, y, A, B] 0 (2 * x)) 3 (B - x) := by
          ext m; fin_cases m <;> rfl
        rw [← heq] at hb
        have hd' : dfs2 k (2 * x) y = true := by
          by_cases hxy : x ≤ y
          · simpa [min_eq_left hxy, max_eq_right hxy] using h2
          · rw [dfs2_comm]; simpa [min_eq_right (le_of_not_ge hxy), max_eq_left (le_of_not_ge hxy)] using h3
        exact ih (2 * x) y A (B - x) (2 * U) (2 * V) hd' (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) hb
      · change y ≤ x at hle
        change canEmptyWithin (k + 2) (Function.update (Function.update ![x, y, A, B] 1 (2 * y)) 0 (x - y)) at hb
        have heq : (![x - y, 2 * y, A, B] : State) =
            Function.update (Function.update ![x, y, A, B] 1 (2 * y)) 0 (x - y) := by
          ext m; fin_cases m <;> rfl
        rw [← heq] at hb
        have hd' : dfs2 k (x - y) (2 * y) = true := by
          rw [dfs2_comm]; simpa [min_eq_right hle, max_eq_left hle] using h1
        exact ih (x - y) (2 * y) A B (2 * U) (2 * V) hd' (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) hb
      · change canEmptyWithin (k + 2) (Function.update (Function.update ![x, y, A, B] 1 (2 * y)) 2 (A - y)) at hb
        have heq : (![x, 2 * y, A - y, B] : State) =
            Function.update (Function.update ![x, y, A, B] 1 (2 * y)) 2 (A - y) := by
          ext m; fin_cases m <;> rfl
        rw [← heq] at hb
        have hd' : dfs2 k x (2 * y) = true := by
          by_cases hxy : x ≤ y
          · simpa [min_eq_left hxy, max_eq_right hxy] using h3
          · rw [dfs2_comm]; simpa [min_eq_right (le_of_not_ge hxy), max_eq_left (le_of_not_ge hxy)] using h2
        exact ih x (2 * y) (A - y) B (2 * U) (2 * V) hd' (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) hb
      · change canEmptyWithin (k + 2) (Function.update (Function.update ![x, y, A, B] 1 (2 * y)) 3 (B - y)) at hb
        have heq : (![x, 2 * y, A, B - y] : State) =
            Function.update (Function.update ![x, y, A, B] 1 (2 * y)) 3 (B - y) := by
          ext m; fin_cases m <;> rfl
        rw [← heq] at hb
        have hd' : dfs2 k x (2 * y) = true := by
          by_cases hxy : x ≤ y
          · simpa [min_eq_left hxy, max_eq_right hxy] using h3
          · rw [dfs2_comm]; simpa [min_eq_right (le_of_not_ge hxy), max_eq_left (le_of_not_ge hxy)] using h2
        exact ih x (2 * y) A (B - y) (2 * U) (2 * V) hd' (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) hb
      · change A ≤ x at hle; omega
      · change A ≤ y at hle; omega
      · change canEmptyWithin (k + 2) (Function.update (Function.update ![x, y, A, B] 2 (2 * A)) 3 (B - A)) at hb
        have heq : (![x, y, 2 * A, B - A] : State) =
            Function.update (Function.update ![x, y, A, B] 2 (2 * A)) 3 (B - A) := by
          ext m; fin_cases m <;> rfl
        rw [← heq, perm_swap23] at hb
        have hd_self : dfs2 k x y = true := by
          have h' : dfs2 (k + 1) x y = true := by
            simp only [ds1, Bool.and_eq_true, Bool.not_eq_true']
            exact ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
          exact dfs2_mono k x y h'
        exact ih x y (B - A) (2 * A) U (2 * V) hd_self hxU hyU (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) hb
      · change B ≤ x at hle; omega
      · change B ≤ y at hle; omega
      · change B ≤ A at hle; omega

private def aSafe (p p1 y A0 B0 : ℕ) : Bool :=
  let A2 := Nat.mul 2 A0
  let W := cond (Nat.ble A2 B0) (Nat.sub B0 A2) (Nat.sub A2 B0)
  let U2 := Nat.mul 2 y
  let V := cond (Nat.ble U2 W) W U2
  let Uf := Nat.mul p y
  let drain := Nat.mul p1 y
  let Vf := Nat.mul p V
  let S := Nat.add A0 B0
  Bool.and (Nat.ble (Nat.add (Nat.add (Nat.add (Nat.mul 9 Uf) drain) Vf) 1) S)
    (Bool.and (Nat.ble (Nat.add (Nat.add (Nat.add (Nat.mul 3 Uf) drain) (Nat.mul 2 Vf)) 1) S)
      (Nat.ble (Nat.add (Nat.add drain (Nat.mul 4 Vf)) 1) S))

private def avoid1 (M lhs rhs : ℕ) : Bool :=
  cond (Nat.ble lhs rhs)
    (let t := Nat.sub rhs lhs
     cond (Nat.ble 31360 t) true (Nat.beq (Nat.land (Nat.shiftRight M t) 1) 0))
    true

private def avoidC (M c lhs rhs : ℕ) : Bool :=
  cond (Nat.ble lhs rhs)
    (let d := Nat.sub rhs lhs
     cond (Nat.beq (Nat.mod d c) 0)
       (let t := Nat.div d c
        cond (Nat.ble 31360 t) true (Nat.beq (Nat.land (Nat.shiftRight M t) 1) 0))
       true)
    true

private def leafOk (M x y A0 B0 : ℕ) : Bool :=
  let y2 := Nat.mul 2 y
  let y3 := Nat.mul 3 y
  let x3 := Nat.mul 3 x
  let A2 := Nat.mul 2 A0
  let A3 := Nat.mul 3 A0
  let B2 := Nat.mul 2 B0
  Bool.and (Nat.ble 1 A0)
  (Bool.and (Nat.ble 1 B0)
  (Bool.and (Nat.ble (Nat.add x 1) A0)
  (Bool.and (Nat.ble (Nat.add x3 1) B0)
  (Bool.and (Nat.ble (Nat.add (Nat.add x y) 1) B0)
  (Bool.and (Nat.ble (Nat.add A0 1) B2)
  (Bool.and (cond (Nat.beq A2 B0) (Nat.ble y A0) true)
  (Bool.and (avoid1 M A0 y)
  (Bool.and (avoid1 M B0 A0)
  (Bool.and (avoid1 M A0 x3)
  (Bool.and (avoid1 M A0 y3)
  (Bool.and (avoidC M 2 B0 y3)
  (Bool.and (avoidC M 3 A3 y)
  (Bool.and (avoid1 M A3 B0)
  (Bool.and (avoid1 M A0 (Nat.mul 2 x))
  (Bool.and (avoid1 M A0 y2)
  (Bool.and (avoidC M 2 B0 y2)
  (Bool.and (avoidC M 2 A2 y)
  (Bool.and (avoid1 M A0 (Nat.add x y))
  (Bool.and (avoid1 M (Nat.add x A0) y)
  (Bool.and (avoid1 M B0 (Nat.add A0 x))
  (Bool.and (avoid1 M B0 (Nat.add A0 y))
  (Bool.and (avoid1 M (Nat.add B0 x) A0)
            (avoid1 M (Nat.add B0 y) A0)))))))))))))))))))))))

private def leafCheck (M a b A0 B0 : ℕ) : Bool :=
  cond (Bool.and (Nat.ble (Nat.add (Nat.mul 3 b) 1) A0)
         (Bool.and (Nat.ble (Nat.add (Nat.add A0 b) 1) B0)
           (Nat.ble (Nat.add B0 1) (Nat.mul 3 A0))))
    true
    (leafOk M a b A0 B0)

private def stepCheck (rec : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (p a b A0 B0 : ℕ) : Bool :=
  cond (aSafe p (Nat.sub p 1) b A0 B0)
    true
    (let p2 := Nat.div p 2
     Bool.and (Nat.ble (Nat.add b 1) A0)
     (Bool.and (Nat.ble (Nat.add A0 1) B0)
     (Bool.and (rec p2 (Nat.mul 2 a) (Nat.sub b a) A0 B0)
     (Bool.and (rec p2 (Nat.mul 2 a) b (Nat.sub A0 a) B0)
     (Bool.and (rec p2 (Nat.mul 2 a) b A0 (Nat.sub B0 a))
     (Bool.and (rec p2 a (Nat.mul 2 b) (Nat.sub A0 b) B0)
     (Bool.and (rec p2 a (Nat.mul 2 b) A0 (Nat.sub B0 b))
               (rec p2 a b (Nat.sub B0 A0) (Nat.mul 2 A0)))))))))

private def checkTree (M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (fun _ x y A0 B0 => cond (Nat.ble x y) (leafCheck M x y A0 B0) (leafCheck M y x A0 B0))
    (fun _ rec p x y A0 B0 => cond (Nat.ble x y) (stepCheck rec p x y A0 B0) (stepCheck rec p y x A0 B0))

private lemma checkTree0 (M p x y A0 B0 : ℕ) :
    checkTree M 0 p x y A0 B0 =
      cond (Nat.ble x y) (leafCheck M x y A0 B0) (leafCheck M y x A0 B0) := rfl

private lemma checkTreeS (M k p x y A0 B0 : ℕ) :
    checkTree M (k + 1) p x y A0 B0 =
      cond (Nat.ble x y) (stepCheck (checkTree M k) p x y A0 B0)
        (stepCheck (checkTree M k) p y x A0 B0) := rfl

private lemma testBit_false_contra {M t : ℕ}
    (h1 : M.testBit t = true)
    (h2 : Nat.beq (Nat.land (Nat.shiftRight M t) 1) 0 = true) : False := by
  have hb : (M >>> t) &&& 1 = 0 := Nat.beq_eq.mp h2
  rw [Nat.and_one_is_mod] at hb
  rw [Nat.testBit] at h1
  simp at h1
  omega

private lemma avoid1_sound {M lhs rhs t : ℕ}
    (ht : t < 31360) (hM : M.testBit t = true)
    (h : avoid1 M lhs rhs = true) : t + lhs ≠ rhs := by
  intro heq
  have hle : Nat.ble lhs rhs = true := Nat.ble_eq.mpr (by omega)
  have hsub : Nat.sub rhs lhs = t := by change rhs - lhs = t; omega
  have hlt : Nat.ble 31360 t = false := by
    cases h' : Nat.ble 31360 t
    · rfl
    · have := Nat.ble_eq.mp h'; omega
  unfold avoid1 at h
  rw [hle] at h
  simp only [cond_true] at h
  change cond (Nat.ble 31360 (Nat.sub rhs lhs)) true (Nat.beq (Nat.land (Nat.shiftRight M (Nat.sub rhs lhs)) 1) 0) = true at h
  rw [hsub, hlt] at h
  exact testBit_false_contra hM h

private lemma avoidC_sound {M c lhs rhs t : ℕ} (hc : 0 < c)
    (ht : t < 31360) (hM : M.testBit t = true)
    (h : avoidC M c lhs rhs = true) : c * t + lhs ≠ rhs := by
  intro heq
  have hle : Nat.ble lhs rhs = true := Nat.ble_eq.mpr (by omega)
  have hdiff : Nat.sub rhs lhs = c * t := by change rhs - lhs = c * t; omega
  have hmod : Nat.beq (Nat.mod (Nat.sub rhs lhs) c) 0 = true := by
    rw [hdiff]; exact Nat.beq_eq.mpr (Nat.mul_mod_right c t)
  have hdiv : Nat.div (Nat.sub rhs lhs) c = t := by
    rw [hdiff]; exact Nat.mul_div_cancel_left t hc
  have hlt : Nat.ble 31360 t = false := by
    cases h' : Nat.ble 31360 t
    · rfl
    · have := Nat.ble_eq.mp h'; omega
  unfold avoidC at h
  rw [hle] at h
  simp only [cond_true] at h
  change cond (Nat.beq (Nat.mod (Nat.sub rhs lhs) c) 0)
    (cond (Nat.ble 31360 (Nat.div (Nat.sub rhs lhs) c)) true
      (Nat.beq (Nat.land (Nat.shiftRight M (Nat.div (Nat.sub rhs lhs) c)) 1) 0)) true = true at h
  rw [hmod] at h
  simp only [cond_true] at h
  rw [hdiv, hlt] at h
  exact testBit_false_contra hM h

set_option maxHeartbeats 800000 in
private lemma leafOk_sound {M x y A0 B0 t : ℕ}
    (ht : t < 31360) (hM : M.testBit t = true)
    (h2v : can2_2v x y = false) (hxy : x ≤ y)
    (hl : leafOk M x y A0 B0 = true) :
    ¬ canEmptyWithin 2 ![x, y, t + A0, 2 * t + B0] := by
  have hp := can2_2v_false_props h2v
  unfold leafOk at hl
  simp only [Bool.and_eq_true] at hl
  obtain ⟨gA0, gB0, gxA0, g3xB0, gxyB0, gA0B2, gc0,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17⟩ := hl
  have hA0 : 1 ≤ A0 := Nat.ble_eq.mp gA0
  have hB0 : 1 ≤ B0 := Nat.ble_eq.mp gB0
  have hxA0 : x + 1 ≤ A0 := Nat.ble_eq.mp gxA0
  have h3xB0 : 3 * x + 1 ≤ B0 := Nat.ble_eq.mp g3xB0
  have hxyB0 : x + y + 1 ≤ B0 := Nat.ble_eq.mp gxyB0
  have hA0B2 : A0 + 1 ≤ 2 * B0 := Nat.ble_eq.mp gA0B2
  have hc0' : 2 * A0 = B0 → y ≤ A0 := by
    intro heq
    have hbeq : Nat.beq (Nat.mul 2 A0) B0 = true := Nat.beq_eq.mpr heq
    rw [hbeq] at gc0
    exact Nat.ble_eq.mp gc0
  have h1 : t + A0 ≠ y := avoid1_sound ht hM e1
  have h2 : t + B0 ≠ A0 := avoid1_sound ht hM e2
  have h3 : t + A0 ≠ 3 * x := avoid1_sound ht hM e3
  have h4 : t + A0 ≠ 3 * y := avoid1_sound ht hM e4
  have h5 : 2 * t + B0 ≠ 3 * y := avoidC_sound (by omega : 0 < 2) ht hM e5
  have h6 : 3 * t + 3 * A0 ≠ y := avoidC_sound (by omega : 0 < 3) ht hM e6
  have h7 : t + 3 * A0 ≠ B0 := avoid1_sound ht hM e7
  have h8 : t + A0 ≠ 2 * x := avoid1_sound ht hM e8
  have h9 : t + A0 ≠ 2 * y := avoid1_sound ht hM e9
  have h10 : 2 * t + B0 ≠ 2 * y := avoidC_sound (by omega : 0 < 2) ht hM e10
  have h11 : 2 * t + 2 * A0 ≠ y := avoidC_sound (by omega : 0 < 2) ht hM e11
  have h12 : t + A0 ≠ x + y := avoid1_sound ht hM e12
  have h13 : t + (x + A0) ≠ y := avoid1_sound ht hM e13
  have h14 : t + B0 ≠ A0 + x := avoid1_sound ht hM e14
  have h15 : t + B0 ≠ A0 + y := avoid1_sound ht hM e15
  have h16 : t + (B0 + x) ≠ A0 := avoid1_sound ht hM e16
  have h17 : t + (B0 + y) ≠ A0 := avoid1_sound ht hM e17
  apply not_can2_of
  · intro i; fin_cases i <;> simp <;> omega
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
  · intro i j k hij hik hjk hlt
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk hlt ⊢ <;> omega
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
  · intro i j k hij hik hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp at hij hik hjk ⊢ <;> omega

private lemma leafCheck_sound {M a b A0 B0 t : ℕ}
    (ht : t < 31360) (hM : M.testBit t = true)
    (h2v : can2_2v a b = false) (hab : a ≤ b)
    (hl : leafCheck M a b A0 B0 = true) :
    ¬ canEmptyWithin 2 ![a, b, t + A0, 2 * t + B0] := by
  unfold leafCheck at hl
  cases hfast : Bool.and (Nat.ble (Nat.add (Nat.mul 3 b) 1) A0)
      (Bool.and (Nat.ble (Nat.add (Nat.add A0 b) 1) B0)
        (Nat.ble (Nat.add B0 1) (Nat.mul 3 A0)))
  · rw [hfast] at hl
    exact leafOk_sound ht hM h2v hab hl
  · simp only [Bool.and_eq_true] at hfast
    have f1 : 3 * b + 1 ≤ A0 := Nat.ble_eq.mp hfast.1
    have f2 : A0 + b + 1 ≤ B0 := Nat.ble_eq.mp hfast.2.1
    have f3 : B0 + 1 ≤ 3 * A0 := Nat.ble_eq.mp hfast.2.2
    exact not_can2_fast h2v hab (by omega) (by omega) (by omega)

private lemma aSafe_sound {k a b A0 B0 t : ℕ}
    (hdfs : dfs2 k a b = true) (hab : a ≤ b)
    (hs : aSafe (2 ^ k) (2 ^ k - 1) b A0 B0 = true) :
    ¬ canEmptyWithin (k + 2) ![a, b, t + A0, 2 * t + B0] := by
  unfold aSafe at hs
  set W := cond (Nat.ble (2 * A0) B0) (B0 - 2 * A0) (2 * A0 - B0)
  set V := cond (Nat.ble (2 * b) W) W (2 * b)
  simp only [Bool.and_eq_true] at hs
  have hW : (B0 ≤ 2 * A0 + W) ∧ (2 * A0 ≤ B0 + W) := by
    dsimp only [W]
    cases hc : Nat.ble (2 * A0) B0
    · have hlt : ¬ (2 * A0 ≤ B0) := by intro h; have := Nat.ble_eq.mpr h; rw [this] at hc; cases hc
      simp only [cond_false]; omega
    · have hle : 2 * A0 ≤ B0 := Nat.ble_eq.mp hc
      simp only [cond_true]; omega
  have hV : 2 * b ≤ V ∧ W ≤ V := by
    dsimp only [V]
    cases hc : Nat.ble (2 * b) W
    · have hlt : ¬ (2 * b ≤ W) := by intro h; have := Nat.ble_eq.mpr h; rw [this] at hc; cases hc
      simp only [cond_false]; omega
    · have hle : 2 * b ≤ W := Nat.ble_eq.mp hc
      simp only [cond_true]; omega
  have c1 : 9 * (2 ^ k * b) + (2 ^ k - 1) * b + 2 ^ k * V + 1 ≤ A0 + B0 := Nat.ble_eq.mp hs.1
  have c2 : 3 * (2 ^ k * b) + (2 ^ k - 1) * b + 2 * (2 ^ k * V) + 1 ≤ A0 + B0 := Nat.ble_eq.mp hs.2.1
  have c3 : (2 ^ k - 1) * b + 4 * (2 ^ k * V) + 1 ≤ A0 + B0 := Nat.ble_eq.mp hs.2.2
  exact analytic_sound k a b (t + A0) (2 * t + B0) b V hdfs hab (le_refl b) hV.1
    (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma checkTree_sound (M t : ℕ) (ht : t < 31360) (hM : M.testBit t = true)
    (k : ℕ) : ∀ (x y A0 B0 : ℕ),
    dfs2 k x y = true →
    checkTree M k (2 ^ k) x y A0 B0 = true →
    ¬ canEmptyWithin (k + 2) ![x, y, t + A0, 2 * t + B0] := by
  induction k with
  | zero =>
    intro x y A0 B0 hdfs hc
    rw [checkTree0] at hc
    simp only [ds0, Bool.not_eq_true'] at hdfs
    cases hxy : Nat.ble x y
    · rw [hxy] at hc
      have hgt : y ≤ x := by
        by_contra h; have := Nat.ble_eq.mpr (by omega : x ≤ y); rw [this] at hxy; cases hxy
      rw [perm_swap01]
      have hdfs' : can2_2v y x = false := by
        simpa [can2_2v, Nat.min_comm, Nat.max_comm] using hdfs
      exact leafCheck_sound ht hM hdfs' hgt hc
    · rw [hxy] at hc
      exact leafCheck_sound ht hM hdfs (Nat.ble_eq.mp hxy) hc
  | succ k ih =>
    intro x y A0 B0 hdfs hc
    rw [checkTreeS] at hc
    have step_aux : ∀ (a b : ℕ), a ≤ b → dfs2 (k + 1) a b = true →
        stepCheck (checkTree M k) (2 ^ (k + 1)) a b A0 B0 = true →
        ¬ canEmptyWithin (k + 3) ![a, b, t + A0, 2 * t + B0] := by
      intro a b hab hd hstep
      unfold stepCheck at hstep
      cases hs : aSafe (2 ^ (k + 1)) (Nat.sub (2 ^ (k + 1)) 1) b A0 B0
      · rw [hs] at hstep
        simp only [cond_false, Bool.and_eq_true] at hstep
        obtain ⟨hbA, hAB, m1, m2, m3, m4, m5, m6⟩ := hstep
        have hbA' : b + 1 ≤ A0 := Nat.ble_eq.mp hbA
        have hAB' : A0 + 1 ≤ B0 := Nat.ble_eq.mp hAB
        have hp2 : Nat.div (2 ^ (k + 1)) 2 = 2 ^ k := by
          change 2 ^ (k + 1) / 2 = 2 ^ k
          rw [pow_succ, Nat.mul_div_cancel _ (by omega : 0 < 2)]
        rw [hp2] at m1 m2 m3 m4 m5 m6
        simp only [ds1, Bool.and_eq_true, Bool.not_eq_true'] at hd
        obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hd
        have hp := can2_2v_false_props h0
        have hmin : min a b = a := min_eq_left hab
        have hmax : max a b = b := max_eq_right hab
        rw [hmin, hmax] at h1 h2 h3
        rintro (⟨i, hi⟩ | ⟨st, ⟨i, j, hij, hle, rfl⟩, hst⟩)
        · fin_cases i <;> simp at hi <;> omega
        · fin_cases i <;> fin_cases j <;> first | contradiction | skip
          · change canEmptyWithin (k + 2) (Function.update (Function.update ![a, b, t + A0, 2 * t + B0] 0 (2 * a)) 1 (b - a)) at hst
            have heq : (![2 * a, b - a, t + A0, 2 * t + B0] : State) =
                Function.update (Function.update ![a, b, t + A0, 2 * t + B0] 0 (2 * a)) 1 (b - a) := by
              ext m; fin_cases m <;> rfl
            rw [← heq] at hst
            exact ih (2 * a) (b - a) A0 B0 h1 m1 hst
          · change canEmptyWithin (k + 2) (Function.update (Function.update ![a, b, t + A0, 2 * t + B0] 0 (2 * a)) 2 (t + A0 - a)) at hst
            have heq : (![2 * a, b, t + (A0 - a), 2 * t + B0] : State) =
                Function.update (Function.update ![a, b, t + A0, 2 * t + B0] 0 (2 * a)) 2 (t + A0 - a) := by
              ext m; fin_cases m <;> (simp; try omega)
            rw [← heq] at hst
            exact ih (2 * a) b (A0 - a) B0 h2 m2 hst
          · change canEmptyWithin (k + 2) (Function.update (Function.update ![a, b, t + A0, 2 * t + B0] 0 (2 * a)) 3 (2 * t + B0 - a)) at hst
            have heq : (![2 * a, b, t + A0, 2 * t + (B0 - a)] : State) =
                Function.update (Function.update ![a, b, t + A0, 2 * t + B0] 0 (2 * a)) 3 (2 * t + B0 - a) := by
              ext m; fin_cases m <;> (simp; try omega)
            rw [← heq] at hst
            exact ih (2 * a) b A0 (B0 - a) h2 m3 hst
          · change b ≤ a at hle; omega
          · change canEmptyWithin (k + 2) (Function.update (Function.update ![a, b, t + A0, 2 * t + B0] 1 (2 * b)) 2 (t + A0 - b)) at hst
            have heq : (![a, 2 * b, t + (A0 - b), 2 * t + B0] : State) =
                Function.update (Function.update ![a, b, t + A0, 2 * t + B0] 1 (2 * b)) 2 (t + A0 - b) := by
              ext m; fin_cases m <;> (simp; try omega)
            rw [← heq] at hst
            exact ih a (2 * b) (A0 - b) B0 h3 m4 hst
          · change canEmptyWithin (k + 2) (Function.update (Function.update ![a, b, t + A0, 2 * t + B0] 1 (2 * b)) 3 (2 * t + B0 - b)) at hst
            have heq : (![a, 2 * b, t + A0, 2 * t + (B0 - b)] : State) =
                Function.update (Function.update ![a, b, t + A0, 2 * t + B0] 1 (2 * b)) 3 (2 * t + B0 - b) := by
              ext m; fin_cases m <;> (simp; try omega)
            rw [← heq] at hst
            exact ih a (2 * b) A0 (B0 - b) h3 m5 hst
          · change t + A0 ≤ a at hle; omega
          · change t + A0 ≤ b at hle; omega
          · change canEmptyWithin (k + 2) (Function.update (Function.update ![a, b, t + A0, 2 * t + B0] 2 (2 * (t + A0))) 3 (2 * t + B0 - (t + A0))) at hst
            have heq : (![a, b, 2 * t + 2 * A0, t + (B0 - A0)] : State) =
                Function.update (Function.update ![a, b, t + A0, 2 * t + B0] 2 (2 * (t + A0))) 3 (2 * t + B0 - (t + A0)) := by
              ext m; fin_cases m <;> (simp; try omega)
            rw [← heq, perm_swap23] at hst
            have hd_self : dfs2 k a b = true := by
              have h' : dfs2 (k + 1) a b = true := by
                simp only [ds1, hmin, hmax, Bool.and_eq_true, Bool.not_eq_true']
                exact ⟨⟨⟨by simpa [hmin, hmax] using h0, h1⟩, h2⟩, h3⟩
              exact dfs2_mono k a b h'
            exact ih a b (B0 - A0) (2 * A0) hd_self m6 hst
          · change 2 * t + B0 ≤ a at hle; omega
          · change 2 * t + B0 ≤ b at hle; omega
          · change 2 * t + B0 ≤ t + A0 at hle; omega
      · exact aSafe_sound hd hab hs
    cases hxy : Nat.ble x y
    · rw [hxy] at hc
      have hgt : y ≤ x := by
        by_contra h; have := Nat.ble_eq.mpr (by omega : x ≤ y); rw [this] at hxy; cases hxy
      rw [perm_swap01]
      exact step_aux y x hgt (by rw [dfs2_comm]; exact hdfs) hc
    · rw [hxy] at hc
      exact step_aux x y (Nat.ble_eq.mp hxy) hdfs hc

private lemma shift_sound {M A0 B0 t : ℕ}
    (hsum : A0 + B0 = 53765)
    (ht : t < 31360)
    (hM : M.testBit t = true)
    (hchk : checkTree M 8 256 51 70 A0 B0 = true) :
    ¬ diameterAtMost (53886 + 3 * t) 10 := by
  intro hall
  have htot : total ![51, 70, t + A0, 2 * t + B0] = 53886 + 3 * t := by
    simp [total, Fin.sum_univ_four]
    omega
  exact checkTree_sound M t ht hM 8 51 70 A0 B0 dfs2_51_70 hchk (hall _ htot)
private def M1 : ℕ := 0xfffbffffffffffff7bffffffffffefffffeffffffdfffffffff7bfbffffffffffff7fefffffffffefffffffbffffdfffffffffffebffffffffffff7ff7bfffffffeffffffffefffdffffffffffffbbfffffffffff7ffffeffffffeffff7ffff7bfdffffffffffffbfeffffffffff7ffffffbffffefffffffffffedffffffffffffbff7bffffffff7fffffffefffeffffffffffffdbfffffffffffbffffefffffff7ffffffff7bfeffffffffffffdfeffffffffffbffffffbfffff7ffffffffffeeffffffffffffdff7bffffffffbfffffffeffff7fffffffffffebfffffffffffdffffefffffffbfff7ffff7bff7fffffffffffefeffffffffffdffffffbfffffbffffffffffef7fffffffffffeff7bffffffffdfffffffeffffbffffffffffff3fffffffffffeffffefffffffdffffffff7bffbffffffffffff7effffffffffeffffffbfffffdffffffffffefbffffffffffff7f7bffffffffefffffffeffffdffffffffffffbffffffffffff7fffefffffffefff7ffff7bffdffffffffffffbefffffffffff7fffffbfffffeffffffffffefdffffffffffffbf7bfffffffff7ffffffeffffeffffffffffff9ffffffffffffbfffeffffffff7fffffff7bffeffffffffffffdefffffffffffbfffffbffffff7fffffffffefeffffffffffffdf7bfffffffffbffffffefffff7fffffffffffaffffffff7fffdfffeffffffffbff7ffff7bfff7fffffffffffeefffffffffffdfffffbffffffbfffffffffeff7fffffffffffef7bfffffffffdffffffefffffbfffffffffffb7fffffffffffefffeffffffffdfffffff7bfffbffffffffffff6fffffffffffefffffbffffffdfffffffffeffbffffffffffff77bfffffffffeffffffefffffdfffffffffffbbffffffffffff7ffeffffffffeff7ffff7bfffdffffffffffffaffffffffffff7ffffbffffffefffffffffeffdffffffffffffb7bffffffffff7fffffefffffefffffffffffbdffffffffffffbffefffffffff7ffffff7bfffeffffffffffffcffffffffffffbffffbfffffff7ffffffffeffeffffffffffffd7bffffffffffbfffffeffffff7ffffffffffbeffffffffffffdffefffffffffbf7ffff7bffff7fffffffffffeffffffffffffdffffbfffffffbffffffffefff7fffffffffffe7bffffffffffdfffffeffffffbffffffffffbf7fffffffffffeffefffffffffdffffff7bffffbfffffffffffe7fffffffffffeffffbfffffffdffffffffefffbffffffffffff7bffffffffffefffffeffffffdffffffffffbfbffffffffffff7fefffffffffef7ffff7bffffdfffffffffffebffffffffffff7fffbfffffffeffffffffefffdffffffffffff3bfffffffffff7ffffeffffffeffffffffffbfdffffffffffffbfeffffffffff7fffff7bffffefffffffffffedffffffffffffbfffbffffffff7fffffffefffeffffffffffff5bfffffffffffbffffefffffff7fffffffffbfeffffff7fffffdfeffffffffffb7ffff7bfffff7ffffffffffeeffffffffffffdfffbffffffffbfffffffeffff7fffffffffff6bfffffffffffdffffefffffffbfffffffffbff7fffffffffffefeffffffffffdfffff7bfffffbffffffffffef7fffffffffffefffbffffffffdfffffffeffffbfffffffffff73fffffffffffeffffefffffffdfffffffffbffbffffffffffff7effffffffffe7ffff7bfffffdffffffffffefbffffffffffff7ffbffffffffefffffffeffffdfffffffffff7bffffffffffff7fffefffffffefffffffffbffdffffffffffffbefffffffffef7ffff7bfffffeffffffffffefdfffffffffff7bffbfffffffef7ffffffeffffefffffffffff79ffffffffffffbfffeffffffef7ffffffffbffeffffffffffffdeffffffffff73ffff7bffffef7fffffffffefeffffffffffffdffbfffffffffbffffffefffef7ffffffffff7affffffffffffdfffefffffff7bffffffffbfef7fffffffffffeefffffffffffdffff7bffffffbfffffffffeef7fffffffffffeffbfffffffffdffffffeffff7bffffffffff6b7fffffffffffefffeffffffffdffffffffbfffbffffffffffef6fffffffffff6ffff7bffffffdfffffffffef7bffffffffffef7fbfffffffffeffffffefffffdffffffffff7bbffffffffffef7ffeffffffffeffffffffbfffdfffffffffff7affffffffffef7fff7bffffffefffffffffeffdffffffffffffbfbffffffffef7fffffefffffeffffffffff7bdfffffffffff7bffefffffffef7ffffff7bfffeffff7fffffffcfffffffffff7bfff7bfffffef7ffffffffeffeffffffffffffdfbfffffffff7bfffffeffffef7fffffffff7beffffffffffffdffeffffdffffbfffffffbdfef7fffffff7fffef7ffdfffffffdfff7bdfdf7f7bffff7fffef6f7dfffffffdffefbdfdf7fffffdf7fffef5f7dfbfffffcfff7ad7df7fffffff7effef5f7dffffdffdffffbd7d73fffffff7ffee75f7dffffff7cfff7bd7df7ffdffff7ffdef5f3dfffffffdfef7bd7df7fffffef7ffdef5f7dfdfffffd7ff7b53df7fffffff6f7def5f7dffffeffdfff7bd7df5fffffff7ffdeb5f7dfeffffed7ff7bd7df7ffeffff7ffdef5f5dfffffffdff73bd7df7ffffef77ffdef5f7dfefffffdfff7bd5df7ffffdff7fbdef5f7dfffef7fdfff7bd7df6ffffdff7ffded5f7dfffff775bff7bd7df7fef7dff7ffdef5f6dfffff7fdfff5bd7df7ffffdfb7ffdee5f7def7ff7fdfff7bd6df7ffffdff7fddef5f7dffff73fdfff7bd7de77fffdff7ffdee5f7dfffff7fddff7bd7df7fffbdff7ffdef5e75fffff7fdfff6bd7df7ffffdfd7ffdef5f7df7bff7fdfef7bc75f7fffffff7fadef5f7dffffedfdfef7bd7df7bfffffe7fbdef5f7dffffff7deef7bd7cf7fffdfff7fbfef5f39fffffffdfeef3d7cf7ffffffe7fbfef5f3dffdffffdfed7bd78f7fffffff7eb7ef5f3dfffffefdfedfbd7cf7dffffff7fb7e71f3dfffffffcf6d7bd7cf7fffefff7fb7ef5f3dfffffffdfedfbd7cf7effffef7fb7ef563dffeffffdfff7bd58f7fffffff7f7bef563dffffef7dffffbd58f7eff7fff7fffef563dffffff7dfbf7bd58f7ffef7ff7fffef563cfffffffdffff9d58f7f77fff73fffef573dfed7fffdfff7bd5cf7ff7ffff7ffdef573dffdfffbdffffad5cf6f77ffff7fffef473dffdffffdfdf7bd5cf7ff77bff7fffef572d7fdffff9ffffad5cf7ebffffe5fffef7f3dfafbfff9fff7bdec77ebffffe7ff6ef7f3dfaffffd9ffffbdfcf76bffffe7fffee773dfaf7ff79fef7bdfdf7ebdfdfe7fffcf7f7dbaf7ffedfffe35fdf7ebdffff6fffcf7f7dfaf5fffdfff73df5b7ebdffff7fef4f7f7dfaf7ffedffff3dfdf7e9dffff7fffcf7b7dfaf7fffdef773dfde7ebdfeff7fffef7f79daf7ffd5ffff39fde7efdfff677ffef7f79fbf6ffddfff7bdfcc7efdfff77fffaf7f79ebf7fed5ffffbdfde7eedfff77fffef7d79fbf77f5df7b7bdfdf7efdcf777fffef7f7debf77fddffffbdfdf7efddff77bffef7f7dfbe77fddfff7bdfde7efddff77fffcf7f7dfbf77f59efffbdfdf7ef5dff77bffef7e7dfbf7ffddefd7bdfdf7efdffb77bfeef7f7cf3f7fffdeffbbcfdf7efdffff79feef7f7dfbf7bffdeff3bdfcf7afdffff7bfeef7f7debf7fffdeffbbdfdf7af9ffff3ffeef6f7debfffd7cffe3bdfdf7effff5f3ffee77f7d7bfffdfcfffbad7df7effff7f3eeeef7f7dfbffdffcffb3bdfdf3effffef3feee77f7debfffffcffbbbdf5f7afdffff3ffeef753debfffffcfef3bdf577affffef3fffef7d5de9bffffcffffbdbd77aefffff2f7fef7f5debbfeffcfff7bdfd75aefff7d3fff6b7f5dfbfffde47fffbdfd77efe7f7d3fffef7f5dfbfffd74fff2bdfd76efffe773fffaf7f5dfafffdfcfffebddd77effff7f37bfaf7f55fbfef5fcffb7bdfd56effffff3fefed7f55fbfffffcbfbfbdfd57eef3fff3fefef7f0dfbeafffcffb5bdff776fabf6b3fefef7efdeb6aff7cdfbfbdaff7ffaffdf36cfef7dbdffebfb3cdff6bdf7677faffcf37ffee7dfdffebff7cdfff99b7f7ff2bfdf7fffe67cb5ffebff75fff699f7776eaffcd2fffe75dfddfa9ff74fbbf9cb7977eaf75f7fef677dbccfabf925ffb79dff77bcafe4f33ffe779fdefa17b7cef3f9dbec7feade5f5bdd477fa9cfaf7e317f6719ff67f43ffce13dfc76cfdff8e7f707d1f9d2bc7ff2fb1d5ef7877aad47effe317fd78cef77de3ff8d51ffe738fdf76b3f74779f9cbf47fdaef1d5dfec77fade76fbf517ff79cff77f83ffc919ffa7747dffef3f6c7e8e9dbde7ffadd1b5ffb877f2ca3efef297fe4147f77ef3ffcf48ff275e6dfbcd1f7c7bcc8d3fa3ffaf79b7ef7037facf3efde68fff68c6f13fd1ffce3cffe37a25fee79b7cff478db693ff87e8f7ffde27fa5d1edf73cfff7883f56f792fce747fe36f34fdec8f7cbde6adbfd1ffafbcf6f7aa35fa479aeef743ff7ad3f71ee8b74e067be97d1cff6acf7c7fa385af71efabf077ffee17f8ce8ee7f1c7bd3a51f72fb8bfc67a3fca779c36ee477cfef39d9fe0ff2adc737bf497ea43ce7e6391fd6b59e70ff27dce073ded7e4c77ede73c9fd9bdbf30d7a7c9375af692fac766fff0d10f5bccf71fda6bca759fef73cc7f6fb37cce79a98ff07f87ed35fdbec77ac5e6bfb7d9ff7b9cd716fb3fce379aee67647eeef34cdbecb9bfd06babbd97ff7ac53a45a2ff2351a76b96771fab30c43ecfe47dc49fafc95cef3cb1a6e33b86b5167efe77baccd2cec0ceef1bde7133d9dbcb3b4a2d7fb8dd2f69e4efe13dbfe13ca5bee7f4a4e7988ddcfefa94f273dbb312f3126e7f73ea7ad1efcdcafc0fce3dbb755fa32b46bf3c93f84f78b4a4557e2b4d366ca2e2ed35e38f35ddbfab80f8668bbdb6f79e2e0374fabef3eaca6efc9ad6447b5dd36b7bc7af4b1beb6779f6edd76cad6f2cbda6eba57d67d5b695ba9ebcf9e09b9632d7974edb76ee2e52e75bcc77cfde7ce96d982a714faf6bb3d52e61b3c7d628ebc51e79cee76df9a3cf0f59a33bb4fbe78bbc64e68d24f177863ed3e78ee6bbd7da7cd3ddde7b58472e7bb3ef2669e74bf53fefcd3ce9eeada9f1a5853dd5f6be34fbc7923dfac69e72d3776f58d3ef4ec8cf6f987d4bd598ee6389bf73b12f6e71f60e766b5fc63ce8cecc7bc9e74d09d1af1fb8eb67a93766958c7ee724bf76f3af5ea09ebe5679dbcc99fa5b8e315bb32beb79e36e306f6eec3eedceecfae5a59fb59dad7fb4ea96b2b29eb69b66d7365b52e362daeeea36da6d4b99db6d7bdc8269b9aaa3238469776ca6e57a0dce6fa2cdae499d952559bdec36a92e3a71bde6f774db2cb5b8d666aaeed2ee82c1ca5c5adfe2499a4b8f33686b376d32eb632de46daefdece9ae9db505b5afb7d1aeaa339a8ec873db56b279dfe22a6acc6e78f1ce7d08cde77f98a38338b8a3d725f7672ea4f26a8e4cc5e79f1c60dcb46c7363ae32b3af2ebd55cd56b4bbcfacbae6dea37af1ce3c53c2c77e9aeb0b3a68cfb769f36f4b3cea6
private def M2 : ℕ := 0x4000000000000840000000000100000100000020000000008400000000000000801000000000100000004000020000000000014000000000000800840000000100000000100020000000000004400000000000800001000000100008000084020000000000004010000000000800000040000100000000000120000000000004008400000000800000001000100000000000024000000000004000010000000800000000840100000000000020100000000004000000400000800000000001100000000000020084000000004000000010000800000000000140000000000020000100000004000800008400800000000000100000000000020000004000004000000000010800000000000100840000000020000000100004000000000000c0000000000010000100000002000000008400400000000000081000000000010000004000002000000000010400000000000080040000000010000000100002000000000000400000000000080001000000010008000084002000000000000410000000000080000040000010000000000102000000000000408400000000080000001000010000000000006000000000000400010000000080000000840010000000000002100000000000400000400000080000000001000000000000002084000000000400000010000080000000000050000000080002000100000000400800008400080000000000011000000000002000004000000400000000010080000000000010840000000002000000100000400000000000480000000000010001000000002000000084000400000000000090000000000010000040000002000000000100400000000000088400000000010000001000002000000000004400000000000080010000000010080000840002000000000000500000000000080000400000010000000001002000000000000480000000000080000010000010000000000042000000000000400100000000080000008400010000000000003000000000000400004000000080000000010010000000000002840000000000400000100000080000000000410000000000002001000000000408000084000080000000000010000000000002000040000000400000000100080000000000018400000000002000001000000400000000004080000000000010010000000002000000840000400000000000180000000000010000400000002000000001000400000000000084000000000010000010000002000000000040000000000000080100000000010800008400002000000000001400000000000080004000000010000000010002000000000000c4000000000008000010000001000000000040200000000000040100000000008000008400001000000000001200000000000040004000000008000000010001000000000000a4000000000004000010000000800000000040100000080000020100000000004800008400000800000000001100000000000020004000000004000000010000800000000000940000000000020000100000004000000000400800000000000100000000000020000084000004000000000010800000000000100040000000020000000100004000000000008c0000000000010000100000002000000000400400000000000081000000000018000084000002000000000010400000000000080040000000010000000100002000000000008400000000000080001000000010000000004002000000000000410000000001080000840000010000000000102000000000008400400000001080000001000010000000000086000000000000400010000001080000000040010000000000002100000000008c000084000010000000000010000000000000020040000000004000000100010800000000008500000000000020001000000084000000004010800000000000110000000000020000840000004000000000110800000000000100400000000020000001000084000000000094800000000000100010000000020000000040004000000000010900000000000900008400000020000000001084000000000010804000000000100000010000020000000000844000000000010800100000000100000000400020000000000085000000000010800084000000100000000010020000000000004000000000010800000000000100000000008420000000000084001000000010800000084000100008000000030000000000084000840000010800000000100100000000000020400000000084000001000010800000000084100000000000020010000200004000000042010800000008000108002000000020008420208004000080001080820000000200104202080000020800010a0820400000300085282080000000810010a08200002002000042820c0000000800118a0820000008300084282080020000800210a0c20000000201084282080000010800210a0820000000280084282080000000900210a0820000100200084282080000000800214a0820100001280084282080010000800210a08200000002008c4282080000108800210a00201000002000842a2080000200804210a0820001080200084282090000200800210a0820000088240084282080108200800210a09200000802000a4082080000204800211a0821080080200084292080000200802210a08200008c0200084282188000200800211a0820000080220084282080004200800210a18a0000080200094282080000200800210a082084008020108438a000000000805200a0820000120001084282084000001804210a0020000008211084283080002000804010a0c6000000020110c203080000001804010a0c20020000201284287080000000814810a0c20000010201204283082000000804810e0820000000309204282080001000804810a0c20000000201204283081000010804810a9c200100002000842a6080000000800410a9c200001082000042a7081008000800010a9c200000082040842a7080010800800010a9c20000000200006287080080008c00010a0c201280002000842a3080080000800210a8c200200042000052a3080080000800010a8c200200002000842a3080088400800010a8d200200006000052a3081400001a0001080c2050000060008421388140000180091080c2050000260000420308940000180001188c205080086010842020814200018000308082450000120001ca020814200009000308082050a00020008c20a4814200008010b00082050800120000c2020816200008000308482050800021088420208042010080001080862108002a0000c6021800200098000108086000900220008420338002000880005080861008012a00004202180120008800010828400088022084802020010230880000008082140080220000420008102200884001080820418802200084202180022008800030808204088026100042020810a20088400108182040800221028420208102004884011080030c000002100443000810200008601108002040840021004420108502000084011080821408000210044200085020000c00110800214000281001c42000810000a040011880020400020100045280081000080411000800204002003004c02000c1000010c011088002140000030044020a005020000c001108ac014000003000c420a805000010c0001082a01440000300004202885100000d0001080a2144010030008420288510008240009480a2040002198000420288100808240001080a204000289000d420289100018840005080a2050002010001422288100008048001080a204010a0100480202a91000000c0100280aa0400000340000202a8110c000c0000080f204110003004a0000889044094c0100001021491008320400210080050020c9300082400014008320094208908050030c80011820000140083200066080000d402080001982480014008a00096608809150032d00018a2002056008b044023086081508a0001088824130440298004822008843100b04c00188600104e800310c0220038015208004029800563040810e001866009803c0031cc001883000061800f006002942800d00e201087085523800018e002853108821c00708c0018c7020894400b00604300b802510e28000388052189040ae000863008807c0036c0005803800010c093017102021800502c400047880d35c000086001b68000810c00309700d821920412c003043360805c00508648100f400530c102087000972806c02e0031c3001c809a0108648300b842086c007817080021d805824100883000837802900650210b001c80cb00016083401952002e005003080005ca05a0451000b400852808e01748b109041280a100952083005c22008e10440b800001e80721400802304285aa00d00300398540358863c810a803010c62001f00d5228c000b6815b4018018660094a218e00d8231d0421080b2080208c320064000cf205036c8250964003081000a24d0041308e00590218a6010843380104c83318654200f806812c800413885220140082600846328c104c031886510808380100cb3041344002f9040022800853ac5324500d8265084698860148b30c1300b8039401026a110c30e1004c03902a100008845330c100a1110e4018e48020010c03142000720c00609000ec0000ec118011803400067100100006a0480204ca100e110000c11802a10220502f001c2048a205c802940832c03a0074810280154a249924d0002881c70882040142b02993402080061d0340304400c1124900260099304820c90003840a040108806091228934080430249044a80182241220521030419240984206091048910c02c10a40388200182149067900a3040804822c11e4c3001d6002ac186210882045830c00658800b041824039111628a048070802c1060084420058228020184a3b841004810891608a40ac00022c1140142060c5030802801418a043005820138408c208090270810a01610806780340a47119c62008842d0110e01e108142011c2102103843218a2540850a047108806880062118010c300880450a05e2001a80624134601a0518e2048d014821c814e100102c0122103051a4020082050804b1469040c2049249920c1a48910892410148924922402049204235d9240100c9063920813491285720180493241b64028d8224011c91691048a4019008324d308062890541124116c120582040018b24190408c1310481249108842098040021104512208e2001008265104882510068820894482201dd0112280060831827400088067582083005820820890410b04916082080060831c2348900c10418c48108102a81089420430430419205c800a31c32c1900816410e0011230489608902443048
private def M3 : ℕ := 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000008400000000000080000000000000000000000002000000000000000000000000000000000000000000000000002000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000002000000000008000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000800000000000100000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008004000000000000800010000000000000000000000000000000000000000000000000000000000000000000001000000000008000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000020000800000000000080000000000000000000000000000000000000000000000000000000080000000000010000000000002000000000000000000000000080000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000800010100000000000000000400000000000000001000000080000000004000000000000000010000000000000000040000000000000000100000000000000020400008000004000080000000800010000000080000000000020000000000000000000000000000000000000100000000000000000000008000000000000000000000000000000000000000000000000000000000000080000800000000000200000000000000000800000000000080002000000000000000000000000000000000020000400000000001080000000020000000200000000080000000808000000200000002000000000800010008000000000000040020000000000000100080000000000000400000000000000000000020000000001000000080000000000000000202000000000000400000000000080000000000000000000000000000000080000000000000000200000000000000000800000000000000002000000000000000008000000000000000020000000000000000000404000000000000200004000000000000000010000000000000004040000000000000010100000000400000000420000001000000001080000004000000004040000000000000010000200000000000000000800000000000000002000000000000004008000000000000001020000000000000000080000000000000000200000000000040000800000008000100002001000420000400000004000080000000020010008000004001000000020a000208000001000c08000800000080000020002010020010008002004040100000000a0000000008010004080000000000000002220000000000008080880020000000000002201000000000000008000000000000000026000088020000000000006040000002020a000000000001010508000830080000000020000080000020208080001240000000000000008800000000110000001008000000000000000140001000000000300100000000000000000020a020040000040008000080108080000000021210000000000000000040010840000010000000080000040001000000f08000004200001000000058400000000408001000001001000c080000040800440000008000000000000080000000400000000000800000000830010008020004000000000028800000018000100000200240000800000080000905080000000820a02000000004040000000800008000000000024000001000020000000008100000000000000020000000000001080001000000200002000004100000000000008010000008001000000040000b0000100002004000020000404000044008088101000000012135000000200084240424040090800002108012101002401002424000080b18006020010501010c040044040c81808004010400103001003000400000004400000040041000020a80008010800100181042000042020000500500404041080001c880010100041101010400208020200484001014840410800000000012109040101010028008084800404000060060490008202000000181000020001020000200004084001004000810000008000100100000101010020000300004404000004040080800410a08090100081111000020010420200004009084040050801010000010100202101040020a4a4202080041000860400400210104080080040011010010000280202000001440000c0080800810808080200107103000040010a20600400004104040090860010818400108000101400001800020200404204084040400040010818090010100101000001a400242020000010041014100400008000004081401000100010010240000800000040444400c1804800010080080100010001000224202000200004000c1000000080000004000010001000900112c3021a1200104042430408404800084041080021011000210004002084a40000800410400012104042001040000058000118106000083121000000450444704084000080050080411000218006081000202800810410440500002202001000010410000000504000080243800000414848500000004009080101
private def M4 : ℕ := 0x20000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000080000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000004000000000000000010000000000000000040000000040000000100002000000000000000008000000000000000020000000000000008080200000000040000000800000000000000002000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000040000000000000000000000000000000000000000000000000000000080000000000000000000000002000000000000000000100000080000000000000000000000000000040200000000000000001000000000000000000000301000000040000000004000000000000000011000000000200000000100040000000000000000000000000000000000000201000010000040000000000008000000000000001800050200000000002000000000000000000000000000000000000000000200000010000040000000000008000000400000101800010000000000400000044040000000000800000480000000000000040000000002000000100000000009180000404000000000002000000000000000000020000084000040000010000000000000000000000010000002020000000800000008080000000000000000000000000000000080000080004000000000004000000000000010010000000000000040040000000000000000000800000000000000002008000000000000000020000000000000000000000000000000000000004000000200400000080000000001100008000000000001000000010080001004000080000008000000000000000000040000200004000000100000001000000000400000000000080000000000000000000000000000000000000000000000000000000000000000000000080000010000080000002000002020000000000000000000000400000000000001000008000000000000000000200000000000100090000200000000000000000000400000000000000000000000000000000000000010000000000000000040000000000000084000000000000800200000000100400000800020000000200002001040000000800000000020100400000000000084000000004000040200000800000241000900000000000000000000040020000000008000800000000010000000000200004010000040000010404020100000000800000000040100000000000020000000000c000000001800008000010000313000000002000000008400000000004000020008400000000001000000000000000000010000400000000000000000010
private def M5 : ℕ := 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000004000000000000000000000000000000000040000000000000000100000000000000000400000000000000000000020010800000000000000000000000000000000000080000000000010000000000000000000000000000000000000000000000000010000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000080000000800000080004000000000000020000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000010000000000000000101028000000000000400000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000200014002000000000000000008000000000000000020000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000100000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000410000200000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000001000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def M6 : ℕ := 0x80000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000

private lemma mask_cover :
    Nat.lor M1 (Nat.lor M2 (Nat.lor M3 (Nat.lor M4 (Nat.lor M5 M6)))) =
      Nat.sub (Nat.shiftLeft 1 31360) 1 := by
  decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 20000 in
private lemma check_1 : checkTree M1 8 256 51 70 17920 35845 = true := by
  decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 20000 in
private lemma check_2 : checkTree M2 8 256 51 70 17928 35837 = true := by
  decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 20000 in
private lemma check_3 : checkTree M3 8 256 51 70 17911 35854 = true := by
  decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 20000 in
private lemma check_4 : checkTree M4 8 256 51 70 17926 35839 = true := by
  decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 20000 in
private lemma check_5 : checkTree M5 8 256 51 70 17910 35855 = true := by
  decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 20000 in
private lemma check_6 : checkTree M6 8 256 51 70 17912 35853 = true := by
  decide +kernel

private lemma main_t (t : ℕ) (ht : t < 31360) : ¬ diameterAtMost (53886 + 3 * t) 10 := by
  have hfull : (Nat.sub (Nat.shiftLeft 1 31360) 1).testBit t = true := by
    change (1 <<< 31360 - 1).testBit t = true
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true ht
  rw [← mask_cover] at hfull
  change (M1 ||| (M2 ||| (M3 ||| (M4 ||| (M5 ||| M6))))).testBit t = true at hfull
  simp only [Nat.testBit_lor, Bool.or_eq_true] at hfull
  rcases hfull with h1 | h2 | h3 | h4 | h5 | h6
  · exact shift_sound (by decide) ht h1 check_1
  · exact shift_sound (by decide) ht h2 check_2
  · exact shift_sound (by decide) ht h3 check_3
  · exact shift_sound (by decide) ht h4 check_4
  · exact shift_sound (by decide) ht h5 check_5
  · exact shift_sound (by decide) ht h6 check_6

end OMA.PourTenH4

theorem OMA.solution : OMA.R_oeis_a383586_R1_H2_R2_H2_R1_H2_R1.H4 := by
  intro S hlo hhi hmod
  have hS : S = 53886 + 3 * ((S - 53886) / 3) := by omega
  have ht : (S - 53886) / 3 < 31360 := by omega
  rw [hS]
  exact OMA.PourTenH4.main_t ((S - 53886) / 3) ht
