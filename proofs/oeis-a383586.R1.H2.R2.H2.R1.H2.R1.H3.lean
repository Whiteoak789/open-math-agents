import OMAReductions.R_oeis_a383586_R1_H2_R2_H2_R1_H2_R1

/-!
# Resistance to ten pours on 53884 ≤ S < 147964 with S % 3 = 2

Every S in [53884, 147964) with S % 3 = 2 has the form S = 53885 + 3 * t
with 0 ≤ t < 31360. For each shift (A0, B0) with A0 + B0 = 53764, the initial
state ![51, 70, t + A0, 2 * t + B0] has total sum S.

We combine:
1. An analytic induction lemma (`analytic_sound`) tracking U ≥ max(x, y) and
   V ≥ max(|B - 2A|, 2U), which prunes ~95% of the depth-8 game tree for all
   t : ℕ simultaneously using `dfs2 8 51 70 = true`.
2. An exact pure-Nat symbolic tree verifier (`checkTree`) over the remaining
   depth-8 leaves, checking that no leaf collision falls on a bit t set in the
   shift's 31360-bit mask M.
3. 7 shifts (d ∈ {-2, -6, 12, 3, -12, 4, 6}) whose bitmasks cover every t < 31360.
-/

namespace OMA.PourTenH3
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
    (hsum : A0 + B0 = 53764)
    (ht : t < 31360)
    (hM : M.testBit t = true)
    (hchk : checkTree M 8 256 51 70 A0 B0 = true) :
    ¬ diameterAtMost (53885 + 3 * t) 10 := by
  intro hall
  have htot : total ![51, 70, t + A0, 2 * t + B0] = 53885 + 3 * t := by
    simp [total, Fin.sum_univ_four]
    omega
  exact checkTree_sound M t ht hM 8 51 70 A0 B0 dfs2_51_70 hchk (hall _ htot)

private def M1 : ℕ := 0xfff7fffffffffffef7ffffffffffdfffffdffffffbffffffffbf7f7fffffffffffeffdfffffffffdfffffff7ffffbfffffffffffd7fffffffffffeffbf7fffffffdffffffffdfffbffffffffffff77ffffffffffefffffdffffffdfbffffffbf7fbffffffffffff7fdfffffffffefffffff7ffffdfffffffffffdbffffffffffff7fbf7fffffffeffffffffdfffdffffffffffffb7fffffffffff7ffffdffffffeffffffffbf7fdffffffffffffbfdffffffffff7ffffff7ffffefffffffffffddffffffffffffbfbf7ffffffff7fffffffdfffeffffffffffffd7fffffffffffbffffdfffffff7bffffffbf7feffffffffffffdfdffffffffffbffffff7fffff7ffffffffffdeffffffffffffdfbf7ffffffffbfffffffdffff7fffffffffffe7fffffffffffdffffdfffffffbfffffffbf7ff7fffffffffffefdffffffffffdffffff7fffffbffffffffffdf7fffffffffffefbf7ffffffffdfffffffdffffbffffffffffff7fffffffffffeffffdfffffffdbffffffbf7ffbffffffffffff7dffffffffffeffffff7fffffdffffffffffdfbffffffffffff7bf7ffffffffefffffffdffffdffffffffffff3ffffffffffff7fffdfffffffefffffffbf7ffdffffffffffffbdfffffffffff7fffff7fffffeffffffffffdfdffffffffffffbbf7fffffffff7ffffffdffffeffffffffffbf5ffffffffffffbfffdffffffff3ffffffbf7ffeffffffffffffddfffffffffffbfffff7ffffff7fffffffffdfeffffffffffffdbf7fffffffffbffffffdfffff7fffffffffff6ffffffffffffdfffdffffffffbffffffbf7fff7fffffffffffedfffffffffffdfffff7ffffffbfffffffffdff7fffffffffffebf7fffffffffdffffffdfffffbfffffffffff77fffffffffffefffdffffffff9ffffffbf7fffbffffffffffff5fffffffffffefffff7ffffffdfffffffffdffbffffffffffff3f7fffffffffeffffffdfffffdfffffffffff7bffffffffffff7ffdffffffffeffffffbf7fffdffffffffffff9ffffffffffff7ffff7ffffffefffffffffdffdffffffffffffbf7ffffffffff7fffffdfffffefffffffffff7dffffffffffffbffdffffffffb7fffffbf7fffeffffffffffffdffffffffffffbffff7fffffff7ffffffffdffeffffffffffff9f7ffffffffffbfffffdffffff7ffffffffff7effffffffffffdffdfffffffffbfffffbf7ffff7fffffffffffcffffffffffffdffff7fffffffbffffffffdfff7fffffffffffaf7ffffffffffdfffffdffffffbffffffffff7f7fffffffffffeffdffffffffbdfffffbf7ffffbfffffffffffd7fffffffffffeffff7fffffffdffffffffdfffbfffffffffffb77ffffffffffefffffdffffffdffffffffff7fbffffffffffff7fdfffffffffefffffbf7ffffdfffffffffffdbffffffffffff7fff7fffffffeffffffffdfffdfffffffffffbb7fffffffffff7ffffdffffffeffffffffbf7fdffffffffffffbfdffffffffbf7ffffbf7ffffefffffffffffddffffffffffffbfff7ffffffff7fffffffdfffefffffffffffbd7fffffffffffbffffdfffffff7fffffffff7feffffffffffffdfdffffffffffbffffbf7fffff7ffffffffffdeffffffffffffdfff7ffffffffbfffffffdffff7ffffffffffbe7fffffffffffdffffdfffffffbfffffffff7ff7fffffffffffefdffffffffbfdffffbf7fffffbffffffffffdf7fffffffffffefff7ffffffffdfffffffdffffbffffffffffbf7fffffffffffeffffdfffffffdfffffffff7ffbffffffffffff7dfffffffff7effffbf7fffffdffffffffffdfbffffffffffbf7ff7fffffff7efffffffdffffdffffffffffbf3ffffffffffff7fffdffffff7efffffffff7ffdffffffffffffbdffffffffbbf7fffbf7ffff7effffffffffdfdffffffffffffbff7fffffffff7ffffffdfff7effffffffffbf5ffffffffffffbfffdffffffbf7ffffffff7f7effffffffffffddfffffffffffbfffbf7ffffff7fffffffffd7effffffffffffdff7fffffffffbffffffdfffbf7fffffffffb76ffffffffffffdfffdffffffffbffffffff7fff7ffffffffff7edffffffffbffdfffbf7ffffffbfffffffffdbf7ffffffffff7eff7fffffffffdffffffdfffffbfffffffffbf77ffffffffff7efffdffffffffdffffffff7fffbffffffffffbf5ffffffffff7efffbf7ffffffdfffffffffdffbffffffffffff7f7ffffffff7effffffdfffffdffbffffffbf7bffffffffffbf7ffdfffffff7effffffbf7fffdffffffffffff9ffffffffbfff7ffbf7fffff7efffffffffdffdffffffffffffbf7ffffffffbf7fffffdffff7efffffffffbf7dffffffffffffbffdffffbffff7fffffff7ef7efffffffeffffdfbffbfffffffbffbf7efbefbf7fffeffffdf3efbfffffffbffdf7efbeffffffbeffffdfbefbf7fff7fbffbf7efbefffffffefdffdfbefbffffbffbffff7efbe7ffffffefff7cfbefbfffbfff9ffbf7efbefffbfffefffbdfbe7bfffffffbf7ef7efbeffffffdefffbdfbefbfbfffbfbffaf3e7befffffffe7efbdfbefbffffdffbffef7efbebffffffefffbd7bef3ffffff7affaf7efbefffdfffefffbdfbebbfffffffbfbe77efbefffff7eefffbdfbefbfdfffffbffaf7ebbefffffbfeff7bdfbefbfff7effbffef7efbedffffbfefffbdbbefbfffbefbb7faf7efbeff7efbfefffbdfbedbffffeffbffeb7efbefffffbf6fff3dfbefb7effeffbffaf7edbefffffbfeffbbdfbefbfffbe7fbffef7efb6effffbfefffbddbefbffffeffbbfaf7efbeffff7bfefffbdfb6ebffffeffbffed7efbefffffbfafffbdfbefbbf7feffbfdaf76ebefffffffeff5b5fbefbfffffbfbfdef7efbef7fff7feff7b5ebefbfffbfffbddaf7ef9effffbffeff7fdfba73fffffffbfd7e7ef9efffffffcff7fdfbe7bffbffffbfdbf7ef1efffffffef76fdfbe7bfffffdfbfdbf7ef9efbfffffeff6f9f3e7bfffffff3edbf7ef9effffdffeff6fdfbe7bfffffffbfdbf7ef96ffffff7eff6fdfac7bffdffffbffbf7eb1efffffffefbf7dfac7bffff7efbffbf7eb1efdfffffeffffdfac7bfffbfffbf7bf7eb1efff7effeffffdfac79fffffffbffff3eb1affefffbe7fffdfae7bf7affffbffbf7eb9effeffffefffbdfae7bffbfff7bff7f7eb9e7eeffffeffffdf8e7bffbffffbfbbf7eb9effebf7feffffdfae7affbffff3ffff5eb9efd7ffffcbfffdfbe7bf5f7fff3ffbf7e78ebd7ffffcfffddfbe7bf5ffffb3ffff7ef9ebd7ffffcffffd7ae7bf5ebfff3fdbf7efbefd7bfbfcffff9fbefb75ef7ffbfff66efbefd7bfffedfff9fbefbf5ebfffbffbe7ebb6fd7bfffeff7e9fbefbf5efffdbfffe7efbefd3bfffeffff9fb6fbf5effffb7ebe7efbcfd7bfdfeffffdfbef3b5efbfbbfffb76fbcfdfbffe6efffdfbef3f7edf7bbffbf7efb8fdfbffeeffff5fbe73f7eff7abffff7efbcfddbffeeffffdfbaf3f7eaffbbbf3f7efbefdfb3eeeffffdfbefbd7eeffbbffff7afbefdfbbfeef7ffdfbefbf76effbbffbf7efbcfdfbbfeeffff9fbefbf7eefbb3dfff7efbef5ebbfeef7ffdfbcfbf7efffbbdfbf7efbefdfbff6ef77ddebef3e7effffbdff778fbefdfbfffef3fddebefbf7af7ffbdfb77af3ef5fbfffef7fddfbefbd7effffbdff77afbef5f3fffe7ffdde3efbd7fbfbf9ff977afbefdfffebe7fbddebefbf7fffbf9fff77afbefdfffefe7ddddebefbf7ffbff9ff377afbe7dff7ffe7fd5cebefbd7fffff9ff777eebef5fbfffe7ffddfba7bd7fffff9f7a77eeaef5ffffde7fffdfbabbd37ffff9ffff7e7aef5dffffe7effdfbebbd77fdff9ffbf7efaeb5dffefa7ffbd7bebbf7fffb68ffbf7efaefdfdfefa7fffdfbebbf7fbfbe9ffb57ef2efdfff6ee7fff5fbebbf5fffbf9fffd7ebaefdfffefe3f7f5fbeabf7f7ebf9ff3f7efaaddfffffe7fdfdbbeabf7fffff17f7f7efaafd7e7ffe7fdfdfbc9bf7d5fff9ff3b7efbebdf57b747fdfdfbffb76d5fef1bf7f7cdf6fff5ffbe6f9fdfb9fbffd7f4f9b7bf7eef6aff5ff3e6fffddbbfbffd7fef1bfff34efeffb57fbeffffcdb1ebffd3feebffbd36efeaed5ff38f7ffcf9bfbbf56fee3fb7f34ef8efd5f6beffdf8fb9fa9f57f0e3ff3f1affab7c5fc3ea7ff4eb9fbdf52f6f3df3f38fe8ffd5bc3eb7bc8fbd73cf56fea2fe3e38ffcbf07ff3cb3bf8fa9fbff1e7ee2f83f38d7cffe7fa3ab7ef8fb57a0fdffce2ffbf28dfebbe7ff3a83ffcf34fbeeda7ee2ef9f3cfe0ffb7df3abbfe8fbd7be6db7e82ffbf3cffebf87ff30b9ff4fa0fbffdf3ed2fe1d3cfbe7ff7b836bff74fb47b87df7cd8ff9820ffebdf3ff3ea1fe4fbe5bf79c3ef2f7c91cff87ff7ef96fdee07bd59f3d7bee1ffbd1c5f23fc3ff347cffc7b84bf7cf16f1ff0f1cfd23ff2fe1efffbc5bd6bc3dbbc78ffaf187fa3ef05f16f0ffc79f297bda1ef37be55c7f83ff7f78ed6ff87bd68f959dee07fbf5e3f63fc16e349e77d3b839fbd5cef2ff07087ee1df57e0efffdd3b539c1dcfcba77b7483fe1f747f06f07f97af986ddc0ef3fdf33c3fc1fe753a66b7f93bd387cc5cef23fb76e9de1fe4fb348f3bdbbc98efdbe6733f937cfe60af6fb26eb7ed91d58f4dffc9b21bb7e9fe3fb65736ed3fdba7c87edfa6f33cb9549fe0ff3fdb29fb7c9ad78be53f6f93faf768a62df27f34ef95dd8f48fdddf293b7e974ffa25777792ffbf5ca568b85fe4ea94bd764fe3f5721227e9fc9bba13f5fd2b17e7c644de277276a8cfdfd6b5799a115abadda37ae7227b5b710f6c45abfb1ba5ed9c35fd27c7fc2396b7ecfe949e3111bd9fdd52ce1e7eb6627e6847cff67d5b5b35f9b85f21f1e78b6ecbf5256cd7e79b3d23ef92952b2f956cb349b44c578fbe71f2bdb7f5704f26d1b7ce7ef9c5c0f69f57df357b4edf9172e09f6a9b633f78f7e96b7d62cf1eddbb6d35a9e1cfb4ed77af2c7ab6d5b5f3f7853e13b2965ef1e3db76d7c7ca1cfb7a8ef9f3c7372dd34f0e28f5ed7a7aa7cd94f8fb451df8b39f3ccde3bf3673e3ed3473768774f1b72638d1cc9eb6f3c7da1cf1de95fafb439a7bdb9f3e0c63cf7a77c7cd1ce97f27fdf9b3173de5c5be3632a7bcbe77c68578f287bd58d98e5e76e3eb1a35e3da19f9f327a97bd33f3c7447ee7a27e7ce9e61cf0d6bf8d117b9e99f7e3c63a13c35cbf74d70f7a6ec72b10f5cf4c7eedf35ebd61377cb85bb79d33d1b74862e7a61f76f966dc70df9dd93ddb9ed3f7cb643f699b6eff6cd72d7945b76d96ed2f69b6e5d20db5ed74fdb65b9719b6dbf7a33693345d64cd0ed2e6d36dda1c9b9cdf4d9b713369da2eb37a726d725db6cbdbcd6f61b65968d9aced775da757259996b9b507769331976cf40ed6767865d6859bcadb5dfbd3735d18ee0b6a7f6fab55744b1d3d11279ead61d3afe436d5987cb1c596bb910b5ebfb3471470cf47a67beecc1569f2dd1c99837f3c5967a9701266cb7cf5475dbd7b2b9aad63579f6cf7cdbd66f5cd9679b30d3abdb7d6347147c7761be6de14f9d6d
private def M2 : ℕ := 0x80000000000010800000000002000002000000400000000408080000000000010020000000002000000080000400000000000280000000000010040800000002000000002000400000000000008000000000010000020000002040000004080400000000000080200000000010000000800002000000000002400000000000080408000000010000000020002000000000000480000000000080000200000010000000040802000000000000402000000000080000008000010000000000002000000000000404080000000080000000200010000000000002800000000000400002000000084000000408010000000000002020000000000400000080000080000000000210000000000002040800000000400000002000080000000000018000000000002000020000000400000004080080000000000010200000000002000000800000400000000002080000000000010408000000002000000020000400000000000080000000000010000200000002400000040800400000000000082000000000010000008000002000000000020400000000000084080000000010000000200002000000000000c0000000000008000200000001000000040800200000000000042000000000008000008000001000000000020200000000000044080000000008000000200001000000000040a0000000000004000200000000c00000040800100000000000002000000000004000008000000800000000020100000000000024080000000004000000200000800000000000900000000000020002000000004000000408000800000000000120000000000020000080000004000000000200800000000000140800000000020000002000004000000000000800000000000100020000000060000004080004000000000000a00000000000100000800000020000000002004000000000000c0800000000010000002000002000000000008400000000000080020000000010000004080002000000000000600000000000080000800000010000000002002000000000000408000000000080000020000010000000000082000000000000400200000000480000040800010000000000002000000000000400008000000080000000020010000000000006080000000000400000200000080000000000810000000000002002000000000400000408000080000000000030000000000002000080000000400000000200080000000000050800000000002000002000000400000000008080000000000010020000000042000004080000400000000000280000000000010000800000002000000002000400000000000408000000000010000020000002000000000080400000000000080200000000010000040800002000000000002400000000000080008000000010000000020002000000000000480000000000080000200000010000000040802000000000000402000000004080000408000010000000000002000000000000400080000000080000000200010000000000042800000000000400002000000080000000008010000000000002020000000000400004080000080000000000210000000000002000800000000400000002000080000000000418000000000002000020000000400000000080080000000000010200000000402000040800000400000000002080000000000010008000000002000000020000400000000004080000000000010000200000002000000000800400000000000082000000000810000408000002000000000020400000000004080080000000810000000200002000000000040c0000000000008000200000081000000000800200000000000042000000004408000408000081000000000020200000000000040080000000008000000200081000000000040a0000000000004000200000040800000000808100000000000002000000000000000408000000800000000028100000000000020080000000004000000200040800000000040900000000000020002000000004000000008000800000000008120000000040020004080000004000000000240800000000008100800000000020000002000004000000000400800000000008100020000000020000000080004000000000040a0000000000810004080000002000000000200400000000000080800000000810000002000002004000000408400000000004080020000000810000004080002000000000000600000000400080040800000810000000002002000000000000408000000004080000020000810000000004082000000000000400200004000080000000810810000000100002040040000000400408104104080001000020c1040000000400208104100000041000020410408000804004081041000000010200204104000040040000810418000000100083041040004000600408104100040001000420418400000004081081041000000210004204104040004040050c18410000000181042041040000200400108104140000001000428410c00000085005081041000200010004204104000000040410810410000080100042041040200000400508104100000401008420410400081004001081041200000010004204104000410048050810410081040100042041240000100400140104100000409000c20410481001004005081241000004010004204100000418040010010481000040100040241040000100040508104100008401000420481400001004001281041000004050004200104408010040250881410000000100a4a0410400000404021081041080008010084a141040004000402508106100004001008020450c00000004028181061000000030080204184004000040240810e10000000100902041840000020402408106104000001009060c1840000000c12408106100002001009020418400000004024081069000000810090204384002000040040810e1000000010408204384000081040040810e1020000010000204384000400040840810e1000810010000204386000000040000c10e50010004180002041840850000400408106100100001000420418400400084008081061801000010000206184004000040440810610014080100002041850040000c0000a10610280000340002041840a08000c0040818614280000300002041840a00000c0000810614280000300002841840a14000c0240810410284040300006041040a1080040000910410284000120006041040a1400040001810490284000100816041040a1000240001810410284000100006049040a1000048141810430284020100002041084a10400000040904302040008100020410c08120804004081007020400010000a0410c0010081400008104300240001000020050c0805000440c0810410200c001000020410428010004000085041020040010800204104088100040040810430200400100006041040801000c2000810410a10400108002043040810000420408104102040081088021410c18100004200087041020400010c00214104085080042040850c10a0400010800204104281000042000850410a0c0001800021c104280404060060850410200014180402141040800040600008504102000101800021410408004006004085041820080018008214104280000060000801410a0400018000200584280000060850800410a0000218000200104248000060000818410820000181002041042080200600408104148200101800428410408000487004081041020201058000204104080404160042810c1020008018000a041040a00040600028104102000101c080a040140808140600c08100502000001802024401408000006808081005028180018020204120080a00060084810414200840380202040040902010a408081209000a0040906020060400280b02484000108500a00c090000204040020010a40004a101004280410000120e14002c00140042481005108008708003024004021001c0480ca106100a0941002070060120280e1c00c0a5005481a03c00800a106042025090c20c087003000a43c1484070420c30a9000d01c187003405800c3084070120400e1800d0140c5283001800814810704a80d020020d004091201041800803400304b040124800c1060c3005004820810400304284092480250040c30014068000b0600b00d040020c12d0182c3041800803494000304b846820812700028d001420c00c11a00b041a40863410d0810e30068008106902005840860c28411a0040c1a05c03400c383003844b40830690e00d0e3025c00d01a100041a4294342443870050c6805c105a0e90d003860968421a1048410a3803400808612900684287048420058040a1c01c01081c921082c03060400010d0060b7801c20280c100002c4284180303050840a3401e00380e906806850069000c10c0000c3c01a010a040948024428780382100c04091421e00100c8308424410610240180c02483001a5090048148124e087092001201e0481201c0412848124024580781204908c10429600d00c02496048125283412c0902405009240d20480ca10480070870002092848120b000d20008250040025a8344a00a014b4208901c0201a858120160012c0a0210e818218920400d00043020294280258ca1050214841045848486f0901a5400a05a1243ca0258380258694803014961080a4060202d21e18140058084b8300180a4a0ca0205a01e0e18748034025281281824c29c10694a90d042934c924181a870410e0942480205b0c90e48218104380f09602820ca84b1202e8c0960912494c087081294828c30e1020492ca561c30431208504381492a4a0c0872c12c0d61a10e1c2481283825c3048021060438c0d224b0e0970a12848058126b070410c2030c60c1121840418c1812430409708b0648c9c50e0161490c3825c30c212a0504b825842460c0d21c3084883812c2168058020248e0c21a1a414908584341082972870c6840852461a1881c10a1ca1821860600d8160420c0c303380180581021601c30d2940528e806106081c29812c34a3000928f0848030908f083093801204a14212c08347a048420c0a40860d1841e0090609030d204006c020612c083491c0022481009120d0861a40926812d09248182cd240120b02498060a249240010490441820832e12409241025c1204120902408040624c104858090048248342412909a41861702421208025880506269024af809004860030be121898618207824252482042c0482a60034958090148200b0c2c00e5860521e285003490807830638690008b4a1400430430f303841840021e2960d00c1003c80438618148dac0834830030a242809020521428609308124209023061824892c5424821430e381089a409216b04292
private def M3 : ℕ := 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000400000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000080000000000010000000000000000000000000000000000000000000000000000000000000000000040000000400000000004000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000400000040000000000008000100000000000020000000000004000000000000000000000000100000000000000000000000000000000040000000000000000100000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000004000000000000000010000000000000000040000000000000000100000000000000000400000000000000001000000000000000004000000000000000010000000000000000040000000000000000000000000000000000400000000000000001000000000000000004000000000000000010000000000000000040000000000000000000000000000000000010000000000002000000000000400000000000000000000000010000000000000000000000000000000000000080000000000900000000000000000000000000000000040004000000000000000000000000000000000000000400000000000000000000000000000000000000000000000004000000040000800000000000100000000000000000000000004000000000000000000008000000000000000020000000000004000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000200000000000000000800000000000000002000000000000000008000000000000000020000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000002200000000000000000800000000000000002010000000000000008001000000000000000004000000000000000011100000000000000044400800000000000001002000000000000004008000000000000010020000000000000040000000000000000100000000000000000400000000000000001000000110000000004000000000000000410000000000000000140000000000000000502000000000000001400000000800000005000000000000000024400200000004000000000a00800000000000802800040000000000000000100000040000000000400008100100000001000020400000080004000081000000800000000204000000001000000810010022004000000040040008010000000100100200000000000400440800100000040000000000015000104000000800000000400040020000000020000000000014000004000000a00000440000440000000000028000000000005000000000005000001000000460004000000148000080001001010100000000a00000040400040000010000148000000000001000004000005000000000000060000000000448000088000001000020000615200000000000440000000000008000002200001000000000011a00000000000040000220000008000800000001000000800000200000000000040000020000008000000000021000000a000002000000000004400800080000480000010000010001002220102000000000002010000080004440002030000088400002008011000020000422420004080081480000880010080000004102213000020c0000240000c1900000800400300100d0008002000018040340400002610000180c00400001850000091000000022002000244c04000400000880800080000030000010040242820012000000000002400040080000480000011900080001002222003002200444000480005088800480000a10014010011040000012000008c458000020440400000c400001812019000014300000008024062004020480108880000080001a00004040000000000800001840000100002004260020002001000000998010100000802000400044200c000000000000800100000400040000420000028000024023200000080000000008a0000000000000202200000800000000000000006000040080000000000000100002000000000020000008000900400000000000800404008000000000800001020000140000000080008000100000001050020000000a2200440000220040088000000888080080000000002203200000000000000004000000040000000012180000100002021000080000404000000200080c00000008010080001000202020000010000040000042000040040800400008880100580081001020000000006004006000001044000800000200000111080020000020010008000000000000000020c02408109000080080009020820002200204000000000a008440000002080000a00000010000040102010002008000002408440000084c80480a009100100010088200224022002240864880010048000900892001000020000408208024110080a000208a0400440000804c820090001008000182090240100020000008204110c0000000002889040000a080000080040000800040004002000462400000488088000000180011000800002202644000002080420241010000008000000404440008800000002000100002000400600000000088008000004010008002000
private def M4 : ℕ := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000010000000000000000040000000000000000100000000080000000400000000000000001000000000000010004000000000000040010000000000000100040000000000000400100000000000001000400000000000004001000000000000010004000000000000040010000000000000000040000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000008000000000000000020000000000000000080000000000000000200000000000000000800000000000000002000000000000000008000000000000000020000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000001000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000020000000000000000080000000000001000000000000000008000000010000000000000000000000000000000001100400000000000004000000000000000000000000000000000040000000000000000010000000010000000000000000000000000100000000000000008400000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002200000000000000000800000000000000020000000000000000008000000000000000000000000000000000000000000000000000400000000000020000000000000000000000000000010000000008000e000040000000800008000000100001000000020000000080002000000000000000000000000100000020000000000000000000008000000004000000000000000000000000020000000000000000000000000800000000004000000020000000000000000000000000000100000000000000000000000000000000004000000000000000000000000000000100000000000000000000000000000000000000000000000000000001000008000000800000004000004800000000000002000000000100000000000000004000000000010000000000200000040000020000000000000000000002000848400000080000000000000120000000000000000000000000000110000080200000000000000000000000000000800000000000400000800001020001000000010000000000000000040011000000000000000040000000000004000000000000800000000000000000000000080000000000000000000000000001000080000000000100000000000000000000008000000000000000000000400000000000000001000000000000000000002000000000000000000000000000000000000000000000000080000000000010000000000000000100020001000000004400004004000080000000800000000000000000000000020000200000000000000000c00000408000000000004040020000000000000080080000040000000000200000100000000000000020000000000000000000100010000000000000080000000000000000200800000000000000000000000020002002000000000000000004000000000080100010000004020000000000000000000000000000000000080000000000000020000800000000000000000000000000000080000001000000004000020000004000010000000018002000000000004000000000000820000080000000020000000000000000800000000000900000020000000040000000000000000000000000080000000000000800000008000000000000000
private def M5 : ℕ := 0x100000000000000000000000000000000000000000000000000000020000000000400000000002000001000000000000000004000000000000000000000000000000000040001000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000020000002000000000000000000000000000000000000000000008808800000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000080000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000020020000000000000000000020000800000004000000000000800000000000100000000020020000000000000000000000080800000000010080000000000000800800000004000000000000800020000000000000000
private def M6 : ℕ := 0x4000000000000000010000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def M7 : ℕ := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private lemma mask_cover :
    Nat.lor M1 (Nat.lor M2 (Nat.lor M3 (Nat.lor M4 (Nat.lor M5 (Nat.lor M6 (M7)))))) =
      Nat.sub (Nat.shiftLeft 1 31360) 1 := by
  decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 20000 in
private lemma check_1 : checkTree M1 8 256 51 70 17919 35845 = true := by
  decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 20000 in
private lemma check_2 : checkTree M2 8 256 51 70 17915 35849 = true := by
  decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 20000 in
private lemma check_3 : checkTree M3 8 256 51 70 17933 35831 = true := by
  decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 20000 in
private lemma check_4 : checkTree M4 8 256 51 70 17924 35840 = true := by
  decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 20000 in
private lemma check_5 : checkTree M5 8 256 51 70 17909 35855 = true := by
  decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 20000 in
private lemma check_6 : checkTree M6 8 256 51 70 17925 35839 = true := by
  decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 20000 in
private lemma check_7 : checkTree M7 8 256 51 70 17927 35837 = true := by
  decide +kernel

private lemma main_t (t : ℕ) (ht : t < 31360) : ¬ diameterAtMost (53885 + 3 * t) 10 := by
  have hfull : (Nat.sub (Nat.shiftLeft 1 31360) 1).testBit t = true := by
    change (1 <<< 31360 - 1).testBit t = true
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true ht
  rw [← mask_cover] at hfull
  change (M1 ||| (M2 ||| (M3 ||| (M4 ||| (M5 ||| (M6 ||| (M7))))))).testBit t = true at hfull
  simp only [Nat.testBit_lor, Bool.or_eq_true] at hfull
  rcases hfull with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact shift_sound (by decide) ht h1 check_1
  · exact shift_sound (by decide) ht h2 check_2
  · exact shift_sound (by decide) ht h3 check_3
  · exact shift_sound (by decide) ht h4 check_4
  · exact shift_sound (by decide) ht h5 check_5
  · exact shift_sound (by decide) ht h6 check_6
  · exact shift_sound (by decide) ht h7 check_7

end OMA.PourTenH3

theorem OMA.solution : OMA.R_oeis_a383586_R1_H2_R2_H2_R1_H2_R1.H3 := by
  intro S hlo hhi hmod
  have hS : S = 53885 + 3 * ((S - 53885) / 3) := by omega
  have ht : (S - 53885) / 3 < 31360 := by omega
  rw [hS]
  exact OMA.PourTenH3.main_t ((S - 53885) / 3) ht
