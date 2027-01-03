import OMAReductions.R_oeis_a383586_R1_H2_R2_H2_R1_H2_R1

/-!
# Resistance to ten pours on 53884 ≤ S < 147964 with S % 3 = 1

Every S in [53884, 147964) with S % 3 = 1 has the form S = 53884 + 3 * t
with 0 ≤ t < 31360. For each shift (A0, B0) with A0 + B0 = 53763, the initial
state ![51, 70, t + A0, 2 * t + B0] has total sum S.

We combine:
1. An analytic induction lemma (`analytic_sound`) tracking U ≥ max(x, y) and
   V ≥ max(|B - 2A|, 2U), which prunes ~95% of the depth-8 game tree for all
   t : ℕ simultaneously using `dfs2 8 51 70 = true`.
2. An exact pure-Nat symbolic tree verifier (`checkTree`) over the remaining
   depth-8 leaves, checking that no leaf collision falls on a bit t set in the
   shift's 31360-bit mask M.
3. Seven shifts (d ∈ {9, -6, -1, -8, 1, -4, -7}) whose bitmasks cover every
   t < 31360.
-/

namespace OMA.PourTenH2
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
    (hsum : A0 + B0 = 53763)
    (ht : t < 31360)
    (hM : M.testBit t = true)
    (hchk : checkTree M 8 256 51 70 A0 B0 = true) :
    ¬ diameterAtMost (53884 + 3 * t) 10 := by
  intro hall
  have htot : total ![51, 70, t + A0, 2 * t + B0] = 53884 + 3 * t := by
    simp [total, Fin.sum_univ_four]
    omega
  exact checkTree_sound M t ht hM 8 51 70 A0 B0 dfs2_51_70 hchk (hall _ htot)
private def M1 : ℕ := 0xffbffeffffffffffffdefffffffffffbfffffbffffff7fffffffffefeffffdfffffffdffbfffffffffbffffffefffff7fffffffffffaffffffffffffdfffeffffffdfbffffffffbfff7fffffffffffeefffffffffffdfffffbffffffbfffffffffeff7fffdfffffffeffbfffffffffdfffffdefffffbfffffffffffb7fffffffffffefffeffffffdfdffffffffbfffbffffffffffff6fffffffffffefffffbffffffdfffffffffeffbfffdffffffff7fbfffffffffeffffffefffffdfffffffffffbbffffffffffff7ffeffffffdfeffffffffbfffdffffffffffffaffffffffffff7ffffbffffffefffffffffeffdfffdffffffffbfbffffffffff7ffffdefffffefffffffffffbdffffffffffffbffeffffffdff7fffffffbfffeffffffffffffcffffffffffffbffffbfffffff7ffffffffeffefffdffffffffdfbffffffffffbfffffeffffff7ffffffffffbeffffffffffffdffeffffffdffbfffffffbffff7fffffffffffeffffffffffffdffffbfffffffbffffffffefff7ffdffffffffefbffffffffffdffffdeffffffbffffffffffbf7fffffffffffeffeffffffdffdfffffffbffffbfffffffffffe7fffffffffffeffffbfffffffdffffffffefffbffdfffffffff7bffffffffffefffffeffffffdffffffffffbfbffffffffffff7feffffffdffefffffffbffffdfffffffffffebffffffffffff7fffbfffffffeffffffffefffdffdfffffffffbbfffffffffff7fffdeffffffeffffffffffbfdffffffffffffbfeffffffdfff7ffffffbffffefffffffffffedffffffffffffbfffbffffffff7fffffffefdfeffdfffffffffdbfffffffffffbffffefffffff7fffffffffbfeffffffffffffdfeffffffdfffbffffffbfffff7ffffffffffeeffffffffffffdfffbffffffffbfffffffeffff7fdfffffffffebfffffffffffdfffdefffffffbfffffffffbff7fffffffffffefeffffffdfffdffffffbfffffbffffffffffef7fffffffffffefffbffffffffdfffffffeffffbfdffffffffff3fffffffffffeffffefffffffdfffffffffbffbffffffffffff7effffffdfffeffffffbfffffdffffffffffefbffffffffffff7ffbffffffffefffffffeffffdfdffffffffffbffffffffffff7ffdefffffffefffffffffbffdffffffffffffbeffffffdffff7fffffbfffffeffffffffffefdffffffffffffbffbfffffffff7ffffffeffffefdffffffffff9ffffffffffffbfffeffffffff7ffffffffbffeffffffffffffdeffffffdffffbfffffbffffff7fffffffffefeffffffffffffdffbfffffffffbffffffefffff7dffffffffffaffffffffffffdffdeffffffffbffffffffbfff7fffffffffffeeffffffdffffdfffffbffffffbfffffffffeff7fffffffffffeffbfffffffffdffffffefffffbdffffffffffb7fffffffffffefffeffffffffdffffffffbfffbffffffffffff6ffffffdffffefffffbffffffdfffffffffeffbffffffffffff7fbfffffffffeffffffefffffddffffffffffbbffffffffffff7fdeffffffffeffffffffbfffdffffffffffffaffffffdfffff7ffffbffffffefffffffffeffdffffffffffffbfbffffffffff7fffffefdfffedffffffffffbdffffffffffffbffefffffffff7fffffffbfffeffffffffffffcffffffdfffffbffffbfffffff7ffffffffeffeffffffffffffdfbffffffffffbfffffeffffff5ffffffffffbeffffffffffffdfdefffffffffbfffffffbffff7fffffffffffeffffffdfffffdffffbfffffffbffffffffefff7fffffffffffefbffffffffffdfffffebfffff9ffffffffffbf7fffffffffffeffefffdfffffdffffffbbffffbfffffffffffe7fffffdfffffeffffbfffffffdffffffbfefffbffffffffffff7bffffffffffefffffedfffffdffffffbfffbfbffffffffffff7defffffffffefffffffbffffdffffffbffffebfffffdffffff7fffbfffffffeffffffdfefffdffffffbfffffbbfffffffffff7ffffeffffffcffffffffffbfdffffffbfffffbfeffffffffff7ffffffbffffeffffffdffffedfffffdbfffffbfffbffffffff7fffffffefffeffffffffffffdbfffffbfffffbffffeffffffd7fffffffffbfeffffffdfffffddeffffbfffffbffffffbfffff7ffffffffffeefffffdffffffdfffbffbfffffbfffffffeffff7fffffffffffebfffffdfffffdffffefbffffdbfffffffffbff7fffffffffffefeffffffffffdffffffbfffffbffffffffffef7ffffdffffffefffbffdfffffdffffffbeffffbffffffffffff3fffffffffffeffffeffffffddffffffbffbffbffffffffffff5effffffffffeffffff9fffffdffffffbfffefbffffdfffffff7ffbffff7fffef7fffffeffffdfffffdbdffffbffff7fffff7f7fffefdf7dfdeffdfdfdffbffdf7ffffb7f7ffbefff7dfffffd7dffffbf7df7effff7f7fffefdf7dfdfbfdfdfbffbf7df7ffff77f7fffebdf7cfffffdddffff9f7df7fbfff7f3fffefdf7dfdf7fdfdfff7bf7cf7fffff7f7ffdefdf7dbffffdbdfff7bf7df7f7fff7f7ffdefcf7dfdfdfdfdfdf7bf7db7ffffb7f7ffdeddf7d7ffffdfdfff7af7df7fffff7f5ffdefdb7dfdfbfdfdfff7bf7d77fffff7b7ffcefdf7ddffffdddfff7bb7df7fbfff7f7ffdefd77dfdfff5fdfef7bf7df7ffffd7f7ffdafdf7dbffff5fdfff7b77df7ffffd7f6ffdefdd7dfdfdf5fdffb7bf7db7ffffd7f7ffd6fdf7dfffff5edfff7bf7df7fdffd7f7bfdefdb7dfdfff5fddf77bf7df7bfffc7f7ffdcfdf7ddffff5f9fff7bb7df7ffffd7f77fdefdf7dfdfef5fdfff7bf7dd7ffffd3f7ffdafdf7dfffff5f5fff7bf7df7feffd7f7dbdefdd7dfdffbdfdfeb7bf7df7dffff7f7fbdefdf7deffffdfdfef7bd7df7ffbff7f7bbdefdf3dfdff7dfdfeffbf7ce7fffff5f7fbdcfdf3dfbfffdf9feffbf7cf7ff7ff7f7fb7efde3dfdfffdfdfedfbf7cf3fffff3f7fb7efdf3df7fffdfdfedfbe78f7ffdff7f7db7efdf3dfdffbdfdfedfbf7cf7fffff7f7fb7efdf3dfffffdfdfedfbf18f7ffbff7f7fffefd63dfdfffdbdffefbf58f5fffff5f7fffebd63dfbfffdfdffffbf58f7fffff7f7effefd63dfdffddfdfffbbf58f3fffff7f7ffde7d63dffdffdfcffffbf5cf7ff5ff7f7fbfefd73dfddffdddfff7bf5cf7ff7ff6f7fffefd73dfddffdfdbfffbf1cf7ff7ff7f7f7fefd73dbddfedfdfffdbf5cf5ff7ff7a7fffebd73dfafffdf97fffbffcf7ebeff7e7fffefff1df8fff9f9fffbbffcf7ebfff767fffefff3dfafffdf9dfffbfdcf7ebdbf7e7fbfefff7df8f7f5f9ffff3ffdf6ebdff7f7ffdcdff7dfab7fdfdbfff3ffdf7ebd7f7f7fff8fff6df8f7fdfdfffd3ffdf7abdff7b7fffcfff7dfa75fdfdffff3fedf7ebdff7f7fdfcfff79f8f7f9fdffffbffde76bdff777fffeeff79fbd7fddddfffbff9e7efdbf777fffcfff71f9f7fdddfffebffde7efdff757fffefbf79fbb7fdddffffbff5e7efddf377fefefff7df9f77dddffffbffdf7afddf777ffdef7f7dfbf77dddefffbffdf7efddf777ffbefff79f9f77dddffff3ffdf7efddf767bffefdf7dfbd77dddebffbff9f7efdff777bf7efff7df9f7fcddeffbbdfdf7cfdff7f3bfeef3f7dfbf7fdfde7fbbdfdf3efdef7f7bfcef7f7de9f7fdbdeffbbffdf7afdff7f7bfeef7f7debe7fdfcfffbbdfdf7afffb7f3ffaef7f7df9fffd7cfffbbdfdf7effff7f1ffcef5f7dfbfbfdfcfbbbbdfdf5efff77f3feeef7f7cf9fffdfcffbb9dfdf7abfff7f3feeeffd7debf7fdfcfffbbff4f7afffd7f3ffceffd5da9fffdbcffffbff577a6fff7f3fffefef5debbffdfcfdffbffd37aeffb7f3fffefff5d69bffdf4ffffaffd77edfff7d1fffeffb5dfbfbfdf4ffffbffd77effff7d3ffeafff5df9fffddcfffebbfd77ebfff7f3ffdaff75dfbfff9fcfefebffd57efffd7f3fefafff55b9fffdfcffbfb7fd57effff7f2fefefff15fbfcfdfcfdbfbffd37efabf6f3fef6fdffdf9eafdecffbfbdbef7edabf5f33efeffbbdffebed7cdd3fbff7f7ffafe4f37ffefedfdddebfd78dfffbbb7f7ffaff5f37ffe6fdb9ffeaed7dfddb9bf7d7ffaff0d7fffa6f9fd9dabfd75ff7f97b6f77eafe5d6fede7fdb5dfa9ad7dfdbb9bf7b73eafe4d77ef676ffdedaaf96dcfff9db7d7bca5e5f7befa77bb1ffab69756d791fffe7bebde485fdfc77df9d90ffd796f3f1bb2f7fe3df5c5743e7fab9efcecc757ddb1debd11fbff085bf7a72bfdf5cf7c7547ff9eabe7dcbcf5d5df7c7bd91ff6fac7175bb1ffff7dd3ef405fffe7befded0ffd6577de9d90f7ffbef1b5be1a7ff3df7ef646d7dea9efde78fbff4b5dfb010ffdf9efbd7963fc9f3db7ef3c35f5efb23de98ffefcd6df9d80fffb3efbf70a3fffa39b64f5c7fd7cfbef8eb897ff9e65f3db1e3ffa4fbe5ac3dfdf38b7ed7c7b7f4b1efde18ff5fde49d3db1ff8fbad3f7b635f6f7da3ef347fefed3cbdeb8f7fd1f69bb490fffebefbc79a2dd7d3de7a73033ffabb4f5ec8e17f9c79eac91dfdfba7be73a3b9f435e76e147fcbceaed1ce8ef2f9b70db9915f7fbee3e7b83fcea55c5cf327fff0fb8f94847f7edf79c3d89f57d1ef3b7b811dfb7d4767726fff8c34ede44dd4f9b69fb1b9bff43443f6be3fc7d6da56d5e3fbf8bb0fdadc5f779f68f3981fe7e96d3d6bb3dff17da7e4327fdeef34c58eced7d9f69bb9a91fbbbe5376bd2effb45a6ee525fdfabb4fd058bfc49569faca9fc7caec154bf3f93b3527eb7a573fcfacf9a8cee5ed559db9bdeef334b3b437bbc6f5de4cd6f2d2deda8b5ace374bdb797bda0fefb84f2d69f9fd293de7237f3fb6a5bcbceeacc4dcd49f9dbcfabab67bf3323f43f3cf7e91d7eac8d9adca16ff57df2d22135faadb2f9b48b89f5f7ce3e96f6feae03e5da1effdb9f78f81bd3cabbefbf69fbf26b5d13ed632dedef1cfd2d6fad9de7dbb535b7b5bcbbf29faef4d59f5692f6fe7ef3e7427e5acb9a7d794bd9f9b94b9f2a31df3f71f7e52a69e9853ebc8dcf54b9b6df1d38a32f167be7abbdf5e6cd7c35e68eae93ef9e36f5d79a3d9393de78db4f9e3bfaff5e69f34f3f3befc1bcf9edcdfdb9a79d2cb4ffbf36f3e79ebeb386d654d3d7deb8dbef1a58f76b1b79cbcbddfd634dbd3b633fbe25f52f3667ff8eaef9c9c4fcd9d7dc39b9ad7b1af3673f13efc79d7427c4bd3eebaf9ef4dd9e5631fb8a9af9dbeebc5ac25eb979f76b3a276b4eb8c5edccfdedf5cda8a1bfbbb2fbb737b7ef96de7a9376fcdeda8e12facb7a9b6d4a1adb6dcbad994bf9edab6db72a776db7e7266d84eeba899e5c819c9693b5f93339be4a36fb66a7f4dd26f4e492e4bba9d7f59a93c36cb2dfb359daee8b4f960b3f3d732b6e69246b2ebdedddacbcf483ad8bb695b6baf7b766a237d816d6eed6569aa8de787a03cf6c5acba74bc8edab31f1a34f3db72326b9e5668e2ce3da8d1cf6c59c9a93ad9a3823176e34f3cf32f0a5808cf9aacebdbad3473452d6af1afbeb8b7ac4cb5f1cb36f0a79e86f2c2cebcbacbcf581bd29a3
private def M2 : ℕ := 0x400100000000000021000000000004000004000000800000000010100002000000020040000000004000000100000800000000000500000000000020001000000204000000000000800000000000110000000000020000040000004000000000100800020000000100400000000020000021000004000000000004800000000000100010000002020000000040004000000000000900000000000100000400000020000000001004000200000000804000000000100000010000020000000000044000000000000000100000020100000000400020000000000005000000000000800004000000100000000010020002000000004040000000000800002100000100000000000420000000000004001000000200800000004000100000000000030000000000004000040000000800000000100100020000000020400000000004000001000000800000000004100000000000020010000002004000000040000800000000000100000000000020000400000004000000001000800200000000104000000000020000210000004000000000040800000000000100100000020020000000400004000000000001800000000000100004000000020000000010004002000000000840000000000100000100000000000000000404000000000000801000000200100000004000020000000000014000000000000800040000000100000000000020020000000004400000000000800021000000100000000004020000000000004010000002000800000040000100000000000120000000000004000400000000800000001020100200000000024000000000004000010000000800000000040100000000000020100000000004000000400000800000000001100000000000000004000000004000000010000802000000000140000000000020002100000004000000000400800000000000101000000200020000004000004000000000010800000000000100040000000000000000100004020000000000c00000000000100001000000020000000004004000000000000810000002000100000040000020000000000104000000000000800400000000100000001000020200000000004000000000000800210000000100000000040020000000000004100000020000800000400000100000000001020000000000004004000000000800000010000102000000000060000000000004000100000000800000000400100000000000021000000200004000004000000800000000010100000000000020040000000004000000100000820000000000500000000000020021000000004000000000000800000000000110000002000020000040000004000000000100800000000000100400000000020000001000004200000000004800000000000100010000000020000000040004000000000000900000020000100000400000020000000001004000000000000804000000000100000010000022000000000044000000000000002100000000100000000400020000000000005000000200000800004000000100000000010020000000000004040000000000800000102000120000000000420000000000004001000000000800000004000100000000000030000002000004000040000000800000000100100000000000020400000000004000001000000a00000000004100000000000020210000000004000000040000800000000000100000020000020000400000004000000001000800000000000104000000000020000014000006000000000040800000000000100100020000020000004400004000000000001800000200000100000000000020000004010004000000000000840000000000100000120000020000004000404000000000000821000000000100000004000020000004000014000002000000800040000000100000020000020000004000004400000000000800001000000300000000004020000004000004010000000000800000040000100000020000120000024000004000400000000800000001000100000000000024000004000004000010000002800000000040100000020000022100004000004000000400000800000000001100000200000000004004000004000000010000800000000000140000020000020000104000024000000000400800000000000101000000000020000004000004000000000010800002000000100040020000020000004100004000000000000c00000000000100001000000220000004004004000000000000a1000000000010000006000002000000400010400002000000080040000800010800000100002000002420000400008000008080001020820210020202004002080000480800010008200000282000040820810000808000102082020400020400408208000088080001420830000022200006082080400080c0001020820208020200084083080000080800210208240000042000840820808000808002103082020202020208408248000048080021020828000020200085082080000080a002102480020402020008008288000008400031020822000022200084080080400080800210288202000a0201084082080000280800210008240000a0200084082080000280900210228202020a0200084082480000280800290208200000a1200084082080000280840010248202000a0200884082084000380800230208220000a0200084082080000280800210208202000a02000840822800002c0800010208200000a0a00084082080100280824210228202004202010840820820000808042102082100002020008428208004008084421020c2020082020100408318000008080421020c2040002060100408308008008080481021c202000202012040830c00000c080481020c2080000020120418708002008082481020c2020042020120408308000008080481020c200000202012040e708004008080001029c202000242000040a30a00000a080001429c204000202000040a708000000081001029c202002202000440a70c000008080021829c000200203000000a30800a008080401028c202200222000840a308000009080001028c202200202400040e308008008080801008c242201202000240a30a0080085800014284205000206800040010014100818000000062070006040004400108140008980001000420500020600004021081420081804010000203080a060000c0000914200808002300002054802020000c0000814280808000300012070802020002c0000854000848000300002050a02020000c0100810200808020300002050806020000400008942008880001000820428022200004006081020088800030008a060802220000400208102008a800010408204480222000040020810200c080101000820608822200004002085022088800210808204088222100040020810200888000100082060882220000c0020810220898400102082042882221400400608102008884081000820608032010044202083020080440110c08204080200180440020c1021080000310808216080240100440020850200800401108082141802010004420208500048040011080820600028100044202081000080600310a08204040001044442020a1000880401110008306000201004462020854000804010100082140802010000400308500028040020000a25600024300000002085900080c0000010821040020302000002485100480c0000000829640020b00001002881000082e0000004a00400020b0000000288100008240010000a20600022300000000881000080c0020008a20400060301000002a80000280c0100000aa4600020300400002a81000080d0100000ea0402020302400000c01050090801090200006140213004042400010500a0c4101004400014028302c040080000501b0c00010020022140287000040480000500a0c00018024400141282002060080000400f280005806006210008a008060090080401a29012180200201652820240600840c0401a28010989000101402920000620800005a1a080105884440010868a8286e0001840401a7a0203882022630028600c0e04d0800c20a0a0b81805461030338a8220e2040ee0400f3a00858d0000a30838a880021441820420a222082802260000138e8a44e0000820800bfa0001841020230021a0820626f0800400e0801a1800c208109b92020461020870400b08200fcf002061000860c0240c20810c2c208100dc2167001030820227d0004c10408f5c0005064830a380083040001474800619a0c04a100052041a53c2000c60810838480b4e102187002021a40c2460060410808494a080825810c3801010c3420460800c08604b6f000141041061c0282c20810cfc400404b020330c0061060434e0020410418c5c0003820811c180103041023170090608c0462e8000411c184740204a23810cd0000f04702b3b00810086082360a02c10c0047ca20082b81089800070c9020b320b0600604e440001c33c0941c0282024a1281c040644f00523808060940c63e0101612c08440200680581bcd000000cb227120280408640654c040012c8142d00042251018da000540b00fa440306816050160301001e8b40c0200c0d80085a0c030500252300a028a4246401008800849c04029022130210d2d0104740121c89420840421f000063050960402c280188880c04858430200522a0309606042010541800c81c0a408208164200417060225a1008000808dc4201404100417052000821c169010100cc0a25a10024600701c42c3444104090040c80a2a81094d202108202d280526018204aca48480300056050092a60286d09018108182d01a134218280340404462420c58e20c082081094821258c14322308a46092040c70800e18018504200181283420161014c1020c9080001c26c2c218604106044050081860c90c0c0103c4302121002460062534b0040c10c180141082821ab0c280007040021850894e082243420021c1000848c0040820810c98000304102363003260820c6060000c10c98c0e000380283581b40810450200b2000a9ce04344106041101253ca042060810c59010204220123202020830574c4044410408c048000801016c810101046025052084408225a420900410243404125082009488900810c0120900052600a25a60486c0200cc4401358000184803221809020c02405208086124080209000c26050114200894008088d49010831050421222524102444240494809410048190c0823290101082064152180859c000081300034111054c0061ca08008dc980202005113002472e2080a60604c1001818c0811c3083088024a3c51065521420108a80a250910a5001444852b1420a20810b48206101153103453420a0640d65c
private def M3 : ℕ := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000004000000000000800000000000000000000004020000000000000000000000000000000000000000000000004020000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000020000000020000000000000000000000000000000000000000000000004000004000000000000000000000000100000000000000000000000024000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000020000020000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100004000000000000000000000000000000000000000000800000000000000000000000000000000000000000000020000000000004000000000000000000000000000000000000000000800000000000000000000000000000000000000000000020000000000000000000000000000000000008000000000000000020800000000000100080000000020000000200000000000000000800000000020000002000004000000000008004000000000000020000000000000000080000000004000000200000000000004000800000000000000002000020000000000008000800000000000020004000000000000080020000000000000000000000000000100040000000020000000100004000000000000400000000000100001000000000000000004000000000000000810000000800000000000000000000000000000000000000000000000000000000000000000000000004000004000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000008000000000000000020000020000000000080000000000000000200000000000000000800000000000000002000000000000000008004000000000000020000000000000000080000000000000020200000000000000000800000800000000002000000000000000008001000200000000020004000800000000080011002000000000000004008800000000000010002004000000000040008000000000000100020000000000000400000020000000001000020004000000004000000000000800050000000000000000144020004000000000500000000000000001400000100000000005000000000000000004000000000000000010000000010000000040020800040000000000002000100000000000100020400008000000020000100020000000080000000080000100200000000200004000800000000800010002000100000204000028001000000000100020044020000000840080110000000000004a004000000004040008011001008000000020241040030000040280300000040000000a0004100010000000000102010000000000400c0000090000400000100001080400000000010000000400002000000040400000402000000003000001000030100080000040480090400000000000000241000000000000010c000808000000000000000404044000000000000080110000100000004200402000000000000900120000000010002004000000000002000000200000000000000000c0018000002000010600020000000002040c0009000000000200100000000000000000600000000220008001004040000800100004000800000200000010000200040000000000000804120000010000008001400001040200028000020200004800000044000810002a00200100200001040000220040208000000000001110002000080000000000408000200020040000000004000240040000880000000302101000200048000002400808800000001009010002000000000020000008000300040008008000000c00000200000000201000100011000200004002200040800800010009808102000200040020030001028000340008201000000004840a0000000800000200010110102020000200004a44020800100800830800002021002010002004028004000000808000000014000014000000020041110110002200020000400804004c000804000008080120201000480028200000288041204020a04040a0010000008000110000000000000800600000100000006000114000400000010002000001000020004000000024040080001020000010000000004000000000044000600220000100000400000080008000404220000100020004000a200445008040004000a0120008818104020000100022864000040000120200080000020000000000400020000002200005000800000000800006000005100000000214020100002000004040000000000a0000010c001500080001800001004000300002000000050000400000004100000080020020010004100004000000040240020004000010104800080000880810512000100100202001200000c00000800106020000000022021004800100124000041040030000080020004100801000000081080320100502000240320004004008200804900801000004102090008000400020448308144004000200020902020c040040000800880800000000102081010140002400008008050400040281000880140000400202001240458002200000608001040000001041808200000000001001002040040244050a080080000440110432200001000440410410820404000002000002080410400010410808280000000010050020000
private def M4 : ℕ := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000021000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000100000000010000000000000000000000000000000000000000000000000000420000000000000000080000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000400200000000000000000800010000000000002000000000000000000000000000010000020000000000000000000000000000004000000000000800010800000110000000000000000000840008000000400100c00000000400000000000000000000000008002000000000000400000000000140000080000000000000000000004100000000000800000010000000002000000000000000008000000010000000020000000000000000000021000000800000000800100000800000020010000000004000000000000000000000000000000000000020000000000000002020000004000000400000000000400000000000000000104000000000400000000000000000000040000000000000000104000020002000042004000000100000000000120000000010400000000000010000000000010000000100000000002100000000080400000000000000000000402010000000000000000000000000000000000000400208000000400000000000000000000000000000000000000080000000000000908004000000008000020080401000000000000241000000000000000100000000000080000000000000000000000000100000400000000000000000000000010000000000002000000000000400000000000000000000000000000004000800200000000000c40000000000100002000002424000000008004000000041000000000000000300400084000000000800004000000000400000000000210000000100000000008000000000000400400000000800000000000000000000000040000000010084000800000011000004000010900000020002420000000000404000024000090040100000010100000100000200004000000401000800800000411104002000000004100020008000104000404000020000000650000100000000000100002000200004000000000004800000200100000003004010920000008004020000004000024000404000110080180100000120010120024006000000000400010800000000000000002000800000000004000000100000000080400000004000000000000000000000
private def M5 : ℕ := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000400000000000000000000000010000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000008000000000000000000000000000000000000000000200008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000001000000000010004000000000000000000010000000000000000000000000000800000000000000000000100000000000000000000000000000000000000000000000000000000000000001000020000000040000000000000400000000000000002000000000000000000000004000000000000000000000000000000000000000000000010000000000000000000000000400000000000000000000000000000000000000000000000000000000000004000000000000000040000000000000001000000000000000000000000000000000000000000000000000000080000000000010000000000000000000000000080000000000000000000000000000000000000000002000000000000000000000000000000000020000000000000000080000000000000000200000000000002000800000000000000002000000000000000000020000000000000000000410000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000004000400000000000080000000000000000000000000010200000000000000000000000000000000000010000000000010000000000000000000028000000000000000000008000000000000000020000000000000000000000000008000000000000000000800000040000000000000000000000004000000000000400000000000000000000008000000000001000000000004000000001000000040000000028000000
private def M6 : ℕ := 0x800000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000100000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000008000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000010000000000010000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def M7 : ℕ := 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private lemma mask_cover :
    Nat.lor M1 (Nat.lor M2 (Nat.lor M3 (Nat.lor M4 (Nat.lor M5 (Nat.lor M6 M7))))) =
      Nat.sub (Nat.shiftLeft 1 31360) 1 := by
  decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 20000 in
private lemma check_1 : checkTree M1 8 256 51 70 17930 35833 = true := by
  decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 20000 in
private lemma check_2 : checkTree M2 8 256 51 70 17915 35848 = true := by
  decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 20000 in
private lemma check_3 : checkTree M3 8 256 51 70 17920 35843 = true := by
  decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 20000 in
private lemma check_4 : checkTree M4 8 256 51 70 17913 35850 = true := by
  decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 20000 in
private lemma check_5 : checkTree M5 8 256 51 70 17922 35841 = true := by
  decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 20000 in
private lemma check_6 : checkTree M6 8 256 51 70 17917 35846 = true := by
  decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 20000 in
private lemma check_7 : checkTree M7 8 256 51 70 17914 35849 = true := by
  decide +kernel

private lemma main_t (t : ℕ) (ht : t < 31360) : ¬ diameterAtMost (53884 + 3 * t) 10 := by
  have hfull : (Nat.sub (Nat.shiftLeft 1 31360) 1).testBit t = true := by
    change (1 <<< 31360 - 1).testBit t = true
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true ht
  rw [← mask_cover] at hfull
  change (M1 ||| (M2 ||| (M3 ||| (M4 ||| (M5 ||| (M6 ||| M7)))))).testBit t = true at hfull
  simp only [Nat.testBit_lor, Bool.or_eq_true] at hfull
  rcases hfull with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact shift_sound (by decide) ht h1 check_1
  · exact shift_sound (by decide) ht h2 check_2
  · exact shift_sound (by decide) ht h3 check_3
  · exact shift_sound (by decide) ht h4 check_4
  · exact shift_sound (by decide) ht h5 check_5
  · exact shift_sound (by decide) ht h6 check_6
  · exact shift_sound (by decide) ht h7 check_7

end OMA.PourTenH2

theorem OMA.solution : OMA.R_oeis_a383586_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro S hlo hhi hmod
  have hS : S = 53884 + 3 * ((S - 53884) / 3) := by omega
  have ht : (S - 53884) / 3 < 31360 := by omega
  rw [hS]
  exact OMA.PourTenH2.main_t ((S - 53884) / 3) ht
