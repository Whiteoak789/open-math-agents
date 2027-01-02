import OMAReductions.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1_H1_R1

-- Step alspach-hamilton-decomposition-abelian-cayley.R1.H2.R1.H1.R1.H3: hypothesis H3 of reduction alspach-hamilton-decomposition-abelian-cayley.R1.H2.R1.H1.R1
-- Credit: @LogicSeeker77
-- Proves H3 (6-valent Cayley graphs of (Z/2Z)^r for 3 <= r <= 6):
-- 1. Rewrites the inclusion-exclusion sieve sum as the count of valid 3-cycle witnesses,
--    so exhibiting one witness proves the sum is nonzero.
-- 2. Maps (forall i, ZMod (d i)) via an additive equivalence to (Fin r -> ZMod 2), extracts an
--    F2-basis inside S using connectedness, and maps it to the standard basis.
-- 3. Reduces modulo coordinate permutations in S_r to 14 canonical generating sets (2 for r=3,
--    7 for r=4, 4 for r=5, 1 for r=6), each certified by an explicit 3-Hamilton-cycle witness.

namespace OMA.Proof_alspach_H3

open OMA.S_alspach_hamilton_decomposition_abelian_cayley
open Finset SimpleGraph

/-! ### Part 1: Computable Encoding, Checker, and Verified Witnesses -/

private def ofMask (r : ℕ) (m : ℕ) : Fin r → ZMod 2 :=
  fun i => if m.testBit i.val then 1 else 0

private def toMask {r : ℕ} (v : Fin r → ZMod 2) : ℕ :=
  ∑ i : Fin r, (v i).val * 2 ^ i.val

private def stepPairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: rest => (a :: rest).zip (rest ++ [a])

private def nodupNat : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && nodupNat xs

private def checkCycle (n : ℕ) (S : List ℕ) (c : List ℕ) : Bool :=
  (c.length == n) &&
  c.all (fun v => decide (v < n)) &&
  (List.range n).all (fun v => c.elem v) &&
  (stepPairs c).all (fun p => S.elem (p.1 ^^^ p.2))

private def edgeKey (n : ℕ) (p : ℕ × ℕ) : ℕ :=
  min p.1 p.2 * n + max p.1 p.2

private def checkDecomp (n : ℕ) (S : List ℕ) (C : Fin 3 → List ℕ) : Bool :=
  (S.length == 6) &&
  nodupNat S &&
  S.all (fun s => decide (0 < s ∧ s < n)) &&
  checkCycle n S (C 0) &&
  checkCycle n S (C 1) &&
  checkCycle n S (C 2) &&
  nodupNat ((stepPairs (C 0) ++ stepPairs (C 1) ++ stepPairs (C 2)).map (edgeKey n))

private def w_r3_miss3 : Fin 3 → List ℕ
  | ⟨0, _⟩ => [0, 5, 1, 4, 2, 6, 3, 7]
  | ⟨1, _⟩ => [0, 2, 3, 4, 5, 7, 1, 6]
  | ⟨2, _⟩ => [0, 1, 3, 5, 2, 7, 6, 4]

private def w_r3_miss7 : Fin 3 → List ℕ
  | ⟨0, _⟩ => [0, 3, 6, 5, 7, 2, 4, 1]
  | ⟨1, _⟩ => [0, 4, 5, 3, 2, 1, 7, 6]
  | ⟨2, _⟩ => [0, 2, 6, 4, 7, 3, 1, 5]

private def w_r4_c1 : Fin 3 → List ℕ
  | ⟨0, _⟩ => [0, 8, 12, 4, 6, 5, 7, 11, 9, 10, 14, 2, 1, 13, 15, 3]
  | ⟨1, _⟩ => [0, 1, 5, 4, 8, 9, 13, 12, 14, 15, 7, 3, 11, 10, 6, 2]
  | ⟨2, _⟩ => [0, 4, 7, 6, 14, 13, 5, 9, 1, 3, 2, 10, 8, 11, 15, 12]

private def w_r4_c2 : Fin 3 → List ℕ
  | ⟨0, _⟩ => [0, 8, 11, 3, 1, 2, 10, 9, 12, 13, 14, 15, 7, 6, 5, 4]
  | ⟨1, _⟩ => [0, 3, 2, 7, 5, 13, 8, 9, 11, 10, 15, 12, 14, 6, 4, 1]
  | ⟨2, _⟩ => [0, 2, 6, 3, 7, 4, 12, 8, 10, 14, 11, 15, 13, 9, 1, 5]

private def w_r4_c3 : Fin 3 → List ℕ
  | ⟨0, _⟩ => [0, 8, 11, 3, 1, 2, 10, 9, 4, 5, 6, 7, 15, 14, 12, 13]
  | ⟨1, _⟩ => [0, 2, 3, 14, 6, 4, 7, 10, 11, 15, 12, 8, 9, 13, 5, 1]
  | ⟨2, _⟩ => [0, 4, 12, 1, 9, 11, 6, 2, 15, 13, 14, 10, 8, 5, 7, 3]

private def w_r4_c4 : Fin 3 → List ℕ
  | ⟨0, _⟩ => [0, 8, 11, 3, 1, 2, 10, 9, 14, 15, 12, 13, 5, 4, 6, 7]
  | ⟨1, _⟩ => [0, 4, 3, 2, 5, 7, 15, 13, 10, 11, 9, 8, 12, 14, 6, 1]
  | ⟨2, _⟩ => [0, 2, 6, 5, 1, 9, 13, 14, 10, 8, 15, 11, 12, 4, 7, 3]

private def w_r4_c5 : Fin 3 → List ℕ
  | ⟨0, _⟩ => [0, 8, 11, 3, 1, 2, 10, 9, 6, 7, 4, 5, 13, 12, 14, 15]
  | ⟨1, _⟩ => [0, 2, 3, 12, 4, 6, 5, 7, 15, 11, 10, 8, 9, 13, 14, 1]
  | ⟨2, _⟩ => [0, 4, 11, 9, 1, 5, 10, 14, 6, 2, 13, 15, 12, 8, 7, 3]

private def w_r4_c6 : Fin 3 → List ℕ
  | ⟨0, _⟩ => [0, 8, 15, 7, 3, 4, 12, 11, 9, 13, 10, 14, 6, 2, 5, 1]
  | ⟨1, _⟩ => [0, 7, 5, 4, 6, 13, 12, 14, 15, 11, 3, 8, 9, 1, 10, 2]
  | ⟨2, _⟩ => [0, 4, 15, 13, 5, 14, 9, 2, 3, 1, 6, 7, 12, 8, 10, 11]

private def w_r4_c7 : Fin 3 → List ℕ
  | ⟨0, _⟩ => [0, 8, 15, 7, 5, 2, 13, 10, 11, 12, 3, 4, 6, 9, 14, 1]
  | ⟨1, _⟩ => [0, 7, 6, 2, 3, 1, 9, 8, 10, 14, 12, 13, 5, 4, 11, 15]
  | ⟨2, _⟩ => [0, 2, 10, 5, 1, 6, 14, 15, 13, 9, 11, 3, 7, 8, 12, 4]

private def w_r5_w2 : Fin 3 → List ℕ
  | ⟨0, _⟩ => [0, 8, 24, 16, 18, 2, 3, 1, 17, 19, 27, 25, 26, 10, 9, 11, 15, 31, 23, 7, 5, 13, 14, 6, 22, 30, 29, 21, 20, 28, 12, 4]
  | ⟨1, _⟩ => [0, 3, 19, 16, 20, 23, 22, 18, 17, 21, 5, 4, 6, 7, 15, 14, 12, 13, 29, 25, 24, 28, 31, 30, 26, 27, 11, 10, 8, 9, 1, 2]
  | ⟨2, _⟩ => [0, 1, 5, 6, 2, 10, 14, 30, 28, 29, 31, 27, 24, 26, 18, 19, 23, 21, 22, 20, 4, 7, 3, 11, 8, 12, 15, 13, 9, 25, 17, 16]

private def w_r5_w3 : Fin 3 → List ℕ
  | ⟨0, _⟩ => [0, 8, 24, 16, 18, 2, 10, 26, 30, 25, 17, 22, 23, 19, 27, 31, 29, 28, 20, 21, 5, 7, 15, 13, 12, 14, 6, 4, 3, 11, 9, 1]
  | ⟨1, _⟩ => [0, 2, 3, 7, 6, 1, 5, 4, 12, 8, 9, 13, 10, 14, 15, 11, 27, 28, 30, 31, 24, 25, 29, 26, 18, 22, 20, 19, 17, 21, 23, 16]
  | ⟨2, _⟩ => [0, 4, 20, 16, 17, 1, 3, 19, 18, 21, 29, 13, 5, 2, 6, 22, 30, 14, 9, 25, 27, 26, 24, 28, 12, 11, 10, 8, 15, 31, 23, 7]

private def w_r5_w4 : Fin 3 → List ℕ
  | ⟨0, _⟩ => [0, 8, 24, 16, 18, 2, 10, 26, 30, 17, 25, 22, 23, 19, 27, 31, 29, 28, 20, 21, 5, 7, 15, 13, 12, 14, 6, 9, 1, 3, 11, 4]
  | ⟨1, _⟩ => [0, 1, 14, 15, 31, 16, 17, 21, 23, 24, 26, 18, 29, 25, 27, 20, 22, 30, 28, 19, 3, 12, 4, 6, 7, 8, 9, 11, 10, 5, 13, 2]
  | ⟨2, _⟩ => [0, 16, 20, 4, 5, 1, 17, 19, 18, 22, 6, 2, 3, 7, 23, 31, 30, 14, 10, 8, 12, 28, 24, 25, 9, 13, 29, 21, 26, 27, 11, 15]

private def w_r5_w5 : Fin 3 → List ℕ
  | ⟨0, _⟩ => [0, 8, 24, 16, 18, 2, 10, 26, 30, 1, 9, 22, 23, 31, 27, 11, 15, 13, 5, 7, 3, 19, 12, 28, 29, 25, 6, 14, 17, 21, 20, 4]
  | ⟨1, _⟩ => [0, 31, 30, 22, 20, 28, 24, 25, 17, 16, 15, 14, 12, 4, 6, 7, 23, 19, 27, 26, 18, 13, 9, 8, 10, 11, 3, 2, 29, 21, 5, 1]
  | ⟨2, _⟩ => [0, 2, 6, 22, 18, 19, 17, 1, 3, 28, 30, 14, 10, 21, 23, 8, 12, 13, 29, 31, 15, 7, 24, 26, 5, 4, 27, 25, 9, 11, 20, 16]

private def w_r6_q6 : Fin 3 → List ℕ
  | ⟨0, _⟩ => [0, 1, 9, 8, 12, 13, 5, 4, 20, 21, 29, 28, 24, 16, 17, 25, 57, 56, 48, 49, 33, 41, 40, 32, 36, 37, 45, 44, 60, 52, 53, 61, 63, 31, 27, 59, 43, 11, 15, 47, 46, 42, 58, 62, 30, 26, 10, 14, 6, 22, 23, 7, 3, 19, 18, 50, 54, 55, 51, 35, 39, 38, 34, 2]
  | ⟨1, _⟩ => [0, 4, 6, 7, 39, 55, 63, 47, 45, 13, 15, 14, 12, 44, 46, 38, 36, 52, 54, 62, 60, 28, 30, 31, 23, 19, 51, 59, 57, 61, 29, 25, 9, 41, 43, 42, 40, 8, 10, 11, 27, 26, 24, 56, 58, 50, 48, 16, 20, 22, 18, 2, 3, 1, 17, 49, 53, 21, 5, 37, 33, 35, 34, 32]
  | ⟨2, _⟩ => [0, 8, 24, 25, 27, 19, 17, 21, 23, 55, 53, 37, 39, 47, 43, 35, 3, 11, 9, 13, 29, 31, 15, 7, 5, 1, 33, 32, 48, 52, 20, 28, 12, 4, 36, 44, 40, 56, 60, 61, 45, 41, 57, 49, 51, 50, 34, 42, 10, 2, 6, 38, 54, 22, 30, 14, 46, 62, 63, 59, 58, 26, 18, 16]

private lemma w_r3_miss3_ok : checkDecomp 8 [1, 2, 4, 5, 6, 7] w_r3_miss3 = true := by decide
private lemma w_r3_miss7_ok : checkDecomp 8 [1, 2, 4, 3, 5, 6] w_r3_miss7 = true := by decide

private lemma w_r4_c1_ok : checkDecomp 16 [1, 2, 4, 8, 3, 12] w_r4_c1 = true := by decide
private lemma w_r4_c2_ok : checkDecomp 16 [1, 2, 4, 8, 3, 5] w_r4_c2 = true := by decide
private lemma w_r4_c3_ok : checkDecomp 16 [1, 2, 4, 8, 3, 13] w_r4_c3 = true := by decide
private lemma w_r4_c4_ok : checkDecomp 16 [1, 2, 4, 8, 3, 7] w_r4_c4 = true := by decide
private lemma w_r4_c5_ok : checkDecomp 16 [1, 2, 4, 8, 3, 15] w_r4_c5 = true := by decide
private lemma w_r4_c6_ok : checkDecomp 16 [1, 2, 4, 8, 7, 11] w_r4_c6 = true := by decide
private lemma w_r4_c7_ok : checkDecomp 16 [1, 2, 4, 8, 7, 15] w_r4_c7 = true := by decide

private lemma w_r5_w2_ok : checkDecomp 32 [1, 2, 4, 8, 16, 3] w_r5_w2 = true := by decide
private lemma w_r5_w3_ok : checkDecomp 32 [1, 2, 4, 8, 16, 7] w_r5_w3 = true := by decide
private lemma w_r5_w4_ok : checkDecomp 32 [1, 2, 4, 8, 16, 15] w_r5_w4 = true := by decide
private lemma w_r5_w5_ok : checkDecomp 32 [1, 2, 4, 8, 16, 31] w_r5_w5 = true := by decide

private lemma w_r6_q6_ok : checkDecomp 64 [1, 2, 4, 8, 16, 32] w_r6_q6 = true := by decide

private def permMask {r : ℕ} (l : List (Fin r)) (m : ℕ) : ℕ :=
  (List.finRange r).foldl
    (fun acc i => if m.testBit (l.getD i.val i).val then acc + 2 ^ i.val else acc) 0

private def sort5 (m : Fin 32) : List (Fin 5) :=
  (List.finRange 5).filter (fun i => m.val.testBit i.val) ++
  (List.finRange 5).filter (fun i => !(m.val.testBit i.val))

private lemma sort5_ok :
    ∀ m : Fin 32, (sort5 m).length = 5 ∧ (sort5 m).Nodup ∧
      (m.val ∉ ([0, 1, 2, 4, 8, 16] : List ℕ) →
        permMask (sort5 m) m.val ∈ ([3, 7, 15, 31] : List ℕ)) := by
  decide

private def sort4 (u v : Fin 16) : List (Fin 4) :=
  let a := if ((List.finRange 4).filter fun i => u.val.testBit i.val && !(v.val.testBit i.val)).length ≤
              ((List.finRange 4).filter fun i => v.val.testBit i.val && !(u.val.testBit i.val)).length
           then u.val else v.val
  let b := if ((List.finRange 4).filter fun i => u.val.testBit i.val && !(v.val.testBit i.val)).length ≤
              ((List.finRange 4).filter fun i => v.val.testBit i.val && !(u.val.testBit i.val)).length
           then v.val else u.val
  (List.finRange 4).filter (fun i => a.testBit i.val && b.testBit i.val) ++
  (List.finRange 4).filter (fun i => a.testBit i.val && !(b.testBit i.val)) ++
  (List.finRange 4).filter (fun i => !(a.testBit i.val) && b.testBit i.val) ++
  (List.finRange 4).filter (fun i => !(a.testBit i.val) && !(b.testBit i.val))

private lemma sort4_ok :
    ∀ u v : Fin 16, (sort4 u v).length = 4 ∧ (sort4 u v).Nodup ∧
      (u ≠ v → u.val ∉ ([0, 1, 2, 4, 8] : List ℕ) → v.val ∉ ([0, 1, 2, 4, 8] : List ℕ) →
        let x := permMask (sort4 u v) u.val
        let y := permMask (sort4 u v) v.val
        (min x y, max x y) ∈
          ([(3, 5), (3, 7), (3, 12), (3, 13), (3, 15), (7, 11), (7, 15)] : List (ℕ × ℕ))) := by
  decide

/-! ### Part 2: Sieve Non-Vanishing from a Single Witness -/

section ClassicalProofs

open scoped Classical

private lemma power_entry {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) (n : ℕ) (x y : V) :
    (A ^ (n + 1)) x y =
      ∑ t : Fin n → V, ∏ i : Fin (n + 1),
        A ((Fin.cons x t : Fin (n + 1) → V) i) ((Fin.snoc t y : Fin (n + 1) → V) i) := by
  induction n generalizing x with
  | zero =>
    simp
    change A x y = A x ((Fin.snoc default y : Fin 1 → V) (Fin.last 0))
    rw [Fin.snoc_last]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply,
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => V)), Fintype.sum_prod_type]
    apply sum_congr rfl
    intro z _
    rw [ih, mul_sum]
    apply sum_congr rfl
    intro t _
    change _ = ∏ i : Fin (n + 2), A ((Fin.cons x (Fin.cons z t) : Fin (n + 2) → V) i)
      ((Fin.snoc (Fin.cons z t) y : Fin (n + 2) → V) i)
    rw [← Fin.cons_snoc_eq_snoc_cons]
    conv_rhs => rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]

private lemma trace_words {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) (n : ℕ) (hn : 0 < n) :
    Matrix.trace (A ^ n) =
      ∑ t : Fin n → V, ∏ i, A (t i) (t (finRotate n i)) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => V)), Fintype.sum_prod_type]
    change ∑ x, (A ^ (n + 1)) x x = _
    apply sum_congr rfl
    intro x _
    rw [power_entry]
    apply sum_congr rfl
    intro t _
    apply prod_congr rfl
    intro i _
    change A _ _ = A ((Fin.cons x t : Fin (n + 1) → V) i)
      ((Fin.cons x t : Fin (n + 1) → V) (finRotate (n + 1) i))
    congr 1
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last, finRotate_last, Fin.cons_zero]
    · have hr : finRotate (n + 1) j.castSucc = j.succ := finRotate_of_lt j.isLt
      rw [Fin.snoc_castSucc, hr, Fin.cons_succ]

private lemma sieve_ne_zero_of_witness {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (n : ℕ) (hn : 0 < n)
    (t₀ : Fin 3 → Fin n → V)
    (hsurj : ∀ j, Function.Surjective (t₀ j))
    (hcov : ∀ e ∈ E, ∃ j i, s(t₀ j i, t₀ j (finRotate n i)) = e) :
    (∑ D ∈ (E.disjSum (univ : Finset (Fin 3 × V))).powerset,
      (-1 : ℤ) ^ D.card * ∏ j : Fin 3, Matrix.trace
        ((Matrix.of fun x y : V =>
          if Sum.inl s(x, y) ∉ D ∧ Sum.inr (j, x) ∉ D then (1 : ℤ) else 0) ^ n)) ≠ 0 := by
  let U := E.disjSum (univ : Finset (Fin 3 × V))
  let used (t : Fin 3 → Fin n → V) :=
    (univ.image fun p : Fin 3 × Fin n => s(t p.1 p.2, t p.1 (finRotate n p.2))).disjSum
      (univ.image fun p : Fin 3 × Fin n => (p.1, t p.1 p.2))
  let w (D : Finset (Sym2 V ⊕ Fin 3 × V)) (t : Fin 3 → Fin n → V) :=
    ∏ j, ∏ i, if Sum.inl s(t j i, t j (finRotate n i)) ∉ D ∧
      Sum.inr (j, t j i) ∉ D then (1 : ℤ) else 0
  have hw (D t) : w D t = if Disjoint D (used t) then 1 else 0 := by
    have hd : Disjoint D (used t) ↔ ∀ j i,
        Sum.inl s(t j i, t j (finRotate n i)) ∉ D ∧ Sum.inr (j, t j i) ∉ D := by
      rw [disjoint_comm, Finset.disjoint_left]
      constructor
      · intro h j i
        exact ⟨h (inl_mem_disjSum.mpr (mem_image.mpr ⟨(j, i), mem_univ _, rfl⟩)),
          h (inr_mem_disjSum.mpr (mem_image.mpr ⟨(j, i), mem_univ _, rfl⟩))⟩
      · rintro h (e | p) he
        · obtain ⟨⟨j, i⟩, _, rfl⟩ := mem_image.mp (inl_mem_disjSum.mp he)
          exact (h j i).1
        · obtain ⟨⟨j, i⟩, _, rfl⟩ := mem_image.mp (inr_mem_disjSum.mp he)
          exact (h j i).2
    simp only [w, Fintype.prod_ite_zero, prod_const_one, hd]
  have hsum_eq :
      (∑ D ∈ U.powerset, (-1 : ℤ) ^ D.card * ∏ j : Fin 3, Matrix.trace
        ((Matrix.of fun x y : V =>
          if Sum.inl s(x, y) ∉ D ∧ Sum.inr (j, x) ∉ D then (1 : ℤ) else 0) ^ n)) =
      ∑ t : Fin 3 → Fin n → V, if U ⊆ used t then (1 : ℤ) else 0 := by
    simp only [trace_words _ n hn, Fintype.prod_sum, Matrix.of_apply]
    change ∑ D ∈ U.powerset, (-1 : ℤ) ^ D.card * ∑ t : Fin 3 → Fin n → V, w D t = _
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    have hf : U.powerset.filter (fun D => Disjoint D (used t)) = (U \ used t).powerset := by
      apply Finset.ext
      intro D
      rw [mem_filter, mem_powerset, mem_powerset, Finset.disjoint_left]
      exact ⟨fun h _ hx => mem_sdiff.mpr ⟨h.1 hx, h.2 hx⟩,
        fun h => ⟨fun _ hx => (mem_sdiff.mp (h hx)).1, fun _ hx => (mem_sdiff.mp (h hx)).2⟩⟩
    simp only [hw, mul_ite, mul_one, mul_zero, ← sum_filter, hf]
    by_cases hsub : U ⊆ used t
    · rw [if_pos hsub, sdiff_eq_empty_iff_subset.mpr hsub]
      simp
    · rw [if_neg hsub]
      exact sum_powerset_neg_one_pow_card_of_nonempty
        (Finset.nonempty_iff_ne_empty.mpr (mt sdiff_eq_empty_iff_subset.mp hsub))
  rw [hsum_eq]
  have ht0 : U ⊆ used t₀ := by
    rintro (e | ⟨j, x⟩) hx
    · obtain ⟨j, i, rfl⟩ := hcov e (inl_mem_disjSum.mp hx)
      exact inl_mem_disjSum.mpr (mem_image.mpr ⟨(j, i), mem_univ _, rfl⟩)
    · obtain ⟨i, rfl⟩ := hsurj j x
      exact inr_mem_disjSum.mpr (mem_image.mpr ⟨(j, i), mem_univ _, rfl⟩)
  have hpos : (0 : ℤ) < ∑ t : Fin 3 → Fin n → V, if U ⊆ used t then (1 : ℤ) else 0 := by
    have hle : (if U ⊆ used t₀ then (1 : ℤ) else 0) ≤
        ∑ t : Fin 3 → Fin n → V, if U ⊆ used t then (1 : ℤ) else 0 :=
      Finset.single_le_sum (f := fun t => if U ⊆ used t then (1 : ℤ) else 0)
        (fun t _ => by split_ifs <;> norm_num) (mem_univ t₀)
    rw [if_pos ht0] at hle
    linarith
  exact ne_of_gt hpos

/-! ### Part 3: Transporting Witnesses Along Additive Equivalences -/

private def HasWitness {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : Finset A) : Prop :=
  ∃ t : Fin 3 → Fin (Fintype.card A) → A,
    (∀ j, Function.Surjective (t j)) ∧
    ∀ e ∈ (cayley S).edgeFinset, ∃ j i, s(t j i, t j (finRotate (Fintype.card A) i)) = e

private lemma finRotate_cast {n m : ℕ} (h : n = m) (i : Fin n) :
    finRotate m (Fin.cast h i) = Fin.cast h (finRotate n i) := by
  subst h
  rfl

private lemma hasWitness_of_addEquiv {A B : Type}
    [AddCommGroup A] [Fintype A] [DecidableEq A]
    [AddCommGroup B] [Fintype B] [DecidableEq B]
    (φ : A ≃+ B) (S : Finset A) (hW : HasWitness (S.image φ)) :
    HasWitness S := by
  obtain ⟨t, hsurj, hcov⟩ := hW
  have hcard : Fintype.card A = Fintype.card B := Fintype.card_congr φ.toEquiv
  refine ⟨fun j i => φ.symm (t j (Fin.cast hcard i)), ?_, ?_⟩
  · intro j a
    obtain ⟨k, hk⟩ := hsurj j (φ a)
    refine ⟨Fin.cast hcard.symm k, ?_⟩
    simp [hk]
  · intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet] at he
      have hadjB : (cayley (S.image φ)).Adj (φ x) (φ y) := by
        rcases he with ⟨hne, hrel | hrel⟩
        · refine ⟨fun h => hne (φ.injective h), Or.inl ?_⟩
          dsimp only
          rw [← map_sub]
          exact mem_image_of_mem φ hrel
        · refine ⟨fun h => hne (φ.injective h), Or.inr ?_⟩
          dsimp only
          rw [← map_sub]
          exact mem_image_of_mem φ hrel
      obtain ⟨j, k, hk⟩ := hcov s(φ x, φ y) (mem_edgeFinset.mpr hadjB)
      refine ⟨j, Fin.cast hcard.symm k, ?_⟩
      have hrot : Fin.cast hcard (finRotate (Fintype.card A) (Fin.cast hcard.symm k)) =
          finRotate (Fintype.card B) k := by
        rw [← finRotate_cast hcard]
        simp
      have hkk : Fin.cast hcard (Fin.cast hcard.symm k) = k := by ext; rfl
      dsimp only
      rw [hkk, hrot]
      have hk' := congrArg (Sym2.map φ.symm) hk
      simpa using hk'

private lemma connected_image_addEquiv {A B : Type}
    [AddCommGroup A] [AddCommGroup B] [DecidableEq B]
    (φ : A ≃+ B) (S : Finset A) (hconn : (cayley S).Connected) :
    (cayley (S.image φ)).Connected := by
  let g : cayley S →g cayley (S.image φ) :=
    { toFun := φ
      map_rel' := by
        intro x y h
        rcases h with ⟨hne, hrel | hrel⟩
        · refine ⟨fun hc => hne (φ.injective hc), Or.inl ?_⟩
          dsimp only
          rw [← map_sub]
          exact mem_image_of_mem φ hrel
        · refine ⟨fun hc => hne (φ.injective hc), Or.inr ?_⟩
          dsimp only
          rw [← map_sub]
          exact mem_image_of_mem φ hrel }
  refine { preconnected := fun x y => ?_, nonempty := ⟨φ hconn.nonempty.some⟩ }
  obtain ⟨p⟩ := hconn.preconnected (φ.symm x) (φ.symm y)
  have hp := (p.map g).reachable
  simpa [g] using hp

/-! ### Part 4: Connectedness Yields an F2-Basis Inside S -/

private lemma span_eq_top_of_connected {r : ℕ} (S : Finset (Fin r → ZMod 2))
    (hconn : (cayley S).Connected) :
    Submodule.span (ZMod 2) (S : Set (Fin r → ZMod 2)) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨p⟩ := hconn.preconnected 0 y
  have hwalk : ∀ {a b : Fin r → ZMod 2}, (cayley S).Walk a b →
      b - a ∈ Submodule.span (ZMod 2) (S : Set (Fin r → ZMod 2)) := by
    intro a b q
    induction q with
    | nil =>
      rw [sub_self]
      exact Submodule.zero_mem _
    | @cons u v w hadj _ ih =>
      have huv : v - u ∈ Submodule.span (ZMod 2) (S : Set (Fin r → ZMod 2)) := by
        rcases hadj.2 with h | h
        · exact Submodule.subset_span h
        · have hneg : -(u - v) ∈ Submodule.span (ZMod 2) (S : Set (Fin r → ZMod 2)) :=
            Submodule.neg_mem _ (Submodule.subset_span h)
          simpa [neg_sub] using hneg
      have hsum := Submodule.add_mem _ ih huv
      simpa [sub_add_sub_cancel] using hsum
  simpa using hwalk p

private lemma exists_basis_in_S {r : ℕ} (S : Finset (Fin r → ZMod 2))
    (hconn : (cayley S).Connected) :
    ∃ φ : (Fin r → ZMod 2) ≃+ (Fin r → ZMod 2),
      ∀ i : Fin r, Pi.single i (1 : ZMod 2) ∈ S.image φ := by
  have hspan := span_eq_top_of_connected S hconn
  obtain ⟨T, hTS, hTspan, hTli⟩ := exists_linearIndependent (ZMod 2) (S : Set (Fin r → ZMod 2))
  rw [hspan] at hTspan
  let b₀ : Module.Basis T (ZMod 2) (Fin r → ZMod 2) :=
    Module.Basis.mk hTli (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hTspan])
  have hcardT : Fintype.card T = r := by
    have h1 := Module.finrank_eq_card_basis b₀
    have h2 : Module.finrank (ZMod 2) (Fin r → ZMod 2) = r := by
      simp [Module.finrank_fintype_fun_eq_card]
    omega
  let eT : T ≃ Fin r := Fintype.equivFinOfCardEq hcardT
  let b : Module.Basis (Fin r) (ZMod 2) (Fin r → ZMod 2) := b₀.reindex eT
  refine ⟨b.equivFun.toAddEquiv, fun i => ?_⟩
  have hmem : b i ∈ S := by
    dsimp only [b]
    rw [Module.Basis.reindex_apply]
    dsimp only [b₀]
    rw [Module.Basis.mk_apply]
    exact hTS (eT.symm i).property
  have hval : b.equivFun (b i) = Pi.single i (1 : ZMod 2) := by
    ext j
    simp [Pi.single_apply, eq_comm]
  rw [← hval]
  exact mem_image_of_mem _ hmem

/-! ### Part 5: Bitmask Properties and Soundness of checkDecomp -/

private lemma testBit_toMask {r : ℕ} (v : Fin r → ZMod 2) (i : Fin r) :
    (toMask v).testBit i.val = decide (v i = 1) := by
  have hlt : ∀ j : Fin r, (v j).val < 2 := fun j => ZMod.val_lt (v j)
  have hmod : toMask v / 2 ^ i.val % 2 = (v i).val := by
    have hsplit : toMask v =
        (∑ j ∈ univ.filter (fun j : Fin r => j.val < i.val), (v j).val * 2 ^ j.val) +
        (v i).val * 2 ^ i.val +
        (∑ j ∈ univ.filter (fun j : Fin r => i.val < j.val), (v j).val * 2 ^ j.val) := by
      unfold toMask
      rw [← sum_filter_add_sum_filter_not (s := univ) (p := fun j : Fin r => j.val ≤ i.val)]
      have hnot : univ.filter (fun j : Fin r => ¬ j.val ≤ i.val) =
          univ.filter (fun j : Fin r => i.val < j.val) := by
        ext j; simp
      rw [hnot]
      congr 1
      rw [← sum_filter_add_sum_filter_not
        (s := univ.filter (fun j : Fin r => j.val ≤ i.val)) (p := fun j : Fin r => j.val < i.val)]
      have hltf : (univ.filter (fun j : Fin r => j.val ≤ i.val)).filter
          (fun j : Fin r => j.val < i.val) = univ.filter (fun j : Fin r => j.val < i.val) := by
        ext j; simp only [mem_filter, mem_univ, true_and]; omega
      have heqf : (univ.filter (fun j : Fin r => j.val ≤ i.val)).filter
          (fun j : Fin r => ¬ j.val < i.val) = {i} := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
      rw [hltf, heqf, sum_singleton]
    have hlo : (∑ j ∈ univ.filter (fun j : Fin r => j.val < i.val), (v j).val * 2 ^ j.val) <
        2 ^ i.val := by
      calc
        ∑ j ∈ univ.filter (fun j : Fin r => j.val < i.val), (v j).val * 2 ^ j.val
            ≤ ∑ j ∈ univ.filter (fun j : Fin r => j.val < i.val), 2 ^ j.val := by
              apply sum_le_sum
              intro j _
              have hj := hlt j
              have : (v j).val ≤ 1 := by omega
              nlinarith [Nat.pow_pos (show 0 < 2 by decide) (n := j.val)]
        _ ≤ ∑ k ∈ range i.val, 2 ^ k := by
              rw [← sum_image (f := fun k => 2 ^ k) (fun a _ b _ h => Fin.ext h)]
              apply sum_le_sum_of_subset
              intro k hk
              obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
              exact mem_range.mpr (mem_filter.mp hj).2
        _ = 2 ^ i.val - 1 := by
              have hgeom : ∀ m : ℕ, ∑ k ∈ range m, 2 ^ k = 2 ^ m - 1 := by
                intro m
                induction m with
                | zero => simp
                | succ m ih =>
                  rw [sum_range_succ, ih, pow_succ]
                  have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
                  omega
              exact hgeom i.val
        _ < 2 ^ i.val := Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)
    have hhi : 2 ^ (i.val + 1) ∣
        ∑ j ∈ univ.filter (fun j : Fin r => i.val < j.val), (v j).val * 2 ^ j.val := by
      apply Finset.dvd_sum
      intro j hj
      have hgt : i.val + 1 ≤ j.val := (mem_filter.mp hj).2
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hgt) _
    obtain ⟨q, hq⟩ := hhi
    rw [hsplit, hq]
    set lo := ∑ j ∈ univ.filter (fun j : Fin r => j.val < i.val), (v j).val * 2 ^ j.val
    have h2 : 2 ^ (i.val + 1) * q = (2 * q) * 2 ^ i.val := by rw [pow_succ]; ring
    rw [h2]
    have hcomb : lo + (v i).val * 2 ^ i.val + 2 * q * 2 ^ i.val =
        lo + ((v i).val + 2 * q) * 2 ^ i.val := by ring
    rw [hcomb, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt hlo, zero_add]
    have hvi := hlt i
    omega
  rw [Nat.testBit_eq_decide_div_mod_eq, hmod]
  generalize v i = x
  fin_cases x <;> decide

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma ofMask_toMask {r : ℕ} (v : Fin r → ZMod 2) :
    ofMask r (toMask v) = v := by
  ext i
  simp only [ofMask, testBit_toMask]
  rcases zmod2_cases (v i) with h | h <;> simp [h]

private lemma toMask_lt {r : ℕ} (v : Fin r → ZMod 2) : toMask v < 2 ^ r := by
  calc
    toMask v ≤ ∑ i : Fin r, 2 ^ i.val := by
      unfold toMask
      apply sum_le_sum
      intro i _
      have hi : (v i).val ≤ 1 := by have := ZMod.val_lt (v i); omega
      nlinarith [Nat.pow_pos (show 0 < 2 by decide) (n := i.val)]
    _ = ∑ k ∈ range r, 2 ^ k := by
      rw [← Fin.sum_univ_eq_sum_range]
    _ = 2 ^ r - 1 := by
      have hgeom : ∀ m : ℕ, ∑ k ∈ range m, 2 ^ k = 2 ^ m - 1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [sum_range_succ, ih, pow_succ]
          have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          omega
      exact hgeom r
    _ < 2 ^ r := Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)

private lemma toMask_ofMask {r : ℕ} {m : ℕ} (hm : m < 2 ^ r) :
    toMask (ofMask r m) = m := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < r
  · have h := testBit_toMask (ofMask r m) ⟨k, hk⟩
    simp only [ofMask] at h
    rw [h]
    by_cases hbit : m.testBit k = true
    · simp [hbit]
    · have hbit' : m.testBit k = false := Bool.eq_false_iff.mpr hbit
      simp [hbit']
  · have h1 : (toMask (ofMask r m)).testBit k = false :=
      Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le (toMask_lt _) (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : m.testBit k = false :=
      Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h1, h2]

private lemma ofMask_xor (r a b : ℕ) :
    ofMask r (a ^^^ b) = ofMask r a + ofMask r b := by
  ext i
  simp only [ofMask, Pi.add_apply, Nat.testBit_xor]
  cases a.testBit i.val <;> cases b.testBit i.val <;> decide

private lemma ofMask_single (r : ℕ) (i : Fin r) :
    ofMask r (2 ^ i.val) = Pi.single i (1 : ZMod 2) := by
  ext j
  simp only [ofMask, Nat.testBit_two_pow, Pi.single_apply]
  by_cases h : i = j
  · subst h; simp
  · have hne : i.val ≠ j.val := fun hc => h (Fin.ext hc)
    simp [hne, Ne.symm h]

private lemma sub_eq_add_zmod2 {r : ℕ} (x y : Fin r → ZMod 2) : x - y = x + y := by
  ext i
  simp only [Pi.sub_apply, Pi.add_apply]
  generalize x i = a
  generalize y i = b
  fin_cases a <;> fin_cases b <;> decide

private lemma list_getElem_idx {α : Type} (l : List α) {i j : ℕ} (h : i = j)
    (hi : i < l.length) (hj : j < l.length) : l[i] = l[j] := by
  subst h
  rfl

private lemma nodup_of_nodupNat (l : List ℕ) (h : nodupNat l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨by simpa [List.elem_eq_mem] using h.1, ih h.2⟩

private lemma stepPairs_length (c : List ℕ) : (stepPairs c).length = c.length := by
  cases c with
  | nil => rfl
  | cons a rest =>
    simp [stepPairs]

private lemma stepPairs_getElem (xs : List ℕ) (i : ℕ) (hi : i < xs.length) :
    (stepPairs xs)[i]'(by rw [stepPairs_length]; exact hi) =
      (xs[i], xs[(i + 1) % xs.length]'(Nat.mod_lt _ (by omega))) := by
  cases xs with
  | nil => simp at hi
  | cons a rest =>
    simp only [stepPairs, List.getElem_zip]
    congr 1
    by_cases hlast : i + 1 < (a :: rest).length
    · have hi' : i < rest.length := by simp at hlast; omega
      have hmod : (i + 1) % (a :: rest).length = i + 1 := Nat.mod_eq_of_lt hlast
      simp only [hmod]
      rw [List.getElem_append_left hi']
      rfl
    · have hi' : i = rest.length := by simp at hi hlast; omega
      have hmod : (i + 1) % (a :: rest).length = 0 := by
        simp only [List.length_cons, hi', Nat.mod_self]
      simp only [hmod, List.getElem_cons_zero]
      rw [List.getElem_append_right (by omega)]
      simp [hi']

private lemma finRotate_val_eq {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  cases n with
  | zero => omega
  | succ m =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · have hr : finRotate (m + 1) j.castSucc = j.succ := finRotate_of_lt j.isLt
      rw [hr]
      simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ j.isLt)]

private lemma hasWitness_of_checkDecomp (r : ℕ) (S : List ℕ) (C : Fin 3 → List ℕ)
    (hchk : checkDecomp (2 ^ r) S C = true) :
    HasWitness (S.map (ofMask r)).toFinset := by
  set n := 2 ^ r
  have hn : 0 < n := Nat.pow_pos (by decide)
  simp only [checkDecomp, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hSlen, hSnd⟩, hSbd⟩, hC0⟩, hC1⟩, hC2⟩, hEdgeNd⟩ := hchk
  have hCj : ∀ j : Fin 3, checkCycle n S (C j) = true := by
    intro j
    fin_cases j
    · exact hC0
    · exact hC1
    · exact hC2
  have hClen : ∀ j : Fin 3, (C j).length = n := by
    intro j
    have h := hCj j
    simp only [checkCycle, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1
  have hCbd : ∀ j : Fin 3, ∀ i : Fin n, (C j)[i.val]'(by rw [hClen j]; exact i.isLt) < n := by
    intro j i
    have h := hCj j
    simp only [checkCycle, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2 _ (List.getElem_mem _)
  have hCmem : ∀ j : Fin 3, ∀ v < n, v ∈ C j := by
    intro j v hv
    have h := hCj j
    simp only [checkCycle, Bool.and_eq_true, List.all_eq_true] at h
    have hv' := h.1.2 v (List.mem_range.mpr hv)
    simpa [List.elem_eq_mem] using hv'
  have hCstep : ∀ j : Fin 3, ∀ i : Fin n,
      (((C j)[i.val]'(by rw [hClen j]; exact i.isLt)) ^^^
        ((C j)[(i.val + 1) % n]'(by rw [hClen j]; exact Nat.mod_lt _ hn))) ∈ S := by
    intro j i
    have h := hCj j
    simp only [checkCycle, Bool.and_eq_true, List.all_eq_true] at h
    have hp := h.2 _ (List.getElem_mem (l := stepPairs (C j)) (n := i.val)
      (by rw [stepPairs_length, hClen j]; exact i.isLt))
    rw [stepPairs_getElem (C j) i.val (by rw [hClen j]; exact i.isLt)] at hp
    simp only [hClen j] at hp
    simpa [List.elem_eq_mem] using hp
  have hcardV : Fintype.card (Fin r → ZMod 2) = n := by
    simp [n, ZMod.card]
  let Sfin : Finset (Fin r → ZMod 2) := (S.map (ofMask r)).toFinset
  let t : Fin 3 → Fin (Fintype.card (Fin r → ZMod 2)) → (Fin r → ZMod 2) :=
    fun j i => ofMask r ((C j)[(Fin.cast hcardV i).val]'(by rw [hClen j]; exact (Fin.cast hcardV i).isLt))
  refine ⟨t, ?_, ?_⟩
  · intro j v
    have hmem := hCmem j (toMask v) (toMask_lt v)
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
    have hidx' : idx < n := by rw [← hClen j]; exact hidx
    refine ⟨Fin.cast hcardV.symm ⟨idx, hidx'⟩, ?_⟩
    change ofMask r ((C j)[idx]'hidx) = v
    rw [hget, ofMask_toMask]
  · let eFn : Fin 3 × Fin (Fintype.card (Fin r → ZMod 2)) → Sym2 (Fin r → ZMod 2) :=
      fun p => s(t p.1 p.2, t p.1 (finRotate (Fintype.card (Fin r → ZMod 2)) p.2))
    have hmemE : ∀ p, eFn p ∈ (cayley Sfin).edgeFinset := by
      rintro ⟨j, i⟩
      rw [mem_edgeFinset, mem_edgeSet]
      set k : Fin n := Fin.cast hcardV i
      have hkrot : (Fin.cast hcardV (finRotate (Fintype.card (Fin r → ZMod 2)) i)).val =
          (k.val + 1) % n := by
        rw [← finRotate_cast hcardV]
        exact finRotate_val_eq hn k
      set u := (C j)[k.val]'(by rw [hClen j]; exact k.isLt)
      set v := (C j)[(k.val + 1) % n]'(by rw [hClen j]; exact Nat.mod_lt _ hn)
      have huvS : u ^^^ v ∈ S := hCstep j k
      have huv0 : 0 < u ^^^ v := (hSbd _ huvS).1
      have hu_lt : u < n := hCbd j k
      have hv_lt : v < n := hCbd j ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩
      have hne : ofMask r u ≠ ofMask r v := by
        intro heq
        have hEq : u = v := by
          rw [← toMask_ofMask hu_lt, ← toMask_ofMask hv_lt, heq]
        rw [hEq] at huv0
        simp at huv0
      have hdiff : ofMask r v - ofMask r u ∈ Sfin := by
        rw [sub_eq_add_zmod2, add_comm, ← ofMask_xor]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem huvS)
      change (cayley Sfin).Adj (ofMask r u) (t j (finRotate (Fintype.card (Fin r → ZMod 2)) i))
      have htv : t j (finRotate (Fintype.card (Fin r → ZMod 2)) i) = ofMask r v := by
        dsimp only [t, v]
        congr 1
        exact list_getElem_idx (C j) hkrot _ _
      rw [htv]
      exact ⟨hne, Or.inl hdiff⟩
    have hndAll : ((stepPairs (C 0) ++ stepPairs (C 1) ++ stepPairs (C 2)).map (edgeKey n)).Nodup :=
      nodup_of_nodupNat _ hEdgeNd
    let keyList := (stepPairs (C 0) ++ stepPairs (C 1) ++ stepPairs (C 2)).map (edgeKey n)
    have hkeyLen : keyList.length = 3 * n := by
      simp [keyList, stepPairs_length, hClen]
      omega
    have hkeyBound : ∀ (j : Fin 3) (k : Fin n), j.val * n + k.val < keyList.length := by
      intro j k
      rw [hkeyLen]
      have hj : j.val ≤ 2 := by have := j.isLt; omega
      have hk := k.isLt
      nlinarith
    have hkeyAt : ∀ (j : Fin 3) (k : Fin n),
        keyList[j.val * n + k.val]'(hkeyBound j k) =
          edgeKey n ((C j)[k.val]'(by rw [hClen j]; exact k.isLt),
            (C j)[(k.val + 1) % n]'(by rw [hClen j]; exact Nat.mod_lt _ hn)) := by
      intro j k
      have hk := k.isLt
      simp only [keyList, List.getElem_map]
      congr 1
      fin_cases j
      · simp only [Fin.zero_eta, zero_mul, zero_add]
        rw [List.getElem_append_left (by simp [stepPairs_length, hClen]; omega),
            List.getElem_append_left (by rw [stepPairs_length, hClen]; exact hk)]
        simpa [hClen] using stepPairs_getElem (C 0) k.val (by rw [hClen]; exact hk)
      · simp only [Fin.mk_one, one_mul]
        rw [List.getElem_append_left (by simp [stepPairs_length, hClen, hk]),
            List.getElem_append_right (by rw [stepPairs_length, hClen]; omega)]
        have hidx : n + k.val - (stepPairs (C 0)).length = k.val := by
          rw [stepPairs_length, hClen]; omega
        rw [list_getElem_idx (stepPairs (C 1)) hidx _ (by rw [stepPairs_length, hClen]; exact hk)]
        simpa [hClen] using stepPairs_getElem (C 1) k.val (by rw [hClen]; exact hk)
      · simp only [Fin.reduceFinMk]
        rw [List.getElem_append_right (by simp [stepPairs_length, hClen]; omega)]
        have hidx : 2 * n + k.val - (stepPairs (C 0) ++ stepPairs (C 1)).length = k.val := by
          simp [stepPairs_length, hClen]; omega
        rw [list_getElem_idx (stepPairs (C 2)) hidx _ (by rw [stepPairs_length, hClen]; exact hk)]
        simpa [hClen] using stepPairs_getElem (C 2) k.val (by rw [hClen]; exact hk)
    have hinjE : Function.Injective eFn := by
      rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq
      set k₁ : Fin n := Fin.cast hcardV i₁
      set k₂ : Fin n := Fin.cast hcardV i₂
      have hrot₁ : (Fin.cast hcardV (finRotate (Fintype.card (Fin r → ZMod 2)) i₁)).val =
          (k₁.val + 1) % n := by rw [← finRotate_cast hcardV]; exact finRotate_val_eq hn k₁
      have hrot₂ : (Fin.cast hcardV (finRotate (Fintype.card (Fin r → ZMod 2)) i₂)).val =
          (k₂.val + 1) % n := by rw [← finRotate_cast hcardV]; exact finRotate_val_eq hn k₂
      set u₁ := (C j₁)[k₁.val]'(by rw [hClen j₁]; exact k₁.isLt)
      set v₁ := (C j₁)[(k₁.val + 1) % n]'(by rw [hClen j₁]; exact Nat.mod_lt _ hn)
      set u₂ := (C j₂)[k₂.val]'(by rw [hClen j₂]; exact k₂.isLt)
      set v₂ := (C j₂)[(k₂.val + 1) % n]'(by rw [hClen j₂]; exact Nat.mod_lt _ hn)
      have heq' : s(ofMask r u₁, ofMask r v₁) = s(ofMask r u₂, ofMask r v₂) := by
        convert heq using 2 <;> dsimp only [t, u₁, v₁, u₂, v₂]
        · exact congrArg (ofMask r) (list_getElem_idx (C j₁) hrot₁.symm _ _)
        · exact congrArg (ofMask r) (list_getElem_idx (C j₂) hrot₂.symm _ _)
      have hkeyEq : edgeKey n (u₁, v₁) = edgeKey n (u₂, v₂) := by
        rw [Sym2.eq_iff] at heq'
        have hu1 : u₁ < n := hCbd j₁ k₁
        have hv1 : v₁ < n := hCbd j₁ ⟨(k₁.val + 1) % n, Nat.mod_lt _ hn⟩
        have hu2 : u₂ < n := hCbd j₂ k₂
        have hv2 : v₂ < n := hCbd j₂ ⟨(k₂.val + 1) % n, Nat.mod_lt _ hn⟩
        rcases heq' with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have h1 : u₁ = u₂ := by rw [← toMask_ofMask hu1, ← toMask_ofMask hu2, ha]
          have h2 : v₁ = v₂ := by rw [← toMask_ofMask hv1, ← toMask_ofMask hv2, hb]
          rw [h1, h2]
        · have h1 : u₁ = v₂ := by rw [← toMask_ofMask hu1, ← toMask_ofMask hv2, ha]
          have h2 : v₁ = u₂ := by rw [← toMask_ofMask hv1, ← toMask_ofMask hu2, hb]
          simp [edgeKey, h1, h2, min_comm, max_comm]
      have hidxEq : j₁.val * n + k₁.val = j₂.val * n + k₂.val := by
        have hgetEq :
            keyList[j₁.val * n + k₁.val]'(hkeyBound j₁ k₁) =
            keyList[j₂.val * n + k₂.val]'(hkeyBound j₂ k₂) := by
          rw [hkeyAt j₁ k₁, hkeyAt j₂ k₂]
          exact hkeyEq
        exact (List.Nodup.getElem_inj_iff hndAll).mp hgetEq
      have hj : j₁ = j₂ := Fin.ext (by have := k₁.isLt; have := k₂.isLt; nlinarith)
      have hk : k₁ = k₂ := Fin.ext (by rw [hj] at hidxEq; omega)
      have hi : i₁ = i₂ := Fin.ext (by simpa [k₁, k₂] using congrArg Fin.val hk)
      exact Prod.ext hj hi
    have hSfin_zero : (0 : Fin r → ZMod 2) ∉ Sfin := by
      intro h0
      obtain ⟨s, hs, hs0⟩ := List.mem_map.mp (List.mem_toFinset.mp h0)
      have hsbd := hSbd s hs
      have hto := toMask_ofMask hsbd.2
      rw [hs0] at hto
      have hzero : toMask (0 : Fin r → ZMod 2) = 0 := by simp [toMask]
      omega
    have hSfin_card : Sfin.card = 6 := by
      have hndS : S.Nodup := nodup_of_nodupNat S hSnd
      have hndMap : (S.map (ofMask r)).Nodup := by
        refine List.Nodup.map_on ?_ hndS
        intro a ha b hb hab
        rw [← toMask_ofMask (hSbd a ha).2, ← toMask_ofMask (hSbd b hb).2, hab]
      rw [List.toFinset_card_of_nodup hndMap, List.length_map, hSlen]
    have hreg : ∀ x : Fin r → ZMod 2, (cayley Sfin).degree x = 6 := by
      intro x
      rw [← card_neighborFinset_eq_degree]
      have hnb : (cayley Sfin).neighborFinset x = Sfin.image (fun s => x + s) := by
        ext y
        simp only [mem_neighborFinset, mem_image]
        constructor
        · intro hadj
          rcases hadj.2 with h | h
          · refine ⟨y - x, h, by abel⟩
          · refine ⟨x - y, h, ?_⟩
            rw [sub_eq_add_zmod2, ← add_assoc, ← sub_eq_add_zmod2 x x, sub_self, zero_add]
        · rintro ⟨s, hs, rfl⟩
          refine ⟨fun h => ?_, Or.inl (by simpa using hs)⟩
          have hs0 : s = 0 := by simpa using h.symm
          exact hSfin_zero (hs0 ▸ hs)
      rw [hnb, card_image_of_injective _ (add_right_injective x), hSfin_card]
    have hEcard : (cayley Sfin).edgeFinset.card = 3 * n := by
      have h := (cayley Sfin).sum_degrees_eq_twice_card_edges
      simp only [hreg, sum_const, card_univ, smul_eq_mul, hcardV] at h
      omega
    have hsub : univ.image eFn ⊆ (cayley Sfin).edgeFinset := by
      intro e he
      obtain ⟨p, _, rfl⟩ := mem_image.mp he
      exact hmemE p
    have hcard_eq : (univ.image eFn).card = (cayley Sfin).edgeFinset.card := by
      rw [card_image_of_injective _ hinjE, card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, hcardV, hEcard]
    have heqSet : univ.image eFn = (cayley Sfin).edgeFinset :=
      eq_of_subset_of_card_le hsub hcard_eq.ge
    intro e he
    rw [← heqSet] at he
    obtain ⟨⟨j, i⟩, _, rfl⟩ := mem_image.mp he
    exact ⟨j, i, rfl⟩

/-! ### Part 6: Coordinate Permutations and Orbit Reduction for r = 3, 4, 5, 6 -/

private def permAddEquiv {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    (Fin r → ZMod 2) ≃+ (Fin r → ZMod 2) where
  toFun v := v ∘ σ
  invFun v := v ∘ σ.symm
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  map_add' _ _ := rfl

private noncomputable def permOfList {r : ℕ} (l : List (Fin r)) (hlen : l.length = r) (hnd : l.Nodup) :
    Equiv.Perm (Fin r) :=
  Equiv.ofBijective (fun i => l.get (i.cast hlen.symm))
    ((Finite.injective_iff_bijective).mp fun i j hij => by
      have h := (List.Nodup.get_inj_iff hnd).mp hij
      exact Fin.ext (by simpa using congrArg Fin.val h))

private lemma ofMask_permMask {r : ℕ} (l : List (Fin r)) (hlen : l.length = r) (hnd : l.Nodup)
    (m : ℕ) :
    permAddEquiv (permOfList l hlen hnd) (ofMask r m) = ofMask r (permMask l m) := by
  have hpm : permMask l m =
      toMask (permAddEquiv (permOfList l hlen hnd) (ofMask r m)) := by
    have hfold : ∀ (ks : List (Fin r)) (init : ℕ),
        ks.foldl (fun acc i => if m.testBit (l.getD i.val i).val then acc + 2 ^ i.val else acc) init =
        init + (ks.map fun i => if m.testBit (l.getD i.val i).val then 2 ^ i.val else 0).sum := by
      intro ks
      induction ks with
      | nil => intro init; simp
      | cons a rest ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih]
        split_ifs <;> omega
    rw [permMask, hfold, zero_add]
    unfold toMask
    have hlist : (List.finRange r).map (fun i => if m.testBit (l.getD i.val i).val then 2 ^ i.val else 0) =
        (List.finRange r).map (fun i => ((permAddEquiv (permOfList l hlen hnd) (ofMask r m)) i).val * 2 ^ i.val) := by
      apply List.map_congr_left
      intro i _
      have hgetD : l.getD i.val i = l.get (i.cast hlen.symm) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact i.isLt)]
      simp only [permAddEquiv, permOfList, Equiv.coe_fn_mk, Function.comp_apply, ofMask,
        AddEquiv.coe_mk, Equiv.ofBijective_apply, hgetD]
      cases m.testBit (l.get (i.cast hlen.symm)).val <;> simp [ZMod.val_one]
    rw [hlist]
    have hsum_fin : ∀ f : Fin r → ℕ, ((List.finRange r).map f).sum = ∑ i : Fin r, f i := by
      intro f
      rw [← List.sum_toFinset _ (List.nodup_finRange r)]
      have hfin : (List.finRange r).toFinset = univ := by ext i; simp
      rw [hfin]
    exact hsum_fin _
  rw [hpm, ofMask_toMask]

private lemma image_basis_perm {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    (univ.image fun i : Fin r => Pi.single i (1 : ZMod 2)).image (permAddEquiv σ) =
      univ.image fun i : Fin r => Pi.single i (1 : ZMod 2) := by
  ext v
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    refine ⟨σ.symm i, ?_⟩
    ext j
    by_cases h : σ j = i
    · subst h; simp [permAddEquiv]
    · have h' : j ≠ σ.symm i := fun hc => h (by rw [hc, Equiv.apply_symm_apply])
      simp [permAddEquiv, h, h']
  · rintro ⟨i, rfl⟩
    refine ⟨Pi.single (σ i) 1, ⟨σ i, rfl⟩, ?_⟩
    ext j
    simp only [permAddEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, Function.comp_apply,
      Pi.single_apply, σ.injective.eq_iff]

private lemma basis_set_card {r : ℕ} :
    (univ.image fun i : Fin r => Pi.single i (1 : ZMod 2)).card = r := by
  rw [card_image_of_injective _ (fun i j h => by
    by_contra hne
    have := congrFun h i
    simp [hne] at this), card_univ, Fintype.card_fin]

private lemma insert_map_toFinset {α β : Type} [DecidableEq β] (f : α → β) (l : List α) (a : α) :
    insert (f a) (l.map f).toFinset = ((l ++ [a]).map f).toFinset := by
  ext x; simp

private lemma insert2_map_toFinset {α β : Type} [DecidableEq β] (f : α → β) (l : List α) (a b : α) :
    insert (f a) (insert (f b) (l.map f).toFinset) = ((l ++ [a, b]).map f).toFinset := by
  ext x; simp

private lemma basis_eq_toFinset_r4 :
    (univ.image fun i : Fin 4 => Pi.single i (1 : ZMod 2)) =
      ([1, 2, 4, 8].map (ofMask 4)).toFinset := by
  ext v
  simp only [mem_image, mem_univ, true_and, List.mem_toFinset, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨1, Or.inl rfl, ofMask_single 4 0⟩
    · exact ⟨2, Or.inr (Or.inl rfl), ofMask_single 4 1⟩
    · exact ⟨4, Or.inr (Or.inr (Or.inl rfl)), ofMask_single 4 2⟩
    · exact ⟨8, Or.inr (Or.inr (Or.inr rfl)), ofMask_single 4 3⟩
  · rintro ⟨m, rfl | rfl | rfl | rfl, rfl⟩
    · exact ⟨0, (ofMask_single 4 0).symm⟩
    · exact ⟨1, (ofMask_single 4 1).symm⟩
    · exact ⟨2, (ofMask_single 4 2).symm⟩
    · exact ⟨3, (ofMask_single 4 3).symm⟩

private lemma basis_eq_toFinset_r5 :
    (univ.image fun i : Fin 5 => Pi.single i (1 : ZMod 2)) =
      ([1, 2, 4, 8, 16].map (ofMask 5)).toFinset := by
  ext v
  simp only [mem_image, mem_univ, true_and, List.mem_toFinset, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨1, Or.inl rfl, ofMask_single 5 0⟩
    · exact ⟨2, Or.inr (Or.inl rfl), ofMask_single 5 1⟩
    · exact ⟨4, Or.inr (Or.inr (Or.inl rfl)), ofMask_single 5 2⟩
    · exact ⟨8, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ofMask_single 5 3⟩
    · exact ⟨16, Or.inr (Or.inr (Or.inr (Or.inr rfl))), ofMask_single 5 4⟩
  · rintro ⟨m, rfl | rfl | rfl | rfl | rfl, rfl⟩
    · exact ⟨0, (ofMask_single 5 0).symm⟩
    · exact ⟨1, (ofMask_single 5 1).symm⟩
    · exact ⟨2, (ofMask_single 5 2).symm⟩
    · exact ⟨3, (ofMask_single 5 3).symm⟩
    · exact ⟨4, (ofMask_single 5 4).symm⟩

private lemma basis_eq_toFinset_r6 :
    (univ.image fun i : Fin 6 => Pi.single i (1 : ZMod 2)) =
      ([1, 2, 4, 8, 16, 32].map (ofMask 6)).toFinset := by
  ext v
  simp only [mem_image, mem_univ, true_and, List.mem_toFinset, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨1, Or.inl rfl, ofMask_single 6 0⟩
    · exact ⟨2, Or.inr (Or.inl rfl), ofMask_single 6 1⟩
    · exact ⟨4, Or.inr (Or.inr (Or.inl rfl)), ofMask_single 6 2⟩
    · exact ⟨8, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ofMask_single 6 3⟩
    · exact ⟨16, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ofMask_single 6 4⟩
    · exact ⟨32, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), ofMask_single 6 5⟩
  · rintro ⟨m, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
    · exact ⟨0, (ofMask_single 6 0).symm⟩
    · exact ⟨1, (ofMask_single 6 1).symm⟩
    · exact ⟨2, (ofMask_single 6 2).symm⟩
    · exact ⟨3, (ofMask_single 6 3).symm⟩
    · exact ⟨4, (ofMask_single 6 4).symm⟩
    · exact ⟨5, (ofMask_single 6 5).symm⟩

private lemma hasWitness_r6 (S : Finset (Fin 6 → ZMod 2))
    (hcard : S.card = 6) (hbas : ∀ i : Fin 6, Pi.single i (1 : ZMod 2) ∈ S) :
    HasWitness S := by
  let B : Finset (Fin 6 → ZMod 2) := univ.image fun i : Fin 6 => Pi.single i (1 : ZMod 2)
  have hBcard : B.card = 6 := basis_set_card
  have hB : B = ([1, 2, 4, 8, 16, 32].map (ofMask 6)).toFinset := basis_eq_toFinset_r6
  have hsub : B ⊆ S := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact hbas i
  have heq : S = B := (eq_of_subset_of_card_le hsub (by rw [hcard, hBcard])).symm
  rw [heq, hB]
  exact hasWitness_of_checkDecomp 6 _ w_r6_q6 w_r6_q6_ok

private lemma hasWitness_r5 (S : Finset (Fin 5 → ZMod 2))
    (h0 : 0 ∉ S) (hcard : S.card = 6) (hbas : ∀ i : Fin 5, Pi.single i (1 : ZMod 2) ∈ S) :
    HasWitness S := by
  let B : Finset (Fin 5 → ZMod 2) := univ.image fun i : Fin 5 => Pi.single i (1 : ZMod 2)
  have hBcard : B.card = 5 := basis_set_card
  have hB : B = ([1, 2, 4, 8, 16].map (ofMask 5)).toFinset := basis_eq_toFinset_r5
  have hsub : B ⊆ S := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact hbas i
  have hdiff_card : (S \ B).card = 1 := by
    rw [card_sdiff, inter_eq_left.mpr hsub, hcard, hBcard]
  obtain ⟨v, hv⟩ := card_eq_one.mp hdiff_card
  have hSv : S = insert v B := by
    have := sdiff_union_of_subset hsub
    rw [hv, singleton_union] at this
    exact this.symm
  have hvS : v ∈ S := by rw [hSv]; exact mem_insert_self v B
  have hvB : v ∉ B := by
    intro h
    have hv' : v ∈ S \ B := by rw [hv]; exact mem_singleton_self v
    exact (mem_sdiff.mp hv').2 h
  let m : Fin 32 := ⟨toMask v, toMask_lt v⟩
  have hm_not : m.val ∉ ([0, 1, 2, 4, 8, 16] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h | h | h | h)
    · apply h0
      have hv0 : v = 0 := by rw [← ofMask_toMask v]; change ofMask 5 m.val = 0; rw [h]; ext i; simp [ofMask]
      rwa [← hv0]
    · apply hvB; rw [hB, ← ofMask_toMask v]; change ofMask 5 m.val ∈ _; rw [h]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem (by decide))
    · apply hvB; rw [hB, ← ofMask_toMask v]; change ofMask 5 m.val ∈ _; rw [h]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem (by decide))
    · apply hvB; rw [hB, ← ofMask_toMask v]; change ofMask 5 m.val ∈ _; rw [h]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem (by decide))
    · apply hvB; rw [hB, ← ofMask_toMask v]; change ofMask 5 m.val ∈ _; rw [h]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem (by decide))
    · apply hvB; rw [hB, ← ofMask_toMask v]; change ofMask 5 m.val ∈ _; rw [h]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem (by decide))
  obtain ⟨hlen, hnd, horb⟩ := sort5_ok m
  let σ := permOfList (sort5 m) hlen hnd
  have hBperm : B.image (permAddEquiv σ) = B := image_basis_perm σ
  apply hasWitness_of_addEquiv (permAddEquiv σ) S
  have himg : S.image (permAddEquiv σ) = insert (ofMask 5 (permMask (sort5 m) m.val)) B := by
    rw [hSv, image_insert, hBperm]
    congr 1
    rw [← ofMask_toMask v]
    exact ofMask_permMask (sort5 m) hlen hnd m.val
  rw [himg, hB, insert_map_toFinset]
  have hmem := horb hm_not
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h <;> rw [h]
  · exact hasWitness_of_checkDecomp 5 [1, 2, 4, 8, 16, 3] w_r5_w2 w_r5_w2_ok
  · exact hasWitness_of_checkDecomp 5 [1, 2, 4, 8, 16, 7] w_r5_w3 w_r5_w3_ok
  · exact hasWitness_of_checkDecomp 5 [1, 2, 4, 8, 16, 15] w_r5_w4 w_r5_w4_ok
  · exact hasWitness_of_checkDecomp 5 [1, 2, 4, 8, 16, 31] w_r5_w5 w_r5_w5_ok

private lemma hasWitness_r4 (S : Finset (Fin 4 → ZMod 2))
    (h0 : 0 ∉ S) (hcard : S.card = 6) (hbas : ∀ i : Fin 4, Pi.single i (1 : ZMod 2) ∈ S) :
    HasWitness S := by
  let B : Finset (Fin 4 → ZMod 2) := univ.image fun i : Fin 4 => Pi.single i (1 : ZMod 2)
  have hBcard : B.card = 4 := basis_set_card
  have hB : B = ([1, 2, 4, 8].map (ofMask 4)).toFinset := basis_eq_toFinset_r4
  have hsub : B ⊆ S := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv
    exact hbas i
  have hdiff_card : (S \ B).card = 2 := by
    rw [card_sdiff, inter_eq_left.mpr hsub, hcard, hBcard]
  obtain ⟨u, v, huv, huvEq⟩ := card_eq_two.mp hdiff_card
  have hSuv : S = insert u (insert v B) := by
    have := sdiff_union_of_subset hsub
    rw [huvEq] at this
    simpa [insert_union] using this.symm
  have huS : u ∈ S := by rw [hSuv]; simp
  have hvS : v ∈ S := by rw [hSuv]; simp
  have huB : u ∉ B := by
    intro h
    have h' : u ∈ S \ B := by rw [huvEq]; simp
    exact (mem_sdiff.mp h').2 h
  have hvB : v ∉ B := by
    intro h
    have h' : v ∈ S \ B := by rw [huvEq]; simp
    exact (mem_sdiff.mp h').2 h
  let mu : Fin 16 := ⟨toMask u, toMask_lt u⟩
  let mv : Fin 16 := ⟨toMask v, toMask_lt v⟩
  have hmuv : mu ≠ mv := by
    intro h
    apply huv
    rw [← ofMask_toMask u, ← ofMask_toMask v]
    exact congrArg (ofMask 4) (congrArg Fin.val h)
  have hnotB : ∀ (w : Fin 4 → ZMod 2), w ∈ S → w ∉ B →
      toMask w ∉ ([0, 1, 2, 4, 8] : List ℕ) := by
    intro w hwS hwB
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h | h | h)
    · apply h0
      have hw0 : w = 0 := by rw [← ofMask_toMask w, h]; ext i; simp [ofMask]
      rwa [← hw0]
    · apply hwB; rw [hB, ← ofMask_toMask w, h]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem (by decide))
    · apply hwB; rw [hB, ← ofMask_toMask w, h]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem (by decide))
    · apply hwB; rw [hB, ← ofMask_toMask w, h]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem (by decide))
    · apply hwB; rw [hB, ← ofMask_toMask w, h]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem (by decide))
  obtain ⟨hlen, hnd, horb⟩ := sort4_ok mu mv
  let σ := permOfList (sort4 mu mv) hlen hnd
  have hBperm : B.image (permAddEquiv σ) = B := image_basis_perm σ
  apply hasWitness_of_addEquiv (permAddEquiv σ) S
  set x := permMask (sort4 mu mv) mu.val
  set y := permMask (sort4 mu mv) mv.val
  have himg : S.image (permAddEquiv σ) =
      insert (ofMask 4 (min x y)) (insert (ofMask 4 (max x y)) B) := by
    rw [hSuv, image_insert, image_insert, hBperm]
    have hx : permAddEquiv σ u = ofMask 4 x := by
      rw [← ofMask_toMask u]; exact ofMask_permMask (sort4 mu mv) hlen hnd mu.val
    have hy : permAddEquiv σ v = ofMask 4 y := by
      rw [← ofMask_toMask v]; exact ofMask_permMask (sort4 mu mv) hlen hnd mv.val
    rw [hx, hy]
    rcases le_total x y with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hle, max_eq_left hle, insert_comm]
  rw [himg, hB, insert2_map_toFinset]
  have hmem := horb hmuv (hnotB u huS huB) (hnotB v hvS hvB)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h1, h2]
  · exact hasWitness_of_checkDecomp 4 [1, 2, 4, 8, 3, 5] w_r4_c2 w_r4_c2_ok
  · exact hasWitness_of_checkDecomp 4 [1, 2, 4, 8, 3, 7] w_r4_c4 w_r4_c4_ok
  · exact hasWitness_of_checkDecomp 4 [1, 2, 4, 8, 3, 12] w_r4_c1 w_r4_c1_ok
  · exact hasWitness_of_checkDecomp 4 [1, 2, 4, 8, 3, 13] w_r4_c3 w_r4_c3_ok
  · exact hasWitness_of_checkDecomp 4 [1, 2, 4, 8, 3, 15] w_r4_c5 w_r4_c5_ok
  · exact hasWitness_of_checkDecomp 4 [1, 2, 4, 8, 7, 11] w_r4_c6 w_r4_c6_ok
  · exact hasWitness_of_checkDecomp 4 [1, 2, 4, 8, 7, 15] w_r4_c7 w_r4_c7_ok

private lemma hasWitness_r3 (S : Finset (Fin 3 → ZMod 2))
    (h0 : 0 ∉ S) (hcard : S.card = 6) (hbas : ∀ i : Fin 3, Pi.single i (1 : ZMod 2) ∈ S) :
    HasWitness S := by
  let NZ : Finset (Fin 3 → ZMod 2) := univ.erase 0
  have hsubNZ : S ⊆ NZ := fun v hv => mem_erase.mpr ⟨fun hv0 => h0 (hv0 ▸ hv), mem_univ v⟩
  have hNZcard : NZ.card = 7 := by
    rw [card_erase_of_mem (mem_univ 0), card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    decide
  have hdiff : (NZ \ S).card = 1 := by
    rw [card_sdiff, inter_eq_left.mpr hsubNZ, hNZcard, hcard]
  obtain ⟨w, hw⟩ := card_eq_one.mp hdiff
  have hSw : S = NZ.erase w := by
    ext v
    simp only [mem_erase]
    constructor
    · intro hv
      refine ⟨?_, hsubNZ hv⟩
      intro hvw
      rw [hvw] at hv
      have : w ∈ NZ \ S := by rw [hw]; exact mem_singleton_self w
      exact (mem_sdiff.mp this).2 hv
    · rintro ⟨hvw, hvNZ⟩
      by_contra hvS
      have : v ∈ NZ \ S := mem_sdiff.mpr ⟨hvNZ, hvS⟩
      rw [hw, mem_singleton] at this
      exact hvw this
  have hwNZ : w ∈ NZ := by
    have : w ∈ NZ \ S := by rw [hw]; exact mem_singleton_self w
    exact (mem_sdiff.mp this).1
  have hwS : w ∉ S := by
    have : w ∈ NZ \ S := by rw [hw]; exact mem_singleton_self w
    exact (mem_sdiff.mp this).2
  have hw_cases : toMask w = 3 ∨ toMask w = 5 ∨ toMask w = 6 ∨ toMask w = 7 := by
    have hlt := toMask_lt w
    have hne0 : toMask w ≠ 0 := by
      intro h
      apply (mem_erase.mp hwNZ).1
      rw [← ofMask_toMask w, h]; ext i; simp [ofMask]
    have hne1 : toMask w ≠ 1 := by
      intro h; apply hwS
      have h1 : ofMask 3 1 = Pi.single (0 : Fin 3) (1 : ZMod 2) := ofMask_single 3 0
      rw [← ofMask_toMask w, h, h1]; exact hbas 0
    have hne2 : toMask w ≠ 2 := by
      intro h; apply hwS
      have h2 : ofMask 3 2 = Pi.single (1 : Fin 3) (1 : ZMod 2) := ofMask_single 3 1
      rw [← ofMask_toMask w, h, h2]; exact hbas 1
    have hne4 : toMask w ≠ 4 := by
      intro h; apply hwS
      have h4 : ofMask 3 4 = Pi.single (2 : Fin 3) (1 : ZMod 2) := ofMask_single 3 2
      rw [← ofMask_toMask w, h, h4]; exact hbas 2
    omega
  have hNZ_perm : ∀ σ : Equiv.Perm (Fin 3),
      (NZ.erase w).image (permAddEquiv σ) = NZ.erase (permAddEquiv σ w) := by
    intro σ
    ext v
    simp only [mem_image, mem_erase, NZ, mem_univ, and_true]
    constructor
    · rintro ⟨u, ⟨huw, hu0⟩, rfl⟩
      exact ⟨fun h => huw ((permAddEquiv σ).injective h),
        fun h => hu0 ((permAddEquiv σ).injective (by simpa using h))⟩
    · rintro ⟨hvw, hv0⟩
      refine ⟨(permAddEquiv σ).symm v, ⟨fun h => hvw (by simpa using congrArg (permAddEquiv σ) h),
        fun h => hv0 (by simpa using congrArg (permAddEquiv σ) h)⟩, by simp⟩
  have hEraseEq : ∀ (m : ℕ) (L : List ℕ), m < 2 ^ 3 →
      (∀ k < 8, (k ≠ m ∧ k ≠ 0) ↔ k ∈ L) → (∀ k ∈ L, k < 2 ^ 3) →
      NZ.erase (ofMask 3 m) = (L.map (ofMask 3)).toFinset := by
    intro m L hm hiff hLlt
    ext v
    simp only [NZ, mem_erase, mem_univ, and_true, List.mem_toFinset, List.mem_map]
    have hvlt : toMask v < 2 ^ 3 := toMask_lt v
    have hne_m : v ≠ ofMask 3 m ↔ toMask v ≠ m := by
      constructor
      · intro h hc; exact h (by rw [← ofMask_toMask v, hc])
      · intro h hc; exact h (by rw [hc, toMask_ofMask hm])
    have hne_0 : v ≠ 0 ↔ toMask v ≠ 0 := by
      have h0m : ofMask 3 0 = 0 := by ext i; simp [ofMask]
      rw [← h0m]
      constructor
      · intro h hc; exact h (by rw [← ofMask_toMask v, hc])
      · intro h hc; exact h (by rw [hc, toMask_ofMask (by decide : 0 < 2 ^ 3)])
    rw [hne_m, hne_0, hiff (toMask v) hvlt]
    constructor
    · intro hvL
      exact ⟨toMask v, hvL, ofMask_toMask v⟩
    · rintro ⟨a, haL, rfl⟩
      rw [toMask_ofMask (hLlt a haL)]
      exact haL
  have hEq3 : NZ.erase (ofMask 3 3) = ([1, 2, 4, 5, 6, 7].map (ofMask 3)).toFinset :=
    hEraseEq 3 [1, 2, 4, 5, 6, 7] (by decide) (by intro k hk; interval_cases k <;> simp) (by simp)
  have hEq7 : NZ.erase (ofMask 3 7) = ([1, 2, 4, 3, 5, 6].map (ofMask 3)).toFinset :=
    hEraseEq 7 [1, 2, 4, 3, 5, 6] (by decide) (by intro k hk; interval_cases k <;> simp) (by simp)
  rcases hw_cases with hw3 | hw5 | hw6 | hw7
  · rw [hSw, ← ofMask_toMask w, hw3, hEq3]
    exact hasWitness_of_checkDecomp 3 _ w_r3_miss3 w_r3_miss3_ok
  · apply hasWitness_of_addEquiv (permAddEquiv (Equiv.swap (1 : Fin 3) 2)) S
    rw [hSw, hNZ_perm]
    have hsw : permAddEquiv (Equiv.swap (1 : Fin 3) 2) w = ofMask 3 3 := by
      rw [← ofMask_toMask w, hw5]
      ext i; fin_cases i <;> simp [permAddEquiv, Equiv.swap_apply_def, ofMask] <;> decide
    rw [hsw, hEq3]
    exact hasWitness_of_checkDecomp 3 _ w_r3_miss3 w_r3_miss3_ok
  · apply hasWitness_of_addEquiv (permAddEquiv (Equiv.swap (0 : Fin 3) 2)) S
    rw [hSw, hNZ_perm]
    have hsw : permAddEquiv (Equiv.swap (0 : Fin 3) 2) w = ofMask 3 3 := by
      rw [← ofMask_toMask w, hw6]
      ext i; fin_cases i <;> simp [permAddEquiv, Equiv.swap_apply_def, ofMask] <;> decide
    rw [hsw, hEq3]
    exact hasWitness_of_checkDecomp 3 _ w_r3_miss3 w_r3_miss3_ok
  · rw [hSw, ← ofMask_toMask w, hw7, hEq7]
    exact hasWitness_of_checkDecomp 3 _ w_r3_miss7 w_r3_miss7_ok

private def zmodCast {a b : ℕ} (h : a = b) : ZMod a ≃+ ZMod b := by
  subst h
  exact AddEquiv.refl _

private lemma hasWitness_std (r : ℕ) (hr3 : 3 ≤ r) (hr6 : r ≤ 6)
    (S : Finset (Fin r → ZMod 2)) (h0 : 0 ∉ S) (hcard : S.card = 6)
    (hbas : ∀ i : Fin r, Pi.single i (1 : ZMod 2) ∈ S) :
    HasWitness S := by
  interval_cases r
  · exact hasWitness_r3 S h0 hcard hbas
  · exact hasWitness_r4 S h0 hcard hbas
  · exact hasWitness_r5 S h0 hcard hbas
  · exact hasWitness_r6 S hcard hbas

private lemma hasWitness_binary (r : ℕ) (d : Fin r → ℕ) [∀ i, NeZero (d i)]
    (hd2 : ∀ i, d i = 2) (hr3 : 3 ≤ r) (hr6 : r ≤ 6)
    (S : Finset (∀ i, ZMod (d i))) (h0 : 0 ∉ S) (hcard : S.card = 6)
    (hconn : (cayley S).Connected) :
    HasWitness S := by
  let e₀ : (∀ i : Fin r, ZMod (d i)) ≃+ (Fin r → ZMod 2) :=
    AddEquiv.piCongrRight fun i => zmodCast (hd2 i)
  apply hasWitness_of_addEquiv e₀ S
  set S₁ := S.image e₀
  have h0₁ : (0 : Fin r → ZMod 2) ∉ S₁ := by
    intro h
    obtain ⟨x, hxS, hx0⟩ := mem_image.mp h
    have hx : x = 0 := e₀.injective (by simpa using hx0)
    exact h0 (hx ▸ hxS)
  have hcard₁ : S₁.card = 6 := by
    rw [card_image_of_injective _ e₀.injective, hcard]
  have hconn₁ : (cayley S₁).Connected := connected_image_addEquiv e₀ S hconn
  obtain ⟨φ, hbas⟩ := exists_basis_in_S S₁ hconn₁
  apply hasWitness_of_addEquiv φ S₁
  set S₂ := S₁.image φ
  have h0₂ : (0 : Fin r → ZMod 2) ∉ S₂ := by
    intro h
    obtain ⟨x, hxS, hx0⟩ := mem_image.mp h
    have hx : x = 0 := φ.injective (by simpa using hx0)
    exact h0₁ (hx ▸ hxS)
  have hcard₂ : S₂.card = 6 := by
    rw [card_image_of_injective _ φ.injective, hcard₁]
  exact hasWitness_std r hr3 hr6 S₂ h0₂ hcard₂ hbas

private lemma h3_proof : OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1_H1_R1.H3 := by
  intro r d _ _ hn S h0 _ hcard hconn _ hd2 hr3 hr6
  obtain ⟨t₀, hsurj, hcov⟩ := hasWitness_binary r d hd2 hr3 hr6 S h0 hcard hconn
  exact sieve_ne_zero_of_witness (cayley S).edgeFinset (Fintype.card (∀ i, ZMod (d i)))
    (by omega) t₀ hsurj hcov

end ClassicalProofs

end OMA.Proof_alspach_H3

theorem OMA.solution : OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1_H1_R1.H3 :=
  OMA.Proof_alspach_H3.h3_proof
