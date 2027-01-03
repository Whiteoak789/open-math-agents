import OMAReductions.R_opg_switching_reconstruction_conjecture_R1_H1_R1_H2_R1
import Mathlib

-- Step opg-switching-reconstruction-conjecture.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction opg-switching-reconstruction-conjecture.R1.H1.R1.H2.R1
-- Credit: @PythonProgrammer77

namespace SwitchH1Decide

def circ7Adj (bits : Fin 8) (i j : Fin 7) : Bool :=
  if i == j then false else
  let d := min ((j.val + 7 - i.val) % 7) ((i.val + 7 - j.val) % 7)
  (bits.val >>> (d - 1)) % 2 == 1

def c5Adj (i j : Fin 5) : Bool :=
  let d := min ((j.val + 5 - i.val) % 5) ((i.val + 5 - j.val) % 5)
  d == 1

def inMask7 (mask : Fin 128) (i : Fin 7) : Bool := (mask.val >>> i.val) % 2 == 1
def inMask5 (mask : Fin 32) (i : Fin 5) : Bool := (mask.val >>> i.val) % 2 == 1

def checkCirc7NoSplit : Bool :=
  (List.finRange 8).all fun bits =>
    if bits == 0 || bits == 7 then true else
    (List.finRange 128).all fun mask =>
      let cnt := (List.finRange 7).countP (inMask7 mask)
      if cnt < 2 || cnt > 5 then true else
      (List.finRange 7).any fun u =>
        !inMask7 mask u &&
        ((List.finRange 7).any fun w => inMask7 mask w && circ7Adj bits u w) &&
        ((List.finRange 7).any fun w => inMask7 mask w && !circ7Adj bits u w)

lemma checkCirc7NoSplit_eq_true : checkCirc7NoSplit = true := by decide

lemma circ7_no_homogeneous_split_mask :
    ∀ bits : Fin 8, bits ≠ 0 ∧ bits ≠ 7 → ∀ mask : Fin 128,
      2 ≤ (List.finRange 7).countP (inMask7 mask) →
      (List.finRange 7).countP (inMask7 mask) ≤ 5 →
      ¬ (∀ u : Fin 7, inMask7 mask u = false →
          (∀ w : Fin 7, inMask7 mask w = true → circ7Adj bits u w = true) ∨
          (∀ w : Fin 7, inMask7 mask w = true → circ7Adj bits u w = false)) := by
  intro bits ⟨hb0, hb7⟩ mask hlo hhi hall
  have h1 := List.all_eq_true.mp checkCirc7NoSplit_eq_true bits (List.mem_finRange bits)
  have hb : (bits == 0 || bits == 7) = false := by
    simp [hb0, hb7]
  rw [if_neg (by rw [hb]; decide)] at h1
  have h2 := List.all_eq_true.mp h1 mask (List.mem_finRange mask)
  have hc : ((List.finRange 7).countP (inMask7 mask) < 2 || (List.finRange 7).countP (inMask7 mask) > 5) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  rw [if_neg (by rw [hc]; decide)] at h2
  rcases List.any_eq_true.mp h2 with ⟨u, _, hu⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hu
  rcases hu with ⟨⟨huF, hT⟩, hF⟩
  rcases List.any_eq_true.mp hT with ⟨w1, _, hw1⟩
  rcases List.any_eq_true.mp hF with ⟨w2, _, hw2⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw1 hw2
  rcases hall u huF with hAllT | hAllF
  · have := hAllT w2 hw2.1; rw [hw2.2] at this; exact Bool.noConfusion this
  · have := hAllF w1 hw1.1; rw [hw1.2] at this; exact Bool.noConfusion this

lemma c5_no_homogeneous_split_mask :
    ∀ mask : Fin 32,
      2 ≤ (List.finRange 5).countP (inMask5 mask) →
      (List.finRange 5).countP (inMask5 mask) ≤ 4 →
      ¬ (∀ u : Fin 5, inMask5 mask u = false →
          (∀ w : Fin 5, inMask5 mask w = true → c5Adj u w = true) ∨
          (∀ w : Fin 5, inMask5 mask w = true → c5Adj u w = false)) := by
  decide

lemma circ7_sub6_not_homogeneous :
    ∀ bits : Fin 8, bits ≠ 0 ∧ bits ≠ 7 → ∀ w : Fin 7,
      (∃ u1 u2 : Fin 7, u1 ≠ w ∧ u2 ≠ w ∧ u1 ≠ u2 ∧ circ7Adj bits u1 u2 = true) ∧
      (∃ u1 u2 : Fin 7, u1 ≠ w ∧ u2 ≠ w ∧ u1 ≠ u2 ∧ circ7Adj bits u1 u2 = false) := by
  decide

lemma c5_sub4_not_homogeneous :
    ∀ w : Fin 5,
      (∃ u1 u2 : Fin 5, u1 ≠ w ∧ u2 ≠ w ∧ u1 ≠ u2 ∧ c5Adj u1 u2 = true) ∧
      (∃ u1 u2 : Fin 5, u1 ≠ w ∧ u2 ≠ w ∧ u1 ≠ u2 ∧ c5Adj u1 u2 = false) := by
  decide


/-! ### Fast GMP-Kernel Computable Engine for Deck-Invariant & Two-Graph Verification -/

structure B12 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  b8 : Bool
  b9 : Bool
  b10 : Bool
  b11 : Bool
deriving DecidableEq

def B12.get (b : B12) (i : Fin 12) : Bool :=
  match i.val with
  | 0 => b.b0 | 1 => b.b1 | 2 => b.b2 | 3 => b.b3
  | 4 => b.b4 | 5 => b.b5 | 6 => b.b6 | 7 => b.b7
  | 8 => b.b8 | 9 => b.b9 | 10 => b.b10 | _ => b.b11

def bi (b : Bool) : Nat := if b then 1 else 0

def ofMask (m : Nat) : B12 :=
  ⟨m % 2 == 1, (m / 2) % 2 == 1, (m / 4) % 2 == 1, (m / 8) % 2 == 1,
   (m / 16) % 2 == 1, (m / 32) % 2 == 1, (m / 64) % 2 == 1, (m / 128) % 2 == 1,
   (m / 256) % 2 == 1, (m / 512) % 2 == 1, (m / 1024) % 2 == 1, (m / 2048) % 2 == 1⟩

def pow13 (d : Nat) : Nat :=
  match d with
  | 0 => 1 | 1 => 13 | 2 => 169 | 3 => 2197 | 4 => 28561
  | 5 => 371293 | 6 => 4826809 | 7 => 62748517 | 8 => 815730721
  | 9 => 10604499373 | 10 => 137858491849 | _ => 1792160394037

def pow256 (k : Nat) : Nat :=
  match k with
  | 0 => 1 | 1 => 256 | 2 => 65536 | 3 => 16777216
  | 4 => 4294967296 | 5 => 1099511627776 | 6 => 281474976710656 | _ => 72057594037927936

def hashOne (h : Nat) : Nat :=
  let t := h % 1000000007
  (t * t + 37 * t) % 1000000007

def rowB (r x : B12) (xi : Bool) : B12 :=
  ⟨r.b0 != (xi != x.b0), r.b1 != (xi != x.b1), r.b2 != (xi != x.b2), r.b3 != (xi != x.b3),
   r.b4 != (xi != x.b4), r.b5 != (xi != x.b5), r.b6 != (xi != x.b6), r.b7 != (xi != x.b7),
   r.b8 != (xi != x.b8), r.b9 != (xi != x.b9), r.b10 != (xi != x.b10), r.b11 != (xi != x.b11)⟩

def popB12 (e : B12) : Nat :=
  bi e.b0 + bi e.b1 + bi e.b2 + bi e.b3 + bi e.b4 + bi e.b5 +
  bi e.b6 + bi e.b7 + bi e.b8 + bi e.b9 + bi e.b10 + bi e.b11

def upd (d : Nat) (e : Bool) : Nat := if e then d - 1 else d + 1

def flipHash (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 : Nat) (ev : B12) (v : Nat) : Nat :=
  let h :=
    pow13 (if v == 0 then 11 - d0 else upd d0 ev.b0) +
    pow13 (if v == 1 then 11 - d1 else upd d1 ev.b1) +
    pow13 (if v == 2 then 11 - d2 else upd d2 ev.b2) +
    pow13 (if v == 3 then 11 - d3 else upd d3 ev.b3) +
    pow13 (if v == 4 then 11 - d4 else upd d4 ev.b4) +
    pow13 (if v == 5 then 11 - d5 else upd d5 ev.b5) +
    pow13 (if v == 6 then 11 - d6 else upd d6 ev.b6) +
    pow13 (if v == 7 then 11 - d7 else upd d7 ev.b7) +
    pow13 (if v == 8 then 11 - d8 else upd d8 ev.b8) +
    pow13 (if v == 9 then 11 - d9 else upd d9 ev.b9) +
    pow13 (if v == 10 then 11 - d10 else upd d10 ev.b10) +
    pow13 (if v == 11 then 11 - d11 else upd d11 ev.b11)
  hashOne h

def deckKeyFastR (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 x : B12) : Nat :=
  let e0 := rowB r0 x x.b0; let d0 := popB12 e0
  let e1 := rowB r1 x x.b1; let d1 := popB12 e1
  let e2 := rowB r2 x x.b2; let d2 := popB12 e2
  let e3 := rowB r3 x x.b3; let d3 := popB12 e3
  let e4 := rowB r4 x x.b4; let d4 := popB12 e4
  let e5 := rowB r5 x x.b5; let d5 := popB12 e5
  let e6 := rowB r6 x x.b6; let d6 := popB12 e6
  let e7 := rowB r7 x x.b7; let d7 := popB12 e7
  let e8 := rowB r8 x x.b8; let d8 := popB12 e8
  let e9 := rowB r9 x x.b9; let d9 := popB12 e9
  let e10 := rowB r10 x x.b10; let d10 := popB12 e10
  let e11 := rowB r11 x x.b11; let d11 := popB12 e11
  flipHash d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 e0 0 +
  flipHash d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 e1 1 +
  flipHash d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 e2 2 +
  flipHash d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 e3 3 +
  flipHash d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 e4 4 +
  flipHash d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 e5 5 +
  flipHash d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 e6 6 +
  flipHash d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 e7 7 +
  flipHash d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 e8 8 +
  flipHash d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 e9 9 +
  flipHash d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 e10 10 +
  flipHash d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 e11 11

def deckKeyFast (rows : Fin 12 → B12) (x : B12) : Nat :=
  deckKeyFastR (rows 0) (rows 1) (rows 2) (rows 3) (rows 4) (rows 5)
    (rows 6) (rows 7) (rows 8) (rows 9) (rows 10) (rows 11) x

def degHashGv (rows : Fin 12 → B12) (v : Fin 12) : Nat :=
  let x := rows v
  pow13 (popB12 (rowB (rows 0) x x.b0)) + pow13 (popB12 (rowB (rows 1) x x.b1)) +
  pow13 (popB12 (rowB (rows 2) x x.b2)) + pow13 (popB12 (rowB (rows 3) x x.b3)) +
  pow13 (popB12 (rowB (rows 4) x x.b4)) + pow13 (popB12 (rowB (rows 5) x x.b5)) +
  pow13 (popB12 (rowB (rows 6) x x.b6)) + pow13 (popB12 (rowB (rows 7) x x.b7)) +
  pow13 (popB12 (rowB (rows 8) x x.b8)) + pow13 (popB12 (rowB (rows 9) x x.b9)) +
  pow13 (popB12 (rowB (rows 10) x x.b10)) + pow13 (popB12 (rowB (rows 11) x x.b11))

def edpOne (rows : Fin 12 → B12) (x : B12) : Nat :=
  let e := fun i : Fin 12 => rowB (rows i) x (x.get i)
  let d := fun i : Fin 12 => popB12 (e i)
  (List.finRange 12).foldl (fun acc i =>
    acc + (List.finRange 12).foldl (fun acc2 j =>
      if (e i).get j then acc2 + d i * d j else acc2) 0) 0

def flipB12 (x : B12) (v : Fin 12) : B12 :=
  match v.val with
  | 0 => { x with b0 := !x.b0 }
  | 1 => { x with b1 := !x.b1 }
  | 2 => { x with b2 := !x.b2 }
  | 3 => { x with b3 := !x.b3 }
  | 4 => { x with b4 := !x.b4 }
  | 5 => { x with b5 := !x.b5 }
  | 6 => { x with b6 := !x.b6 }
  | 7 => { x with b7 := !x.b7 }
  | 8 => { x with b8 := !x.b8 }
  | 9 => { x with b9 := !x.b9 }
  | 10 => { x with b10 := !x.b10 }
  | _ => { x with b11 := !x.b11 }

def deckEdpSqKey (rows : Fin 12 → B12) (x : B12) : Nat :=
  (List.finRange 12).foldl (fun acc v =>
    let e := edpOne rows (flipB12 x v)
    acc + e * e) 0

inductive BT (α : Type) where
  | leaf (v : α)
  | node (l r : BT α)

def BT.get {α : Type} : BT α → Nat → α
  | .leaf v, _ => v
  | .node l r, n => if n % 2 == 0 then l.get (n / 2) else r.get (n / 2)

def getPack (t : BT Nat) (m : Nat) : Nat :=
  (t.get (m / 8) / pow256 (m % 8)) % 256

def allMask : Nat → Nat → (Nat → Bool) → Bool
  | 0, acc, f => f acc
  | d + 1, acc, f => allMask d (2 * acc) f && allMask d (2 * acc + 1) f

lemma allMask_true : ∀ (d acc : Nat) (f : Nat → Bool),
    allMask d acc f = true → ∀ m, acc * 2 ^ d ≤ m → m < (acc + 1) * 2 ^ d → f m = true := by
  intro d
  induction d with
  | zero =>
    intro acc f h m hlo hhi
    have hm : m = acc := by simp at hlo hhi; omega
    subst hm; exact h
  | succ d ih =>
    intro acc f h m hlo hhi
    simp only [allMask, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    rw [hpow] at hlo hhi
    by_cases hmid : m < (2 * acc + 1) * 2 ^ d
    · exact ih (2 * acc) f h.1 m (by nlinarith) hmid
    · exact ih (2 * acc + 1) f h.2 m (by omega) (by nlinarith)

structure Perm12 where
  p0 : Fin 12
  p1 : Fin 12
  p2 : Fin 12
  p3 : Fin 12
  p4 : Fin 12
  p5 : Fin 12
  p6 : Fin 12
  p7 : Fin 12
  p8 : Fin 12
  p9 : Fin 12
  p10 : Fin 12
  p11 : Fin 12
deriving DecidableEq

def Perm12.app (p : Perm12) (i : Fin 12) : Fin 12 :=
  match i.val with
  | 0 => p.p0 | 1 => p.p1 | 2 => p.p2 | 3 => p.p3
  | 4 => p.p4 | 5 => p.p5 | 6 => p.p6 | 7 => p.p7
  | 8 => p.p8 | 9 => p.p9 | 10 => p.p10 | _ => p.p11

def idPerm12 : Perm12 := ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11⟩

def isPerm12 (p : Perm12) : Bool :=
  (List.finRange 12).all fun i =>
    (List.finRange 12).all fun j =>
      if p.app i == p.app j then i == j else true

def presT12 (rows : Fin 12 → B12) (p : Perm12) : Bool :=
  (List.finRange 12).all fun i =>
    (List.finRange 12).all fun j =>
      if i.val < j.val then
        (List.finRange 12).all fun k =>
          if j.val < k.val then
            let pi := p.app i; let pj := p.app j; let pk := p.app k
            let lhs := ((rows pi).get pj != (rows pi).get pk) != (rows pj).get pk
            let rhs := ((rows i).get j != (rows i).get k) != (rows j).get k
            lhs == rhs
          else true
      else true

def qAct11Bool (rows : Fin 12 → B12) (q : Perm12) (m : Nat) : Nat :=
  let x := ofMask m
  let q11 := q.p11
  let r11 := rows 11
  let rq11 := rows q11
  let xq11 := x.get q11
  let bit := fun (i : Fin 12) =>
    let qi := q.app i
    bi (((rq11.get qi != x.get qi) != xq11) != r11.get i)
  bit 0 + 2 * bit 1 + 4 * bit 2 + 8 * bit 3 + 16 * bit 4 + 32 * bit 5 +
  64 * bit 6 + 128 * bit 7 + 256 * bit 8 + 512 * bit 9 + 1024 * bit 10

def checkBFS_step (rows : Fin 12 → B12) (gens : List Perm12) (bfs : BT Nat) (reps : List Nat) (m : Nat) : Bool :=
  let v := getPack bfs m
  let d := v / 8
  let gi := v % 8
  if gi == 0 then
    reps.contains m
  else
    if gi - 1 < gens.length then
      let g := gens.getD (gi - 1) idPerm12
      let m' := qAct11Bool rows g m
      let d' := getPack bfs m' / 8
      d' < d
    else false

def checkBFS (rows : Fin 12 → B12) (gens : List Perm12) (bfs : BT Nat) (reps : List Nat) : Bool :=
  allMask 11 0 (checkBFS_step rows gens bfs reps)

lemma checkBFS_of_halves (rows : Fin 12 → B12) (gens : List Perm12) (bfs : BT Nat) (reps : List Nat)
    (h0 : allMask 10 0 (checkBFS_step rows gens bfs reps) = true)
    (h1 : allMask 10 1 (checkBFS_step rows gens bfs reps) = true) :
    checkBFS rows gens bfs reps = true := by
  change (allMask 10 0 (checkBFS_step rows gens bfs reps) &&
          allMask 10 1 (checkBFS_step rows gens bfs reps)) = true
  rw [h0, h1]; rfl

def checkSortedAux (rows : Fin 12 → B12) : Nat → List Nat → Bool
  | _, [] => true
  | prev, r :: rs =>
    let k := deckKeyFast rows (ofMask r)
    prev < k && checkSortedAux rows k rs

def checkSortedDeckKeys (rows : Fin 12 → B12) : List Nat → Bool
  | [] => true
  | r :: rs => checkSortedAux rows (deckKeyFast rows (ofMask r)) rs

def checkSortedTieAux (rows : Fin 12 → B12) (t1 t2 : Nat) : Nat → Nat → List Nat → Bool
  | _, _, [] => true
  | prevR, prevK, r :: rs =>
    let k := deckKeyFast rows (ofMask r)
    ((prevK < k) || (prevR == t1 && r == t2 && prevK == k)) &&
    checkSortedTieAux rows t1 t2 r k rs

def checkSortedDeckKeysTie (rows : Fin 12 → B12) (t1 t2 : Nat) : List Nat → Bool
  | [] => true
  | r :: rs => checkSortedTieAux rows t1 t2 r (deckKeyFast rows (ofMask r)) rs

/-! ### `q = 11` Data & Certificates -/

def adjQ11 (bits : Nat) (i j : Fin 12) : Bool :=
  if i.val == 11 || j.val == 11 || i == j then false else
  let d := min ((j.val + 11 - i.val) % 11) ((i.val + 11 - j.val) % 11)
  let pow2 := match d - 1 with | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
  (bits / pow2) % 2 == 1

def rowsQ11 (bits : Nat) (i : Fin 12) : B12 :=
  ⟨adjQ11 bits i 0, adjQ11 bits i 1, adjQ11 bits i 2, adjQ11 bits i 3,
   adjQ11 bits i 4, adjQ11 bits i 5, adjQ11 bits i 6, adjQ11 bits i 7,
   adjQ11 bits i 8, adjQ11 bits i 9, adjQ11 bits i 10, adjQ11 bits i 11⟩

def q11_rot : Perm12 := ⟨1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 11⟩
def q11_ref : Perm12 := ⟨0, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 11⟩
def q11_gens : List Perm12 := [q11_rot, q11_ref]

def q11_bfs : BT Nat := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 2533347805429760) (BT.leaf 1808505420328798738)) (BT.node (BT.leaf 1808504320817170970) (BT.leaf 1808514255077640722))) (BT.node (BT.node (BT.leaf 1808504320817170978) (BT.leaf 1808504393831614994)) (BT.node (BT.leaf 1808523085530933786) (BT.leaf 1813308160135006738)))) (BT.node (BT.node (BT.node (BT.leaf 1804000686830062122) (BT.leaf 1808504320817170962)) (BT.node (BT.leaf 1808504428193516058) (BT.leaf 1808504428191353362))) (BT.node (BT.node (BT.leaf 1808531847264743970) (BT.leaf 1808531915984210482)) (BT.node (BT.leaf 1815568790955635226) (BT.leaf 1815568790401976850))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 2533347805432369) (BT.leaf 1808505420328798738)) (BT.node (BT.leaf 1808504325112138266) (BT.leaf 1808504320817170962))) (BT.node (BT.node (BT.leaf 1804000759846613282) (BT.leaf 1808504423896386066)) (BT.node (BT.leaf 1808530713393302042) (BT.leaf 1808504423896386066)))) (BT.node (BT.node (BT.node (BT.leaf 2579634955366698) (BT.leaf 1808530812177549873)) (BT.node (BT.leaf 1815286211618615601) (BT.leaf 1808530812177549842))) (BT.node (BT.node (BT.leaf 1811064023080317218) (BT.leaf 1815286211618615601)) (BT.node (BT.leaf 3544668370281509146) (BT.leaf 1815286211618605586)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 2533347805429801) (BT.leaf 1880844493789989394)) (BT.node (BT.leaf 2459565803193829914) (BT.leaf 2459565876209388050))) (BT.node (BT.node (BT.leaf 2533348092283426) (BT.leaf 1808504290752399890)) (BT.node (BT.leaf 1808523016809810458) (BT.leaf 1813308057054153234)))) (BT.node (BT.node (BT.node (BT.leaf 2533455181785385) (BT.leaf 1808505489048275497)) (BT.node (BT.leaf 1804000725486340634) (BT.leaf 1808504290752399890))) (BT.node (BT.node (BT.leaf 1811047529868044578) (BT.leaf 1808504290753972754)) (BT.node (BT.leaf 1808521917299755546) (BT.leaf 1808504290752399890))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 2588465123436841) (BT.leaf 1887599996160248361)) (BT.node (BT.leaf 3605458129965885737) (BT.leaf 1808521882940017170))) (BT.node (BT.node (BT.leaf 2578501486586153) (BT.leaf 1808521981724265001)) (BT.node (BT.leaf 1808803392276474138) (BT.leaf 1808521882940017170)))) (BT.node (BT.node (BT.node (BT.leaf 11868309589469481) (BT.leaf 1813307056328354089)) (BT.node (BT.leaf 1804018318075046185) (BT.leaf 1813025581351635497))) (BT.node (BT.node (BT.leaf 2459565876612049186) (BT.leaf 1813025581754296617)) (BT.node (BT.leaf 2961724897285974298) (BT.leaf 1813025482567387666))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 2533347805429793) (BT.leaf 1880844558214502938)) (BT.node (BT.leaf 2461536231396352538) (BT.leaf 2459565876494606866))) (BT.node (BT.node (BT.leaf 2956939784025082401) (BT.leaf 2965948185889606162)) (BT.node (BT.leaf 3038287190479743514) (BT.leaf 3038287259199212050)))) (BT.node (BT.node (BT.node (BT.leaf 2533347805438241) (BT.leaf 1880844454983698962)) (BT.node (BT.leaf 2956939783623543322) (BT.leaf 2965956882777311762))) (BT.node (BT.node (BT.leaf 3605450506398468642) (BT.leaf 3617008641350175250)) (BT.node (BT.leaf 3617008538823035418) (BT.leaf 3617008503911221778))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 2533347808129569) (BT.leaf 1880844596869204513)) (BT.node (BT.leaf 2452528928777112097) (BT.leaf 2459565807489911314))) (BT.node (BT.node (BT.leaf 2533347807076641) (BT.leaf 1803984194155645458)) (BT.node (BT.leaf 1804001824996985370) (BT.leaf 1813272872682064402)))) (BT.node (BT.node (BT.node (BT.leaf 2579635374795306) (BT.leaf 1885348161986890273)) (BT.node (BT.leaf 2579566234837274) (BT.leaf 1808487798077983250))) (BT.node (BT.node (BT.leaf 9607678919844130) (BT.leaf 1811063953822910994)) (BT.node (BT.leaf 3538169156511336986) (BT.leaf 1815243197519038994)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 2587361316778273) (BT.leaf 1887318517040093729)) (BT.node (BT.leaf 3544668469065752865) (BT.leaf 2459565940919110162))) (BT.node (BT.node (BT.leaf 2587223875199265) (BT.leaf 3544668469064698401)) (BT.node (BT.leaf 3028998515827810586) (BT.leaf 3038287155699976722)))) (BT.node (BT.node (BT.node (BT.leaf 2579527295967521) (BT.leaf 1880844455135748385)) (BT.node (BT.leaf 2569631975940385) (BT.leaf 2459539419210779154))) (BT.node (BT.node (BT.leaf 2570804770513185) (BT.leaf 1803984194156694049)) (BT.node (BT.leaf 1808786899601072410) (BT.leaf 1806517473242057234))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 14128940007436833) (BT.leaf 1887626384590905633)) (BT.node (BT.leaf 3617008500168794401) (BT.leaf 2464069407117216289))) (BT.node (BT.node (BT.leaf 2570731202421025) (BT.leaf 1887607551007203617)) (BT.node (BT.leaf 2569670899081505) (BT.leaf 1806517473242057234)))) (BT.node (BT.node (BT.node (BT.leaf 3038287259199217953) (BT.leaf 1885365754440786209)) (BT.node (BT.leaf 3028988581837349153) (BT.leaf 1810764886660161825))) (BT.node (BT.node (BT.leaf 2459565876477829409) (BT.leaf 2387507109913764129)) (BT.node (BT.leaf 1880844493907435802) (BT.leaf 1806517473242057234)))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 2569631689146393) (BT.leaf 1882814848691739162)) (BT.node (BT.leaf 2387225703656530465) (BT.leaf 2387226803185000994))) (BT.node (BT.node (BT.leaf 2387225634937053465) (BT.leaf 2387225703656532522)) (BT.node (BT.leaf 2387225703808117274) (BT.leaf 2387235638067472938)))) (BT.node (BT.node (BT.node (BT.leaf 2569631689146393) (BT.leaf 2387225703656530194)) (BT.node (BT.leaf 2387225634937057818) (BT.leaf 2387225703657648658))) (BT.node (BT.node (BT.leaf 2380470235781280290) (BT.leaf 2387225776957305394)) (BT.node (BT.leaf 2387244365575762458) (BT.leaf 2392029543259058706))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 2533347805429785) (BT.leaf 1880844493789993497)) (BT.node (BT.leaf 2380470235494418969) (BT.leaf 2387226803184994834))) (BT.node (BT.node (BT.leaf 2569631689155106) (BT.leaf 2387225634937047570)) (BT.node (BT.leaf 2387225673591294490) (BT.leaf 2387225703657572882)))) (BT.node (BT.node (BT.node (BT.leaf 2579527295969834) (BT.leaf 1885348055149578770)) (BT.node (BT.leaf 2380470235765485850) (BT.leaf 2387225639501498898))) (BT.node (BT.node (BT.leaf 2570805038948898) (BT.leaf 2387243227392586002)) (BT.node (BT.leaf 2385272941208809754) (BT.leaf 2391746831314913810)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 2533347805442329) (BT.leaf 1880844592574241329)) (BT.node (BT.leaf 2463804420806222361) (BT.leaf 2459565876494606866))) (BT.node (BT.node (BT.leaf 2533347805436185) (BT.leaf 3040257476662004242)) (BT.node (BT.leaf 3038287151823989274) (BT.leaf 3038287259199212050)))) (BT.node (BT.node (BT.node (BT.leaf 2533347805440537) (BT.leaf 1880844455135283737)) (BT.node (BT.leaf 2552039503104537) (BT.leaf 2387226734179256850))) (BT.node (BT.node (BT.leaf 2570731202421282) (BT.leaf 2380470235227621906)) (BT.node (BT.leaf 2380462577854056986) (BT.leaf 2392029405264349714))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 2588323389518386) (BT.leaf 1887599996311843378)) (BT.node (BT.leaf 3605468026124775961) (BT.leaf 2459565803480156690))) (BT.node (BT.node (BT.leaf 2533347807074585) (BT.leaf 1876059380381190681)) (BT.node (BT.leaf 2552039789431322) (BT.leaf 2387200350195157522)))) (BT.node (BT.node (BT.node (BT.leaf 2579635374795306) (BT.leaf 1885365754323929625)) (BT.node (BT.leaf 2579527982782745) (BT.leaf 2380444946460641810))) (BT.node (BT.node (BT.leaf 9607679205057058) (BT.leaf 1883105051294173714)) (BT.node (BT.leaf 1880844494041647642) (BT.leaf 2382978225544497682))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 2578427784276249) (BT.leaf 1885083175540562473)) (BT.node (BT.leaf 2965947086361143577) (BT.leaf 2461536231396352546))) (BT.node (BT.node (BT.leaf 2956939784027187481) (BT.leaf 2965947086361143577)) (BT.node (BT.leaf 2965946983281928729) (BT.leaf 2965948185889614354)))) (BT.node (BT.node (BT.node (BT.leaf 2533347805429785) (BT.leaf 1885083072461347353)) (BT.node (BT.leaf 2956939784027183385) (BT.leaf 2965947086361143570))) (BT.node (BT.node (BT.leaf 2570731202418969) (BT.leaf 2965946983281920537)) (BT.node (BT.leaf 2956939784177195290) (BT.leaf 2965956883333122578))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 2533347805442585) (BT.leaf 1880844596870781465)) (BT.node (BT.leaf 2452546521246800153) (BT.leaf 2459565876494606873))) (BT.node (BT.node (BT.leaf 2533347805436185) (BT.leaf 1876075873205553689)) (BT.node (BT.leaf 2956913395747133721) (BT.leaf 2965948082808818194)))) (BT.node (BT.node (BT.node (BT.leaf 2579527295969817) (BT.leaf 1885348054763706649)) (BT.node (BT.leaf 2552039503108377) (BT.leaf 2452528928776129042))) (BT.node (BT.node (BT.leaf 2570731772846626) (BT.leaf 1876049484776081945)) (BT.node (BT.leaf 2561974199785754) (BT.leaf 2959438977847921170)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 2587224699908377) (BT.leaf 1887343805807538481)) (BT.node (BT.leaf 3544668331626803481) (BT.leaf 2463804558245175833))) (BT.node (BT.node (BT.leaf 2587224697280793) (BT.leaf 3544668331626803481)) (BT.node (BT.leaf 3533409332556863769) (BT.leaf 3040257476662004242)))) (BT.node (BT.node (BT.node (BT.leaf 2533347805440537) (BT.leaf 1880844455136336409)) (BT.node (BT.leaf 2552040325191961) (BT.leaf 2463804420804643353))) (BT.node (BT.node (BT.leaf 2570731202418969) (BT.leaf 1876049484926490905)) (BT.node (BT.leaf 2552039923652889) (BT.leaf 3533366451065981458))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 2588324228379161) (BT.leaf 1887626384993563161)) (BT.node (BT.leaf 3605468026124769561) (BT.leaf 2464086995294624025))) (BT.node (BT.node (BT.leaf 2533347805436185) (BT.leaf 1876085769212860697)) (BT.node (BT.leaf 2552039923652889) (BT.leaf 3028970989382339097)))) (BT.node (BT.node (BT.node (BT.leaf 2579528000612889) (BT.leaf 1885365647218186521)) (BT.node (BT.leaf 2552040207751449) (BT.leaf 2452510237213137177))) (BT.node (BT.node (BT.leaf 2570731772844313) (BT.leaf 1876049484909713689)) (BT.node (BT.leaf 2552039923652889) (BT.leaf 2544343207512594))))))))

def q11_reps_1_a : List Nat := [127, 319, 55, 2047, 47, 31, 879, 375, 103, 463, 223, 351, 219, 381, 383, 199, 191, 239, 295, 79, 495, 751, 683, 1023, 359, 415, 143, 471, 411, 63, 767, 95, 439, 895, 175, 87, 447, 479, 189, 167, 511, 311, 157, 343, 151, 427, 215, 107, 91, 735, 371, 203, 363, 255, 379, 959, 155, 367, 85, 303, 111, 119, 887]
def q11_reps_1_mid : Nat := 139
def q11_reps_1_b : List Nat := [687, 443, 207, 93, 163, 695, 187, 307, 347, 45, 349, 431, 179, 991, 365, 171, 27, 173, 11, 99, 15, 703, 77, 43, 147, 231, 339, 727, 183, 83, 341, 299, 7, 21, 159, 35, 37, 51, 335, 153, 75, 19, 23, 331, 731, 137, 165, 301, 67, 149, 39, 71, 73, 69, 293, 3, 33, 1, 17, 9, 5, 0]
def q11_reps_1 : List Nat := q11_reps_1_a ++ q11_reps_1_mid :: q11_reps_1_b

def q11_reps_3_a : List Nat := [411, 301, 427, 77, 163, 147, 7, 67, 447, 303, 431, 153, 311, 187, 149, 27, 331, 17, 683, 37, 219, 191, 183, 85, 887, 47, 371, 51, 107, 9, 167, 33, 159, 879, 91, 171, 731, 157, 31, 339, 293, 11, 87, 19, 347, 319, 203, 299, 21, 75, 295, 223, 189, 1, 39, 93, 511, 0, 139, 69, 165, 111, 35]
def q11_reps_3_mid : Nat := 173
def q11_reps_3_b : List Nat := [215, 83, 343, 207, 751, 23, 71, 55, 95, 3, 443, 63, 365, 349, 199, 45, 15, 5, 379, 151, 359, 727, 1023, 367, 363, 479, 231, 735, 695, 471, 959, 99, 143, 351, 381, 383, 687, 73, 155, 79, 767, 335, 2047, 495, 179, 239, 703, 43, 103, 255, 895, 991, 127, 463, 175, 439, 375, 415, 137, 341, 119, 307]
def q11_reps_3 : List Nat := q11_reps_3_a ++ q11_reps_3_mid :: q11_reps_3_b

def q11_reps_5_a : List Nat := [887, 21, 349, 347, 219, 365, 731, 147, 411, 879, 77, 303, 683, 359, 167, 339, 1023, 439, 447, 371, 443, 383, 3, 293, 87, 479, 199, 703, 75, 183, 341, 311, 137, 895, 427, 45, 71, 91, 695, 687, 139, 363, 171, 99, 207, 51, 367, 83, 295, 173, 735, 37, 431, 751, 343, 69, 85, 351, 223, 17, 307, 103, 335]
def q11_reps_5_mid : Nat := 95
def q11_reps_5_b : List Nat := [9, 119, 463, 155, 239, 149, 175, 153, 157, 959, 381, 0, 187, 27, 33, 111, 189, 151, 299, 767, 47, 19, 255, 39, 379, 165, 107, 159, 203, 495, 55, 163, 7, 991, 191, 43, 143, 1, 301, 15, 79, 331, 23, 67, 727, 319, 215, 35, 5, 231, 471, 415, 93, 179, 2047, 375, 11, 511, 127, 73, 31, 63]
def q11_reps_5 : List Nat := q11_reps_5_a ++ q11_reps_5_mid :: q11_reps_5_b

lemma q11_gens_perm : q11_gens.all isPerm12 = true := by decide

def rowsQ11Lit_1 (i : Fin 12) : B12 :=
  match i.val with
  | 0 => ⟨false, true, false, false, false, false, false, false, false, false, true, false⟩
  | 1 => ⟨true, false, true, false, false, false, false, false, false, false, false, false⟩
  | 2 => ⟨false, true, false, true, false, false, false, false, false, false, false, false⟩
  | 3 => ⟨false, false, true, false, true, false, false, false, false, false, false, false⟩
  | 4 => ⟨false, false, false, true, false, true, false, false, false, false, false, false⟩
  | 5 => ⟨false, false, false, false, true, false, true, false, false, false, false, false⟩
  | 6 => ⟨false, false, false, false, false, true, false, true, false, false, false, false⟩
  | 7 => ⟨false, false, false, false, false, false, true, false, true, false, false, false⟩
  | 8 => ⟨false, false, false, false, false, false, false, true, false, true, false, false⟩
  | 9 => ⟨false, false, false, false, false, false, false, false, true, false, true, false⟩
  | 10 => ⟨true, false, false, false, false, false, false, false, false, true, false, false⟩
  | _ => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩

def rowsQ11Lit_3 (i : Fin 12) : B12 :=
  match i.val with
  | 0 => ⟨false, true, true, false, false, false, false, false, false, true, true, false⟩
  | 1 => ⟨true, false, true, true, false, false, false, false, false, false, true, false⟩
  | 2 => ⟨true, true, false, true, true, false, false, false, false, false, false, false⟩
  | 3 => ⟨false, true, true, false, true, true, false, false, false, false, false, false⟩
  | 4 => ⟨false, false, true, true, false, true, true, false, false, false, false, false⟩
  | 5 => ⟨false, false, false, true, true, false, true, true, false, false, false, false⟩
  | 6 => ⟨false, false, false, false, true, true, false, true, true, false, false, false⟩
  | 7 => ⟨false, false, false, false, false, true, true, false, true, true, false, false⟩
  | 8 => ⟨false, false, false, false, false, false, true, true, false, true, true, false⟩
  | 9 => ⟨true, false, false, false, false, false, false, true, true, false, true, false⟩
  | 10 => ⟨true, true, false, false, false, false, false, false, true, true, false, false⟩
  | _ => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩

def rowsQ11Lit_5 (i : Fin 12) : B12 :=
  match i.val with
  | 0 => ⟨false, true, false, true, false, false, false, false, true, false, true, false⟩
  | 1 => ⟨true, false, true, false, true, false, false, false, false, true, false, false⟩
  | 2 => ⟨false, true, false, true, false, true, false, false, false, false, true, false⟩
  | 3 => ⟨true, false, true, false, true, false, true, false, false, false, false, false⟩
  | 4 => ⟨false, true, false, true, false, true, false, true, false, false, false, false⟩
  | 5 => ⟨false, false, true, false, true, false, true, false, true, false, false, false⟩
  | 6 => ⟨false, false, false, true, false, true, false, true, false, true, false, false⟩
  | 7 => ⟨false, false, false, false, true, false, true, false, true, false, true, false⟩
  | 8 => ⟨true, false, false, false, false, true, false, true, false, true, false, false⟩
  | 9 => ⟨false, true, false, false, false, false, true, false, true, false, true, false⟩
  | 10 => ⟨true, false, true, false, false, false, false, true, false, true, false, false⟩
  | _ => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩

lemma rowsQ11Lit_1_eq : ∀ i : Fin 12, rowsQ11Lit_1 i = rowsQ11 1 i := by decide
lemma rowsQ11Lit_3_eq : ∀ i : Fin 12, rowsQ11Lit_3 i = rowsQ11 3 i := by decide
lemma rowsQ11Lit_5_eq : ∀ i : Fin 12, rowsQ11Lit_5 i = rowsQ11 5 i := by decide


lemma q11_gens_T1 : q11_gens.all (presT12 rowsQ11Lit_1) = true := by decide
lemma q11_gens_T3 : q11_gens.all (presT12 rowsQ11Lit_3) = true := by decide
lemma q11_gens_T5 : q11_gens.all (presT12 rowsQ11Lit_5) = true := by decide

lemma q11_bfs_1_0 : allMask 10 0 (checkBFS_step rowsQ11Lit_1 q11_gens q11_bfs q11_reps_1) = true := by decide
lemma q11_bfs_1_1 : allMask 10 1 (checkBFS_step rowsQ11Lit_1 q11_gens q11_bfs q11_reps_1) = true := by decide
lemma q11_bfs_1_ok : checkBFS rowsQ11Lit_1 q11_gens q11_bfs q11_reps_1 = true :=
  checkBFS_of_halves _ _ _ _ q11_bfs_1_0 q11_bfs_1_1

lemma q11_bfs_3_0 : allMask 10 0 (checkBFS_step rowsQ11Lit_3 q11_gens q11_bfs q11_reps_3) = true := by decide
lemma q11_bfs_3_1 : allMask 10 1 (checkBFS_step rowsQ11Lit_3 q11_gens q11_bfs q11_reps_3) = true := by decide
lemma q11_bfs_3_ok : checkBFS rowsQ11Lit_3 q11_gens q11_bfs q11_reps_3 = true :=
  checkBFS_of_halves _ _ _ _ q11_bfs_3_0 q11_bfs_3_1

lemma q11_bfs_5_0 : allMask 10 0 (checkBFS_step rowsQ11Lit_5 q11_gens q11_bfs q11_reps_5) = true := by decide
lemma q11_bfs_5_1 : allMask 10 1 (checkBFS_step rowsQ11Lit_5 q11_gens q11_bfs q11_reps_5) = true := by decide
lemma q11_bfs_5_ok : checkBFS rowsQ11Lit_5 q11_gens q11_bfs q11_reps_5 = true :=
  checkBFS_of_halves _ _ _ _ q11_bfs_5_0 q11_bfs_5_1

lemma checkSortedAux_append (rows : Fin 12 → B12) :
    ∀ (l1 l2 : List Nat) (prev : Nat) (mid : Nat),
      checkSortedAux rows prev (l1 ++ [mid]) = true →
      checkSortedAux rows (deckKeyFast rows (ofMask mid)) l2 = true →
      checkSortedAux rows prev (l1 ++ mid :: l2) = true := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 prev mid h1 h2
    simp only [List.nil_append, checkSortedAux, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, h2⟩
  | cons a t ih =>
    intro l2 prev mid h1 h2
    simp only [List.cons_append, checkSortedAux, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih l2 (deckKeyFast rows (ofMask a)) mid h1.2 h2⟩

lemma checkSortedDeckKeys_join (rows : Fin 12 → B12) (l1 l2 : List Nat) (mid : Nat)
    (h1 : checkSortedDeckKeys rows (l1 ++ [mid]) = true)
    (h2 : checkSortedAux rows (deckKeyFast rows (ofMask mid)) l2 = true) :
    checkSortedDeckKeys rows (l1 ++ mid :: l2) = true := by
  cases l1 with
  | nil => exact h2
  | cons a t =>
    simp only [List.cons_append, checkSortedDeckKeys] at h1 ⊢
    exact checkSortedAux_append rows t l2 (deckKeyFast rows (ofMask a)) mid h1 h2

lemma checkSortedTieAux_append (rows : Fin 12 → B12) (t1 t2 : Nat) :
    ∀ (l1 l2 : List Nat) (prevR prevK mid : Nat),
      checkSortedTieAux rows t1 t2 prevR prevK (l1 ++ [mid]) = true →
      checkSortedTieAux rows t1 t2 mid (deckKeyFast rows (ofMask mid)) l2 = true →
      checkSortedTieAux rows t1 t2 prevR prevK (l1 ++ mid :: l2) = true := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 prevR prevK mid h1 h2
    simp only [List.nil_append, checkSortedTieAux, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, h2⟩
  | cons a t ih =>
    intro l2 prevR prevK mid h1 h2
    simp only [List.cons_append, checkSortedTieAux, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih l2 a (deckKeyFast rows (ofMask a)) mid h1.2 h2⟩

lemma checkSortedDeckKeysTie_join (rows : Fin 12 → B12) (t1 t2 : Nat) (l1 l2 : List Nat) (mid : Nat)
    (h1 : checkSortedDeckKeysTie rows t1 t2 (l1 ++ [mid]) = true)
    (h2 : checkSortedTieAux rows t1 t2 mid (deckKeyFast rows (ofMask mid)) l2 = true) :
    checkSortedDeckKeysTie rows t1 t2 (l1 ++ mid :: l2) = true := by
  cases l1 with
  | nil => exact h2
  | cons a t =>
    simp only [List.cons_append, checkSortedDeckKeysTie] at h1 ⊢
    exact checkSortedTieAux_append rows t1 t2 t l2 a (deckKeyFast rows (ofMask a)) mid h1 h2

lemma q11_keys_1_a : checkSortedDeckKeys rowsQ11Lit_1 (q11_reps_1_a ++ [q11_reps_1_mid]) = true := by decide
lemma q11_keys_1_b : checkSortedAux rowsQ11Lit_1 (deckKeyFast rowsQ11Lit_1 (ofMask q11_reps_1_mid)) q11_reps_1_b = true := by decide
lemma q11_keys_1_ok : checkSortedDeckKeys rowsQ11Lit_1 q11_reps_1 = true :=
  checkSortedDeckKeys_join rowsQ11Lit_1 q11_reps_1_a q11_reps_1_b q11_reps_1_mid q11_keys_1_a q11_keys_1_b

lemma q11_keys_3_a : checkSortedDeckKeys rowsQ11Lit_3 (q11_reps_3_a ++ [q11_reps_3_mid]) = true := by decide
lemma q11_keys_3_b : checkSortedAux rowsQ11Lit_3 (deckKeyFast rowsQ11Lit_3 (ofMask q11_reps_3_mid)) q11_reps_3_b = true := by decide
lemma q11_keys_3_ok : checkSortedDeckKeys rowsQ11Lit_3 q11_reps_3 = true :=
  checkSortedDeckKeys_join rowsQ11Lit_3 q11_reps_3_a q11_reps_3_b q11_reps_3_mid q11_keys_3_a q11_keys_3_b

lemma q11_keys_5_a : checkSortedDeckKeysTie rowsQ11Lit_5 411 879 (q11_reps_5_a ++ [q11_reps_5_mid]) = true := by decide
lemma q11_keys_5_b : checkSortedTieAux rowsQ11Lit_5 411 879 q11_reps_5_mid (deckKeyFast rowsQ11Lit_5 (ofMask q11_reps_5_mid)) q11_reps_5_b = true := by decide
lemma q11_keys_5_ok : checkSortedDeckKeysTie rowsQ11Lit_5 411 879 q11_reps_5 = true :=
  checkSortedDeckKeysTie_join rowsQ11Lit_5 411 879 q11_reps_5_a q11_reps_5_b q11_reps_5_mid q11_keys_5_a q11_keys_5_b

lemma q11_tie_5_ok : deckEdpSqKey rowsQ11Lit_5 (ofMask 411) ≠ deckEdpSqKey rowsQ11Lit_5 (ofMask 879) := by decide

def mult11Perm (m : Nat) : Perm12 :=
  ⟨⟨(m * 0) % 11, by omega⟩, ⟨(m * 1) % 11, by omega⟩, ⟨(m * 2) % 11, by omega⟩,
   ⟨(m * 3) % 11, by omega⟩, ⟨(m * 4) % 11, by omega⟩, ⟨(m * 5) % 11, by omega⟩,
   ⟨(m * 6) % 11, by omega⟩, ⟨(m * 7) % 11, by omega⟩, ⟨(m * 8) % 11, by omega⟩,
   ⟨(m * 9) % 11, by omega⟩, ⟨(m * 10) % 11, by omega⟩, 11⟩

def canonQ11 (b : Fin 32) : Bool × Nat × Nat :=
  match b.val with
  | 0 => (false, 1, 0)
  | 1 => (false, 1, 1)
  | 2 => (false, 2, 1)
  | 3 => (false, 1, 3)
  | 4 => (false, 3, 1)
  | 5 => (false, 1, 5)
  | 6 => (false, 3, 5)
  | 7 => (true, 5, 5)
  | 8 => (false, 4, 1)
  | 9 => (false, 4, 5)
  | 10 => (false, 2, 3)
  | 11 => (true, 3, 3)
  | 12 => (false, 4, 3)
  | 13 => (true, 2, 5)
  | 14 => (true, 5, 3)
  | 15 => (true, 5, 1)
  | 16 => (false, 5, 1)
  | 17 => (false, 5, 3)
  | 18 => (false, 2, 5)
  | 19 => (true, 4, 3)
  | 20 => (false, 3, 3)
  | 21 => (true, 2, 3)
  | 22 => (true, 4, 5)
  | 23 => (true, 4, 1)
  | 24 => (false, 5, 5)
  | 25 => (true, 3, 5)
  | 26 => (true, 1, 5)
  | 27 => (true, 3, 1)
  | 28 => (true, 1, 3)
  | 29 => (true, 2, 1)
  | 30 => (true, 1, 1)
  | 31 => (false, 1, 31)
  | _ => (false, 1, 0)


def checkCanonQ11 : Bool :=
  (List.finRange 32).all fun b =>
    if b.val == 0 || b.val == 31 then true else
    let (comp, m, target) := canonQ11 b
    let b' := if comp then 31 - b.val else b.val
    let pm := mult11Perm m
    (target == 1 || target == 3 || target == 5) &&
    isPerm12 pm &&
    (List.finRange 12).all fun i =>
      (List.finRange 12).all fun j =>
        adjQ11 b' (pm.app i) (pm.app j) == adjQ11 target i j

lemma checkCanonQ11_ok : checkCanonQ11 = true := by decide

lemma adjQ11_zero : ∀ i j : Fin 12, adjQ11 0 i j = false := by decide
lemma adjQ11_31 : ∀ i j : Fin 12, i ≠ 11 → j ≠ 11 → i ≠ j → adjQ11 31 i j = true := by decide
lemma adjQ11_comp_eq : ∀ b : Fin 32, ∀ u v : Fin 12, u ≠ 11 → v ≠ 11 → u ≠ v →
    adjQ11 (31 - b.val) u v = !adjQ11 b.val u v := by decide
lemma circ7Adj_zero : ∀ i j : Fin 7, circ7Adj 0 i j = false := by decide
lemma circ7Adj_seven : ∀ i j : Fin 7, i ≠ j → circ7Adj 7 i j = true := by decide
lemma circ7_has_edge_and_nonedge :
    ∀ b : Fin 8, b ≠ 0 ∧ b ≠ 7 → ∀ i : Fin 7,
      (∃ j : Fin 7, j ≠ i ∧ circ7Adj b i j = true) ∧
      (∃ j : Fin 7, j ≠ i ∧ circ7Adj b i j = false) := by decide



/-! ### Stage 4: `q = 5 (5, 5, 1, 1)` Computable Engine & Certificates -/

def pow2_5 (d : Nat) : Nat :=
  match d with
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16

def adj5511 (bits : Nat) (i j : Fin 12) : Bool :=
  if i.val == 10 || j.val == 10 || i == j then false
  else if i.val == 11 then
    if j.val < 5 then (bits / 512) % 2 == 1 else (bits / 1024) % 2 == 1
  else if j.val == 11 then
    if i.val < 5 then (bits / 512) % 2 == 1 else (bits / 1024) % 2 == 1
  else if i.val < 5 && j.val < 5 then
    let d := min ((j.val + 5 - i.val) % 5) ((i.val + 5 - j.val) % 5)
    if d == 1 then bits % 2 == 1 else (bits / 2) % 2 == 1
  else if 5 ≤ i.val && 5 ≤ j.val then
    let d := min ((j.val + 5 - i.val) % 5) ((i.val + 5 - j.val) % 5)
    if d == 1 then (bits / 4) % 2 == 1 else (bits / 8) % 2 == 1
  else if i.val < 5 then
    let diff := (j.val - 5 + 5 - i.val) % 5
    (bits / (16 * pow2_5 diff)) % 2 == 1
  else
    let diff := (i.val - 5 + 5 - j.val) % 5
    (bits / (16 * pow2_5 diff)) % 2 == 1

def rows5511 (bits : Nat) (i : Fin 12) : B12 :=
  ⟨adj5511 bits i 0, adj5511 bits i 1, adj5511 bits i 2, adj5511 bits i 3,
   adj5511 bits i 4, adj5511 bits i 5, adj5511 bits i 6, adj5511 bits i 7,
   adj5511 bits i 8, adj5511 bits i 9, adj5511 bits i 10, adj5511 bits i 11⟩

def perm5511 (mult shift : Nat) (swb sw10 : Bool) : Perm12 :=
  let f : Nat → Fin 12 := fun i =>
    let a := (mult * i) % 5
    if swb then ⟨5 + a, by omega⟩ else ⟨a, by omega⟩
  let g : Nat → Fin 12 := fun i =>
    let b := (mult * i + shift) % 5
    if swb then ⟨b, by omega⟩ else ⟨5 + b, by omega⟩
  ⟨f 0, f 1, f 2, f 3, f 4, g 0, g 1, g 2, g 3, g 4,
   if sw10 then 11 else 10, if sw10 then 10 else 11⟩

def cycle55PowApp (m : Nat) (i : Fin 12) : Fin 12 :=
  if i.val < 5 then ⟨(i.val + m) % 5, by omega⟩
  else if i.val < 10 then ⟨5 + (i.val - 5 + m) % 5, by omega⟩
  else i

def checkPerm5511Norm : Bool :=
  [1, 2, 3, 4].all fun mult =>
    [0, 1, 2, 3, 4].all fun shift =>
      [false, true].all fun swb =>
        [false, true].all fun sw10 =>
          let p := perm5511 mult shift swb sw10
          isPerm12 p &&
          (List.finRange 12).all fun i =>
            p.app (cycle55PowApp 1 i) == cycle55PowApp mult (p.app i)

lemma checkPerm5511Norm_ok : checkPerm5511Norm = true := by decide

def swapPerm12 (a b : Fin 12) : Perm12 :=
  let f : Fin 12 → Fin 12 := fun i => if i == a then b else if i == b then a else i
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11⟩

def pow65536 (k : Nat) : Nat :=
  match k with
  | 0 => 1 | 1 => 65536 | 2 => 4294967296 | _ => 281474976710656

def getPack16 (t : BT Nat) (m : Nat) : Nat :=
  (t.get (m / 4) / pow65536 (m % 4)) % 65536

def reps72List : List Nat := [0, 1, 3, 5, 6, 7, 15, 16, 17, 19, 21, 22, 23, 31, 48, 49, 50, 51, 53, 54, 55, 58, 59, 63, 112, 113, 114, 115, 117, 118, 119, 122, 123, 127, 240, 241, 243, 245, 246, 247, 255, 496, 497, 499, 501, 502, 503, 511, 512, 513, 515, 516, 517, 518, 524, 528, 529, 531, 532, 533, 534, 540, 560, 561, 562, 563, 564, 565, 566, 568, 569, 572]

def canon5511BT : BT Nat := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 563504004268032) (BT.leaf 735787353208195632)) (BT.node (BT.leaf 14074509047955504) (BT.leaf 3615038299895113775))) (BT.node (BT.node (BT.leaf 579003407437137927) (BT.leaf 881875095243066423)) (BT.node (BT.leaf 592514412480825399) (BT.leaf 3721155985417906216)))) (BT.node (BT.node (BT.node (BT.leaf 434886020304471559) (BT.leaf 1025992482375732791)) (BT.node (BT.leaf 448397025348159031) (BT.leaf 3685129387329923240))) (BT.node (BT.node (BT.leaf 437137304722540046) (BT.leaf 884689342499523646)) (BT.node (BT.leaf 450648309766227518) (BT.leaf 3718622671888459809))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 290768633171805191) (BT.leaf 1170109869508399159)) (BT.node (BT.leaf 304279638215492663) (BT.leaf 3649102789325826344))) (BT.node (BT.node (BT.leaf 329049260078138510) (BT.leaf 920718676397984958)) (BT.node (BT.leaf 342560265121825982) (BT.leaf 3646563986911930657)))) (BT.node (BT.node (BT.node (BT.leaf 293019917589873678) (BT.leaf 1028806729632190014)) (BT.node (BT.leaf 306530922633561150) (BT.leaf 3862740059021126561))) (BT.node (BT.node (BT.leaf 295834710307308568) (BT.leaf 2289833867043020734)) (BT.node (BT.leaf 1459470019694892094) (BT.leaf 3715807879171024919)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 146651246039138823) (BT.leaf 1314227256641065527)) (BT.node (BT.leaf 160162251082826295) (BT.leaf 3613067945026464168))) (BT.node (BT.node (BT.leaf 220961219728638734) (BT.leaf 956748023181151550)) (BT.node (BT.leaf 234472224772326206) (BT.leaf 3970828107960429857)))) (BT.node (BT.node (BT.node (BT.leaf 184931872945472142) (BT.leaf 1064836063530651326)) (BT.node (BT.leaf 198442877989159614) (BT.leaf 3682593333695096993))) (BT.node (BT.node (BT.leaf 512010786711406360) (BT.leaf 2253804507375148862)) (BT.node (BT.leaf 1495499362183156926) (BT.leaf 3679778540977662103))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 148902530457207310) (BT.leaf 1172924116764856382)) (BT.node (BT.leaf 162413535500894782) (BT.leaf 3610534631538960801))) (BT.node (BT.node (BT.leaf 223776012446073624) (BT.leaf 2217775160591982270)) (BT.node (BT.leaf 1531528708966323518) (BT.leaf 3643749194194495767)))) (BT.node (BT.node (BT.node (BT.leaf 151717323174642200) (BT.leaf 2181745826693520958)) (BT.node (BT.leaf 1567558060044391870) (BT.leaf 3607719838821525911))) (BT.node (BT.node (BT.leaf 154253385399468578) (BT.leaf 2178931579437063735)) (BT.node (BT.leaf 1457218735276823607) (BT.leaf 3605468004655835149))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 2533858906472455) (BT.leaf 737757708110400055)) (BT.node (BT.leaf 16044863950159927) (BT.leaf 3757185332159130152))) (BT.node (BT.node (BT.leaf 112873183674040718) (BT.leaf 740571955366857278)) (BT.node (BT.leaf 126384188717728190) (BT.leaf 3898769405804292641)))) (BT.node (BT.node (BT.node (BT.leaf 76843832595972366) (BT.leaf 776601289265318590)) (BT.node (BT.leaf 90354837639659838) (BT.leaf 4114945495093095201))) (BT.node (BT.node (BT.leaf 115687976391475608) (BT.leaf 2614097988091520062)) (BT.node (BT.leaf 1603587406827558462) (BT.leaf 4040072000219523607))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 40814485812805774) (BT.leaf 812630636048485182)) (BT.node (BT.leaf 54325490856493246) (BT.leaf 3826710720827764513))) (BT.node (BT.node (BT.leaf 43629278530240664) (BT.leaf 2506009934857315006)) (BT.node (BT.leaf 1639616749315823294) (BT.leaf 3931983968459827863)))) (BT.node (BT.node (BT.node (BT.leaf 367893399578739992) (BT.leaf 2397921894507815230)) (BT.node (BT.leaf 1675646096098989886) (BT.leaf 3823895928110328599))) (BT.node (BT.node (BT.leaf 118226787395371426) (BT.leaf 2755401127967729207)) (BT.node (BT.leaf 1601336122409489975) (BT.leaf 4181937553186499085)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 4785143324540942) (BT.leaf 848659995716357054)) (BT.node (BT.leaf 18296148368228414) (BT.leaf 3754652018671627297))) (BT.node (BT.node (BT.leaf 259805363524141976) (BT.leaf 2469980600958853694)) (BT.node (BT.leaf 1747704793960224830) (BT.leaf 3895954613086858263)))) (BT.node (BT.node (BT.node (BT.leaf 79658625313407256) (BT.leaf 2361892547724648638)) (BT.node (BT.leaf 1783734136448489662) (BT.leaf 3787866581327162519))) (BT.node (BT.node (BT.leaf 82191943096008994) (BT.leaf 2611283740835062839)) (BT.node (BT.leaf 1745453509542156343) (BT.leaf 4037820166053833741))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 7599936041975832) (BT.leaf 2325863213826187326)) (BT.node (BT.leaf 1891822181092891198) (BT.leaf 3751837225954192919))) (BT.node (BT.node (BT.leaf 46162596354785442) (BT.leaf 2467166353702396471)) (BT.node (BT.leaf 1889570896674822711) (BT.leaf 3893702778921168397)))) (BT.node (BT.node (BT.node (BT.leaf 10135998266802210) (BT.leaf 2323048966569730103)) (BT.node (BT.leaf 2033688283807489079) (BT.leaf 3749585391788503053))) (BT.node (BT.node (BT.leaf 12104154145751081) (BT.leaf 2176961224534859312)) (BT.node (BT.leaf 1455248380374619184) (BT.leaf 3603497649753630726)))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 37436734551886465) (BT.leaf 4337822634469558961)) (BT.node (BT.leaf 5057824629619753139) (BT.leaf 3614745821035964462))) (BT.node (BT.node (BT.leaf 615876637984754824) (BT.leaf 4916255940731997368)) (BT.node (BT.leaf 5203918968825055418) (BT.leaf 3720861857190651943)))) (BT.node (BT.node (BT.node (BT.leaf 471759250852089480) (BT.leaf 4772142951712951992)) (BT.node (BT.leaf 5348031957844100794) (BT.leaf 3864983092672736679))) (BT.node (BT.node (BT.leaf 438544701181856784) (BT.leaf 4774451410702175296)) (BT.node (BT.leaf 5205959146968843845) (BT.leaf 3718047068768249886))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 327641863719424136) (BT.leaf 4628029962693906616)) (BT.node (BT.leaf 5492144946863146170) (BT.leaf 4009096081691782055))) (BT.node (BT.node (BT.leaf 329893697893371023) (BT.leaf 4667150620711849151)) (BT.node (BT.leaf 5242195201904346306) (BT.leaf 3646272062279723296)))) (BT.node (BT.node (BT.node (BT.leaf 294427314116300304) (BT.leaf 4630334023636618816)) (BT.node (BT.leaf 5350076534034400325) (BT.leaf 3862166105193524126))) (BT.node (BT.node (BT.leaf 297242106800180250) (BT.leaf 2900925378740887488)) (BT.node (BT.leaf 3728755929437836357) (BT.leaf 3715232276050814996)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 183524476586758792) (BT.leaf 4483916973674861240)) (BT.node (BT.leaf 5636257935882191546) (BT.leaf 3612777115426367911))) (BT.node (BT.node (BT.leaf 221805657543871759) (BT.leaf 4559064779419159871)) (BT.node (BT.leaf 5278222349630702402) (BT.leaf 3970535633572408608)))) (BT.node (BT.node (BT.node (BT.leaf 185776310760705679) (BT.leaf 4523037631692803775)) (BT.node (BT.leaf 5386308190923391682) (BT.leaf 3682300309551261856))) (BT.node (BT.node (BT.leaf 512855224526638361) (BT.leaf 2937788705077075775)) (BT.node (BT.leaf 3692974522543379650) (BT.leaf 3679485516833826966))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 150309927050743824) (BT.leaf 4486216636571062336)) (BT.node (BT.leaf 5494193921099956805) (BT.leaf 3609962327003965854))) (BT.node (BT.node (BT.leaf 224620450261307673) (BT.leaf 2973816952331837119)) (BT.node (BT.leaf 3656946275288618306) (BT.leaf 3643457269562288406)))) (BT.node (BT.node (BT.node (BT.leaf 153124719734623770) (BT.leaf 3009013419040054848)) (BT.node (BT.leaf 3620667889138668997) (BT.leaf 3607147534286530964))) (BT.node (BT.node (BT.leaf 335241804056497827) (BT.leaf 2898663099181309624)) (BT.node (BT.leaf 3618665094331503802) (BT.leaf 3605175525796685836))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 39407089454090888) (BT.leaf 4339792989371763384)) (BT.node (BT.leaf 5059794984521957562) (BT.leaf 3756892853266426407))) (BT.node (BT.node (BT.leaf 114280580175301136) (BT.leaf 4450187289695619648)) (BT.node (BT.leaf 5061841759794233797) (BT.leaf 3898193252919880222)))) (BT.node (BT.node (BT.node (BT.leaf 77688270411205263) (BT.leaf 4414946842522290879)) (BT.node (BT.leaf 5098076165479072066) (BT.leaf 4114648622658562848))) (BT.node (BT.node (BT.leaf 117095372892736026) (BT.leaf 3045042765915497536)) (BT.node (BT.leaf 4053020050444392005) (BT.leaf 4039493648278301204))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 41658923628038927) (BT.leaf 4378918595267529535)) (BT.node (BT.leaf 5134104412733833410) (BT.leaf 3826422644486254368))) (BT.node (BT.node (BT.leaf 44473716345473817) (BT.leaf 3081907741502350015)) (BT.node (BT.leaf 3945178300732937922) (BT.leaf 3931689295048551062)))) (BT.node (BT.node (BT.node (BT.leaf 368737837393973017) (BT.leaf 3117934889228706111)) (BT.node (BT.leaf 3837092459440248642) (BT.leaf 3823603453722307350))) (BT.node (BT.node (BT.leaf 479359191189163171) (BT.leaf 3042787083484407480)) (BT.node (BT.leaf 4195128045691737786) (BT.leaf 4181638477156919820)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 6192539876133776) (BT.leaf 4342099249396452288)) (BT.node (BT.leaf 5169929800093401157) (BT.leaf 3754080263900834846))) (BT.node (BT.node (BT.leaf 261212760050568602) (BT.leaf 3189160152981054016)) (BT.node (BT.leaf 3908902663378835525) (BT.leaf 3895380659259255828)))) (BT.node (BT.node (BT.node (BT.leaf 80503063128640153) (BT.leaf 3226020730521395391)) (BT.node (BT.leaf 3801065311713892546) (BT.leaf 3787576305962396822))) (BT.node (BT.node (BT.leaf 83036376574331555) (BT.leaf 3186900072503452856)) (BT.node (BT.leaf 4051015056672692410) (BT.leaf 4037525488137874444))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 9007332593568666) (BT.leaf 3333277540046610496)) (BT.node (BT.leaf 3764785276313279045) (BT.leaf 3751267670240210452))) (BT.node (BT.node (BT.leaf 47007029791165219) (BT.leaf 3331013061522498232)) (BT.node (BT.leaf 3906902067653647034) (BT.leaf 3893412499118829068)))) (BT.node (BT.node (BT.node (BT.leaf 191124416923832483) (BT.leaf 3475126050541543608)) (BT.node (BT.leaf 3762789078634601658) (BT.leaf 3749299510099783692))) (BT.node (BT.node (BT.leaf 48977384693369514) (BT.leaf 2896692744279105201)) (BT.node (BT.leaf 3616694739429299379) (BT.leaf 3603205170894481413))))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 1407392063621633) (BT.leaf 4373851435783424561)) (BT.node (BT.leaf 5093852881169416243) (BT.leaf 3650775172114032814))) (BT.node (BT.node (BT.leaf 579847295496489992) (BT.leaf 4952284742045862968)) (BT.node (BT.leaf 5239947220374718522) (BT.leaf 4081152580496206503)))) (BT.node (BT.node (BT.node (BT.leaf 435729908363824648) (BT.leaf 4808171753026817592)) (BT.node (BT.leaf 5384060209393763898) (BT.leaf 3684833614230792359))) (BT.node (BT.node (BT.leaf 437981742537772047) (BT.leaf 4775236474889243711)) (BT.node (BT.leaf 5206168058472891970) (BT.leaf 3718341192423778336))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 291612521231159304) (BT.leaf 4664058764007772216)) (BT.node (BT.leaf 5528173198412809274) (BT.leaf 3648805366976031015))) (BT.node (BT.node (BT.leaf 330465448234912912) (BT.leaf 4666306200948903104)) (BT.node (BT.leaf 5241913740953322693) (BT.leaf 3645990578553628958)))) (BT.node (BT.node (BT.node (BT.leaf 293864355405106703) (BT.leaf 4631123485870198335)) (BT.node (BT.leaf 5350281047491937346) (BT.leaf 3862458579581610912))) (BT.node (BT.node (BT.leaf 296679148122541081) (BT.leaf 2901760470707019711)) (BT.node (BT.leaf 3729002774093042754) (BT.leaf 3715526399706343446)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 147495134098493960) (BT.leaf 4519945774988726840)) (BT.node (BT.leaf 5672286187431854650) (BT.leaf 3792926602458115751))) (BT.node (BT.node (BT.leaf 222379606908669200) (BT.leaf 4558220359622659392)) (BT.node (BT.leaf 5277940888713233221) (BT.leaf 3970254149837925662)))) (BT.node (BT.node (BT.node (BT.leaf 186352459148758672) (BT.leaf 4522193211862748864)) (BT.node (BT.leaf 5386026730039476933) (BT.leaf 3682018825808390302))) (BT.node (BT.node (BT.leaf 513424775844924698) (BT.leaf 2936944284601098048)) (BT.node (BT.leaf 3692693060963210437) (BT.leaf 3679204033090955412))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 149746968272441359) (BT.leaf 4487010496851152959)) (BT.node (BT.leaf 5494394036510982722) (BT.leaf 3610253152124610976))) (BT.node (BT.node (BT.leaf 225198797672616218) (BT.leaf 2972972531872636608)) (BT.node (BT.leaf 3656664813691671877) (BT.leaf 3643175785836194068)))) (BT.node (BT.node (BT.node (BT.leaf 152561760989875737) (BT.leaf 3009845212471303743)) (BT.node (BT.leaf 3620918032328758722) (BT.leaf 3607438359407176086))) (BT.node (BT.node (BT.leaf 155095074435566627) (BT.leaf 2934691900495175224)) (BT.node (BT.leaf 3654693345881166906) (BT.leaf 3641204876874754188))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 3377746965826056) (BT.leaf 4375821790685628984)) (BT.node (BT.leaf 5095823236071620666) (BT.leaf 3937039591477161127))) (BT.node (BT.node (BT.leaf 113717621489273359) (BT.leaf 4450975102661757503)) (BT.node (BT.leaf 5062047922519212482) (BT.leaf 3898487926331222560)))) (BT.node (BT.node (BT.node (BT.leaf 78261670020188816) (BT.leaf 4414102422734179008)) (BT.node (BT.leaf 5097794704553214277) (BT.leaf 4114367138856971038))) (BT.node (BT.node (BT.leaf 116532414206708249) (BT.leaf 3045880606660699199)) (BT.node (BT.leaf 4053264146320528962) (BT.leaf 4039790520712899094))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 42233422748650256) (BT.leaf 4378074175462640448)) (BT.node (BT.leaf 5133822951824752837) (BT.leaf 3826141160818880286))) (BT.node (BT.node (BT.leaf 45048215466085146) (BT.leaf 3081063321001206464)) (BT.node (BT.leaf 3944896839177934533) (BT.leaf 3931407811280513684)))) (BT.node (BT.node (BT.node (BT.leaf 369311786758770458) (BT.leaf 3117090468761116992)) (BT.node (BT.leaf 3836810997851690821) (BT.leaf 3823321969987824404))) (BT.node (BT.node (BT.leaf 119065727652399651) (BT.leaf 3078815884798273080)) (BT.node (BT.leaf 4231156297241400890) (BT.leaf 4217667828234988172)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 5629581139774351) (BT.leaf 4342890360897473471)) (BT.node (BT.leaf 5170132664283496514) (BT.leaf 3754370539265666080))) (BT.node (BT.node (BT.leaf 260649801339375001) (BT.leaf 3189993595679744575)) (BT.node (BT.leaf 3909151157301483586) (BT.leaf 3895673133647342614)))) (BT.node (BT.node (BT.node (BT.leaf 81076462737623706) (BT.leaf 3225176310087360704)) (BT.node (BT.leaf 3800783850091780293) (BT.leaf 3787294822261468308))) (BT.node (BT.node (BT.leaf 263183114785066915) (BT.leaf 3222928873817318456)) (BT.node (BT.leaf 4087043308222355514) (BT.leaf 4073554839215942796))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 8444373857209241) (BT.leaf 3334106584698789951)) (BT.node (BT.leaf 3765038168282438210) (BT.leaf 3751555746581786134))) (BT.node (BT.node (BT.leaf 407300501917732259) (BT.leaf 3367041862836363832)) (BT.node (BT.leaf 3942930319203310138) (BT.leaf 3929441850196897420)))) (BT.node (BT.node (BT.node (BT.leaf 10977687302900643) (BT.leaf 3511154851855409208)) (BT.node (BT.leaf 3798817330184264762) (BT.leaf 3785328861177852044))) (BT.node (BT.node (BT.leaf 12948042205104682) (BT.leaf 2932721545592970801)) (BT.node (BT.leaf 3652722990978962483) (BT.leaf 3639234521972549765)))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 1700416375294466) (BT.leaf 4337032623327087154)) (BT.node (BT.leaf 5057619567580479542) (BT.leaf 2893888397098231851))) (BT.node (BT.node (BT.leaf 580133722637732873) (BT.leaf 4915472526759955513)) (BT.node (BT.leaf 5203707309615351869) (BT.leaf 2891918042229581860)))) (BT.node (BT.node (BT.node (BT.leaf 436020733618687497) (BT.leaf 4771355139627290169)) (BT.node (BT.leaf 5347824696748017213) (BT.leaf 2927952886528944292))) (BT.node (BT.node (BT.leaf 438832777523366929) (BT.leaf 4773325494521171009)) (BT.node (BT.leaf 5205677668804396615) (BT.leaf 2889103249470269467))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 291907744599642121) (BT.leaf 4627237752494624825)) (BT.node (BT.leaf 5491942083880682557) (BT.leaf 2963979484533041444))) (BT.node (BT.node (BT.leaf 330746927640874129) (BT.leaf 4665237458466573505)) (BT.node (BT.leaf 5241707028472267975) (BT.leaf 2961161947331504411)))) (BT.node (BT.node (BT.node (BT.leaf 294719788504321553) (BT.leaf 4629208107388505665)) (BT.node (BT.leaf 5349795055937061959) (BT.leaf 3141308676952435611))) (BT.node (BT.node (BT.leaf 297532382164945947) (BT.leaf 2899799461796519873)) (BT.node (BT.leaf 3728474450694575175) (BT.leaf 2886288456752834577)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 147794755580596745) (BT.leaf 4483120365361959481)) (BT.node (BT.leaf 5636059471013347901) (BT.leaf 3000006082621024676))) (BT.node (BT.node (BT.leaf 222661086348184849) (BT.leaf 4557149418117074241)) (BT.node (BT.leaf 5277736375255434055) (BT.leaf 3249396721596837147)))) (BT.node (BT.node (BT.node (BT.leaf 186633938621828753) (BT.leaf 4521120071333908161)) (BT.node (BT.leaf 5385824415604933319) (BT.leaf 2925132600548337819))) (BT.node (BT.node (BT.leaf 513706255217331483) (BT.leaf 2935828812874587969)) (BT.node (BT.leaf 3692445116796114119) (BT.leaf 2922317807830902929))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 150606799485276177) (BT.leaf 4485090720255840321)) (BT.node (BT.leaf 5493912443069727303) (BT.leaf 2997191289819769243))) (BT.node (BT.node (BT.leaf 225480277179240731) (BT.leaf 2971858159657754305)) (BT.node (BT.leaf 3656415770012947783) (BT.leaf 2958347154614069521)))) (BT.node (BT.node (BT.node (BT.leaf 153419393145900571) (BT.leaf 3007887502146018881)) (BT.node (BT.leaf 3620386410345076167) (BT.leaf 2994376497102334353))) (BT.node (BT.node (BT.leaf 155390297770495012) (BT.leaf 2897829106902638137)) (BT.node (BT.leaf 3618416051156030525) (BT.leaf 2884318101858953225))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 3670771277498889) (BT.leaf 4339002978229291577)) (BT.node (BT.leaf 5059589922482683965) (BT.leaf 3036035429362248228))) (BT.node (BT.node (BT.leaf 114571405295880721) (BT.leaf 4449061373472672321)) (BT.node (BT.leaf 5061560281671729607) (BT.leaf 3033220636602935835)))) (BT.node (BT.node (BT.node (BT.leaf 78543149451315857) (BT.leaf 4413032030984407745)) (BT.node (BT.leaf 5097589641339601223) (BT.leaf 3105279334464170779))) (BT.node (BT.node (BT.leaf 117386198013315611) (BT.leaf 3043916848929186881)) (BT.node (BT.leaf 4052738571743073863) (BT.leaf 3030405843885500945))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 42514902196554513) (BT.leaf 4377002684201241409)) (BT.node (BT.leaf 5133618988122767559) (BT.leaf 3393514108729503515))) (BT.node (BT.node (BT.leaf 45329694913989403) (BT.leaf 3079946200007254721)) (BT.node (BT.leaf 3944650544278279879) (BT.leaf 3066435194963569297)))) (BT.node (BT.node (BT.node (BT.leaf 369593266198286107) (BT.leaf 3115975546790420801)) (BT.node (BT.leaf 3836562503928780615) (BT.leaf 3102464541746735889))) (BT.node (BT.node (BT.leaf 119359301694720548) (BT.leaf 3041946494035306041)) (BT.node (BT.leaf 4194885599686694461) (BT.leaf 3028435488991619593)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 6486663531596689) (BT.leaf 4340973333123173313)) (BT.node (BT.leaf 5169648322021228615) (BT.leaf 3177338023735602203))) (BT.node (BT.node (BT.leaf 261505234438589851) (BT.leaf 3188034236061852225)) (BT.node (BT.leaf 3908621184610408519) (BT.leaf 3174523231018167313)))) (BT.node (BT.node (BT.node (BT.leaf 81357942168750747) (BT.leaf 3224063587139920065)) (BT.node (BT.leaf 3800533157145614535) (BT.leaf 3210552582096235665))) (BT.node (BT.node (BT.leaf 83328305744775844) (BT.leaf 3186063881167971385)) (BT.node (BT.leaf 4050768212554029117) (BT.leaf 3172552876124285961))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 9301456249031579) (BT.leaf 3332151623194517569)) (BT.node (BT.leaf 3764503797477743175) (BT.leaf 3318640618150833681))) (BT.node (BT.node (BT.leaf 47300058448071460) (BT.leaf 3330181268300636729)) (BT.node (BT.leaf 3906650825421363773) (BT.leaf 3316670263256952329)))) (BT.node (BT.node (BT.node (BT.leaf 11277308709505956) (BT.leaf 3474298655433302073)) (BT.node (BT.leaf 3762533438288698429) (BT.leaf 3460787650389618697))) (BT.node (BT.node (BT.leaf 13241066516777515) (BT.leaf 2895858752000433714)) (BT.node (BT.leaf 3616445696253826102) (BT.leaf 2882347746956748802)))))))))

def checkCanon5511Step (bits : Nat) : Bool :=
  let v := getPack16 canon5511BT bits
  let idx := v % 128
  let rest := v / 128
  let mult := (rest % 4) + 1
  let rest := rest / 4
  let shift := rest % 5
  let rest := rest / 5
  let swb := rest % 2 == 1
  let rest := rest / 2
  let sw10 := rest % 2 == 1
  let comp := (rest / 2) % 2 == 1
  let p := perm5511 mult shift swb sw10
  let raw := fun (i j : Fin 12) =>
    let pi := p.app i; let pj := p.app j
    let a := adj5511 bits pi pj
    if comp && pi != pj then !a else a
  let sw := fun (i j : Fin 12) => (raw i j != raw 10 i) != raw 10 j
  let ext :=
    bi (sw 0 1) + 2 * bi (sw 0 2) + 4 * bi (sw 5 6) + 8 * bi (sw 5 7) +
    16 * bi (sw 0 5) + 32 * bi (sw 0 6) + 64 * bi (sw 0 7) + 128 * bi (sw 0 8) +
    256 * bi (sw 0 9) + 512 * bi (sw 11 0) + 1024 * bi (sw 11 5)
  idx < 72 && ext == reps72List.getD idx 9999

lemma checkCanon5511_0 : allMask 8 0 checkCanon5511Step = true := by decide
lemma checkCanon5511_1 : allMask 8 1 checkCanon5511Step = true := by decide
lemma checkCanon5511_2 : allMask 8 2 checkCanon5511Step = true := by decide
lemma checkCanon5511_3 : allMask 8 3 checkCanon5511Step = true := by decide
lemma checkCanon5511_4 : allMask 8 4 checkCanon5511Step = true := by decide
lemma checkCanon5511_5 : allMask 8 5 checkCanon5511Step = true := by decide
lemma checkCanon5511_6 : allMask 8 6 checkCanon5511Step = true := by decide
lemma checkCanon5511_7 : allMask 8 7 checkCanon5511Step = true := by decide
lemma checkCanon5511_ok : allMask 11 0 checkCanon5511Step = true := by
  change (((allMask 8 0 checkCanon5511Step && allMask 8 1 checkCanon5511Step) &&
           (allMask 8 2 checkCanon5511Step && allMask 8 3 checkCanon5511Step)) &&
          ((allMask 8 4 checkCanon5511Step && allMask 8 5 checkCanon5511Step) &&
           (allMask 8 6 checkCanon5511Step && allMask 8 7 checkCanon5511Step))) = true
  rw [checkCanon5511_0, checkCanon5511_1, checkCanon5511_2, checkCanon5511_3,
      checkCanon5511_4, checkCanon5511_5, checkCanon5511_6, checkCanon5511_7]; rfl

/-! ### Category 1: 13 Twin `≥ 3` Reps -/
def catTwin3List : List (Nat × Nat) := [(0, 4095), (1, 4064), (3, 31), (7, 31), (497, 992), (499, 31), (503, 31), (511, 1023), (512, 31), (513, 2016), (515, 2079), (516, 31), (524, 31)]

def inMask12 (mask : Nat) (i : Fin 12) : Bool := (ofMask mask).get i

def checkTwinPair (rows : Fin 12 → B12) (a b : Fin 12) : Bool :=
  let ra := rows a; let rb := rows b
  let w0 : Fin 12 := if a != 0 && b != 0 then 0 else if a != 1 && b != 1 then 1 else 2
  let c := ra.get w0 != rb.get w0
  (List.finRange 12).all fun w =>
    if w == a || w == b then true else (ra.get w != rb.get w) == c

def firstInMask (mask : Nat) : Fin 12 :=
  let ms := ofMask mask
  if ms.b0 then 0 else if ms.b1 then 1 else if ms.b2 then 2 else if ms.b3 then 3
  else if ms.b4 then 4 else if ms.b5 then 5 else if ms.b6 then 6 else if ms.b7 then 7
  else if ms.b8 then 8 else if ms.b9 then 9 else if ms.b10 then 10 else 11

def checkCatTwin3 : Bool :=
  catTwin3List.all fun (rep, maskS) =>
    let r := rows5511 rep
    let ms := ofMask maskS
    let s0 := firstInMask maskS
    3 ≤ popB12 ms && ms.get s0 &&
    ((List.finRange 12).all fun j =>
      if ms.get j then checkTwinPair r s0 j else true) &&
    ((List.finRange 12).all fun i =>
      (List.finRange 12).all fun j =>
        if ms.get i && !ms.get j then degHashGv r i != degHashGv r j else true)

lemma checkCatTwin3_ok : checkCatTwin3 = true := by decide

/-! ### Category 2: 17 Two-Fix Reps -/
def catTwoFixList : List Nat := [517, 518, 528, 529, 531, 532, 533, 534, 560, 561, 562, 563, 564, 565, 566, 568, 572]

def checkCatTwoFix : Bool :=
  catTwoFixList.all fun rep =>
    let r := rows5511 rep
    let d10 := degHashGv r 10
    let d11 := degHashGv r 11
    let d0 := degHashGv r 0
    (List.finRange 12).all fun i =>
      let di := degHashGv r i
      ((di == d10) == (i == 10)) &&
      ((di == d11) == (i == 11)) &&
      ((di == d0) == (i.val < 5))

lemma checkCatTwoFix_ok : checkCatTwoFix = true := by decide

/-! ### Category 3: 18 Central-Swap `(2, 5, 5)` Reps -/
def catCswapList : List Nat := [17, 19, 23, 49, 50, 51, 54, 55, 59, 113, 114, 115, 118, 119, 123, 241, 243, 247]

def checkCatCswap : Bool :=
  catCswapList.all fun rep =>
    let r := rows5511 rep
    let d10 := degHashGv r 10
    let d0 := degHashGv r 0
    checkTwinPair r 10 11 &&
    (List.finRange 12).all fun i =>
      let di := degHashGv r i
      ((di == d10) == (i == 10 || i == 11)) &&
      ((di == d0) == (i.val < 5))

lemma checkCatCswap_ok : checkCatCswap = true := by decide

/-! ### Category 4: 20 2-Twin `(2, 10)` Reps -/
def cat2TwinAllList : List Nat := [5, 6, 15, 16, 21, 22, 31, 48, 53, 63, 112, 117, 122, 127, 240, 245, 246, 496, 501, 502]

def checkCat2TwinHeader : Bool :=
  cat2TwinAllList.all fun rep =>
    let r := rows5511 rep
    let d10 := degHashGv r 10
    rep < 512 &&
    checkTwinPair r 10 11 &&
    (List.finRange 12).all fun i =>
      (degHashGv r i == d10) == (i == 10 || i == 11)

lemma checkCat2TwinHeader_ok : checkCat2TwinHeader = true := by decide

def pow5 (d : Nat) : Nat :=
  match d with
  | 0 => 1 | 1 => 5 | 2 => 25 | 3 => 125 | _ => 625

def deg4Hash10 (rows : Fin 12 → B12) (verts : List (Fin 12)) : Nat :=
  verts.foldl (fun acc u =>
    let ru := rows u
    let d := verts.countP fun v => v != u && ru.get v
    acc + pow5 d) 0

def deck4Key10 (rows : Fin 12 → B12) (mask : Nat) : Nat :=
  let m := ofMask mask
  let verts := (List.finRange 10).filterMap fun i =>
    let fi : Fin 12 := ⟨i.val, by omega⟩
    if m.get fi then some fi else none
  verts.foldl (fun acc v =>
    let sub := verts.filter fun u => u != v
    let h := deg4Hash10 rows sub
    acc + (h * h * h + 17 * h * h + 3 * h)) 0

def imgMask10 (p : Perm12) (mask : Nat) : Nat :=
  let m := ofMask mask
  let pow2 := fun (k : Nat) =>
    match k with
    | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16
    | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256 | _ => 512
  (List.finRange 10).foldl (fun acc i =>
    let fi : Fin 12 := ⟨i.val, by omega⟩
    if m.get fi then acc + pow2 (p.app fi).val else acc) 0

def isAut10 (rows : Fin 12 → B12) (p : Perm12) : Bool :=
  isPerm12 p && p.p10 == 10 && p.p11 == 11 &&
  (List.finRange 10).all fun i =>
    let fi : Fin 12 := ⟨i.val, by omega⟩
    (List.finRange 10).all fun j =>
      let fj : Fin 12 := ⟨j.val, by omega⟩
      (rows (p.app fi)).get (p.app fj) == (rows fi).get fj

def masks5Half : List Nat := [31, 47, 55, 59, 61, 62, 79, 87, 91, 93, 94, 103, 107, 109, 110, 115, 117, 118, 121, 122, 124, 143, 151, 155, 157, 158, 167, 171, 173, 174, 179, 181, 182, 185, 186, 188, 199, 203, 205, 206, 211, 213, 214, 217, 218, 220, 227, 229, 230, 233, 234, 236, 241, 242, 244, 248, 271, 279, 283, 285, 286, 295, 299, 301, 302, 307, 309, 310, 313, 314, 316, 327, 331, 333, 334, 339, 341, 342, 345, 346, 348, 355, 357, 358, 361, 362, 364, 369, 370, 372, 376, 391, 395, 397, 398, 403, 405, 406, 409, 410, 412, 419, 421, 422, 425, 426, 428, 433, 434, 436, 440, 451, 453, 454, 457, 458, 460, 465, 466, 468, 472, 481, 482, 484, 488, 496]

def check2TwinRep (rows : Fin 12 → B12) (wits : List Perm12) : Bool :=
  wits.all (isAut10 rows) &&
  masks5Half.all fun m =>
    deck4Key10 rows m != deck4Key10 rows (1023 - m) ||
    wits.any fun p => imgMask10 p m == 1023 - m

def rows5511Lit_5 (i : Fin 12) : B12 :=
  match i.val with
  | 0 => ⟨false, true, false, false, true, false, false, false, false, false, false, false⟩
  | 1 => ⟨true, false, true, false, false, false, false, false, false, false, false, false⟩
  | 2 => ⟨false, true, false, true, false, false, false, false, false, false, false, false⟩
  | 3 => ⟨false, false, true, false, true, false, false, false, false, false, false, false⟩
  | 4 => ⟨true, false, false, true, false, false, false, false, false, false, false, false⟩
  | 5 => ⟨false, false, false, false, false, false, true, false, false, true, false, false⟩
  | 6 => ⟨false, false, false, false, false, true, false, true, false, false, false, false⟩
  | 7 => ⟨false, false, false, false, false, false, true, false, true, false, false, false⟩
  | 8 => ⟨false, false, false, false, false, false, false, true, false, true, false, false⟩
  | 9 => ⟨false, false, false, false, false, true, false, false, true, false, false, false⟩
  | 10 => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
  | _ => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
lemma rows5511Lit_5_eq : ∀ i : Fin 12, rows5511Lit_5 i = rows5511 5 i := by decide
def wits_5 : List Perm12 := [⟨5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 10, 11⟩, ⟨6, 7, 8, 9, 5, 4, 0, 1, 2, 3, 10, 11⟩, ⟨7, 8, 9, 5, 6, 3, 4, 0, 1, 2, 10, 11⟩, ⟨8, 9, 5, 6, 7, 2, 3, 4, 0, 1, 10, 11⟩, ⟨9, 5, 6, 7, 8, 1, 2, 3, 4, 0, 10, 11⟩]
lemma check2Twin_5_ok : check2TwinRep rows5511Lit_5 wits_5 = true := by decide

def rows5511Lit_6 (i : Fin 12) : B12 :=
  match i.val with
  | 0 => ⟨false, false, true, true, false, false, false, false, false, false, false, false⟩
  | 1 => ⟨false, false, false, true, true, false, false, false, false, false, false, false⟩
  | 2 => ⟨true, false, false, false, true, false, false, false, false, false, false, false⟩
  | 3 => ⟨true, true, false, false, false, false, false, false, false, false, false, false⟩
  | 4 => ⟨false, true, true, false, false, false, false, false, false, false, false, false⟩
  | 5 => ⟨false, false, false, false, false, false, true, false, false, true, false, false⟩
  | 6 => ⟨false, false, false, false, false, true, false, true, false, false, false, false⟩
  | 7 => ⟨false, false, false, false, false, false, true, false, true, false, false, false⟩
  | 8 => ⟨false, false, false, false, false, false, false, true, false, true, false, false⟩
  | 9 => ⟨false, false, false, false, false, true, false, false, true, false, false, false⟩
  | 10 => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
  | _ => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
lemma rows5511Lit_6_eq : ∀ i : Fin 12, rows5511Lit_6 i = rows5511 6 i := by decide
def wits_6 : List Perm12 := [⟨5, 7, 9, 6, 8, 0, 3, 1, 4, 2, 10, 11⟩, ⟨6, 8, 5, 7, 9, 2, 0, 3, 1, 4, 10, 11⟩, ⟨7, 9, 6, 8, 5, 4, 2, 0, 3, 1, 10, 11⟩, ⟨8, 5, 7, 9, 6, 1, 4, 2, 0, 3, 10, 11⟩, ⟨9, 6, 8, 5, 7, 3, 1, 4, 2, 0, 10, 11⟩]
lemma check2Twin_6_ok : check2TwinRep rows5511Lit_6 wits_6 = true := by decide

def rows5511Lit_21 (i : Fin 12) : B12 :=
  match i.val with
  | 0 => ⟨false, true, false, false, true, true, false, false, false, false, false, false⟩
  | 1 => ⟨true, false, true, false, false, false, true, false, false, false, false, false⟩
  | 2 => ⟨false, true, false, true, false, false, false, true, false, false, false, false⟩
  | 3 => ⟨false, false, true, false, true, false, false, false, true, false, false, false⟩
  | 4 => ⟨true, false, false, true, false, false, false, false, false, true, false, false⟩
  | 5 => ⟨true, false, false, false, false, false, true, false, false, true, false, false⟩
  | 6 => ⟨false, true, false, false, false, true, false, true, false, false, false, false⟩
  | 7 => ⟨false, false, true, false, false, false, true, false, true, false, false, false⟩
  | 8 => ⟨false, false, false, true, false, false, false, true, false, true, false, false⟩
  | 9 => ⟨false, false, false, false, true, true, false, false, true, false, false, false⟩
  | 10 => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
  | _ => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
lemma rows5511Lit_21_eq : ∀ i : Fin 12, rows5511Lit_21 i = rows5511 21 i := by decide
def wits_21 : List Perm12 := [⟨5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 10, 11⟩, ⟨5, 9, 8, 7, 6, 0, 4, 3, 2, 1, 10, 11⟩, ⟨6, 5, 9, 8, 7, 1, 0, 4, 3, 2, 10, 11⟩, ⟨7, 6, 5, 9, 8, 2, 1, 0, 4, 3, 10, 11⟩, ⟨8, 7, 6, 5, 9, 3, 2, 1, 0, 4, 10, 11⟩, ⟨9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 10, 11⟩]
lemma check2Twin_21_ok : check2TwinRep rows5511Lit_21 wits_21 = true := by decide

def rows5511Lit_22 (i : Fin 12) : B12 :=
  match i.val with
  | 0 => ⟨false, false, true, true, false, true, false, false, false, false, false, false⟩
  | 1 => ⟨false, false, false, true, true, false, true, false, false, false, false, false⟩
  | 2 => ⟨true, false, false, false, true, false, false, true, false, false, false, false⟩
  | 3 => ⟨true, true, false, false, false, false, false, false, true, false, false, false⟩
  | 4 => ⟨false, true, true, false, false, false, false, false, false, true, false, false⟩
  | 5 => ⟨true, false, false, false, false, false, true, false, false, true, false, false⟩
  | 6 => ⟨false, true, false, false, false, true, false, true, false, false, false, false⟩
  | 7 => ⟨false, false, true, false, false, false, true, false, true, false, false, false⟩
  | 8 => ⟨false, false, false, true, false, false, false, true, false, true, false, false⟩
  | 9 => ⟨false, false, false, false, true, true, false, false, true, false, false, false⟩
  | 10 => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
  | _ => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
lemma rows5511Lit_22_eq : ∀ i : Fin 12, rows5511Lit_22 i = rows5511 22 i := by decide
def wits_22 : List Perm12 := [⟨1, 2, 6, 4, 7, 3, 0, 5, 9, 8, 10, 11⟩, ⟨1, 5, 3, 6, 0, 4, 9, 8, 7, 2, 10, 11⟩, ⟨7, 9, 6, 8, 5, 2, 4, 1, 3, 0, 10, 11⟩, ⟨1, 7, 4, 6, 2, 3, 8, 9, 5, 0, 10, 11⟩, ⟨1, 9, 3, 4, 8, 6, 5, 0, 2, 7, 10, 11⟩, ⟨2, 8, 0, 7, 3, 4, 9, 5, 6, 1, 10, 11⟩, ⟨3, 2, 8, 0, 7, 1, 4, 9, 5, 6, 10, 11⟩, ⟨4, 3, 9, 1, 8, 2, 0, 5, 6, 7, 10, 11⟩, ⟨4, 7, 1, 2, 6, 9, 8, 3, 0, 5, 10, 11⟩, ⟨4, 8, 1, 9, 3, 2, 7, 6, 5, 0, 10, 11⟩, ⟨5, 7, 9, 6, 8, 0, 2, 4, 1, 3, 10, 11⟩, ⟨6, 8, 5, 7, 9, 1, 3, 0, 2, 4, 10, 11⟩, ⟨6, 9, 7, 5, 8, 1, 4, 2, 0, 3, 10, 11⟩, ⟨7, 4, 6, 2, 1, 8, 9, 5, 0, 3, 10, 11⟩, ⟨8, 6, 9, 7, 5, 3, 1, 4, 2, 0, 10, 11⟩]
lemma check2Twin_22_ok : check2TwinRep rows5511Lit_22 wits_22 = true := by decide

def rows5511Lit_31 (i : Fin 12) : B12 :=
  match i.val with
  | 0 => ⟨false, true, true, true, true, true, false, false, false, false, false, false⟩
  | 1 => ⟨true, false, true, true, true, false, true, false, false, false, false, false⟩
  | 2 => ⟨true, true, false, true, true, false, false, true, false, false, false, false⟩
  | 3 => ⟨true, true, true, false, true, false, false, false, true, false, false, false⟩
  | 4 => ⟨true, true, true, true, false, false, false, false, false, true, false, false⟩
  | 5 => ⟨true, false, false, false, false, false, true, true, true, true, false, false⟩
  | 6 => ⟨false, true, false, false, false, true, false, true, true, true, false, false⟩
  | 7 => ⟨false, false, true, false, false, true, true, false, true, true, false, false⟩
  | 8 => ⟨false, false, false, true, false, true, true, true, false, true, false, false⟩
  | 9 => ⟨false, false, false, false, true, true, true, true, true, false, false, false⟩
  | 10 => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
  | _ => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
lemma rows5511Lit_31_eq : ∀ i : Fin 12, rows5511Lit_31 i = rows5511 31 i := by decide
def wits_31 : List Perm12 := [⟨5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 10, 11⟩, ⟨5, 7, 6, 9, 8, 0, 2, 1, 4, 3, 10, 11⟩, ⟨6, 5, 8, 7, 9, 1, 0, 3, 2, 4, 10, 11⟩, ⟨7, 9, 5, 8, 6, 2, 4, 0, 3, 1, 10, 11⟩, ⟨8, 6, 9, 5, 7, 3, 1, 4, 0, 2, 10, 11⟩, ⟨9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 10, 11⟩, ⟨5, 8, 9, 6, 7, 0, 3, 4, 1, 2, 10, 11⟩, ⟨6, 5, 7, 9, 8, 1, 0, 2, 4, 3, 10, 11⟩, ⟨6, 5, 9, 8, 7, 1, 0, 4, 3, 2, 10, 11⟩, ⟨7, 6, 5, 9, 8, 2, 1, 0, 4, 3, 10, 11⟩, ⟨7, 8, 5, 6, 9, 2, 3, 0, 1, 4, 10, 11⟩, ⟨5, 6, 8, 7, 9, 0, 1, 3, 2, 4, 10, 11⟩, ⟨5, 7, 6, 8, 9, 0, 2, 1, 3, 4, 10, 11⟩, ⟨5, 9, 7, 8, 6, 0, 4, 2, 3, 1, 10, 11⟩, ⟨8, 6, 7, 5, 9, 3, 1, 2, 0, 4, 10, 11⟩, ⟨9, 6, 7, 8, 5, 4, 1, 2, 3, 0, 10, 11⟩]
lemma check2Twin_31_ok : check2TwinRep rows5511Lit_31 wits_31 = true := by decide

def rows5511Lit_48 (i : Fin 12) : B12 :=
  match i.val with
  | 0 => ⟨false, false, false, false, false, true, true, false, false, false, false, false⟩
  | 1 => ⟨false, false, false, false, false, false, true, true, false, false, false, false⟩
  | 2 => ⟨false, false, false, false, false, false, false, true, true, false, false, false⟩
  | 3 => ⟨false, false, false, false, false, false, false, false, true, true, false, false⟩
  | 4 => ⟨false, false, false, false, false, true, false, false, false, true, false, false⟩
  | 5 => ⟨true, false, false, false, true, false, false, false, false, false, false, false⟩
  | 6 => ⟨true, true, false, false, false, false, false, false, false, false, false, false⟩
  | 7 => ⟨false, true, true, false, false, false, false, false, false, false, false, false⟩
  | 8 => ⟨false, false, true, true, false, false, false, false, false, false, false, false⟩
  | 9 => ⟨false, false, false, true, true, false, false, false, false, false, false, false⟩
  | 10 => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
  | _ => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
lemma rows5511Lit_48_eq : ∀ i : Fin 12, rows5511Lit_48 i = rows5511 48 i := by decide
def wits_48 : List Perm12 := [⟨5, 9, 8, 7, 6, 0, 4, 3, 2, 1, 10, 11⟩, ⟨6, 5, 9, 8, 7, 1, 0, 4, 3, 2, 10, 11⟩, ⟨7, 6, 5, 9, 8, 2, 1, 0, 4, 3, 10, 11⟩, ⟨8, 7, 6, 5, 9, 3, 2, 1, 0, 4, 10, 11⟩, ⟨9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 10, 11⟩]
lemma check2Twin_48_ok : check2TwinRep rows5511Lit_48 wits_48 = true := by decide

def rows5511Lit_53 (i : Fin 12) : B12 :=
  match i.val with
  | 0 => ⟨false, true, false, false, true, true, true, false, false, false, false, false⟩
  | 1 => ⟨true, false, true, false, false, false, true, true, false, false, false, false⟩
  | 2 => ⟨false, true, false, true, false, false, false, true, true, false, false, false⟩
  | 3 => ⟨false, false, true, false, true, false, false, false, true, true, false, false⟩
  | 4 => ⟨true, false, false, true, false, true, false, false, false, true, false, false⟩
  | 5 => ⟨true, false, false, false, true, false, true, false, false, true, false, false⟩
  | 6 => ⟨true, true, false, false, false, true, false, true, false, false, false, false⟩
  | 7 => ⟨false, true, true, false, false, false, true, false, true, false, false, false⟩
  | 8 => ⟨false, false, true, true, false, false, false, true, false, true, false, false⟩
  | 9 => ⟨false, false, false, true, true, true, false, false, true, false, false, false⟩
  | 10 => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
  | _ => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
lemma rows5511Lit_53_eq : ∀ i : Fin 12, rows5511Lit_53 i = rows5511 53 i := by decide
def wits_53 : List Perm12 := [⟨5, 9, 8, 7, 6, 0, 4, 3, 2, 1, 10, 11⟩, ⟨6, 5, 9, 8, 7, 1, 0, 4, 3, 2, 10, 11⟩, ⟨7, 6, 5, 9, 8, 2, 1, 0, 4, 3, 10, 11⟩, ⟨8, 7, 6, 5, 9, 3, 2, 1, 0, 4, 10, 11⟩, ⟨9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 10, 11⟩]
lemma check2Twin_53_ok : check2TwinRep rows5511Lit_53 wits_53 = true := by decide

def rows5511Lit_63 (i : Fin 12) : B12 :=
  match i.val with
  | 0 => ⟨false, true, true, true, true, true, true, false, false, false, false, false⟩
  | 1 => ⟨true, false, true, true, true, false, true, true, false, false, false, false⟩
  | 2 => ⟨true, true, false, true, true, false, false, true, true, false, false, false⟩
  | 3 => ⟨true, true, true, false, true, false, false, false, true, true, false, false⟩
  | 4 => ⟨true, true, true, true, false, true, false, false, false, true, false, false⟩
  | 5 => ⟨true, false, false, false, true, false, true, true, true, true, false, false⟩
  | 6 => ⟨true, true, false, false, false, true, false, true, true, true, false, false⟩
  | 7 => ⟨false, true, true, false, false, true, true, false, true, true, false, false⟩
  | 8 => ⟨false, false, true, true, false, true, true, true, false, true, false, false⟩
  | 9 => ⟨false, false, false, true, true, true, true, true, true, false, false, false⟩
  | 10 => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
  | _ => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
lemma rows5511Lit_63_eq : ∀ i : Fin 12, rows5511Lit_63 i = rows5511 63 i := by decide
def wits_63 : List Perm12 := [⟨5, 9, 8, 7, 6, 0, 4, 3, 2, 1, 10, 11⟩, ⟨6, 5, 9, 8, 7, 1, 0, 4, 3, 2, 10, 11⟩, ⟨7, 6, 5, 9, 8, 2, 1, 0, 4, 3, 10, 11⟩, ⟨8, 7, 6, 5, 9, 3, 2, 1, 0, 4, 10, 11⟩, ⟨9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 10, 11⟩]
lemma check2Twin_63_ok : check2TwinRep rows5511Lit_63 wits_63 = true := by decide

def rows5511Lit_112 (i : Fin 12) : B12 :=
  match i.val with
  | 0 => ⟨false, false, false, false, false, true, true, true, false, false, false, false⟩
  | 1 => ⟨false, false, false, false, false, false, true, true, true, false, false, false⟩
  | 2 => ⟨false, false, false, false, false, false, false, true, true, true, false, false⟩
  | 3 => ⟨false, false, false, false, false, true, false, false, true, true, false, false⟩
  | 4 => ⟨false, false, false, false, false, true, true, false, false, true, false, false⟩
  | 5 => ⟨true, false, false, true, true, false, false, false, false, false, false, false⟩
  | 6 => ⟨true, true, false, false, true, false, false, false, false, false, false, false⟩
  | 7 => ⟨true, true, true, false, false, false, false, false, false, false, false, false⟩
  | 8 => ⟨false, true, true, true, false, false, false, false, false, false, false, false⟩
  | 9 => ⟨false, false, true, true, true, false, false, false, false, false, false, false⟩
  | 10 => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
  | _ => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
lemma rows5511Lit_112_eq : ∀ i : Fin 12, rows5511Lit_112 i = rows5511 112 i := by decide
def wits_112 : List Perm12 := [⟨5, 9, 8, 7, 6, 0, 4, 3, 2, 1, 10, 11⟩, ⟨6, 5, 9, 8, 7, 1, 0, 4, 3, 2, 10, 11⟩, ⟨7, 6, 5, 9, 8, 2, 1, 0, 4, 3, 10, 11⟩, ⟨8, 7, 6, 5, 9, 3, 2, 1, 0, 4, 10, 11⟩, ⟨9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 10, 11⟩]
lemma check2Twin_112_ok : check2TwinRep rows5511Lit_112 wits_112 = true := by decide

def rows5511Lit_117 (i : Fin 12) : B12 :=
  match i.val with
  | 0 => ⟨false, true, false, false, true, true, true, true, false, false, false, false⟩
  | 1 => ⟨true, false, true, false, false, false, true, true, true, false, false, false⟩
  | 2 => ⟨false, true, false, true, false, false, false, true, true, true, false, false⟩
  | 3 => ⟨false, false, true, false, true, true, false, false, true, true, false, false⟩
  | 4 => ⟨true, false, false, true, false, true, true, false, false, true, false, false⟩
  | 5 => ⟨true, false, false, true, true, false, true, false, false, true, false, false⟩
  | 6 => ⟨true, true, false, false, true, true, false, true, false, false, false, false⟩
  | 7 => ⟨true, true, true, false, false, false, true, false, true, false, false, false⟩
  | 8 => ⟨false, true, true, true, false, false, false, true, false, true, false, false⟩
  | 9 => ⟨false, false, true, true, true, true, false, false, true, false, false, false⟩
  | 10 => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
  | _ => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
lemma rows5511Lit_117_eq : ∀ i : Fin 12, rows5511Lit_117 i = rows5511 117 i := by decide
def wits_117 : List Perm12 := [⟨1, 0, 4, 9, 2, 8, 7, 6, 5, 3, 10, 11⟩, ⟨2, 7, 0, 4, 3, 9, 8, 1, 6, 5, 10, 11⟩, ⟨3, 8, 7, 0, 5, 4, 9, 2, 1, 6, 10, 11⟩, ⟨5, 9, 8, 7, 6, 0, 4, 3, 2, 1, 10, 11⟩, ⟨6, 4, 9, 8, 1, 7, 0, 5, 3, 2, 10, 11⟩, ⟨4, 3, 8, 1, 0, 6, 5, 9, 2, 7, 10, 11⟩, ⟨6, 5, 3, 2, 7, 1, 0, 4, 9, 8, 10, 11⟩, ⟨7, 6, 5, 9, 8, 2, 1, 0, 4, 3, 10, 11⟩, ⟨8, 7, 6, 5, 9, 3, 2, 1, 0, 4, 10, 11⟩, ⟨9, 2, 1, 6, 5, 4, 3, 8, 7, 0, 10, 11⟩]
lemma check2Twin_117_ok : check2TwinRep rows5511Lit_117 wits_117 = true := by decide

def rows5511Lit_122 (i : Fin 12) : B12 :=
  match i.val with
  | 0 => ⟨false, false, true, true, false, true, true, true, false, false, false, false⟩
  | 1 => ⟨false, false, false, true, true, false, true, true, true, false, false, false⟩
  | 2 => ⟨true, false, false, false, true, false, false, true, true, true, false, false⟩
  | 3 => ⟨true, true, false, false, false, true, false, false, true, true, false, false⟩
  | 4 => ⟨false, true, true, false, false, true, true, false, false, true, false, false⟩
  | 5 => ⟨true, false, false, true, true, false, false, true, true, false, false, false⟩
  | 6 => ⟨true, true, false, false, true, false, false, false, true, true, false, false⟩
  | 7 => ⟨true, true, true, false, false, true, false, false, false, true, false, false⟩
  | 8 => ⟨false, true, true, true, false, true, true, false, false, false, false, false⟩
  | 9 => ⟨false, false, true, true, true, false, true, true, false, false, false, false⟩
  | 10 => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
  | _ => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
lemma rows5511Lit_122_eq : ∀ i : Fin 12, rows5511Lit_122 i = rows5511 122 i := by decide
def wits_122 : List Perm12 := [⟨5, 9, 8, 7, 6, 0, 4, 3, 2, 1, 10, 11⟩, ⟨6, 5, 9, 8, 7, 1, 0, 4, 3, 2, 10, 11⟩, ⟨7, 6, 5, 9, 8, 2, 1, 0, 4, 3, 10, 11⟩, ⟨8, 7, 6, 5, 9, 3, 2, 1, 0, 4, 10, 11⟩, ⟨9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 10, 11⟩]
lemma check2Twin_122_ok : check2TwinRep rows5511Lit_122 wits_122 = true := by decide

def rows5511Lit_127 (i : Fin 12) : B12 :=
  match i.val with
  | 0 => ⟨false, true, true, true, true, true, true, true, false, false, false, false⟩
  | 1 => ⟨true, false, true, true, true, false, true, true, true, false, false, false⟩
  | 2 => ⟨true, true, false, true, true, false, false, true, true, true, false, false⟩
  | 3 => ⟨true, true, true, false, true, true, false, false, true, true, false, false⟩
  | 4 => ⟨true, true, true, true, false, true, true, false, false, true, false, false⟩
  | 5 => ⟨true, false, false, true, true, false, true, true, true, true, false, false⟩
  | 6 => ⟨true, true, false, false, true, true, false, true, true, true, false, false⟩
  | 7 => ⟨true, true, true, false, false, true, true, false, true, true, false, false⟩
  | 8 => ⟨false, true, true, true, false, true, true, true, false, true, false, false⟩
  | 9 => ⟨false, false, true, true, true, true, true, true, true, false, false, false⟩
  | 10 => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
  | _ => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
lemma rows5511Lit_127_eq : ∀ i : Fin 12, rows5511Lit_127 i = rows5511 127 i := by decide
def wits_127 : List Perm12 := [⟨5, 9, 8, 7, 6, 0, 4, 3, 2, 1, 10, 11⟩, ⟨6, 5, 9, 8, 7, 1, 0, 4, 3, 2, 10, 11⟩, ⟨7, 6, 5, 9, 8, 2, 1, 0, 4, 3, 10, 11⟩, ⟨8, 7, 6, 5, 9, 3, 2, 1, 0, 4, 10, 11⟩, ⟨9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 10, 11⟩]
lemma check2Twin_127_ok : check2TwinRep rows5511Lit_127 wits_127 = true := by decide

def rows5511Lit_240 (i : Fin 12) : B12 :=
  match i.val with
  | 0 => ⟨false, false, false, false, false, true, true, true, true, false, false, false⟩
  | 1 => ⟨false, false, false, false, false, false, true, true, true, true, false, false⟩
  | 2 => ⟨false, false, false, false, false, true, false, true, true, true, false, false⟩
  | 3 => ⟨false, false, false, false, false, true, true, false, true, true, false, false⟩
  | 4 => ⟨false, false, false, false, false, true, true, true, false, true, false, false⟩
  | 5 => ⟨true, false, true, true, true, false, false, false, false, false, false, false⟩
  | 6 => ⟨true, true, false, true, true, false, false, false, false, false, false, false⟩
  | 7 => ⟨true, true, true, false, true, false, false, false, false, false, false, false⟩
  | 8 => ⟨true, true, true, true, false, false, false, false, false, false, false, false⟩
  | 9 => ⟨false, true, true, true, true, false, false, false, false, false, false, false⟩
  | 10 => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
  | _ => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
lemma rows5511Lit_240_eq : ∀ i : Fin 12, rows5511Lit_240 i = rows5511 240 i := by decide
def wits_240 : List Perm12 := [⟨5, 9, 6, 7, 8, 0, 2, 3, 4, 1, 10, 11⟩, ⟨6, 5, 9, 8, 7, 1, 0, 4, 3, 2, 10, 11⟩, ⟨7, 6, 5, 9, 8, 2, 1, 0, 4, 3, 10, 11⟩, ⟨8, 7, 6, 5, 9, 3, 2, 1, 0, 4, 10, 11⟩, ⟨9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 10, 11⟩, ⟨5, 9, 8, 7, 6, 0, 4, 3, 2, 1, 10, 11⟩, ⟨6, 7, 9, 5, 8, 3, 0, 1, 4, 2, 10, 11⟩, ⟨6, 8, 9, 7, 5, 4, 0, 3, 1, 2, 10, 11⟩, ⟨7, 5, 8, 9, 6, 1, 4, 0, 2, 3, 10, 11⟩, ⟨7, 8, 6, 9, 5, 4, 2, 0, 1, 3, 10, 11⟩, ⟨9, 6, 5, 8, 7, 2, 1, 4, 3, 0, 10, 11⟩, ⟨8, 5, 6, 7, 9, 1, 2, 3, 0, 4, 10, 11⟩, ⟨9, 5, 7, 6, 8, 1, 3, 2, 4, 0, 10, 11⟩, ⟨9, 7, 8, 5, 6, 3, 4, 1, 2, 0, 10, 11⟩, ⟨5, 9, 6, 8, 7, 0, 2, 4, 3, 1, 10, 11⟩, ⟨8, 6, 5, 7, 9, 2, 1, 3, 0, 4, 10, 11⟩]
lemma check2Twin_240_ok : check2TwinRep rows5511Lit_240 wits_240 = true := by decide

def rows5511Lit_245 (i : Fin 12) : B12 :=
  match i.val with
  | 0 => ⟨false, true, false, false, true, true, true, true, true, false, false, false⟩
  | 1 => ⟨true, false, true, false, false, false, true, true, true, true, false, false⟩
  | 2 => ⟨false, true, false, true, false, true, false, true, true, true, false, false⟩
  | 3 => ⟨false, false, true, false, true, true, true, false, true, true, false, false⟩
  | 4 => ⟨true, false, false, true, false, true, true, true, false, true, false, false⟩
  | 5 => ⟨true, false, true, true, true, false, true, false, false, true, false, false⟩
  | 6 => ⟨true, true, false, true, true, true, false, true, false, false, false, false⟩
  | 7 => ⟨true, true, true, false, true, false, true, false, true, false, false, false⟩
  | 8 => ⟨true, true, true, true, false, false, false, true, false, true, false, false⟩
  | 9 => ⟨false, true, true, true, true, true, false, false, true, false, false, false⟩
  | 10 => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
  | _ => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
lemma rows5511Lit_245_eq : ∀ i : Fin 12, rows5511Lit_245 i = rows5511 245 i := by decide
def wits_245 : List Perm12 := [⟨5, 9, 8, 7, 6, 0, 4, 3, 2, 1, 10, 11⟩, ⟨6, 5, 9, 8, 7, 1, 0, 4, 3, 2, 10, 11⟩, ⟨7, 6, 5, 9, 8, 2, 1, 0, 4, 3, 10, 11⟩, ⟨8, 7, 6, 5, 9, 3, 2, 1, 0, 4, 10, 11⟩, ⟨9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 10, 11⟩]
lemma check2Twin_245_ok : check2TwinRep rows5511Lit_245 wits_245 = true := by decide

def rows5511Lit_246 (i : Fin 12) : B12 :=
  match i.val with
  | 0 => ⟨false, false, true, true, false, true, true, true, true, false, false, false⟩
  | 1 => ⟨false, false, false, true, true, false, true, true, true, true, false, false⟩
  | 2 => ⟨true, false, false, false, true, true, false, true, true, true, false, false⟩
  | 3 => ⟨true, true, false, false, false, true, true, false, true, true, false, false⟩
  | 4 => ⟨false, true, true, false, false, true, true, true, false, true, false, false⟩
  | 5 => ⟨true, false, true, true, true, false, true, false, false, true, false, false⟩
  | 6 => ⟨true, true, false, true, true, true, false, true, false, false, false, false⟩
  | 7 => ⟨true, true, true, false, true, false, true, false, true, false, false, false⟩
  | 8 => ⟨true, true, true, true, false, false, false, true, false, true, false, false⟩
  | 9 => ⟨false, true, true, true, true, true, false, false, true, false, false, false⟩
  | 10 => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
  | _ => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
lemma rows5511Lit_246_eq : ∀ i : Fin 12, rows5511Lit_246 i = rows5511 246 i := by decide
def wits_246 : List Perm12 := [⟨1, 0, 4, 8, 5, 9, 3, 6, 7, 2, 10, 11⟩, ⟨3, 2, 1, 5, 7, 6, 0, 8, 9, 4, 10, 11⟩, ⟨7, 5, 8, 6, 9, 1, 4, 2, 0, 3, 10, 11⟩, ⟨2, 3, 4, 8, 6, 7, 0, 5, 9, 1, 10, 11⟩, ⟨2, 3, 7, 5, 1, 4, 9, 8, 0, 6, 10, 11⟩, ⟨2, 6, 8, 4, 3, 9, 5, 0, 7, 1, 10, 11⟩, ⟨2, 6, 9, 0, 1, 8, 7, 4, 5, 3, 10, 11⟩, ⟨3, 4, 8, 6, 2, 0, 5, 9, 1, 7, 10, 11⟩, ⟨3, 7, 5, 1, 2, 9, 8, 0, 6, 4, 10, 11⟩, ⟨4, 3, 7, 9, 0, 2, 5, 6, 1, 8, 10, 11⟩, ⟨5, 7, 3, 2, 1, 9, 4, 6, 0, 8, 10, 11⟩, ⟨5, 7, 9, 6, 8, 3, 0, 2, 4, 1, 10, 11⟩, ⟨5, 8, 6, 9, 7, 4, 2, 0, 3, 1, 10, 11⟩, ⟨6, 8, 5, 7, 9, 4, 1, 3, 0, 2, 10, 11⟩, ⟨9, 6, 8, 5, 7, 2, 4, 1, 3, 0, 10, 11⟩]
lemma check2Twin_246_ok : check2TwinRep rows5511Lit_246 wits_246 = true := by decide

def rows5511Lit_501 (i : Fin 12) : B12 :=
  match i.val with
  | 0 => ⟨false, true, false, false, true, true, true, true, true, true, false, false⟩
  | 1 => ⟨true, false, true, false, false, true, true, true, true, true, false, false⟩
  | 2 => ⟨false, true, false, true, false, true, true, true, true, true, false, false⟩
  | 3 => ⟨false, false, true, false, true, true, true, true, true, true, false, false⟩
  | 4 => ⟨true, false, false, true, false, true, true, true, true, true, false, false⟩
  | 5 => ⟨true, true, true, true, true, false, true, false, false, true, false, false⟩
  | 6 => ⟨true, true, true, true, true, true, false, true, false, false, false, false⟩
  | 7 => ⟨true, true, true, true, true, false, true, false, true, false, false, false⟩
  | 8 => ⟨true, true, true, true, true, false, false, true, false, true, false, false⟩
  | 9 => ⟨true, true, true, true, true, true, false, false, true, false, false, false⟩
  | 10 => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
  | _ => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
lemma rows5511Lit_501_eq : ∀ i : Fin 12, rows5511Lit_501 i = rows5511 501 i := by decide
def wits_501 : List Perm12 := [⟨5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 10, 11⟩, ⟨6, 7, 8, 9, 5, 4, 0, 1, 2, 3, 10, 11⟩, ⟨7, 8, 9, 5, 6, 3, 4, 0, 1, 2, 10, 11⟩, ⟨8, 9, 5, 6, 7, 2, 3, 4, 0, 1, 10, 11⟩, ⟨9, 5, 6, 7, 8, 1, 2, 3, 4, 0, 10, 11⟩]
lemma check2Twin_501_ok : check2TwinRep rows5511Lit_501 wits_501 = true := by decide

def rows5511Lit_502 (i : Fin 12) : B12 :=
  match i.val with
  | 0 => ⟨false, false, true, true, false, true, true, true, true, true, false, false⟩
  | 1 => ⟨false, false, false, true, true, true, true, true, true, true, false, false⟩
  | 2 => ⟨true, false, false, false, true, true, true, true, true, true, false, false⟩
  | 3 => ⟨true, true, false, false, false, true, true, true, true, true, false, false⟩
  | 4 => ⟨false, true, true, false, false, true, true, true, true, true, false, false⟩
  | 5 => ⟨true, true, true, true, true, false, true, false, false, true, false, false⟩
  | 6 => ⟨true, true, true, true, true, true, false, true, false, false, false, false⟩
  | 7 => ⟨true, true, true, true, true, false, true, false, true, false, false, false⟩
  | 8 => ⟨true, true, true, true, true, false, false, true, false, true, false, false⟩
  | 9 => ⟨true, true, true, true, true, true, false, false, true, false, false, false⟩
  | 10 => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
  | _ => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
lemma rows5511Lit_502_eq : ∀ i : Fin 12, rows5511Lit_502 i = rows5511 502 i := by decide
def wits_502 : List Perm12 := [⟨5, 7, 9, 6, 8, 0, 3, 1, 4, 2, 10, 11⟩, ⟨6, 8, 5, 7, 9, 2, 0, 3, 1, 4, 10, 11⟩, ⟨7, 9, 6, 8, 5, 4, 2, 0, 3, 1, 10, 11⟩, ⟨8, 5, 7, 9, 6, 1, 4, 2, 0, 3, 10, 11⟩, ⟨9, 6, 8, 5, 7, 3, 1, 4, 2, 0, 10, 11⟩]
lemma check2Twin_502_ok : check2TwinRep rows5511Lit_502 wits_502 = true := by decide

/-! ### Category 5: 4 Deck-Invariant Reps (58, 255, 540, 569) -/

def rows5511Lit_58 (i : Fin 12) : B12 :=
  match i.val with
  | 0 => ⟨false, false, true, true, false, true, true, false, false, false, false, false⟩
  | 1 => ⟨false, false, false, true, true, false, true, true, false, false, false, false⟩
  | 2 => ⟨true, false, false, false, true, false, false, true, true, false, false, false⟩
  | 3 => ⟨true, true, false, false, false, false, false, false, true, true, false, false⟩
  | 4 => ⟨false, true, true, false, false, true, false, false, false, true, false, false⟩
  | 5 => ⟨true, false, false, false, true, false, false, true, true, false, false, false⟩
  | 6 => ⟨true, true, false, false, false, false, false, false, true, true, false, false⟩
  | 7 => ⟨false, true, true, false, false, true, false, false, false, true, false, false⟩
  | 8 => ⟨false, false, true, true, false, true, true, false, false, false, false, false⟩
  | 9 => ⟨false, false, false, true, true, false, true, true, false, false, false, false⟩
  | 10 => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
  | _ => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
lemma rows5511Lit_58_eq : ∀ i : Fin 12, rows5511Lit_58 i = rows5511 58 i := by decide
def gens_58 : List Perm12 := [⟨1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 10, 11⟩, ⟨0, 1, 4, 10, 2, 7, 11, 5, 8, 9, 6, 3⟩]
def bfs_58 : BT Nat := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 2533347805429760) (BT.leaf 4780916501592027682)) (BT.node (BT.leaf 4197980755107854657) (BT.leaf 3621512340314407458))) (BT.node (BT.node (BT.leaf 4195421057814436153) (BT.leaf 3616989877444424250)) (BT.node (BT.leaf 2387225703269143050) (BT.leaf 2459565876494602762)))) (BT.node (BT.node (BT.node (BT.leaf 3537913000905224497) (BT.leaf 5852764381915005497)) (BT.node (BT.leaf 4697607703700259137) (BT.leaf 5276320187098417490))) (BT.node (BT.node (BT.leaf 5854997554052866594) (BT.leaf 5348361150637158946)) (BT.node (BT.leaf 4116625553156026665) (BT.leaf 4123380952480690473))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 1304392571805116970) (BT.leaf 5925102454499850545)) (BT.node (BT.leaf 5355424589696092746) (BT.leaf 4195730089167634753))) (BT.node (BT.node (BT.leaf 5350885702215805498) (BT.leaf 5936353688266879561)) (BT.node (BT.leaf 4202494357313043034) (BT.leaf 5355407031601347146)))) (BT.node (BT.node (BT.node (BT.leaf 3038296016907024929) (BT.leaf 3047003049351067937)) (BT.node (BT.leaf 4778963901817702986) (BT.leaf 7660941108648759890))) (BT.node (BT.node (BT.leaf 4197981858242896418) (BT.leaf 4765136310171742754)) (BT.node (BT.leaf 4202476765262729802) (BT.leaf 4778928476926390842)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 5280752038911291970) (BT.leaf 3546911438696696361)) (BT.node (BT.leaf 2382704442988892433) (BT.leaf 2389477537695207697))) (BT.node (BT.node (BT.leaf 5283031571732445769) (BT.leaf 5283049198143552058)) (BT.node (BT.leaf 1243293875258931761) (BT.leaf 4195684974561735218)))) (BT.node (BT.node (BT.node (BT.leaf 3551423937496367441) (BT.leaf 5857275777833845314)) (BT.node (BT.leaf 5274077183663493473) (BT.leaf 6429232895612770641))) (BT.node (BT.node (BT.leaf 5857275777700153937) (BT.leaf 5861771611909734986)) (BT.node (BT.leaf 4123389989478875466) (BT.leaf 4123671326747083073))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 5918031319125279257) (BT.leaf 4693095101685643545)) (BT.node (BT.leaf 3619278068129612345) (BT.leaf 3546920303105485113))) (BT.node (BT.node (BT.leaf 5357641205541913170) (BT.leaf 5355124418862528850)) (BT.node (BT.leaf 4197955436278325818) (BT.leaf 5350903329163719226)))) (BT.node (BT.node (BT.node (BT.leaf 3544650946003417410) (BT.leaf 5850493954427009594)) (BT.node (BT.leaf 4704363103140799041) (BT.leaf 4127893520536641857))) (BT.node (BT.node (BT.leaf 4202176423166888521) (BT.leaf 5861752954567672393)) (BT.node (BT.leaf 5355116756640354930) (BT.leaf 5929343232461390394))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 2380470235495997729) (BT.leaf 4769937873694181681)) (BT.node (BT.leaf 4188683284783378737) (BT.leaf 3036035425025276225))) (BT.node (BT.node (BT.leaf 5346100623566780721) (BT.leaf 4121419462643632449)) (BT.node (BT.leaf 1885339366042767882) (BT.leaf 1880835628977492490)))) (BT.node (BT.node (BT.node (BT.leaf 5913526551401087249) (BT.leaf 5918355748053203249)) (BT.node (BT.leaf 4760659129156065874) (BT.leaf 5269847228882768193))) (BT.node (BT.node (BT.leaf 4125879042494306858) (BT.leaf 6499303607311675690)) (BT.node (BT.leaf 4110170220814553682) (BT.leaf 4771909095773583946))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 1304392572208818730) (BT.leaf 4121401900672303425)) (BT.node (BT.leaf 3621521106208963130) (BT.leaf 6499302611298116177))) (BT.node (BT.node (BT.leaf 3040539093625356602) (BT.leaf 5922868208485352001)) (BT.node (BT.leaf 4774442645579782474) (BT.leaf 5353163719179387473)))) (BT.node (BT.node (BT.node (BT.leaf 2459599957730670881) (BT.leaf 4116625622162291001)) (BT.node (BT.leaf 2459627655976344146) (BT.leaf 6429259318267370065))) (BT.node (BT.node (BT.leaf 5339326669749105194) (BT.leaf 4116634383491412522)) (BT.node (BT.leaf 3609971836205548090) (BT.leaf 3042509482768871994)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 16044284834359874) (BT.leaf 4119150070927608369)) (BT.node (BT.leaf 3033800182847914321) (BT.leaf 5274324577520073266))) (BT.node (BT.node (BT.leaf 5348334866108856897) (BT.leaf 5355371607248488762)) (BT.node (BT.leaf 1880844695923991098) (BT.leaf 4195413227551203874)))) (BT.node (BT.node (BT.node (BT.leaf 11540475693646402) (BT.leaf 5920308447167466050)) (BT.node (BT.leaf 4763182542973194841) (BT.leaf 5276602765898043954))) (BT.node (BT.node (BT.leaf 5852728128502381138) (BT.leaf 6499329996263410258)) (BT.node (BT.leaf 723445709922783802) (BT.leaf 4195738614945696322))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 1306379454145708593) (BT.leaf 4116616825663996209)) (BT.node (BT.leaf 3544950012642935345) (BT.leaf 3621503514558671153))) (BT.node (BT.node (BT.leaf 3047294557777183314) (BT.leaf 6435997091697877337)) (BT.node (BT.leaf 4197964262300861018) (BT.leaf 3618970200712567321)))) (BT.node (BT.node (BT.node (BT.leaf 1308613593457113410) (BT.leaf 4118868557279347002)) (BT.node (BT.leaf 3546920372242309721) (BT.leaf 5278863361803118921))) (BT.node (BT.node (BT.leaf 2968190124996837961) (BT.leaf 4123389920759401034)) (BT.node (BT.leaf 3617008706866270810) (BT.leaf 4774468999633324625)))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 2552039503108377) (BT.leaf 5276576411827712554)) (BT.node (BT.leaf 4774160032149879105) (BT.leaf 4771908198244888873))) (BT.node (BT.node (BT.leaf 6429197572995881257) (BT.leaf 6438223602058344761)) (BT.node (BT.leaf 4708875463696132425) (BT.leaf 6508327363665279273)))) (BT.node (BT.node (BT.node (BT.leaf 1808513151674165545) (BT.leaf 3626007010688514618)) (BT.node (BT.leaf 3553684567492737337) (BT.leaf 6438223743925963073))) (BT.node (BT.node (BT.leaf 2968198920551409961) (BT.leaf 4695610925890746665)) (BT.node (BT.leaf 5350594430267118153) (BT.leaf 4704336546972643649))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 667167481039237641) (BT.leaf 4195712461949708842)) (BT.node (BT.leaf 5353162928082207041) (BT.leaf 5355424657861321033))) (BT.node (BT.node (BT.leaf 664616644130703689) (BT.leaf 4780898908852857402)) (BT.node (BT.leaf 4781205770979066193) (BT.leaf 5934119618212411969)))) (BT.node (BT.node (BT.node (BT.leaf 1826536380903797289) (BT.leaf 3616998707509737769)) (BT.node (BT.leaf 3553711058851023185) (BT.leaf 5355151974833211729))) (BT.node (BT.node (BT.leaf 1817538046076265034) (BT.leaf 4776684476487049801)) (BT.node (BT.leaf 3549181036332202297) (BT.leaf 4781198143668763210)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 4697817577008285994) (BT.leaf 3542689318070528314)) (BT.node (BT.leaf 2389495129882308905) (BT.leaf 2389477537696256297))) (BT.node (BT.node (BT.leaf 5280779771901987154) (BT.leaf 5931567544602798409)) (BT.node (BT.leaf 4702058354971316521) (BT.leaf 5278573086172057897)))) (BT.node (BT.node (BT.node (BT.leaf 4125915503128621626) (BT.leaf 6503824863549600314)) (BT.node (BT.leaf 5278580885950189906) (BT.leaf 4774451476149440850))) (BT.node (BT.node (BT.leaf 2974954393546349138) (BT.leaf 6515075071489952330)) (BT.node (BT.leaf 4125615400743946593) (BT.leaf 3551441636786522386))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 3542362690252517913) (BT.leaf 5848234359247157809)) (BT.node (BT.leaf 2384974075641024825) (BT.leaf 4197989554941665609))) (BT.node (BT.node (BT.leaf 5283004083673844297) (BT.leaf 5864023445410493001)) (BT.node (BT.leaf 1243293943844639058) (BT.leaf 4774143544057205057)))) (BT.node (BT.node (BT.node (BT.leaf 1313143717997658690) (BT.leaf 1883113954509728298)) (BT.node (BT.leaf 4702120064540297793) (BT.leaf 4130154115890233665))) (BT.node (BT.node (BT.leaf 1315678161019226706) (BT.leaf 5927073810128450106)) (BT.node (BT.leaf 4130145392945351258) (BT.leaf 4780934192429613641))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 2552039923587353) (BT.leaf 16398401112525122)) (BT.node (BT.leaf 2398775111233644841) (BT.leaf 5278827111860296009))) (BT.node (BT.node (BT.leaf 1810756155931703593) (BT.leaf 4693359195065495857)) (BT.node (BT.leaf 4697581211939330361) (BT.leaf 4702366252452098377)))) (BT.node (BT.node (BT.node (BT.leaf 1229836956857938482) (BT.leaf 4188983352389351746)) (BT.node (BT.leaf 1229844717999051090) (BT.leaf 5276629257390477633))) (BT.node (BT.node (BT.leaf 4188675660932266289) (BT.leaf 4188974556296393010)) (BT.node (BT.leaf 2387225841097066817) (BT.leaf 2970732268474741058))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 669128937842491705) (BT.leaf 5924812076457470257)) (BT.node (BT.leaf 2392046138726373697) (BT.leaf 5922903431644864841))) (BT.node (BT.node (BT.leaf 666886002576013649) (BT.leaf 4711137159787135305)) (BT.node (BT.leaf 4769665297469753673) (BT.leaf 4706905311329999433)))) (BT.node (BT.node (BT.node (BT.leaf 4116898300622874913) (BT.leaf 4774423816709482794)) (BT.node (BT.leaf 4195756550574920001) (BT.leaf 5353180521091977545))) (BT.node (BT.node (BT.leaf 1808504493155883337) (BT.leaf 2459574707351075378)) (BT.node (BT.leaf 1808549577024950617) (BT.leaf 4204753780962118210)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 14146566536448314) (BT.leaf 5341904822635481658)) (BT.node (BT.leaf 3036035631301673282) (BT.leaf 3621512310232855098))) (BT.node (BT.node (BT.leaf 1817511765961951569) (BT.leaf 5862069721408627042)) (BT.node (BT.leaf 2975219409652107601) (BT.leaf 3551433837125912866)))) (BT.node (BT.node (BT.node (BT.leaf 16380740207522362) (BT.leaf 4200232525126847050)) (BT.node (BT.leaf 3042791031145388370) (BT.leaf 5353172790134073946))) (BT.node (BT.node (BT.leaf 4195439788167940690) (BT.leaf 4197981927770311242)) (BT.node (BT.leaf 2393981279881218386) (BT.leaf 4197990723980249690))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 3540437483898100017) (BT.leaf 4188992114138892849)) (BT.node (BT.leaf 3036078443266134321) (BT.leaf 3621538698528704826))) (BT.node (BT.node (BT.leaf 3553693363587864929) (BT.leaf 5857294469145643610)) (BT.node (BT.leaf 2972686130566746465) (BT.leaf 4699834150205672033)))) (BT.node (BT.node (BT.node (BT.leaf 1302148400926575170) (BT.leaf 1883122785366192690)) (BT.node (BT.leaf 3033537501959115081) (BT.leaf 5350911089900143170))) (BT.node (BT.node (BT.leaf 1315634146999157329) (BT.leaf 3621230835543460418)) (BT.node (BT.leaf 2468335822294372946) (BT.leaf 3621530035984949842))))))))
def reps_58 : List Nat := [109, 31, 180, 183, 53, 55, 191, 63, 36, 11, 1, 37, 1055, 45, 181, 5, 15, 7, 365, 3, 0]
lemma gens_58_perm : gens_58.all isPerm12 = true := by decide
lemma gens_58_T : gens_58.all (presT12 rows5511Lit_58) = true := by decide
lemma bfs_58_0 : allMask 10 0 (checkBFS_step rows5511Lit_58 gens_58 bfs_58 reps_58) = true := by decide
lemma bfs_58_1 : allMask 10 1 (checkBFS_step rows5511Lit_58 gens_58 bfs_58 reps_58) = true := by decide
lemma bfs_58_ok : checkBFS rows5511Lit_58 gens_58 bfs_58 reps_58 = true :=
  checkBFS_of_halves _ _ _ _ bfs_58_0 bfs_58_1
lemma keys_58_ok : checkSortedDeckKeys rows5511Lit_58 reps_58 = true := by decide

def rows5511Lit_255 (i : Fin 12) : B12 :=
  match i.val with
  | 0 => ⟨false, true, true, true, true, true, true, true, true, false, false, false⟩
  | 1 => ⟨true, false, true, true, true, false, true, true, true, true, false, false⟩
  | 2 => ⟨true, true, false, true, true, true, false, true, true, true, false, false⟩
  | 3 => ⟨true, true, true, false, true, true, true, false, true, true, false, false⟩
  | 4 => ⟨true, true, true, true, false, true, true, true, false, true, false, false⟩
  | 5 => ⟨true, false, true, true, true, false, true, true, true, true, false, false⟩
  | 6 => ⟨true, true, false, true, true, true, false, true, true, true, false, false⟩
  | 7 => ⟨true, true, true, false, true, true, true, false, true, true, false, false⟩
  | 8 => ⟨true, true, true, true, false, true, true, true, false, true, false, false⟩
  | 9 => ⟨false, true, true, true, true, true, true, true, true, false, false, false⟩
  | 10 => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
  | _ => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
lemma rows5511Lit_255_eq : ∀ i : Fin 12, rows5511Lit_255 i = rows5511 255 i := by decide
def gens_255 : List Perm12 := [⟨9, 1, 2, 3, 4, 5, 6, 7, 8, 0, 10, 11⟩, ⟨1, 0, 2, 3, 4, 9, 6, 7, 8, 5, 10, 11⟩, ⟨1, 2, 3, 4, 10, 6, 7, 8, 11, 5, 0, 9⟩]
def bfs_255 : BT Nat := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 18923982389116928) (BT.leaf 4119141209720691243)) (BT.node (BT.leaf 723183170379909641) (BT.leaf 4842296604815999762))) (BT.node (BT.node (BT.leaf 4272301289989356347) (BT.leaf 4119141209720691251)) (BT.node (BT.leaf 7152027684179098433) (BT.leaf 4193812343586771474)))) (BT.node (BT.node (BT.node (BT.leaf 4272591526834094915) (BT.leaf 4700123256918253867)) (BT.node (BT.leaf 6576182693284365129) (BT.leaf 5421026818107075099))) (BT.node (BT.node (BT.leaf 4837757030680980083) (BT.leaf 2531903816049302075)) (BT.node (BT.leaf 4848436307276405618) (BT.leaf 5988409932886799122))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 4270321928541782859) (BT.leaf 4848761870324209939)) (BT.node (BT.leaf 3693807403381508939) (BT.leaf 3695558951307006739))) (BT.node (BT.node (BT.leaf 8303005158276746091) (BT.leaf 3551725212001245459)) (BT.node (BT.leaf 3705102643787010897) (BT.leaf 3687088313307197971)))) (BT.node (BT.node (BT.node (BT.leaf 6001973783744959331) (BT.leaf 4135265857250142507)) (BT.node (BT.leaf 6578390452771441497) (BT.leaf 4193734655950938915))) (BT.node (BT.node (BT.leaf 4274860850244950635) (BT.leaf 5418438807178648083)) (BT.node (BT.leaf 4269732758081835794) (BT.leaf 6003618413020320530)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 21130736585150994) (BT.leaf 5355678405218214155)) (BT.node (BT.leaf 3101029717458358809) (BT.leaf 3121640140906318619))) (BT.node (BT.node (BT.leaf 7719806731441357642) (BT.leaf 3558742153914687755)) (BT.node (BT.leaf 3126442936005434185) (BT.leaf 3110635128486976027)))) (BT.node (BT.node (BT.node (BT.leaf 6580396030432004946) (BT.leaf 4709420723773579554)) (BT.node (BT.leaf 7157155780507683665) (BT.leaf 7150381620650990363))) (BT.node (BT.node (BT.leaf 4837511529792426859) (BT.leaf 5990380257694916875)) (BT.node (BT.leaf 4848489285560703819) (BT.leaf 6005931750052272923))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 4179414444596740947) (BT.leaf 3551734073076164890)) (BT.node (BT.leaf 2536137141877164875) (BT.leaf 3110627595114926883))) (BT.node (BT.node (BT.leaf 4193532135910034266) (BT.leaf 2968480537249523994)) (BT.node (BT.leaf 2536137244957954883) (BT.leaf 2531914845425707555)))) (BT.node (BT.node (BT.node (BT.leaf 7073548951631381339) (BT.leaf 3542698393474380074)) (BT.node (BT.leaf 3123900840294435643) (BT.leaf 3110635129424525867))) (BT.node (BT.node (BT.leaf 4767697146186715915) (BT.leaf 6497096853817527051)) (BT.node (BT.leaf 4272301178589631321) (BT.leaf 6008746767185699601))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 3693579907284742963) (BT.leaf 4704644517721756475)) (BT.node (BT.leaf 7726271786949096249) (BT.leaf 5348976989220063819))) (BT.node (BT.node (BT.leaf 6573622901096461099) (BT.leaf 3693579804205527859)) (BT.node (BT.leaf 7157094165040009787) (BT.leaf 5924831936000897849)))) (BT.node (BT.node (BT.node (BT.leaf 4272591526835217003) (BT.leaf 3695838235550503747)) (BT.node (BT.leaf 4270348480566350698) (BT.leaf 5418766290501462859))) (BT.node (BT.node (BT.leaf 3684835217099659827) (BT.leaf 4272591595553571651)) (BT.node (BT.leaf 3691011203042319122) (BT.leaf 4269785500547763017))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 8877205280178979683) (BT.leaf 4270040522250402107)) (BT.node (BT.leaf 4860284710074532681) (BT.leaf 4193752033388620339))) (BT.node (BT.node (BT.leaf 6001973474774629179) (BT.leaf 4700415761675076427)) (BT.node (BT.leaf 3696069099203007297) (BT.leaf 4772472252157084489)))) (BT.node (BT.node (BT.node (BT.leaf 3700659628565812067) (BT.leaf 4846499213003077955)) (BT.node (BT.leaf 3691037832375913291) (BT.leaf 5424923521676692275))) (BT.node (BT.node (BT.leaf 2543217997159537171) (BT.leaf 4849059872639240819)) (BT.node (BT.leaf 2533586275303232274) (BT.leaf 4848498052262611778)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 8305265852697230146) (BT.leaf 4709420792105087299)) (BT.node (BT.leaf 4281625002294983489) (BT.leaf 4268077859400667691))) (BT.node (BT.node (BT.leaf 6566902750297930562) (BT.leaf 5278846903222156098)) (BT.node (BT.leaf 3121939344833780547) (BT.leaf 7152642251989072705)))) (BT.node (BT.node (BT.node (BT.leaf 4277086262186953571) (BT.leaf 5427736136277766467)) (BT.node (BT.leaf 4270330861806375761) (BT.leaf 5427210470831108651))) (BT.node (BT.node (BT.leaf 3108111680696111883) (BT.leaf 4779237586277974354)) (BT.node (BT.leaf 3112333968303856459) (BT.leaf 4272301178724504379))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 5348714202201211730) (BT.leaf 3547201851367829818)) (BT.node (BT.leaf 3117119223703493449) (BT.leaf 3110635128753437227))) (BT.node (BT.node (BT.leaf 4186741556123421507) (BT.leaf 4121700976274651474)) (BT.node (BT.leaf 2536137107517952835) (BT.leaf 3112895759691498035)))) (BT.node (BT.node (BT.node (BT.leaf 4195731231646894915) (BT.leaf 5925130973637456186)) (BT.node (BT.leaf 3693861270861859667) (BT.leaf 5430025384481086251))) (BT.node (BT.node (BT.leaf 2531633508155802379) (BT.leaf 5357677459091966779)) (BT.node (BT.leaf 2533603755685397321) (BT.leaf 4274561808721922897)))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 18932848195156795) (BT.leaf 5278844639622867251)) (BT.node (BT.leaf 7136309074941131585) (BT.leaf 4846809103750357539))) (BT.node (BT.node (BT.leaf 4272591526835217003) (BT.leaf 3547201855525366083)) (BT.node (BT.leaf 4269741549476717418) (BT.leaf 5416470441385224995)))) (BT.node (BT.node (BT.node (BT.leaf 6001683478180150051) (BT.leaf 4272301289989356339)) (BT.node (BT.leaf 6578443229329562435) (BT.leaf 5348942964238400321))) (BT.node (BT.node (BT.leaf 3121939346042792747) (BT.leaf 4272301289989356347)) (BT.node (BT.leaf 3112360430674858801) (BT.leaf 4846254983965004609))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 6576173905647192923) (BT.leaf 4709465979421864243)) (BT.node (BT.leaf 7157111835475528531) (BT.leaf 4772455969936071467))) (BT.node (BT.node (BT.leaf 3700660728077439843) (BT.leaf 4844238616793327939)) (BT.node (BT.leaf 3691029036282749771) (BT.leaf 5424914691222872867)))) (BT.node (BT.node (BT.node (BT.leaf 5425503994964034395) (BT.leaf 4121702281812003691)) (BT.node (BT.leaf 4774698767649819451) (BT.leaf 4193750869452470865))) (BT.node (BT.node (BT.leaf 3119677615461061443) (BT.leaf 6575881504407304555)) (BT.node (BT.leaf 3112316415176690506) (BT.leaf 5432241870938395443)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 7154832547334210378) (BT.leaf 5283638506581338410)) (BT.node (BT.leaf 7735876948462879563) (BT.leaf 7729103003354551075))) (BT.node (BT.node (BT.leaf 4265545787450739555) (BT.leaf 5418438597099596074)) (BT.node (BT.leaf 4270330853079526225) (BT.leaf 5427210436336626467)))) (BT.node (BT.node (BT.node (BT.leaf 6004225514970170186) (BT.leaf 4700413661401989962)) (BT.node (BT.leaf 4272600219176356675) (BT.leaf 4268077859533437513))) (BT.node (BT.node (BT.leaf 3698356117882755898) (BT.leaf 5360201933075919178)) (BT.node (BT.leaf 3114576937802748755) (BT.leaf 4851022526260392491))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 7652270299975730003) (BT.leaf 4121419707458468146)) (BT.node (BT.leaf 3702622222999049027) (BT.leaf 3689356512129139251))) (BT.node (BT.node (BT.leaf 4193479431830522691) (BT.leaf 5922879139461343786)) (BT.node (BT.leaf 3693861270861859665) (BT.leaf 5430025384481086243)))) (BT.node (BT.node (BT.node (BT.leaf 4263293953564689219) (BT.leaf 3542979593570038106)) (BT.node (BT.leaf 3112895793380674363) (BT.leaf 3110635128753437227))) (BT.node (BT.node (BT.leaf 3617009814582541123) (BT.leaf 5925157361900211002)) (BT.node (BT.leaf 3114858413046184769) (BT.leaf 4853564743712658257))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 18932848196278883) (BT.leaf 23161570017368907)) (BT.node (BT.leaf 723209585925643106) (BT.leaf 4830483623670670163))) (BT.node (BT.node (BT.leaf 3121939380402531115) (BT.leaf 3695840537685932859)) (BT.node (BT.leaf 3112316453833614129) (BT.leaf 3691081740362797889)))) (BT.node (BT.node (BT.node (BT.leaf 2547738124627878691) (BT.leaf 3693579907284742963)) (BT.node (BT.leaf 2533656709145254697) (BT.leaf 4267551253845334841))) (BT.node (BT.node (BT.leaf 2531913712492812835) (BT.leaf 3696138368132461363)) (BT.node (BT.leaf 1885067752466747922) (BT.leaf 3691072948145439289))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 3126459472034876251) (BT.leaf 4272299022247149899)) (BT.node (BT.leaf 734433507325203283) (BT.leaf 4846219799878128443))) (BT.node (BT.node (BT.leaf 1969017874992026443) (BT.leaf 4274859750468569963)) (BT.node (BT.leaf 1954882553504146251) (BT.leaf 4269794330463523658)))) (BT.node (BT.node (BT.node (BT.leaf 2545477493290392139) (BT.leaf 6001681313517159267)) (BT.node (BT.leaf 732172842429403986) (BT.leaf 4853538149139307323))) (BT.node (BT.node (BT.leaf 1950931733210929683) (BT.leaf 5999720746845424187)) (BT.node (BT.leaf 729884483703083794) (BT.leaf 4277077426766433090)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 27886137827345243) (BT.leaf 4848989533793630539)) (BT.node (BT.leaf 3677490470170352457) (BT.leaf 4848489045446310451))) (BT.node (BT.node (BT.leaf 2536145938354428730) (BT.leaf 4205019872189694794)) (BT.node (BT.leaf 2533612585869257555) (BT.leaf 3693579796289379139)))) (BT.node (BT.node (BT.node (BT.leaf 3124138403794477874) (BT.leaf 4785984218987707202)) (BT.node (BT.leaf 2535855555367623515) (BT.leaf 4272301143825267251))) (BT.node (BT.node (BT.leaf 1376741506761315083) (BT.leaf 4200516237496369467)) (BT.node (BT.leaf 1376168755442359115) (BT.leaf 3693579795615662651))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 18633815393780555) (BT.leaf 5350913259280216386)) (BT.node (BT.leaf 3101029855437996875) (BT.leaf 4851304001776472875))) (BT.node (BT.node (BT.leaf 1957415793799609155) (BT.leaf 4783459744735249219)) (BT.node (BT.leaf 1954882372980783937) (BT.leaf 3695840426017309513)))) (BT.node (BT.node (BT.node (BT.leaf 16373150632850251) (BT.leaf 5350939647543493442)) (BT.node (BT.leaf 2524569068505740089) (BT.leaf 4274843361008044873))) (BT.node (BT.node (BT.leaf 3134755349672715) (BT.leaf 4772508540202074939)) (BT.node (BT.leaf 2553242548513337) (BT.leaf 3695840537686459209))))))))
def reps_255 : List Nat := [1023, 35, 255, 3, 39, 15, 63, 1, 0, 7, 34, 511, 102, 127, 1055, 31]
lemma gens_255_perm : gens_255.all isPerm12 = true := by decide
lemma gens_255_T : gens_255.all (presT12 rows5511Lit_255) = true := by decide
lemma bfs_255_0 : allMask 10 0 (checkBFS_step rows5511Lit_255 gens_255 bfs_255 reps_255) = true := by decide
lemma bfs_255_1 : allMask 10 1 (checkBFS_step rows5511Lit_255 gens_255 bfs_255 reps_255) = true := by decide
lemma bfs_255_ok : checkBFS rows5511Lit_255 gens_255 bfs_255 reps_255 = true :=
  checkBFS_of_halves _ _ _ _ bfs_255_0 bfs_255_1
lemma keys_255_ok : checkSortedDeckKeys rows5511Lit_255 reps_255 = true := by decide

def rows5511Lit_540 (i : Fin 12) : B12 :=
  match i.val with
  | 0 => ⟨false, false, false, false, false, true, false, false, false, false, false, true⟩
  | 1 => ⟨false, false, false, false, false, false, true, false, false, false, false, true⟩
  | 2 => ⟨false, false, false, false, false, false, false, true, false, false, false, true⟩
  | 3 => ⟨false, false, false, false, false, false, false, false, true, false, false, true⟩
  | 4 => ⟨false, false, false, false, false, false, false, false, false, true, false, true⟩
  | 5 => ⟨true, false, false, false, false, false, true, true, true, true, false, false⟩
  | 6 => ⟨false, true, false, false, false, true, false, true, true, true, false, false⟩
  | 7 => ⟨false, false, true, false, false, true, true, false, true, true, false, false⟩
  | 8 => ⟨false, false, false, true, false, true, true, true, false, true, false, false⟩
  | 9 => ⟨false, false, false, false, true, true, true, true, true, false, false, false⟩
  | 10 => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
  | _ => ⟨true, true, true, true, true, false, false, false, false, false, false, false⟩
lemma rows5511Lit_540_eq : ∀ i : Fin 12, rows5511Lit_540 i = rows5511 540 i := by decide
def gens_540 : List Perm12 := [⟨1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 10, 11⟩, ⟨0, 1, 2, 3, 10, 5, 6, 7, 8, 11, 4, 9⟩]
def bfs_540 : BT Nat := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 2613612154257408) (BT.leaf 2387269683986895104)) (BT.node (BT.leaf 2394016424910201121) (BT.leaf 3042534771402549802))) (BT.node (BT.node (BT.leaf 3618995523840193049) (BT.leaf 3618995523840193074)) (BT.node (BT.leaf 1238834358621640985) (BT.leaf 1241323653635392058)))) (BT.node (BT.node (BT.node (BT.leaf 7084532823129403921) (BT.leaf 2387270715200582194)) (BT.node (BT.leaf 6440527113009314097) (BT.leaf 6433762883267084858))) (BT.node (BT.node (BT.leaf 5931893892877199889) (BT.leaf 5927100228606974273)) (BT.node (BT.leaf 4706614627137556753) (BT.leaf 5355143075242578241))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 5262800351601963529) (BT.leaf 2387252194879025714)) (BT.node (BT.leaf 7010188417359229233) (BT.leaf 6429233959958821434))) (BT.node (BT.node (BT.leaf 5350620750782999082) (BT.leaf 5348368950549365049)) (BT.node (BT.leaf 1822015222915864873) (BT.leaf 1822051545454299450)))) (BT.node (BT.node (BT.node (BT.leaf 2380541944939493641) (BT.leaf 2380523184257055033)) (BT.node (BT.leaf 2396233075651584305) (BT.leaf 2394034052261302586))) (BT.node (BT.node (BT.leaf 5911346293124966665) (BT.leaf 5924857190794476089)) (BT.node (BT.leaf 2380470304079679753) (BT.leaf 2394026286020890937)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 80543521701888) (BT.leaf 6426990990597357617)) (BT.node (BT.leaf 4693095204765382945) (BT.leaf 7001471522458708522))) (BT.node (BT.node (BT.leaf 4121419527067154730) (BT.leaf 4769937907516584498)) (BT.node (BT.leaf 2385000395200614681) (BT.leaf 1808549572727355962)))) (BT.node (BT.node (BT.node (BT.leaf 2982026482113722674) (BT.leaf 2387225841381814834)) (BT.node (BT.leaf 2963739405256309041) (BT.leaf 2387252264676964922))) (BT.node (BT.node (BT.leaf 5931884070688078114) (BT.leaf 5933836936484632897)) (BT.node (BT.leaf 2963730367705069841) (BT.leaf 2387252229239814458))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 20547673304137728) (BT.leaf 2387243364009455921)) (BT.node (BT.leaf 2965947052272990497) (BT.leaf 2387287276460780074))) (BT.node (BT.node (BT.leaf 5353172647997946154) (BT.leaf 5359646679719031346)) (BT.node (BT.leaf 2965947052271417625) (BT.leaf 2387261987945003578)))) (BT.node (BT.node (BT.node (BT.leaf 18385320479358976) (BT.leaf 2463804661576053041)) (BT.node (BT.leaf 4125668108583123233) (BT.leaf 3044786605576497706))) (BT.node (BT.node (BT.leaf 7399859285524480) (BT.leaf 3544668572144972081)) (BT.node (BT.leaf 2604816061235200) (BT.leaf 3040265345042557482))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 2396550837867520289) (BT.leaf 2403032420124266762)) (BT.node (BT.leaf 2396559633960542497) (BT.leaf 6438275279373799713))) (BT.node (BT.node (BT.leaf 1817829485227677977) (BT.leaf 3619269336729532986)) (BT.node (BT.leaf 1887318659294116145) (BT.leaf 1243293944497901873)))) (BT.node (BT.node (BT.node (BT.leaf 5859554003657570874) (BT.leaf 2400789451182324282)) (BT.node (BT.leaf 6436306092165249329) (BT.leaf 6436014615015012657))) (BT.node (BT.node (BT.leaf 4123345698717569297) (BT.leaf 5283084381572448577)) (BT.node (BT.leaf 4709148146892085834) (BT.leaf 5859553930089927001))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 5281088807952331322) (BT.leaf 2398503600449466938)) (BT.node (BT.leaf 6431757377950855473) (BT.leaf 6433780612336267569))) (BT.node (BT.node (BT.leaf 5350603192806746674) (BT.leaf 5280824890667649353)) (BT.node (BT.leaf 2473093232478278193) (BT.leaf 1822068102552178993)))) (BT.node (BT.node (BT.node (BT.leaf 2398766350174144842) (BT.leaf 2400789451703931217)) (BT.node (BT.leaf 3045095607803992625) (BT.leaf 2387287449046966577))) (BT.node (BT.node (BT.leaf 5933836901973297674) (BT.leaf 5859553999749450250)) (BT.node (BT.leaf 3045068050354281009) (BT.leaf 2391782285867290929)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 4769947807684641330) (BT.leaf 6427280230875009586)) (BT.node (BT.leaf 6998948182061293857) (BT.leaf 6438257789325875497))) (BT.node (BT.node (BT.leaf 1302123284093620522) (BT.leaf 1315634082825769530)) (BT.node (BT.leaf 2459591337060741425) (BT.leaf 1819816268380844345)))) (BT.node (BT.node (BT.node (BT.leaf 2963739405123213626) (BT.leaf 2387278652953999930)) (BT.node (BT.leaf 3038313820202873137) (BT.leaf 2402988475094217017))) (BT.node (BT.node (BT.leaf 4706896381301887506) (BT.leaf 5857302164652823105)) (BT.node (BT.leaf 3038313784782500145) (BT.leaf 2400754232031523129))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 2965947124767932978) (BT.leaf 2387287276192870962)) (BT.node (BT.leaf 3038347732189847841) (BT.leaf 2403050115522177321))) (BT.node (BT.node (BT.leaf 1880897270348140826) (BT.leaf 1894126766055311689)) (BT.node (BT.leaf 3038303751993176369) (BT.leaf 2398528820899035449)))) (BT.node (BT.node (BT.node (BT.leaf 2459626350560500002) (BT.leaf 2472847080101603665)) (BT.node (BT.leaf 2398811468134490401) (BT.leaf 2965947223800097065))) (BT.node (BT.node (BT.leaf 2459599961220321802) (BT.leaf 2472847044818571786)) (BT.node (BT.leaf 2394290207600550177) (BT.leaf 2965947189440358697)))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 2613613383733529) (BT.leaf 2965965778731022889)) (BT.node (BT.leaf 2394016425448132937) (BT.leaf 3042534771789484361))) (BT.node (BT.node (BT.leaf 6514837680077560345) (BT.leaf 2965965778747800089)) (BT.node (BT.leaf 4708866736325728537) (BT.leaf 4195747617181868578)))) (BT.node (BT.node (BT.node (BT.leaf 5931893893128868369) (BT.leaf 2965983370514880833)) (BT.node (BT.leaf 5859545168893528385) (BT.leaf 4774467895557769537))) (BT.node (BT.node (BT.leaf 2965992063262403114) (BT.leaf 2965965645201156650)) (BT.node (BT.leaf 6438283869041541417) (BT.leaf 4195747479355542066))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 5334857945644616009) (BT.leaf 5350902225491351881)) (BT.node (BT.leaf 1819763457461928257) (BT.leaf 1822068033833746761))) (BT.node (BT.node (BT.leaf 3544659883981875754) (BT.leaf 2965947086914791978)) (BT.node (BT.leaf 5285353877713017129) (BT.leaf 4774442577128673586)))) (BT.node (BT.node (BT.node (BT.leaf 3533409607433664777) (BT.leaf 2965947086915840313)) (BT.node (BT.leaf 2400736709505524017) (BT.leaf 2396550804061436474))) (BT.node (BT.node (BT.leaf 2956939857866402145) (BT.leaf 2957240024270715473)) (BT.node (BT.leaf 2956939853286156585) (BT.leaf 2959491858444139058)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 80544885461321) (BT.leaf 4769666328414470729)) (BT.node (BT.leaf 2385000395203238225) (BT.leaf 1808549572727358033))) (BT.node (BT.node (BT.leaf 6510615555292680490) (BT.leaf 4774451407314620970)) (BT.node (BT.leaf 5280859074178142489) (BT.leaf 4778673631017378338)))) (BT.node (BT.node (BT.node (BT.leaf 5931884272401598785) (BT.leaf 4776703202831712833)) (BT.node (BT.leaf 2963748235172198713) (BT.leaf 2387270990347452993))) (BT.node (BT.node (BT.leaf 3542442993793978922) (BT.leaf 2965921767950002730)) (BT.node (BT.leaf 3542442920494319913) (BT.leaf 2965930529682764338))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 5353091108329050433) (BT.leaf 5359928082083957321)) (BT.node (BT.leaf 2965947052405641537) (BT.leaf 2387269684812138825))) (BT.node (BT.node (BT.leaf 3544668435111369002) (BT.leaf 2965974573901752874)) (BT.node (BT.leaf 3544668435110777113) (BT.leaf 2965974574035968546)))) (BT.node (BT.node (BT.node (BT.leaf 3544668469619405097) (BT.leaf 2965974574707655209)) (BT.node (BT.leaf 3544668469334192425) (BT.leaf 2965974574707130921))) (BT.node (BT.node (BT.leaf 7399860530731306) (BT.leaf 727931819907426858)) (BT.node (BT.leaf 2604817155967257) (BT.leaf 725671189505712674))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 2552039926798617) (BT.leaf 723409425217425674)) (BT.node (BT.leaf 2396559634649471570) (BT.leaf 1238790276017885489))) (BT.node (BT.node (BT.leaf 1826589363087677721) (BT.leaf 723470998809168138)) (BT.node (BT.leaf 3544686061942282521) (BT.leaf 1238790276017885457)))) (BT.node (BT.node (BT.node (BT.leaf 1247797336759931153) (BT.leaf 2396558500374331713)) (BT.node (BT.leaf 4123426135519351370) (BT.leaf 3544694857344829745))) (BT.node (BT.node (BT.leaf 2970503359468024370) (BT.leaf 723470997613334794)) (BT.node (BT.leaf 3544685923812852009) (BT.leaf 1238790137505190185))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 651061556620708170) (BT.leaf 1820072420229859657)) (BT.node (BT.leaf 2473129589376436818) (BT.leaf 1822068102553751881))) (BT.node (BT.node (BT.leaf 3555918844395596338) (BT.leaf 2972984068826290482)) (BT.node (BT.leaf 4123381021587167785) (BT.leaf 1815286211751268649)))) (BT.node (BT.node (BT.node (BT.leaf 2400736708963928329) (BT.leaf 2396523350630476089)) (BT.node (BT.leaf 3042525941201449265) (BT.leaf 2391746964863136049))) (BT.node (BT.node (BT.leaf 2970450754977474873) (BT.leaf 723401729441860106)) (BT.node (BT.leaf 3533409401547403561) (BT.leaf 1229783007102570793)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 72848051949897) (BT.leaf 1310849037347918409)) (BT.node (BT.leaf 2459591337060743514) (BT.leaf 1819798676194801985))) (BT.node (BT.node (BT.leaf 4706896382377214250) (BT.leaf 1315634147252310570)) (BT.node (BT.leaf 4132678698071103769) (BT.leaf 1819798676194793761)))) (BT.node (BT.node (BT.node (BT.leaf 2963748201097677377) (BT.leaf 2387270990347520577)) (BT.node (BT.leaf 3038312754378848586) (BT.leaf 2398511263207471425))) (BT.node (BT.node (BT.leaf 3542434433504723282) (BT.leaf 1308597271776072265)) (BT.node (BT.leaf 3616690741426858281) (BT.leaf 1815259720395598129))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 1880860874795270721) (BT.leaf 1882866525741336905)) (BT.node (BT.leaf 3038331240052838994) (BT.leaf 2398528924247738721))) (BT.node (BT.node (BT.leaf 3544668435111369305) (BT.leaf 1885110663333892441)) (BT.node (BT.leaf 3617016333772396825) (BT.leaf 2391755760282444065)))) (BT.node (BT.node (BT.node (BT.leaf 2459582369975316770) (BT.leaf 2461571416442159657)) (BT.node (BT.leaf 3617016338737346865) (BT.leaf 2968216513125366065))) (BT.node (BT.node (BT.leaf 3038303752260499754) (BT.leaf 723410524746355210)) (BT.node (BT.leaf 2552039926274329) (BT.leaf 4812670324777249))))))))
def reps_540 : List Nat := [1123, 124, 1023, 15, 46, 1057, 1007, 103, 109, 108, 39, 101, 7, 3, 999, 35, 38, 63, 487, 227, 224, 1024, 62, 34, 97, 47, 992, 0, 993, 483, 99, 231, 1, 225, 32, 495, 33, 2047, 995, 100, 481, 96, 480, 31]
lemma gens_540_perm : gens_540.all isPerm12 = true := by decide
lemma gens_540_T : gens_540.all (presT12 rows5511Lit_540) = true := by decide
lemma bfs_540_0 : allMask 10 0 (checkBFS_step rows5511Lit_540 gens_540 bfs_540 reps_540) = true := by decide
lemma bfs_540_1 : allMask 10 1 (checkBFS_step rows5511Lit_540 gens_540 bfs_540 reps_540) = true := by decide
lemma bfs_540_ok : checkBFS rows5511Lit_540 gens_540 bfs_540 reps_540 = true :=
  checkBFS_of_halves _ _ _ _ bfs_540_0 bfs_540_1
lemma keys_540_ok : checkSortedDeckKeys rows5511Lit_540 reps_540 = true := by decide

def rows5511Lit_569 (i : Fin 12) : B12 :=
  match i.val with
  | 0 => ⟨false, true, false, false, true, true, true, false, false, false, false, true⟩
  | 1 => ⟨true, false, true, false, false, false, true, true, false, false, false, true⟩
  | 2 => ⟨false, true, false, true, false, false, false, true, true, false, false, true⟩
  | 3 => ⟨false, false, true, false, true, false, false, false, true, true, false, true⟩
  | 4 => ⟨true, false, false, true, false, true, false, false, false, true, false, true⟩
  | 5 => ⟨true, false, false, false, true, false, false, true, true, false, false, false⟩
  | 6 => ⟨true, true, false, false, false, false, false, false, true, true, false, false⟩
  | 7 => ⟨false, true, true, false, false, true, false, false, false, true, false, false⟩
  | 8 => ⟨false, false, true, true, false, true, true, false, false, false, false, false⟩
  | 9 => ⟨false, false, false, true, true, false, true, true, false, false, false, false⟩
  | 10 => ⟨false, false, false, false, false, false, false, false, false, false, false, false⟩
  | _ => ⟨true, true, true, true, true, false, false, false, false, false, false, false⟩
lemma rows5511Lit_569_eq : ∀ i : Fin 12, rows5511Lit_569 i = rows5511 569 i := by decide
def gens_569 : List Perm12 := [⟨1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 10, 11⟩, ⟨0, 1, 4, 11, 2, 7, 10, 5, 8, 9, 6, 3⟩]
def bfs_569 : BT Nat := BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 2533347805429760) (BT.leaf 2461536231396356642)) (BT.node (BT.leaf 2461535131884658977) (BT.leaf 1308597207349924393))) (BT.node (BT.node (BT.leaf 2387225879750187289) (BT.leaf 2387225703659675937)) (BT.node (BT.leaf 2387225703269143050) (BT.leaf 2965921969009136146)))) (BT.node (BT.node (BT.node (BT.leaf 5913526550867876369) (BT.leaf 2459302062288685338)) (BT.node (BT.leaf 4116871774654828817) (BT.leaf 2965912867834563082))) (BT.node (BT.node (BT.leaf 2387225634819154466) (BT.leaf 2459284397225494826)) (BT.node (BT.leaf 4110160325209885194) (BT.leaf 3542407705401106954))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 651131924286884105) (BT.leaf 1810783642917679666)) (BT.node (BT.leaf 2387225703656540449) (BT.leaf 1808504320951916825))) (BT.node (BT.node (BT.leaf 5334876916124561929) (BT.leaf 2454780831955296802)) (BT.node (BT.leaf 4190926184737478937) (BT.leaf 4118868590967990562)))) (BT.node (BT.node (BT.node (BT.leaf 651106738883867169) (BT.leaf 657852277081129513)) (BT.node (BT.leaf 651061555827907081) (BT.leaf 2965947017388956185))) (BT.node (BT.node (BT.leaf 4181937750345392674) (BT.leaf 2452529032141611554)) (BT.node (BT.leaf 4181937540296679970) (BT.leaf 3542408805048986146)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 5343802432851804160) (BT.leaf 5339380407959374385)) (BT.node (BT.leaf 2382704442988892433) (BT.leaf 1808540746569554201))) (BT.node (BT.node (BT.leaf 1885065583353469209) (BT.leaf 1229782938264080913)) (BT.node (BT.leaf 1229782938398312721) (BT.leaf 3037978189057561105)))) (BT.node (BT.node (BT.node (BT.leaf 5373952) (BT.leaf 3612204801915429153)) (BT.node (BT.leaf 1880852289156096289) (BT.leaf 3040265310682810890))) (BT.node (BT.node (BT.leaf 2387225634937053457) (BT.leaf 3540148307791782433)) (BT.node (BT.leaf 4774459133016033546) (BT.leaf 3038294985845387530))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 2387189419218632729) (BT.leaf 3612223493864763937)) (BT.node (BT.leaf 2387225669300015641) (BT.leaf 3040539093086312729))) (BT.node (BT.node (BT.leaf 2387189277483073536) (BT.leaf 3544951047595299089)) (BT.node (BT.leaf 1229782938251563281) (BT.leaf 4121129221386473745)))) (BT.node (BT.node (BT.node (BT.leaf 11577007040766241) (BT.leaf 3612204801747656993)) (BT.node (BT.leaf 3033502253313499417) (BT.leaf 4121411800033466649))) (BT.node (BT.node (BT.leaf 13828699476474401) (BT.leaf 3544932282884235809)) (BT.node (BT.leaf 3040265310682360320) (BT.leaf 3040265310682360330))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 2380470235495997729) (BT.leaf 2459591199891271985)) (BT.node (BT.leaf 4693068713407095073) (BT.leaf 4195686074325996097))) (BT.node (BT.node (BT.leaf 2387225880034882073) (BT.leaf 1810756155126458922)) (BT.node (BT.leaf 1882806052597666314) (BT.leaf 1308597035553853970)))) (BT.node (BT.node (BT.node (BT.leaf 5913526550864206353) (BT.leaf 5913562976481843738)) (BT.node (BT.leaf 4112086700318077457) (BT.leaf 2965912867834571306))) (BT.node (BT.node (BT.leaf 4116590299543378474) (BT.leaf 1810756155277453866)) (BT.node (BT.leaf 4110160325209895489) (BT.leaf 3542407705535326506))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 651106636593181234) (BT.leaf 657862138730263106)) (BT.node (BT.leaf 2387225703656530209) (BT.leaf 3537887677776468505))) (BT.node (BT.node (BT.leaf 5334849320942907657) (BT.leaf 2454780831955296802)) (BT.node (BT.leaf 2396505547434701337) (BT.leaf 3038004581631600930)))) (BT.node (BT.node (BT.node (BT.leaf 4181928846743450145) (BT.leaf 1229828229368003138)) (BT.node (BT.leaf 4181937539757251098) (BT.leaf 2965947159375587642))) (BT.node (BT.node (BT.leaf 4186405027686982178) (BT.leaf 2959191618200086817)) (BT.node (BT.leaf 4186404924759810625) (BT.leaf 3038004680415848745)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 13792484316545090) (BT.leaf 2459565940651659825)) (BT.node (BT.leaf 1880852289156096289) (BT.leaf 4188948198082023985))) (BT.node (BT.node (BT.leaf 1880844665588685122) (BT.leaf 1310848968507396626)) (BT.node (BT.leaf 1880844695653456457) (BT.leaf 2965921831953437202)))) (BT.node (BT.node (BT.node (BT.leaf 11540475426257209) (BT.leaf 2963713943886510625)) (BT.node (BT.leaf 1880852289156096289) (BT.leaf 3038294985845389834))) (BT.node (BT.node (BT.leaf 4116590300063928593) (BT.leaf 3540164800717857057)) (BT.node (BT.leaf 723445708845877770) (BT.leaf 3038294818459103498))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 9343860269527601) (BT.leaf 3612223493445333562)) (BT.node (BT.leaf 3036035424873685273) (BT.leaf 2464060748999496217))) (BT.node (BT.node (BT.leaf 55190329766450) (BT.leaf 3544951047596353842)) (BT.node (BT.leaf 2965930731125680665) (BT.leaf 4121103833834334482)))) (BT.node (BT.node (BT.node (BT.leaf 11576900639662369) (BT.leaf 2963713943886510625)) (BT.node (BT.leaf 3042790927393956154) (BT.leaf 4121411800016693562))) (BT.node (BT.node (BT.leaf 2965938256194714145) (BT.leaf 2965947193735326018)) (BT.node (BT.leaf 3040256518884239657) (BT.leaf 3040256518884239657)))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 2552039503108377) (BT.leaf 2965947090807107882)) (BT.node (BT.leaf 2965947086361150018) (BT.leaf 2389486333923502377))) (BT.node (BT.node (BT.leaf 5353118702669207833) (BT.leaf 4190908593106139449)) (BT.node (BT.leaf 4190926184737478937) (BT.leaf 2389486333923502377)))) (BT.node (BT.node (BT.node (BT.leaf 1229782938402558225) (BT.leaf 1234313029384546601)) (BT.node (BT.leaf 4774397320521462338) (BT.leaf 2965929425455622698))) (BT.node (BT.node (BT.leaf 4184144293953937954) (BT.leaf 1806252590009829674)) (BT.node (BT.leaf 4197954160118805057) (BT.leaf 3542390143281865002))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 662647281363268105) (BT.leaf 734660826236072498)) (BT.node (BT.leaf 2387225707951507761) (BT.leaf 1808539505324013849))) (BT.node (BT.node (BT.leaf 651105536007801097) (BT.leaf 3538169156796555817)) (BT.node (BT.leaf 4190926184737478937) (BT.leaf 4123372126187628826)))) (BT.node (BT.node (BT.node (BT.leaf 660104076893696553) (BT.leaf 1880844493789997353)) (BT.node (BT.leaf 660068892521601545) (BT.leaf 4123355633243789850))) (BT.node (BT.node (BT.leaf 651105708227568186) (BT.leaf 3538169156796555817)) (BT.node (BT.leaf 3533409504104423970) (BT.leaf 3546912473394850330)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 5343802613240430641) (BT.leaf 4690852166013372986)) (BT.node (BT.leaf 2389486333789284649) (BT.leaf 1815286211751254330))) (BT.node (BT.node (BT.leaf 4195693667154467097) (BT.leaf 3544668468526780689)) (BT.node (BT.leaf 4195684768538038545) (BT.leaf 4123381021065416977)))) (BT.node (BT.node (BT.node (BT.leaf 11540650141483008) (BT.leaf 3612204801915429153)) (BT.node (BT.leaf 2459601060850901297) (BT.leaf 3040546785659525425))) (BT.node (BT.node (BT.leaf 4184144294490214673) (BT.leaf 3544933455410373153)) (BT.node (BT.leaf 4774414912422289681) (BT.leaf 3040546785659072785))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 2389441184672592409) (BT.leaf 4693043423718553914)) (BT.node (BT.leaf 2384973869482594841) (BT.leaf 3040265310396037401))) (BT.node (BT.node (BT.leaf 2387189277483086386) (BT.leaf 3544651980435169849)) (BT.node (BT.leaf 1245545778019176786) (BT.leaf 3544643081531363641)))) (BT.node (BT.node (BT.node (BT.leaf 1308622423102925089) (BT.leaf 725671189100501530)) (BT.node (BT.leaf 3033502111428595993) (BT.leaf 3617008641619075385))) (BT.node (BT.node (BT.leaf 1302167091550501434) (BT.leaf 4702077015948403234)) (BT.node (BT.leaf 3544669572755431970) (BT.leaf 3544669572755431970))))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 2552039923587353) (BT.leaf 11868309724148010)) (BT.node (BT.leaf 2396514519621902625) (BT.leaf 2394262646793775658))) (BT.node (BT.node (BT.leaf 1808504321488795929) (BT.leaf 1808504390226164010)) (BT.node (BT.leaf 2396505547434701337) (BT.leaf 2387234465809246506)))) (BT.node (BT.node (BT.node (BT.leaf 1229819364016533810) (BT.leaf 1229819363864940841)) (BT.node (BT.leaf 1229782938803122705) (BT.leaf 3616989876905386273))) (BT.node (BT.node (BT.leaf 1806252624637997610) (BT.leaf 1810818827288650017)) (BT.node (BT.leaf 2382722035310801458) (BT.leaf 1815541229864165665))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 662647252372238890) (BT.leaf 734660728508789298)) (BT.node (BT.leaf 2387551163393329457) (BT.leaf 2393981206178373945))) (BT.node (BT.node (BT.leaf 651105708477591850) (BT.leaf 3538169156796555817)) (BT.node (BT.leaf 2396505547434701337) (BT.leaf 3042509315130337849)))) (BT.node (BT.node (BT.node (BT.leaf 1230090939478386977) (BT.leaf 1245545575597816361)) (BT.node (BT.leaf 1230064418055336201) (BT.leaf 2970450754707990810))) (BT.node (BT.node (BT.leaf 1808504424435358001) (BT.leaf 1229791769103771937)) (BT.node (BT.leaf 1808504320954538265) (BT.leaf 2975235902326516009)))))) (BT.node (BT.node (BT.node (BT.node (BT.node (BT.leaf 13865052082881073) (BT.leaf 2459600025210140977)) (BT.node (BT.leaf 2459601060850901297) (BT.leaf 2459565941171757361))) (BT.node (BT.node (BT.leaf 1820044971090712857) (BT.leaf 1880844494042114337)) (BT.node (BT.leaf 2972966475967043865) (BT.leaf 2393973376451422489)))) (BT.node (BT.node (BT.node (BT.leaf 11585731493964073) (BT.leaf 2963713943886510625)) (BT.node (BT.leaf 2459601060850901297) (BT.leaf 3040547889465663777))) (BT.node (BT.node (BT.leaf 1806252624216922417) (BT.leaf 3549472308380910113)) (BT.node (BT.leaf 2392010709542248770) (BT.leaf 3040547889583108641))))) (BT.node (BT.node (BT.node (BT.node (BT.leaf 730191316821027121) (BT.leaf 723401930247321913)) (BT.node (BT.leaf 3036069509734156569) (BT.leaf 2464087137012228409))) (BT.node (BT.node (BT.leaf 723435947446315305) (BT.leaf 2459565876494606882)) (BT.node (BT.leaf 2974937930380417305) (BT.leaf 3544643081530909218)))) (BT.node (BT.node (BT.node (BT.leaf 1302148400909789473) (BT.leaf 725680019956965922)) (BT.node (BT.leaf 3033545134116000058) (BT.leaf 3617016368263668001))) (BT.node (BT.node (BT.leaf 1302123111756479009) (BT.leaf 2459565877031485986)) (BT.node (BT.leaf 2464069476239419682) (BT.leaf 2464069476239419682))))))))
def reps_569_a : List Nat := [992, 364, 161, 375, 97, 35, 1, 247, 115, 37, 167, 362, 49, 109, 107, 482, 32, 59, 352, 55, 164, 7, 181, 173, 355, 357, 41, 11, 1083, 370, 191, 168, 227, 42, 1055, 171]
def reps_569_mid : Nat := 374
def reps_569_b : List Nat := [1139, 51, 354, 487, 99, 3, 175, 169, 231, 15, 119, 163, 33, 483, 45, 43, 371, 1251, 34, 101, 183, 53, 31, 165, 160, 63, 363, 5, 353, 36, 0, 166, 180, 356, 365]
def reps_569 : List Nat := reps_569_a ++ reps_569_mid :: reps_569_b
lemma gens_569_perm : gens_569.all isPerm12 = true := by decide
lemma gens_569_T : gens_569.all (presT12 rows5511Lit_569) = true := by decide
lemma bfs_569_0 : allMask 10 0 (checkBFS_step rows5511Lit_569 gens_569 bfs_569 reps_569) = true := by decide
lemma bfs_569_1 : allMask 10 1 (checkBFS_step rows5511Lit_569 gens_569 bfs_569 reps_569) = true := by decide
lemma bfs_569_ok : checkBFS rows5511Lit_569 gens_569 bfs_569 reps_569 = true :=
  checkBFS_of_halves _ _ _ _ bfs_569_0 bfs_569_1
lemma keys_569_a : checkSortedDeckKeys rows5511Lit_569 (reps_569_a ++ [reps_569_mid]) = true := by decide
lemma keys_569_b : checkSortedAux rows5511Lit_569 (deckKeyFast rows5511Lit_569 (ofMask reps_569_mid)) reps_569_b = true := by decide
lemma keys_569_ok : checkSortedDeckKeys rows5511Lit_569 reps_569 = true :=
  checkSortedDeckKeys_join rows5511Lit_569 reps_569_a reps_569_b reps_569_mid keys_569_a keys_569_b

def checkAll72Covered : Bool :=
  reps72List.all fun r =>
    (catTwin3List.any fun p => p.1 == r) ||
    catTwoFixList.contains r ||
    catCswapList.contains r ||
    cat2TwinAllList.contains r ||
    [58, 255, 540, 569].contains r

lemma checkAll72Covered_ok : checkAll72Covered = true := by decide

lemma rows5511_get (bits : Nat) (i j : Fin 12) : (rows5511 bits i).get j = adj5511 bits i j := by
  rcases j with ⟨j, hj⟩; interval_cases j <;> rfl

lemma adj5511_15_char : ∀ u v : Fin 12, u.val < 10 → v.val < 10 →
    adj5511 15 u v = (u != v && ((u.val < 5 && v.val < 5) || (5 ≤ u.val && 5 ≤ v.val))) := by decide

lemma adj5511_496_char : ∀ u v : Fin 12, u.val < 10 → v.val < 10 →
    adj5511 496 u v = ((u.val < 5 && 5 ≤ v.val) || (5 ≤ u.val && v.val < 5)) := by decide

lemma adj5511_16_char : ∀ u v : Fin 12, u.val < 10 → v.val < 10 →
    adj5511 16 u v = ((u.val < 5 && v.val == u.val + 5) || (5 ≤ u.val && u.val == v.val + 5)) := by decide

lemma masks5Half_check : allMask 9 0 (fun m => !(popB12 (ofMask m) == 5) || masks5Half.contains m) = true := by decide

lemma masks5Half_complete (m : Nat) (hm : m < 512) (hpop : popB12 (ofMask m) = 5) : m ∈ masks5Half := by
  have h := allMask_true 9 0 _ masks5Half_check m (by omega) (by norm_num; exact hm)
  simp only [Bool.or_eq_true, Bool.not_eq_true', hpop, beq_self_eq_true] at h
  exact List.contains_iff_mem.mp (h.resolve_left (by decide : (true : Bool) ≠ false))

end SwitchH1Decide


namespace SwitchH1

open scoped Classical

abbrev V := Fin 12
abbrev Vec := V → ZMod 2
abbrev Mat := V → V → ZMod 2

def mkT (A : Mat) (i j k : V) : ZMod 2 := A i j + A i k + A j k
def mkB (A : Mat) (x : Vec) (i j : V) : ZMod 2 := A i j + x i + x j
def mkFlip (x : Vec) (v : V) (i : V) : ZMod 2 := x i + if i = v then 1 else 0
def mkOrb (A : Mat) (P : Subgroup (Equiv.Perm V)) (x y : Vec) : Prop :=
  ∃ p : P, ∀ i j, mkB A x i j = mkB A y (p.val i) (p.val j)

lemma perm_apply_inv (p : Equiv.Perm V) (x : V) : p (p⁻¹ x) = x := p.apply_symm_apply x
lemma perm_inv_apply (p : Equiv.Perm V) (x : V) : p⁻¹ (p x) = x := p.symm_apply_apply x

lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl
lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl
lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma mkOrb_refl (A : Mat) (P : Subgroup (Equiv.Perm V)) (x : Vec) : mkOrb A P x x :=
  ⟨1, fun _ _ => rfl⟩

lemma mkOrb_symm {A : Mat} {P : Subgroup (Equiv.Perm V)} {x y : Vec}
    (h : mkOrb A P x y) : mkOrb A P y x := by
  rcases h with ⟨p, hp⟩
  refine ⟨p⁻¹, fun i j => ?_⟩
  have := hp (p.val⁻¹ i) (p.val⁻¹ j)
  rw [perm_apply_inv, perm_apply_inv] at this
  exact this.symm

lemma mkOrb_trans {A : Mat} {P : Subgroup (Equiv.Perm V)} {x y z : Vec}
    (hxy : mkOrb A P x y) (hyz : mkOrb A P y z) : mkOrb A P x z := by
  rcases hxy with ⟨p, hp⟩
  rcases hyz with ⟨q, hq⟩
  refine ⟨q * p, fun i j => ?_⟩
  rw [hp i j, hq (p.val i) (p.val j)]
  rfl

lemma mkOrb_add_one (A : Mat) (P : Subgroup (Equiv.Perm V)) (x : Vec) :
    mkOrb A P x (fun i => x i + 1) := by
  refine ⟨1, fun i j => ?_⟩
  simp only [OneMemClass.coe_one, Equiv.Perm.coe_one, id_eq, mkB]
  calc A i j + x i + x j = A i j + x i + x j + ((1 : ZMod 2) + 1) := by rw [zmod2_one_add_one, add_zero]
    _ = A i j + (x i + 1) + (x j + 1) := by ring

lemma mkFlip_flip (x : Vec) (v : V) : mkFlip (mkFlip x v) v = x := by
  ext i
  simp only [mkFlip]
  by_cases h : i = v <;> simp [h, add_assoc, zmod2_add_self]

lemma mkOrb_flip_perm {A : Mat} {P : Subgroup (Equiv.Perm V)} {x y : Vec}
    (p : P) (hp : ∀ i j, mkB A x i j = mkB A y (p.val i) (p.val j)) (v : V) :
    mkOrb A P (mkFlip x v) (mkFlip y (p.val v)) := by
  refine ⟨p, fun i j => ?_⟩
  simp only [mkB, mkFlip]
  have h1 : (if p.val i = p.val v then (1 : ZMod 2) else 0) = if i = v then 1 else 0 := by
    simp [p.val.injective.eq_iff]
  have h2 : (if p.val j = p.val v then (1 : ZMod 2) else 0) = if j = v then 1 else 0 := by
    simp [p.val.injective.eq_iff]
  rw [h1, h2]
  have hij := hp i j
  simp only [mkB] at hij
  calc A i j + (x i + if i = v then 1 else 0) + (x j + if j = v then 1 else 0)
      = (A i j + x i + x j) + (if i = v then 1 else 0) + (if j = v then 1 else 0) := by ring
    _ = (A (p.val i) (p.val j) + y (p.val i) + y (p.val j)) +
          (if i = v then 1 else 0) + (if j = v then 1 else 0) := by rw [hij]
    _ = A (p.val i) (p.val j) + (y (p.val i) + if i = v then 1 else 0) +
          (y (p.val j) + if j = v then 1 else 0) := by ring

private noncomputable def orbSet (A : Mat) (P : Subgroup (Equiv.Perm V)) (x : Vec) : Finset Vec :=
  Finset.univ.filter (fun z => mkOrb A P x z)

lemma mem_orbSet {A : Mat} {P : Subgroup (Equiv.Perm V)} {x z : Vec} :
    z ∈ orbSet A P x ↔ mkOrb A P x z := by
  simp [orbSet]

lemma self_mem_orbSet (A : Mat) (P : Subgroup (Equiv.Perm V)) (x : Vec) :
    x ∈ orbSet A P x := mem_orbSet.mpr (mkOrb_refl A P x)

lemma orbSet_card_pos (A : Mat) (P : Subgroup (Equiv.Perm V)) (x : Vec) :
    0 < (orbSet A P x).card :=
  Finset.card_pos.mpr ⟨x, self_mem_orbSet A P x⟩

lemma orbSet_eq_of_mkOrb {A : Mat} {P : Subgroup (Equiv.Perm V)} {x y : Vec}
    (h : mkOrb A P x y) : orbSet A P x = orbSet A P y := by
  ext z
  simp only [mem_orbSet]
  exact ⟨fun hz => mkOrb_trans (mkOrb_symm h) hz, fun hz => mkOrb_trans h hz⟩

lemma deg_eq_of_mkOrb {A : Mat} {P : Subgroup (Equiv.Perm V)} {x x' z : Vec}
    (h : mkOrb A P x x') :
    (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip x v))).card =
    (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip x' v))).card := by
  rcases h with ⟨p, hp⟩
  refine Finset.card_bij (fun v _ => p.val v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact mkOrb_trans hv (mkOrb_flip_perm p hp v)
  · intro u _ v _ huv
    exact p.val.injective huv
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨p.val⁻¹ w, ?_, perm_apply_inv p.val w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hfl := mkOrb_flip_perm p hp (p.val⁻¹ w)
    rw [perm_apply_inv] at hfl
    exact mkOrb_trans hw (mkOrb_symm hfl)

lemma orb_double_count (A : Mat) (P : Subgroup (Equiv.Perm V)) (x z : Vec) :
    (orbSet A P z).card * (Finset.univ.filter (fun v : V => mkOrb A P x (mkFlip z v))).card =
    (orbSet A P x).card * (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip x v))).card := by
  have h1 : (orbSet A P z).card * (Finset.univ.filter (fun v : V => mkOrb A P x (mkFlip z v))).card =
      ∑ u ∈ orbSet A P z, ∑ v : V, if mkOrb A P x (mkFlip u v) then 1 else 0 := by
    calc (orbSet A P z).card * (Finset.univ.filter (fun v : V => mkOrb A P x (mkFlip z v))).card
        = ∑ _u ∈ orbSet A P z, (Finset.univ.filter (fun v : V => mkOrb A P x (mkFlip z v))).card := by
          simp [Finset.sum_const]
      _ = ∑ u ∈ orbSet A P z, (Finset.univ.filter (fun v : V => mkOrb A P x (mkFlip u v))).card := by
          refine Finset.sum_congr rfl fun u hu => deg_eq_of_mkOrb (mem_orbSet.mp hu)
      _ = ∑ u ∈ orbSet A P z, ∑ v : V, if mkOrb A P x (mkFlip u v) then 1 else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.card_filter]
  have h2 : (orbSet A P x).card * (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip x v))).card =
      ∑ w ∈ orbSet A P x, ∑ v : V, if mkOrb A P z (mkFlip w v) then 1 else 0 := by
    calc (orbSet A P x).card * (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip x v))).card
        = ∑ _w ∈ orbSet A P x, (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip x v))).card := by
          simp [Finset.sum_const]
      _ = ∑ w ∈ orbSet A P x, (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip w v))).card := by
          refine Finset.sum_congr rfl fun w hw => deg_eq_of_mkOrb (mem_orbSet.mp hw)
      _ = ∑ w ∈ orbSet A P x, ∑ v : V, if mkOrb A P z (mkFlip w v) then 1 else 0 := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.card_filter]
  rw [h1, h2]
  have hsum1 : ∑ u ∈ orbSet A P z, ∑ v : V, (if mkOrb A P x (mkFlip u v) then (1 : ℕ) else 0) =
      ∑ v : V, ∑ u : Vec, if mkOrb A P z u ∧ mkOrb A P x (mkFlip u v) then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [orbSet, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => by split_ifs <;> tauto
  have hsum2 : ∑ w ∈ orbSet A P x, ∑ v : V, (if mkOrb A P z (mkFlip w v) then (1 : ℕ) else 0) =
      ∑ v : V, ∑ w : Vec, if mkOrb A P x w ∧ mkOrb A P z (mkFlip w v) then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [orbSet, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => by split_ifs <;> tauto
  rw [hsum1, hsum2]
  refine Finset.sum_congr rfl fun v _ => ?_
  refine Fintype.sum_equiv (Equiv.mk (fun u => mkFlip u v) (fun w => mkFlip w v)
    (fun u => mkFlip_flip u v) (fun w => mkFlip_flip w v)) _ _ (fun u => ?_)
  simp only [Equiv.coe_fn_mk]
  exact if_congr (by rw [mkFlip_flip, and_comm]) rfl rfl

private noncomputable def F_orb (A : Mat) (P : Subgroup (Equiv.Perm V)) (x y z : Vec) : ℤ :=
  (if z ∈ orbSet A P x then ((orbSet A P y).card : ℤ) else 0) -
  (if z ∈ orbSet A P y then ((orbSet A P x).card : ℤ) else 0)

lemma sum_F_orb_mul (A : Mat) (P : Subgroup (Equiv.Perm V)) (x y : Vec) (g : Vec → ℤ) :
    ∑ z : Vec, F_orb A P x y z * g z =
    ((orbSet A P y).card : ℤ) * (∑ z ∈ orbSet A P x, g z) -
    ((orbSet A P x).card : ℤ) * (∑ z ∈ orbSet A P y, g z) := by
  have hterm : ∀ z : Vec, F_orb A P x y z * g z =
      (if z ∈ orbSet A P x then ((orbSet A P y).card : ℤ) * g z else 0) -
      (if z ∈ orbSet A P y then ((orbSet A P x).card : ℤ) * g z else 0) := fun z => by
    simp only [F_orb, sub_mul, ite_mul, zero_mul]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.mul_sum, ← Finset.sum_filter]
    have hEq : Finset.univ.filter (fun z : Vec => z ∈ orbSet A P x) = orbSet A P x := by
      ext z; exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    rw [hEq]
  · rw [Finset.mul_sum, ← Finset.sum_filter]
    have hEq : Finset.univ.filter (fun z : Vec => z ∈ orbSet A P y) = orbSet A P y := by
      ext z; exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    rw [hEq]

lemma sum_flip_F_eq_zero {A : Mat} {P : Subgroup (Equiv.Perm V)} {x y : Vec}
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v))) (z : Vec) :
    ∑ v : V, F_orb A P x y (mkFlip z v) = 0 := by
  rcases hdeck with ⟨σ, hσ⟩
  have hdx : (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip x v))).card =
             (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip y v))).card := by
    refine Finset.card_bij (fun v _ => σ v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact mkOrb_trans hv (hσ v)
    · intro u _ v _ h; exact σ.injective h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨σ⁻¹ w, ?_, perm_apply_inv σ w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 := hσ (σ⁻¹ w)
      rw [perm_apply_inv] at h1
      exact mkOrb_trans hw (mkOrb_symm h1)
  have hcx := orb_double_count A P x z
  have hcy := orb_double_count A P y z
  have hsum : ∑ v : V, F_orb A P x y (mkFlip z v) =
      ((Finset.univ.filter (fun v : V => mkOrb A P x (mkFlip z v))).card : ℤ) * (orbSet A P y).card -
      ((Finset.univ.filter (fun v : V => mkOrb A P y (mkFlip z v))).card : ℤ) * (orbSet A P x).card := by
    simp only [F_orb, Finset.sum_sub_distrib, mem_orbSet]
    congr 1 <;> simp [Finset.sum_ite, Finset.sum_const]
  rw [hsum]
  have hpos : (0 : ℤ) < (orbSet A P z).card := Nat.cast_pos.mpr (orbSet_card_pos A P z)
  have hmul : ((orbSet A P z).card : ℤ) *
      (((Finset.univ.filter (fun v : V => mkOrb A P x (mkFlip z v))).card : ℤ) * (orbSet A P y).card -
       ((Finset.univ.filter (fun v : V => mkOrb A P y (mkFlip z v))).card : ℤ) * (orbSet A P x).card) = 0 := by
    have hcxz : ((orbSet A P z).card : ℤ) * (Finset.univ.filter (fun v : V => mkOrb A P x (mkFlip z v))).card =
        (orbSet A P x).card * (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip x v))).card := by
      exact_mod_cast hcx
    have hcyz : ((orbSet A P z).card : ℤ) * (Finset.univ.filter (fun v : V => mkOrb A P y (mkFlip z v))).card =
        (orbSet A P y).card * (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip y v))).card := by
      exact_mod_cast hcy
    have hdxz : ((Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip x v))).card : ℤ) =
        (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip y v))).card := by
      exact_mod_cast hdx
    calc ((orbSet A P z).card : ℤ) *
          (((Finset.univ.filter (fun v : V => mkOrb A P x (mkFlip z v))).card : ℤ) * (orbSet A P y).card -
           ((Finset.univ.filter (fun v : V => mkOrb A P y (mkFlip z v))).card : ℤ) * (orbSet A P x).card)
        = (((orbSet A P z).card : ℤ) * (Finset.univ.filter (fun v : V => mkOrb A P x (mkFlip z v))).card) * (orbSet A P y).card -
          (((orbSet A P z).card : ℤ) * (Finset.univ.filter (fun v : V => mkOrb A P y (mkFlip z v))).card) * (orbSet A P x).card := by ring
      _ = ((orbSet A P x).card * (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip x v))).card) * (orbSet A P y).card -
          ((orbSet A P y).card * (Finset.univ.filter (fun v : V => mkOrb A P z (mkFlip y v))).card) * (orbSet A P x).card := by
            rw [hcxz, hcyz]
      _ = 0 := by rw [hdxz]; ring
  exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hpos)

-- Walsh-Hadamard transform over ℤ
def sgnBit (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

lemma sgnBit_zero : sgnBit 0 = 1 := rfl
lemma sgnBit_one : sgnBit 1 = -1 := rfl

lemma sgnBit_add (a b : ZMod 2) : sgnBit (a + b) = sgnBit a * sgnBit b := by
  fin_cases a <;> fin_cases b <;> rfl

lemma sgnBit_mul_self (a : ZMod 2) : sgnBit a * sgnBit a = 1 := by
  fin_cases a <;> rfl

def chi (U : Finset V) (z : Vec) : ℤ := ∏ i ∈ U, sgnBit (z i)

lemma chi_add (U : Finset V) (z w : Vec) :
    chi U (fun i => z i + w i) = chi U z * chi U w := by
  simp only [chi, sgnBit_add, Finset.prod_mul_distrib]

lemma chi_flip (U : Finset V) (z : Vec) (v : V) :
    chi U (mkFlip z v) = (if v ∈ U then -1 else 1) * chi U z := by
  have h1 : mkFlip z v = fun i => z i + (if i = v then (1 : ZMod 2) else 0) := rfl
  rw [h1, chi_add, mul_comm]
  congr 1
  simp only [chi]
  by_cases hv : v ∈ U
  · rw [if_pos hv, ← Finset.mul_prod_erase U _ hv]
    have hrest : ∏ i ∈ U.erase v, sgnBit (if i = v then (1 : ZMod 2) else 0) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      simp [Finset.ne_of_mem_erase hi, sgnBit]
    rw [hrest, mul_one]
    simp [sgnBit]
  · rw [if_neg hv]
    apply Finset.prod_eq_one
    intro i hi
    have hne : i ≠ v := fun h => hv (h ▸ hi)
    simp [hne, sgnBit]

lemma chi_symmDiff (U S : Finset V) (z : Vec) :
    chi (symmDiff U S) z = chi U z * chi S z := by
  have hU : U = (U \ S) ∪ (U ∩ S) := (Finset.sdiff_union_inter U S).symm
  have hS : S = (S \ U) ∪ (U ∩ S) := by rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter S U).symm
  have hsd : symmDiff U S = (U \ S) ∪ (S \ U) := rfl
  have hdisj_sd : Disjoint (U \ S) (S \ U) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hdisj_U : Disjoint (U \ S) (U ∩ S) := Finset.disjoint_sdiff_inter U S
  have hdisj_S : Disjoint (S \ U) (U ∩ S) := by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter S U
  have hpU : chi U z = (∏ i ∈ U \ S, sgnBit (z i)) * (∏ i ∈ U ∩ S, sgnBit (z i)) := by
    conv_lhs => rw [chi, hU]
    exact Finset.prod_union hdisj_U
  have hpS : chi S z = (∏ i ∈ S \ U, sgnBit (z i)) * (∏ i ∈ U ∩ S, sgnBit (z i)) := by
    conv_lhs => rw [chi, hS]
    exact Finset.prod_union hdisj_S
  have hsq : (∏ i ∈ U ∩ S, sgnBit (z i)) * (∏ i ∈ U ∩ S, sgnBit (z i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => sgnBit_mul_self (z i)
  rw [hsd, chi, Finset.prod_union hdisj_sd, hpU, hpS]
  calc (∏ i ∈ U \ S, sgnBit (z i)) * (∏ i ∈ S \ U, sgnBit (z i))
      = (∏ i ∈ U \ S, sgnBit (z i)) * (∏ i ∈ S \ U, sgnBit (z i)) * 1 := (mul_one _).symm
    _ = (∏ i ∈ U \ S, sgnBit (z i)) * (∏ i ∈ S \ U, sgnBit (z i)) *
          ((∏ i ∈ U ∩ S, sgnBit (z i)) * (∏ i ∈ U ∩ S, sgnBit (z i))) := by rw [hsq]
    _ = _ := by ring

def walsh (f : Vec → ℤ) (U : Finset V) : ℤ := ∑ z : Vec, f z * chi U z

lemma walsh_eq_zero_of_M1 {f : Vec → ℤ} (hM : ∀ z, ∑ v : V, f (mkFlip z v) = 0)
    (U : Finset V) (hU : U.card ≠ 6) : walsh f U = 0 := by
  have h0 : ∑ z : Vec, (∑ v : V, f (mkFlip z v)) * chi U z = 0 := by
    simp [hM]
  have h1 : ∑ z : Vec, (∑ v : V, f (mkFlip z v)) * chi U z =
      (12 - 2 * (U.card : ℤ)) * walsh f U := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ v : V, ∑ z : Vec, f (mkFlip z v) * chi U z =
        (if v ∈ U then (-1 : ℤ) else 1) * walsh f U := by
      intro v
      have hbij : ∑ z : Vec, f (mkFlip z v) * chi U z =
          ∑ w : Vec, f w * chi U (mkFlip w v) := by
        refine Fintype.sum_equiv (Equiv.mk (fun z => mkFlip z v) (fun w => mkFlip w v)
          (fun z => mkFlip_flip z v) (fun w => mkFlip_flip w v)) _ _ (fun z => ?_)
        simp only [Equiv.coe_fn_mk, mkFlip_flip]
      rw [hbij]
      simp_rw [chi_flip]
      rw [walsh, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => by ring
    simp_rw [hinner, ← Finset.sum_mul]
    congr 1
    have hc : ∑ v : V, (if v ∈ U then (-1 : ℤ) else 1) =
        ((Finset.univ.filter (fun v : V => v ∉ U)).card : ℤ) - (U.card : ℤ) := by
      rw [Finset.sum_ite]
      simp only [Finset.sum_const, smul_neg, nsmul_eq_mul, mul_one, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      ring
    rw [hc]
    have hcomp : (Finset.univ.filter (fun v : V => v ∉ U)).card + U.card = 12 := by
      have hdisj : Disjoint (Finset.univ.filter (fun v : V => v ∉ U)) U :=
        Finset.disjoint_left.mpr fun v hv1 hv2 => (Finset.mem_filter.mp hv1).2 hv2
      have hunion : Finset.univ.filter (fun v : V => v ∉ U) ∪ U = Finset.univ := by
        ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  rw [h1] at h0
  have hne : (12 - 2 * (U.card : ℤ)) ≠ 0 := by omega
  exact (mul_eq_zero.mp h0).resolve_left hne

lemma sum_chi_univ (w : Vec) :
    ∑ U : Finset V, chi U w = if w = 0 then (4096 : ℤ) else 0 := by
  have hprod : ∏ i : V, (sgnBit (w i) + (1 : ℤ)) = ∑ U : Finset V, chi U w := by
    rw [Fintype.prod_add]
    refine Finset.sum_congr rfl fun U _ => ?_
    simp [chi]
  rw [← hprod]
  by_cases hw : w = 0
  · subst hw
    simp [sgnBit]
  · rw [if_neg hw]
    have hex : ∃ i : V, w i ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (funext h)
    rcases hex with ⟨i, hi⟩
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [sgnBit, hi]

lemma walsh_inversion (f : Vec → ℤ) (z : Vec) :
    ∑ U : Finset V, walsh f U * chi U z = 4096 * f z := by
  simp only [walsh, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ w : Vec, ∑ U : Finset V, f w * chi U w * chi U z =
      f w * (if (fun i => w i + z i) = 0 then (4096 : ℤ) else 0) := by
    intro w
    rw [← sum_chi_univ (fun i => w i + z i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [chi_add]; ring
  simp_rw [hinner]
  have heq : ∀ w : Vec, ((fun i => w i + z i) = 0) ↔ w = z := by
    intro w
    constructor
    · intro h
      ext i
      have hi := congr_fun h i
      simp only [Pi.zero_apply] at hi
      calc w i = w i + z i + z i := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = 0 + z i := by rw [hi]
        _ = z i := zero_add _
    · rintro rfl; ext i; exact zmod2_add_self (w i)
  simp_rw [heq]
  simp [mul_comm]

-- Even P-invariant set parity and complementation!
lemma sum_pairs_mkB_mod2 (A : Mat) (z : Vec) (S : Finset V) (hEven : Even S.card) :
    ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), mkB A z i j =
    (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), A i j) + ∑ i ∈ S, z i := by
  simp only [mkB]
  have h1 : ∀ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), (A i j + z i + z j) =
      (∑ j ∈ S.filter (fun j => i < j), A i j) +
      (∑ j ∈ S.filter (fun j => i < j), z i) +
      (∑ j ∈ S.filter (fun j => i < j), z j) := by
    intro i _; simp only [Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib, add_assoc]
  congr 1
  have hswap : ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), z j =
      ∑ j ∈ S, ∑ i ∈ S.filter (fun i => i < j), z j := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.sum_const, ← add_smul]
  have hpart : (S.filter (fun j => i < j)).card + (S.filter (fun j => j < i)).card = S.card - 1 := by
    have hdisj : Disjoint (S.filter (fun j => i < j)) (S.filter (fun j => j < i)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact absurd (lt_trans h1.2 h2.2) (lt_irrefl i)
    have hunion : (S.filter (fun j => i < j)) ∪ (S.filter (fun j => j < i)) = S.erase i := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨hj, hlt⟩ | ⟨hj, hlt⟩)
        · exact ⟨ne_of_gt hlt, hj⟩
        · exact ⟨ne_of_lt hlt, hj⟩
      · rintro ⟨hne, hj⟩
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inr ⟨hj, h⟩
        · exact Or.inl ⟨hj, h⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hi]
  rw [hpart]
  rcases hEven with ⟨m, hm⟩
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
  have hodd : Odd (S.card - 1) := ⟨m - 1, by omega⟩
  rcases hodd with ⟨k, hk⟩
  rw [hk, add_smul, one_smul, mul_smul]
  have h2 : (2 : ℕ) • z i = 0 := by rw [two_nsmul]; exact zmod2_add_self (z i)
  rw [smul_comm, h2, smul_zero, zero_add]

lemma sum_pinv_const_on_orb {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {P : Subgroup (Equiv.Perm V)} {S : Finset V}
    (hSinv : ∀ p ∈ P, ∀ i ∈ S, p i ∈ S) (hEven : Even S.card)
    {x z : Vec} (hxz : mkOrb A P x z) :
    ∑ i ∈ S, z i = ∑ i ∈ S, x i := by
  rcases hxz with ⟨p, hp⟩
  have hB : ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), mkB A x i j =
            ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), mkB A z i j := by
    let U := S.powersetCard 2
    let edgeVal : Vec → Finset V → ZMod 2 := fun w e =>
      if h : ∃ a b, a < b ∧ e = {a, b} then mkB A w h.choose h.choose_spec.choose else 0
    have hedge_pair : ∀ (w : Vec) (a b : V), a ≠ b →
        edgeVal w {a, b} = mkB A w a b := by
      intro w a b hab
      have hsym_w : ∀ u v, mkB A w u v = mkB A w v u := fun u v => by
        simp only [mkB, hAsym u v]; ring
      have hex : ∃ a' b', a' < b' ∧ ({a, b} : Finset V) = {a', b'} := by
        rcases lt_or_gt_of_ne hab with h | h
        · exact ⟨a, b, h, rfl⟩
        · exact ⟨b, a, h, Finset.pair_comm a b⟩
      simp only [edgeVal, dif_pos hex]
      have hc := hex.choose_spec.choose_spec
      have hma : a ∈ ({hex.choose, hex.choose_spec.choose} : Finset V) :=
        hc.2 ▸ Finset.mem_insert_self a {b}
      have hmb : b ∈ ({hex.choose, hex.choose_spec.choose} : Finset V) :=
        hc.2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hma hmb
      rcases hma with ha | ha <;> rcases hmb with hb | hb
      · exact absurd (ha.trans hb.symm) hab
      · exact congr_arg₂ (mkB A w) ha.symm hb.symm
      · rw [hsym_w a b]; exact congr_arg₂ (mkB A w) hb.symm ha.symm
      · exact absurd (ha.trans hb.symm) hab
    have hsum_pow : ∀ w : Vec,
        ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), mkB A w i j = ∑ e ∈ U, edgeVal w e := by
      intro w
      have h1 : ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), mkB A w i j =
          ∑ ij ∈ (S ×ˢ S).filter (fun ij => ij.1 < ij.2), mkB A w ij.1 ij.2 := by
        rw [Finset.sum_filter, Finset.sum_product]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_filter _ _
      rw [h1]
      refine Finset.sum_bij (fun ij _ => ({ij.1, ij.2} : Finset V)) ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ hab
        simp only [Finset.mem_filter, Finset.mem_product] at hab
        simp only [U, Finset.mem_powersetCard]
        refine ⟨?_, Finset.card_pair (ne_of_lt hab.2)⟩
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> [exact hab.1.1; exact hab.1.2]
      · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
        simp only [Finset.mem_filter, Finset.mem_product] at h1 h2
        have hmem1 : a1 ∈ ({a2, b2} : Finset V) := heq ▸ Finset.mem_insert_self a1 {b1}
        have hmem2 : b1 ∈ ({a2, b2} : Finset V) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b1)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
        rcases hmem1 with rfl | rfl <;> rcases hmem2 with rfl | rfl
        · exact absurd h1.2 (lt_irrefl _)
        · rfl
        · exact absurd (lt_trans h1.2 h2.2) (lt_irrefl _)
        · exact absurd h1.2 (lt_irrefl _)
      · intro e he
        simp only [U, Finset.mem_powersetCard] at he
        rcases Finset.card_eq_two.mp he.2 with ⟨a, b, hab, rfl⟩
        rcases lt_or_gt_of_ne hab with hlt | hlt
        · refine ⟨(a, b), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨he.1 (Finset.mem_insert_self a _), he.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩, hlt⟩
        · refine ⟨(b, a), ?_, Finset.pair_comm b a⟩
          simp only [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨he.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)), he.1 (Finset.mem_insert_self a _)⟩, hlt⟩
      · intro ⟨a, b⟩ hab
        simp only [Finset.mem_filter, Finset.mem_product] at hab
        exact (hedge_pair w a b (ne_of_lt hab.2)).symm
    rw [hsum_pow x, hsum_pow z]
    refine Finset.sum_bij (fun e _ => e.image p.val) ?_ ?_ ?_ ?_
    · intro e he
      simp only [U, Finset.mem_powersetCard] at he ⊢
      refine ⟨?_, ?_⟩
      · intro t ht; rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
        exact hSinv p.val p.prop s (he.1 hs)
      · rw [Finset.card_image_of_injective _ p.val.injective, he.2]
    · intro e1 _ e2 _ heq
      ext t
      have := congr_arg (fun s => p.val t ∈ s) heq
      simp only [Finset.mem_image, p.val.injective.eq_iff, exists_eq_right] at this
      exact eq_iff_iff.mp this
    · intro e he
      simp only [U, Finset.mem_powersetCard] at he
      refine ⟨e.image (p⁻¹).val, ?_, ?_⟩
      · simp only [U, Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro t ht; rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
          exact hSinv (p⁻¹).val (p⁻¹).prop s (he.1 hs)
        · rw [Finset.card_image_of_injective _ (p⁻¹).val.injective, he.2]
      · ext t
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨s, ⟨u, hu, rfl⟩, rfl⟩
          have hpu : p.val ((p⁻¹).val u) = u := perm_apply_inv p.val u
          rw [hpu]; exact hu
        · intro ht
          exact ⟨(p⁻¹).val t, ⟨t, ht, rfl⟩, perm_apply_inv p.val t⟩
    · intro e he
      simp only [U, Finset.mem_powersetCard] at he
      rcases Finset.card_eq_two.mp he.2 with ⟨a, b, hab, rfl⟩
      have him : ({a, b} : Finset V).image p.val = {p.val a, p.val b} := by simp
      rw [him, hedge_pair x a b hab, hedge_pair z (p.val a) (p.val b) (fun h => hab (p.val.injective h))]
      exact hp a b
  rw [sum_pairs_mkB_mod2 A x S hEven, sum_pairs_mkB_mod2 A z S hEven] at hB
  exact (add_left_cancel hB).symm

lemma chi_eq_sgnBit_sum (S : Finset V) (z : Vec) :
    chi S z = sgnBit (∑ i ∈ S, z i) := by
  induction S using Finset.induction_on with
  | empty => simp [chi, sgnBit]
  | insert a s ha ih =>
    rw [chi, Finset.prod_insert ha, Finset.sum_insert ha, sgnBit_add, ← chi, ih]

lemma even_pinv_sum_same {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {P : Subgroup (Equiv.Perm V)} {x y : Vec}
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v)))
    {S : Finset V} (hSinv : ∀ p ∈ P, ∀ i ∈ S, p i ∈ S)
    (hEven : Even S.card) (hNe6 : S.card ≠ 6) :
    ∑ i ∈ S, x i = ∑ i ∈ S, y i := by
  have hw := walsh_eq_zero_of_M1 (sum_flip_F_eq_zero hdeck) S hNe6
  have hval : walsh (F_orb A P x y) S =
      ((orbSet A P x).card : ℤ) * (orbSet A P y).card *
      (sgnBit (∑ i ∈ S, x i) - sgnBit (∑ i ∈ S, y i)) := by
    rw [walsh, sum_F_orb_mul]
    have hx : ∑ z ∈ orbSet A P x, chi S z = ((orbSet A P x).card : ℤ) * sgnBit (∑ i ∈ S, x i) := by
      have : ∀ z ∈ orbSet A P x, chi S z = sgnBit (∑ i ∈ S, x i) := fun z hz => by
        rw [chi_eq_sgnBit_sum, sum_pinv_const_on_orb hAsym hSinv hEven (mem_orbSet.mp hz)]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have hy : ∑ z ∈ orbSet A P y, chi S z = ((orbSet A P y).card : ℤ) * sgnBit (∑ i ∈ S, y i) := by
      have : ∀ z ∈ orbSet A P y, chi S z = sgnBit (∑ i ∈ S, y i) := fun z hz => by
        rw [chi_eq_sgnBit_sum, sum_pinv_const_on_orb hAsym hSinv hEven (mem_orbSet.mp hz)]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    rw [hx, hy]; ring
  rw [hval] at hw
  have hpos : (0 : ℤ) < ((orbSet A P x).card : ℤ) * (orbSet A P y).card :=
    mul_pos (Nat.cast_pos.mpr (orbSet_card_pos A P x)) (Nat.cast_pos.mpr (orbSet_card_pos A P y))
  have hsub : sgnBit (∑ i ∈ S, x i) - sgnBit (∑ i ∈ S, y i) = 0 :=
    (mul_eq_zero.mp hw).resolve_left (ne_of_gt hpos)
  have heq : sgnBit (∑ i ∈ S, x i) = sgnBit (∑ i ∈ S, y i) := sub_eq_zero.mp hsub
  rcases zmod2_eq_zero_or_one (∑ i ∈ S, x i) with hx0 | hx1 <;>
  rcases zmod2_eq_zero_or_one (∑ i ∈ S, y i) with hy0 | hy1
  · rw [hx0, hy0]
  · rw [hx0, hy1] at heq; simp [sgnBit] at heq
  · rw [hx1, hy0] at heq; simp [sgnBit] at heq
  · rw [hx1, hy1]

-- Even-Invariant-Set Complementation Theorem!
lemma even_pinv_F_shift {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {P : Subgroup (Equiv.Perm V)} {x y : Vec}
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v)))
    {S : Finset V} (hSinv : ∀ p ∈ P, ∀ i ∈ S, p i ∈ S)
    (hEven : Even S.card) (hNe6 : S.card ≠ 6) (z : Vec) :
    F_orb A P x y (fun i => z i + if i ∈ S then 1 else 0) =
    ((-1 : ℤ) ^ (S.card / 2)) * F_orb A P x y z := by
  have hsame := even_pinv_sum_same hAsym hdeck hSinv hEven hNe6
  have hU_inter : ∀ U : Finset V, walsh (F_orb A P x y) U ≠ 0 → (U ∩ S).card = S.card / 2 := by
    intro U hU
    have hU6 : U.card = 6 := by
      by_contra hne; exact hU (walsh_eq_zero_of_M1 (sum_flip_F_eq_zero hdeck) U hne)
    have hsd : walsh (F_orb A P x y) (symmDiff U S) =
        sgnBit (∑ i ∈ S, x i) * walsh (F_orb A P x y) U := by
      simp only [walsh, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [chi_symmDiff, chi_eq_sgnBit_sum S w]
      by_cases hwx : w ∈ orbSet A P x
      · rw [sum_pinv_const_on_orb hAsym hSinv hEven (mem_orbSet.mp hwx)]; ring
      · by_cases hwy : w ∈ orbSet A P y
        · rw [sum_pinv_const_on_orb hAsym hSinv hEven (mem_orbSet.mp hwy), ← hsame]; ring
        · simp [F_orb, hwx, hwy]
    have hsdne : walsh (F_orb A P x y) (symmDiff U S) ≠ 0 := by
      rw [hsd]
      apply mul_ne_zero
      · rcases zmod2_eq_zero_or_one (∑ i ∈ S, x i) with h | h <;> simp [h, sgnBit]
      · exact hU
    have hsd6 : (symmDiff U S).card = 6 := by
      by_contra hne; exact hsdne (walsh_eq_zero_of_M1 (sum_flip_F_eq_zero hdeck) _ hne)
    have hcard : (symmDiff U S).card + 2 * (U ∩ S).card = U.card + S.card := by
      have hdisj_sd : Disjoint (U \ S) (S \ U) :=
        Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
      have h1 : (symmDiff U S).card = (U \ S).card + (S \ U).card :=
        Finset.card_union_of_disjoint hdisj_sd
      have h2 := Finset.card_sdiff_add_card_inter U S
      have h3 := Finset.card_sdiff_add_card_inter S U
      rw [Finset.inter_comm] at h3
      omega
    rcases hEven with ⟨m, hm⟩
    omega
  have hinv1 := walsh_inversion (F_orb A P x y) (fun i => z i + if i ∈ S then 1 else 0)
  have hinv2 := walsh_inversion (F_orb A P x y) z
  have hchi_ind : ∀ U : Finset V, chi U (fun i => if i ∈ S then (1 : ZMod 2) else 0) =
      (-1 : ℤ) ^ (U ∩ S).card := by
    intro U
    have hsplit : U = (U ∩ S) ∪ (U \ S) := by rw [Finset.union_comm]; exact (Finset.sdiff_union_inter U S).symm
    have hdisj_is : Disjoint (U ∩ S) (U \ S) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have h1 : ∏ i ∈ U ∩ S, sgnBit (if i ∈ S then (1 : ZMod 2) else 0) = (-1 : ℤ) ^ (U ∩ S).card := by
      calc ∏ i ∈ U ∩ S, sgnBit (if i ∈ S then (1 : ZMod 2) else 0)
          = ∏ _i ∈ U ∩ S, (-1 : ℤ) := Finset.prod_congr rfl fun i hi => by
            simp [(Finset.mem_inter.mp hi).2, sgnBit]
        _ = (-1 : ℤ) ^ (U ∩ S).card := Finset.prod_const _
    have h2 : ∏ i ∈ U \ S, sgnBit (if i ∈ S then (1 : ZMod 2) else 0) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      simp [(Finset.mem_sdiff.mp hi).2, sgnBit]
    calc chi U (fun i => if i ∈ S then (1 : ZMod 2) else 0)
        = ∏ i ∈ (U ∩ S) ∪ (U \ S), sgnBit (if i ∈ S then (1 : ZMod 2) else 0) := by conv_lhs => rw [chi, hsplit]
      _ = (∏ i ∈ U ∩ S, sgnBit (if i ∈ S then (1 : ZMod 2) else 0)) *
          (∏ i ∈ U \ S, sgnBit (if i ∈ S then (1 : ZMod 2) else 0)) := Finset.prod_union hdisj_is
      _ = (-1 : ℤ) ^ (U ∩ S).card := by rw [h1, h2, mul_one]
  have hsum_eq : ∑ U : Finset V, walsh (F_orb A P x y) U *
        chi U (fun i => z i + if i ∈ S then 1 else 0) =
      (-1 : ℤ) ^ (S.card / 2) * ∑ U : Finset V, walsh (F_orb A P x y) U * chi U z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    by_cases hU : walsh (F_orb A P x y) U = 0
    · simp [hU]
    · rw [chi_add, hchi_ind, hU_inter U hU]; ring
  rw [hinv1, hinv2] at hsum_eq
  linarith

lemma even_pinv_card2_orb {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {P : Subgroup (Equiv.Perm V)} {x y : Vec}
    (hne : ¬ mkOrb A P x y)
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v)))
    {S : Finset V} (hSinv : ∀ p ∈ P, ∀ i ∈ S, p i ∈ S) (hcard : S.card = 2) :
    mkOrb A P y (fun i => x i + if i ∈ S then 1 else 0) ∧
    (orbSet A P x).card = (orbSet A P y).card := by
  have hsh := even_pinv_F_shift hAsym hdeck hSinv ⟨1, by omega⟩ (by omega) x
  rw [hcard] at hsh
  norm_num at hsh
  have hxF : F_orb A P x y x = (orbSet A P y).card := by
    have hny : x ∉ orbSet A P y := fun h => hne (mkOrb_symm (mem_orbSet.mp h))
    simp [F_orb, self_mem_orbSet, hny]
  rw [hxF] at hsh
  set x' : Vec := fun i => x i + if i ∈ S then 1 else 0
  have hneg : F_orb A P x y x' < 0 := by
    have hpos : (0 : ℤ) < (orbSet A P y).card := Nat.cast_pos.mpr (orbSet_card_pos A P y)
    linarith
  have hx'y : x' ∈ orbSet A P y := by
    by_contra hny
    simp only [F_orb, if_neg hny, sub_zero] at hneg
    split_ifs at hneg <;> linarith [Nat.cast_nonneg (α := ℤ) (orbSet A P y).card]
  have hx'nx : x' ∉ orbSet A P x := by
    intro hxx
    exact hne (mkOrb_trans (mem_orbSet.mp hxx) (mkOrb_symm (mem_orbSet.mp hx'y)))
  simp only [F_orb, if_neg hx'nx, if_pos hx'y, zero_sub] at hsh
  exact ⟨mem_orbSet.mp hx'y, by omega⟩

lemma even_pinv_card4_orb {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {P : Subgroup (Equiv.Perm V)} {x y : Vec}
    (hne : ¬ mkOrb A P x y)
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v)))
    {S : Finset V} (hSinv : ∀ p ∈ P, ∀ i ∈ S, p i ∈ S) (hcard : S.card = 4) :
    mkOrb A P x (fun i => x i + if i ∈ S then 1 else 0) := by
  have hsh := even_pinv_F_shift hAsym hdeck hSinv ⟨2, by omega⟩ (by omega) x
  rw [hcard] at hsh
  norm_num at hsh
  have hxF : F_orb A P x y x = (orbSet A P y).card := by
    have hny : x ∉ orbSet A P y := fun h => hne (mkOrb_symm (mem_orbSet.mp h))
    simp [F_orb, self_mem_orbSet, hny]
  rw [hxF] at hsh
  set x' : Vec := fun i => x i + if i ∈ S then 1 else 0
  have hpos : 0 < F_orb A P x y x' := by
    have : (0 : ℤ) < (orbSet A P y).card := Nat.cast_pos.mpr (orbSet_card_pos A P y)
    linarith
  have hx'x : x' ∈ orbSet A P x := by
    by_contra hnx
    simp only [F_orb, if_neg hnx, zero_sub] at hpos
    split_ifs at hpos <;> linarith [Nat.cast_nonneg (α := ℤ) (orbSet A P x).card]
  exact mem_orbSet.mp hx'x

-- Corollary: Odd-Odd Separation by a P-invariant 4-set is IMPOSSIBLE!
lemma odd_odd_separation_false {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {P : Subgroup (Equiv.Perm V)} {x y : Vec}
    (hne : ¬ mkOrb A P x y)
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v)))
    {S U W : Finset V}
    (hSinv : ∀ p ∈ P, ∀ i ∈ S, p i ∈ S) (hScard : S.card = 4)
    (hUinv : ∀ p ∈ P, ∀ i ∈ U, p i ∈ U) (hUsub : U ⊆ S) (hUodd : Odd U.card)
    (hWinv : ∀ p ∈ P, ∀ i ∈ W, p i ∈ W) (hWdisj : Disjoint W S) (hWodd : Odd W.card) :
    False := by
  have hsw := even_pinv_card4_orb hAsym hne hdeck hSinv hScard
  rcases hsw with ⟨p, hp⟩
  let bitZ : ZMod 2 → ℤ := fun a => if a = 0 then 0 else 1
  have hbit_flip : ∀ a : ZMod 2, bitZ (a + 1) = 1 - bitZ a := fun a => by
    fin_cases a <;> rfl
  set x' : Vec := fun i => x i + if i ∈ S then 1 else 0
  have hcnt1 : ∑ i ∈ U, ∑ j ∈ W, bitZ (mkB A x i j) =
      ∑ i ∈ U, ∑ j ∈ W, bitZ (mkB A x' (p.val i) (p.val j)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hp i j]
  have hcnt2 : ∑ i ∈ U, ∑ j ∈ W, bitZ (mkB A x' (p.val i) (p.val j)) =
      ∑ i ∈ U, ∑ j ∈ W, bitZ (mkB A x' i j) := by
    have hbijU : ∀ f : V → ℤ, ∑ i ∈ U, f (p.val i) = ∑ i ∈ U, f i := fun f =>
      Finset.sum_bij (fun i _ => p.val i)
        (fun i hi => hUinv p.val p.prop i hi)
        (fun _ _ _ _ h => p.val.injective h)
        (fun i hi => ⟨p.val⁻¹ i, hUinv (p⁻¹).val (p⁻¹).prop i hi, perm_apply_inv p.val i⟩)
        (fun _ _ => rfl)
    have hbijW : ∀ f : V → ℤ, ∑ j ∈ W, f (p.val j) = ∑ j ∈ W, f j := fun f =>
      Finset.sum_bij (fun j _ => p.val j)
        (fun j hj => hWinv p.val p.prop j hj)
        (fun _ _ _ _ h => p.val.injective h)
        (fun j hj => ⟨p.val⁻¹ j, hWinv (p⁻¹).val (p⁻¹).prop j hj, perm_apply_inv p.val j⟩)
        (fun _ _ => rfl)
    rw [hbijU (fun i => ∑ j ∈ W, bitZ (mkB A x' i (p.val j)))]
    exact Finset.sum_congr rfl fun i _ => hbijW (fun j => bitZ (mkB A x' i j))
  have hcnt3 : ∑ i ∈ U, ∑ j ∈ W, bitZ (mkB A x' i j) =
      (U.card : ℤ) * (W.card : ℤ) - ∑ i ∈ U, ∑ j ∈ W, bitZ (mkB A x i j) := by
    have hfl : ∀ i ∈ U, ∀ j ∈ W, bitZ (mkB A x' i j) = 1 - bitZ (mkB A x i j) := by
      intro i hi j hj
      have hiS : i ∈ S := hUsub hi
      have hjS : j ∉ S := Finset.disjoint_left.mp hWdisj hj
      have : mkB A x' i j = mkB A x i j + 1 := by
        simp only [mkB, x', if_pos hiS, if_neg hjS]; ring
      rw [this, hbit_flip]
    calc ∑ i ∈ U, ∑ j ∈ W, bitZ (mkB A x' i j)
        = ∑ i ∈ U, ∑ j ∈ W, (1 - bitZ (mkB A x i j)) :=
          Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hfl i hi j hj
      _ = ∑ i ∈ U, ((W.card : ℤ) - ∑ j ∈ W, bitZ (mkB A x i j)) := by
          simp [Finset.sum_sub_distrib, Finset.sum_const]
      _ = (U.card : ℤ) * (W.card : ℤ) - ∑ i ∈ U, ∑ j ∈ W, bitZ (mkB A x i j) := by
          simp [Finset.sum_sub_distrib, Finset.sum_const]
  have heq : 2 * (∑ i ∈ U, ∑ j ∈ W, bitZ (mkB A x i j)) = (U.card : ℤ) * (W.card : ℤ) := by
    linarith
  rcases hUodd with ⟨a, ha⟩
  rcases hWodd with ⟨b, hb⟩
  have hprod : (U.card : ℤ) * (W.card : ℤ) = 2 * (2 * (a : ℤ) * b + a + b) + 1 := by
    rw [ha, hb]; push_cast; ring
  omega

-- Action of p ∈ Aut(T) on switching vectors Vec!
def pAct (A : Mat) (p : Equiv.Perm V) (z : Vec) (i : V) : ZMod 2 :=
  z (p i) + A (p i) (p 0) + A i 0

lemma mkB_pAct {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {p : Equiv.Perm V} (hp : ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    (z : Vec) (i j : V) :
    mkB A (pAct A p z) i j = mkB A z (p i) (p j) := by
  have ht := hp i j 0
  simp only [mkT] at ht
  simp only [mkB, pAct]
  have h1 : A i j + A (p i) (p 0) + A i 0 + A (p j) (p 0) + A j 0 = A (p i) (p j) := by
    calc A i j + A (p i) (p 0) + A i 0 + A (p j) (p 0) + A j 0
        = (A i j + A i 0 + A j 0) + (A (p i) (p 0) + A (p j) (p 0)) := by ring
      _ = (A (p i) (p j) + A (p i) (p 0) + A (p j) (p 0)) + (A (p i) (p 0) + A (p j) (p 0)) := by
          rw [← ht]
      _ = A (p i) (p j) + (A (p i) (p 0) + A (p i) (p 0)) + (A (p j) (p 0) + A (p j) (p 0)) := by ring
      _ = A (p i) (p j) := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
  have _ := hAsym
  calc A i j + (z (p i) + A (p i) (p 0) + A i 0) + (z (p j) + A (p j) (p 0) + A j 0)
      = (A i j + A (p i) (p 0) + A i 0 + A (p j) (p 0) + A j 0) + z (p i) + z (p j) := by ring
    _ = A (p i) (p j) + z (p i) + z (p j) := by rw [h1]

lemma pAct_injective (A : Mat) (p : Equiv.Perm V) : Function.Injective (pAct A p) := by
  intro z1 z2 h
  ext i
  have hi := congr_fun h (p⁻¹ i)
  simp only [pAct, perm_apply_inv] at hi
  exact add_right_cancel (add_right_cancel hi)

lemma pAct_mem_orbSet {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    {u z : Vec} (hz : z ∈ orbSet A P u) (p : P) :
    pAct A p.val z ∈ orbSet A P u := by
  rw [mem_orbSet] at hz ⊢
  refine mkOrb_trans hz ?_
  exact mkOrb_symm ⟨p, fun i j => mkB_pAct hAsym ((hP p.val).mp p.prop) z i j⟩

lemma mkB_eq_iff {A : Mat} {x y : Vec} :
    (∀ i j, mkB A x i j = mkB A y i j) ↔ x = y ∨ x = fun i => y i + 1 := by
  constructor
  · intro h
    have hdiff : ∀ j : V, x j + y j = x 0 + y 0 := fun j => by
      have hj := h 0 j; simp only [mkB] at hj
      have h0 : (A 0 j + x 0 + x j) + (A 0 j + y 0 + y j) = 0 := by rw [hj, zmod2_add_self]
      have hsum : (x j + y j) + (x 0 + y 0) = 0 := by
        calc (x j + y j) + (x 0 + y 0)
            = (A 0 j + A 0 j) + ((x j + y j) + (x 0 + y 0)) := by rw [zmod2_add_self, zero_add]
          _ = (A 0 j + x 0 + x j) + (A 0 j + y 0 + y j) := by ring
          _ = 0 := h0
      calc x j + y j = ((x j + y j) + (x 0 + y 0)) + (x 0 + y 0) := by
            rw [add_assoc, zmod2_add_self, add_zero]
        _ = x 0 + y 0 := by rw [hsum, zero_add]
    rcases zmod2_eq_zero_or_one (x 0 + y 0) with h0 | h1
    · left; ext j
      have hxj := hdiff j; rw [h0] at hxj
      calc x j = (x j + y j) + y j := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = y j := by rw [hxj, zero_add]
    · right; ext j
      have hxj := hdiff j; rw [h1] at hxj
      calc x j = (x j + y j) + y j := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = y j + 1 := by rw [hxj, add_comm]
  · rintro (rfl | rfl) i j
    · rfl
    · simp only [mkB]
      calc A i j + (y i + 1) + (y j + 1) = A i j + y i + y j + (1 + 1) := by ring
        _ = A i j + y i + y j := by rw [zmod2_one_add_one, add_zero]

lemma orbSet_card_le_two_mul_card_P {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    (x : Vec) :
    (orbSet A P x).card ≤ 2 * Nat.card P := by
  let f : P × ZMod 2 → Vec := fun ⟨p, c⟩ i => pAct A p.val x i + c
  have hsub : orbSet A P x ⊆ Finset.univ.image f := by
    intro z hz
    rcases mkOrb_symm (mem_orbSet.mp hz) with ⟨p, hp⟩
    have hBeq : ∀ i j, mkB A z i j = mkB A (pAct A p.val x) i j := fun i j => by
      rw [hp i j, mkB_pAct hAsym ((hP p.val).mp p.prop) x i j]
    rcases mkB_eq_iff.mp hBeq with rfl | rfl
    · exact Finset.mem_image.mpr ⟨(p, 0), Finset.mem_univ _, by ext i; simp [f]⟩
    · exact Finset.mem_image.mpr ⟨(p, 1), Finset.mem_univ _, by ext i; simp [f]⟩
  calc (orbSet A P x).card ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (P × ZMod 2)).card := Finset.card_image_le
    _ = Fintype.card P * Fintype.card (ZMod 2) := by rw [Finset.card_univ, Fintype.card_prod]
    _ = 2 * Nat.card P := by rw [ZMod.card, Nat.card_eq_fintype_card]; ring

-- Weight-2 Walsh averaging!
lemma weight2_avg_eq {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    {x y : Vec}
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v)))
    {i j : V} (hij : i ≠ j) :
    ∑ p : P, sgnBit (mkB A x (p.val i) (p.val j)) =
    ∑ p : P, sgnBit (mkB A y (p.val i) (p.val j)) := by
  have hU : ({i, j} : Finset V).card = 2 := Finset.card_pair hij
  have hw := walsh_eq_zero_of_M1 (sum_flip_F_eq_zero hdeck) {i, j} (by omega)
  have hchi2 : ∀ z : Vec, chi {i, j} z = sgnBit (A i j) * sgnBit (mkB A z i j) := fun z => by
    rw [chi, Finset.prod_pair hij]
    simp only [mkB, sgnBit_add]
    have := sgnBit_mul_self (A i j)
    calc sgnBit (z i) * sgnBit (z j)
        = (sgnBit (A i j) * sgnBit (A i j)) * (sgnBit (z i) * sgnBit (z j)) := by rw [this, one_mul]
      _ = sgnBit (A i j) * (sgnBit (A i j) * sgnBit (z i) * sgnBit (z j)) := by ring
  have horb_avg : ∀ u : Vec,
      (Nat.card P : ℤ) * (∑ z ∈ orbSet A P u, sgnBit (mkB A z i j)) =
      ((orbSet A P u).card : ℤ) * (∑ p : P, sgnBit (mkB A u (p.val i) (p.val j))) := by
    intro u
    have h1 : ∀ z ∈ orbSet A P u,
        ∑ p : P, sgnBit (mkB A z (p.val i) (p.val j)) =
        ∑ p : P, sgnBit (mkB A u (p.val i) (p.val j)) := by
      intro z hz
      rcases mkOrb_symm (mem_orbSet.mp hz) with ⟨q, hq⟩
      refine Fintype.sum_equiv (Equiv.mulLeft q) _ _ (fun p => ?_)
      have := hq (p.val i) (p.val j)
      simpa [Subgroup.coe_mul, Equiv.Perm.coe_mul] using congr_arg sgnBit this
    have h2 : ∀ p : P,
        ∑ z ∈ orbSet A P u, sgnBit (mkB A z (p.val i) (p.val j)) =
        ∑ z ∈ orbSet A P u, sgnBit (mkB A z i j) := by
      intro p
      have hpT := (hP p.val).mp p.prop
      refine Finset.sum_bij (fun z _ => pAct A p.val z)
        (fun z hz => pAct_mem_orbSet hAsym hP hz p)
        (fun _ _ _ _ h => pAct_injective A p.val h)
        (fun z hz => ?_)
        (fun z _ => by rw [mkB_pAct hAsym hpT z i j])
      let w := pAct A (p⁻¹).val z
      have hwmem : w ∈ orbSet A P u := pAct_mem_orbSet hAsym hP hz p⁻¹
      have hBeq : ∀ a b, mkB A (pAct A p.val w) a b = mkB A z a b := fun a b => by
        rw [mkB_pAct hAsym hpT w a b, mkB_pAct hAsym ((hP (p⁻¹).val).mp (p⁻¹).prop) z (p.val a) (p.val b)]
        have h1 : (p⁻¹).val (p.val a) = a := perm_inv_apply p.val a
        have h2 : (p⁻¹).val (p.val b) = b := perm_inv_apply p.val b
        rw [h1, h2]
      rcases mkB_eq_iff.mp hBeq with heq | heq
      · exact ⟨w, hwmem, heq⟩
      · refine ⟨fun k => w k + 1, mem_orbSet.mpr (mkOrb_trans (mem_orbSet.mp hwmem) (mkOrb_add_one A P w)), ?_⟩
        ext k
        have hk := congr_fun heq k
        simp only [pAct] at hk ⊢
        calc w (p.val k) + 1 + A (p.val k) (p.val 0) + A k 0
            = (w (p.val k) + A (p.val k) (p.val 0) + A k 0) + 1 := by ring
          _ = (z k + 1) + 1 := by rw [hk]
          _ = z k := by rw [add_assoc, zmod2_one_add_one, add_zero]
    have hdbl : ∑ z ∈ orbSet A P u, ∑ p : P, sgnBit (mkB A z (p.val i) (p.val j)) =
        ∑ p : P, ∑ z ∈ orbSet A P u, sgnBit (mkB A z (p.val i) (p.val j)) := Finset.sum_comm
    have hlhs : ∑ z ∈ orbSet A P u, ∑ p : P, sgnBit (mkB A z (p.val i) (p.val j)) =
        ((orbSet A P u).card : ℤ) * ∑ p : P, sgnBit (mkB A u (p.val i) (p.val j)) := by
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    have hrhs : ∑ p : P, ∑ z ∈ orbSet A P u, sgnBit (mkB A z (p.val i) (p.val j)) =
        (Nat.card P : ℤ) * ∑ z ∈ orbSet A P u, sgnBit (mkB A z i j) := by
      rw [Finset.sum_congr rfl (fun p _ => h2 p), Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, nsmul_eq_mul]
    linarith
  have hw2 : ((orbSet A P y).card : ℤ) * (∑ z ∈ orbSet A P x, sgnBit (mkB A z i j)) -
      ((orbSet A P x).card : ℤ) * (∑ z ∈ orbSet A P y, sgnBit (mkB A z i j)) = 0 := by
    have hwal : walsh (F_orb A P x y) {i, j} =
        sgnBit (A i j) * (((orbSet A P y).card : ℤ) * (∑ z ∈ orbSet A P x, sgnBit (mkB A z i j)) -
          ((orbSet A P x).card : ℤ) * (∑ z ∈ orbSet A P y, sgnBit (mkB A z i j))) := by
      rw [walsh, sum_F_orb_mul]
      simp_rw [hchi2, ← Finset.mul_sum]
      ring
    rw [hwal] at hw
    have hsgn : sgnBit (A i j) ≠ 0 := by
      rcases zmod2_eq_zero_or_one (A i j) with h | h <;> simp [h, sgnBit]
    exact (mul_eq_zero.mp hw).resolve_left hsgn
  have hmul : ((orbSet A P x).card : ℤ) * (orbSet A P y).card *
      ((∑ p : P, sgnBit (mkB A x (p.val i) (p.val j))) -
       (∑ p : P, sgnBit (mkB A y (p.val i) (p.val j)))) = 0 := by
    have hx := horb_avg x
    have hy := horb_avg y
    have h1 : (Nat.card P : ℤ) * (((orbSet A P y).card : ℤ) * (∑ z ∈ orbSet A P x, sgnBit (mkB A z i j)) -
        ((orbSet A P x).card : ℤ) * (∑ z ∈ orbSet A P y, sgnBit (mkB A z i j))) = 0 := by
      rw [hw2, mul_zero]
    calc ((orbSet A P x).card : ℤ) * (orbSet A P y).card *
          ((∑ p : P, sgnBit (mkB A x (p.val i) (p.val j))) -
           (∑ p : P, sgnBit (mkB A y (p.val i) (p.val j))))
        = (orbSet A P y).card * ((orbSet A P x).card * ∑ p : P, sgnBit (mkB A x (p.val i) (p.val j))) -
          (orbSet A P x).card * ((orbSet A P y).card * ∑ p : P, sgnBit (mkB A y (p.val i) (p.val j))) := by ring
      _ = (orbSet A P y).card * ((Nat.card P : ℤ) * ∑ z ∈ orbSet A P x, sgnBit (mkB A z i j)) -
          (orbSet A P x).card * ((Nat.card P : ℤ) * ∑ z ∈ orbSet A P y, sgnBit (mkB A z i j)) := by
            rw [← hx, ← hy]
      _ = (Nat.card P : ℤ) * (((orbSet A P y).card : ℤ) * (∑ z ∈ orbSet A P x, sgnBit (mkB A z i j)) -
          ((orbSet A P x).card : ℤ) * (∑ z ∈ orbSet A P y, sgnBit (mkB A z i j))) := by ring
      _ = 0 := h1
  have hpos : (0 : ℤ) < ((orbSet A P x).card : ℤ) * (orbSet A P y).card :=
    mul_pos (Nat.cast_pos.mpr (orbSet_card_pos A P x)) (Nat.cast_pos.mpr (orbSet_card_pos A P y))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt hpos))

-- Corollary: Two fixed points + ANY odd P-invariant set disjoint from them is IMPOSSIBLE!
lemma sum_sgnBit_parity (g : V → ZMod 2) (W : Finset V) :
    Even (∑ w ∈ W, sgnBit (g w) - (W.card : ℤ)) := by
  induction W using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    rcases ih with ⟨m, hm⟩
    have hae : ∃ t : ℤ, sgnBit (g a) - 1 = 2 * t := by
      rcases zmod2_eq_zero_or_one (g a) with h | h <;>
        [exact ⟨0, by simp [h, sgnBit]⟩; exact ⟨-1, by simp [h, sgnBit]⟩]
    rcases hae with ⟨t, ht⟩
    exact ⟨m + t, by linarith⟩

lemma two_fix_odd_orb_false {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    {x y : Vec} (hne : ¬ mkOrb A P x y)
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v)))
    {f1 f2 : V} (hfne : f1 ≠ f2)
    (hf1 : ∀ p ∈ P, p f1 = f1) (hf2 : ∀ p ∈ P, p f2 = f2)
    {W : Finset V} (hWinv : ∀ p ∈ P, ∀ i ∈ W, p i ∈ W)
    (hf1W : f1 ∉ W) (hf2W : f2 ∉ W) (hWodd : Odd W.card) :
    False := by
  let S : Finset V := {f1, f2}
  have hSinv : ∀ p ∈ P, ∀ i ∈ S, p i ∈ S := fun p hp i hi => by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
    rcases hi with rfl | rfl
    · exact Or.inl (hf1 p hp)
    · exact Or.inr (hf2 p hp)
  have hyS := (even_pinv_card2_orb hAsym hne hdeck hSinv (Finset.card_pair hfne)).1
  set x' : Vec := fun i => x i + if i ∈ S then 1 else 0
  have hsum_eq : ∑ w ∈ W, ∑ p : P, sgnBit (mkB A x (p.val f1) (p.val w)) =
                 ∑ w ∈ W, ∑ p : P, sgnBit (mkB A y (p.val f1) (p.val w)) := by
    refine Finset.sum_congr rfl fun w hw => ?_
    exact weight2_avg_eq hAsym hP hdeck (fun h => hf1W (h ▸ hw))
  rcases hyS with ⟨q, hq⟩
  have hsum_y : ∑ w ∈ W, ∑ p : P, sgnBit (mkB A y (p.val f1) (p.val w)) =
                ∑ w ∈ W, ∑ p : P, sgnBit (mkB A x' (p.val f1) (p.val w)) := by
    refine Finset.sum_congr rfl fun w _ => ?_
    refine Fintype.sum_equiv (Equiv.mulLeft q) _ _ (fun p => ?_)
    have := hq (p.val f1) (p.val w)
    simpa [Subgroup.coe_mul, Equiv.Perm.coe_mul] using congr_arg sgnBit this
  have hsum_neg : ∑ w ∈ W, ∑ p : P, sgnBit (mkB A x' (p.val f1) (p.val w)) =
                  -(∑ w ∈ W, ∑ p : P, sgnBit (mkB A x (p.val f1) (p.val w))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hpf1 : p.val f1 = f1 := hf1 p.val p.prop
    have hpw : p.val w ∈ W := hWinv p.val p.prop w hw
    have hpws : p.val w ∉ S := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hf1W (h ▸ hpw), fun h => hf2W (h ▸ hpw)⟩
    have hf1s : f1 ∈ S := Finset.mem_insert_self f1 {f2}
    have hB : mkB A x' (p.val f1) (p.val w) = mkB A x (p.val f1) (p.val w) + 1 := by
      simp only [mkB, x', hpf1, if_pos hf1s, if_neg hpws]; ring
    rw [hB, sgnBit_add, sgnBit_one]; ring
  have hzero : ∑ w ∈ W, ∑ p : P, sgnBit (mkB A x (p.val f1) (p.val w)) = 0 := by linarith
  have hinner : ∑ w ∈ W, ∑ p : P, sgnBit (mkB A x (p.val f1) (p.val w)) =
      (Nat.card P : ℤ) * ∑ w ∈ W, sgnBit (mkB A x f1 w) := by
    rw [Finset.sum_comm]
    calc ∑ p : P, ∑ w ∈ W, sgnBit (mkB A x (p.val f1) (p.val w))
        = ∑ _p : P, ∑ w ∈ W, sgnBit (mkB A x f1 w) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hf1 p.val p.prop]
          exact Finset.sum_bij (fun w _ => p.val w)
            (fun w hw => hWinv p.val p.prop w hw)
            (fun _ _ _ _ h => p.val.injective h)
            (fun w hw => ⟨p.val⁻¹ w, hWinv (p⁻¹).val (p⁻¹).prop w hw, perm_apply_inv p.val w⟩)
            (fun _ _ => rfl)
      _ = (Nat.card P : ℤ) * ∑ w ∈ W, sgnBit (mkB A x f1 w) := by
          rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  rw [hinner] at hzero
  have hPpos : (0 : ℤ) < Nat.card P := Nat.cast_pos.mpr Nat.card_pos
  have hWzero : ∑ w ∈ W, sgnBit (mkB A x f1 w) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hPpos)
  have hparity := sum_sgnBit_parity (fun w => mkB A x f1 w) W
  rw [hWzero, zero_sub] at hparity
  rcases hparity with ⟨m, hm⟩
  rcases hWodd with ⟨k, hk⟩
  omega

-- Central Transposition Lemma!
lemma central_swap_fixes_B {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    {x y : Vec} (hne : ¬ mkOrb A P x y)
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v)))
    {a b : V} (hab : a ≠ b) (hsw : Equiv.swap a b ∈ P)
    (hinv : ∀ p ∈ P, ∀ i ∈ ({a, b} : Finset V), p i ∈ ({a, b} : Finset V)) :
    ∀ i j, mkB A x (Equiv.swap a b i) (Equiv.swap a b j) = mkB A x i j := by
  have hyS := (even_pinv_card2_orb hAsym hne hdeck hinv (Finset.card_pair hab)).1
  let sw := Equiv.swap a b
  have hswT : ∀ i j k, mkT A (sw i) (sw j) (sw k) = mkT A i j k := (hP sw).mp hsw
  let z : Vec := pAct A sw x
  have hz_orb : mkOrb A P x z :=
    mkOrb_symm ⟨⟨sw, hsw⟩, fun i j => mkB_pAct hAsym hswT x i j⟩
  have hex_w : ∃ w0 : V, w0 ≠ a ∧ w0 ≠ b := by
    have hlt : ({a, b} : Finset V).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_pair hab, Finset.card_univ, Fintype.card_fin]; omega
    rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨w0, _, hw0⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw0
    exact ⟨w0, hw0⟩
  rcases hex_w with ⟨w0, hw0a, hw0b⟩
  let c : ZMod 2 := z w0 + x w0
  let z' : Vec := fun i => z i + c
  have hz'_orb : mkOrb A P x z' := by
    rcases zmod2_eq_zero_or_one c with hc | hc
    · have : z' = z := by ext i; simp [z', hc]
      rw [this]; exact hz_orb
    · have : z' = fun i => z i + 1 := by ext i; simp [z', hc]
      rw [this]; exact mkOrb_trans hz_orb (mkOrb_add_one A P z)
  have hz'_out : ∀ w : V, w ≠ a → w ≠ b → z' w = x w := by
    intro w hwa hwb
    have hB := mkB_pAct hAsym hswT x w0 w
    have hsw_w0 : sw w0 = w0 := Equiv.swap_apply_of_ne_of_ne hw0a hw0b
    have hsw_w : sw w = w := Equiv.swap_apply_of_ne_of_ne hwa hwb
    rw [hsw_w0, hsw_w] at hB
    simp only [mkB] at hB
    have h0 : (A w0 w + z w0 + z w) + (A w0 w + x w0 + x w) = 0 := by rw [hB, zmod2_add_self]
    have hsum : (z w + x w) + c = 0 := by
      calc (z w + x w) + c = (A w0 w + A w0 w) + ((z w + x w) + (z w0 + x w0)) := by
            simp only [c]; rw [zmod2_add_self, zero_add]
        _ = (A w0 w + z w0 + z w) + (A w0 w + x w0 + x w) := by ring
        _ = 0 := h0
    simp only [z']
    calc z w + c = ((z w + x w) + c) + x w := by
          have : (z w + x w + c) + x w = (z w + c) + (x w + x w) := by ring
          rw [this, zmod2_add_self, add_zero]
      _ = x w := by rw [hsum, zero_add]
  have hsum_ab := sum_pinv_const_on_orb hAsym hinv ⟨1, by rw [Finset.card_pair hab]⟩ hz'_orb
  rw [Finset.sum_pair hab, Finset.sum_pair hab] at hsum_ab
  rcases zmod2_eq_zero_or_one (z' a + x a) with ha0 | ha1
  · have hza : z' a = x a := by
      calc z' a = (z' a + x a) + x a := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = x a := by rw [ha0, zero_add]
    have hzb : z' b = x b := by
      rw [hza] at hsum_ab; exact add_left_cancel hsum_ab
    have hz'eq : z' = x := by
      ext i
      by_cases hia : i = a
      · rw [hia, hza]
      · by_cases hib : i = b
        · rw [hib, hzb]
        · exact hz'_out i hia hib
    intro i j
    rw [← mkB_pAct hAsym hswT x i j]
    change mkB A z i j = mkB A x i j
    have : mkB A z i j = mkB A z' i j := by
      simp only [mkB, z']
      calc A i j + z i + z j = A i j + z i + z j + (c + c) := by rw [zmod2_add_self, add_zero]
        _ = A i j + (z i + c) + (z j + c) := by ring
    rw [this, hz'eq]
  · have hza : z' a = x a + 1 := by
      calc z' a = (z' a + x a) + x a := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = x a + 1 := by rw [ha1, add_comm]
    have hzb : z' b = x b + 1 := by
      calc z' b = (z' a + z' b) + z' a := by rw [add_comm (z' a) (z' b), add_assoc, zmod2_add_self, add_zero]
        _ = (x a + x b) + (x a + 1) := by rw [hsum_ab, hza]
        _ = (x a + x a) + (x b + 1) := by ring
        _ = x b + 1 := by rw [zmod2_add_self, zero_add]
    have hz'eq : z' = fun i => x i + if i ∈ ({a, b} : Finset V) then 1 else 0 := by
      ext i
      by_cases hia : i = a
      · subst hia; simp [hza]
      · by_cases hib : i = b
        · subst hib; simp [hzb]
        · simp [hia, hib, hz'_out i hia hib]
    rw [hz'eq] at hz'_orb
    exact absurd (mkOrb_trans hz'_orb (mkOrb_symm hyS)) hne


/-! ### Transport Lemmas (Switching, Relabeling, Complementation) -/

lemma mkT_switch (A : Mat) (s : Vec) (i j k : V) :
    mkT (fun a b => A a b + s a + s b) i j k = mkT A i j k := by
  simp only [mkT]
  calc A i j + s i + s j + (A i k + s i + s k) + (A j k + s j + s k)
      = A i j + A i k + A j k + (s i + s i) + (s j + s j) + (s k + s k) := by ring
    _ = A i j + A i k + A j k := by rw [zmod2_add_self, zmod2_add_self, zmod2_add_self]; ring

lemma mkB_switch (A : Mat) (s x : Vec) (i j : V) :
    mkB (fun a b => A a b + s a + s b) (fun a => x a + s a) i j = mkB A x i j := by
  simp only [mkB]
  calc A i j + s i + s j + (x i + s i) + (x j + s j)
      = A i j + x i + x j + (s i + s i) + (s j + s j) := by ring
    _ = A i j + x i + x j := by rw [zmod2_add_self, zmod2_add_self]; ring

lemma mkFlip_add (x s : Vec) (v : V) :
    mkFlip (fun a => x a + s a) v = fun a => mkFlip x v a + s a := by
  ext i; simp only [mkFlip]; ring

lemma mkOrb_switch (A : Mat) (P : Subgroup (Equiv.Perm V)) (s x y : Vec) :
    mkOrb (fun a b => A a b + s a + s b) P (fun a => x a + s a) (fun a => y a + s a) ↔
    mkOrb A P x y := by
  simp only [mkOrb, mkB_switch]

lemma orbSet_card_switch (A : Mat) (P : Subgroup (Equiv.Perm V)) (s x : Vec) :
    (orbSet (fun a b => A a b + s a + s b) P (fun a => x a + s a)).card = (orbSet A P x).card := by
  refine Finset.card_bij (fun z _ => fun a => z a + s a) ?_ ?_ ?_
  · intro z hz
    rw [mem_orbSet] at hz ⊢
    have h := (mkOrb_switch A P s x (fun a => z a + s a)).mp
    have hsz : (fun a => (z a + s a) + s a) = z := by
      ext a; rw [add_assoc, zmod2_add_self, add_zero]
    rw [hsz] at h
    exact h hz
  · intro z1 _ z2 _ heq
    ext a
    have ha := congr_fun heq a
    calc z1 a = (z1 a + s a) + s a := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = (z2 a + s a) + s a := by rw [ha]
      _ = z2 a := by rw [add_assoc, zmod2_add_self, add_zero]
  · intro z hz
    refine ⟨fun a => z a + s a, ?_, ?_⟩
    · rw [mem_orbSet] at hz ⊢
      exact (mkOrb_switch A P s x z).mpr hz
    · ext a; rw [add_assoc, zmod2_add_self, add_zero]

/-- Conjugate a matrix, subgroup, and vectors by `π : Equiv.Perm V`. -/
def matConj (A : Mat) (π : Equiv.Perm V) : Mat := fun i j => A (π i) (π j)
def vecConj (x : Vec) (π : Equiv.Perm V) : Vec := fun i => x (π i)
def grpConj (P : Subgroup (Equiv.Perm V)) (π : Equiv.Perm V) : Subgroup (Equiv.Perm V) :=
  P.map (MulAut.conj π⁻¹).toMonoidHom

lemma mem_grpConj {P : Subgroup (Equiv.Perm V)} {π q : Equiv.Perm V} :
    q ∈ grpConj P π ↔ π * q * π⁻¹ ∈ P := by
  simp only [grpConj, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have : π * (π⁻¹ * p * π) * π⁻¹ = p := by group
    simpa [this] using hp
  · intro h
    refine ⟨π * q * π⁻¹, h, ?_⟩
    simp only [inv_inv]
    group

lemma grpConj_aut {A : Mat} {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    (π : Equiv.Perm V) :
    ∀ q, q ∈ grpConj P π ↔
      ∀ i j k, mkT (matConj A π) (q i) (q j) (q k) = mkT (matConj A π) i j k := by
  intro q
  rw [mem_grpConj, hP]
  constructor
  · intro h i j k
    have := h (π i) (π j) (π k)
    simpa [mkT, matConj, Equiv.Perm.mul_apply] using this
  · intro h i j k
    have := h (π⁻¹ i) (π⁻¹ j) (π⁻¹ k)
    simpa [mkT, matConj, Equiv.Perm.mul_apply] using this

lemma mkOrb_conj (A : Mat) (P : Subgroup (Equiv.Perm V)) (π : Equiv.Perm V) (x y : Vec) :
    mkOrb (matConj A π) (grpConj P π) (vecConj x π) (vecConj y π) ↔ mkOrb A P x y := by
  constructor
  · rintro ⟨⟨q, hq⟩, hB⟩
    refine ⟨⟨π * q * π⁻¹, mem_grpConj.mp hq⟩, fun i j => ?_⟩
    have := hB (π⁻¹ i) (π⁻¹ j)
    simpa [mkB, matConj, vecConj, Equiv.Perm.mul_apply] using this
  · rintro ⟨⟨p, hp⟩, hB⟩
    refine ⟨⟨π⁻¹ * p * π, mem_grpConj.mpr (by simpa [mul_assoc] using hp)⟩, fun i j => ?_⟩
    have := hB (π i) (π j)
    simpa [mkB, matConj, vecConj, Equiv.Perm.mul_apply] using this

lemma mkFlip_conj (x : Vec) (π : Equiv.Perm V) (v : V) :
    mkFlip (vecConj x π) v = vecConj (mkFlip x (π v)) π := by
  ext i
  simp only [mkFlip, vecConj]
  congr 1
  simp [π.injective.eq_iff]

lemma deck_conj {A : Mat} {P : Subgroup (Equiv.Perm V)} {x y : Vec}
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v)))
    (π : Equiv.Perm V) :
    ∃ σ' : Equiv.Perm V, ∀ v,
      mkOrb (matConj A π) (grpConj P π) (mkFlip (vecConj x π) v) (mkFlip (vecConj y π) (σ' v)) := by
  rcases hdeck with ⟨σ, hσ⟩
  refine ⟨π⁻¹ * σ * π, fun v => ?_⟩
  rw [mkFlip_conj, mkFlip_conj, mkOrb_conj]
  simpa [Equiv.Perm.mul_apply] using hσ (π v)

lemma orbSet_card_conj (A : Mat) (P : Subgroup (Equiv.Perm V)) (π : Equiv.Perm V) (x : Vec) :
    (orbSet (matConj A π) (grpConj P π) (vecConj x π)).card = (orbSet A P x).card := by
  refine Finset.card_bij (fun z _ => vecConj z π⁻¹) ?_ ?_ ?_
  · intro z hz
    rw [mem_orbSet] at hz ⊢
    have h := (mkOrb_conj A P π x (vecConj z π⁻¹)).mp
    have hvc : vecConj (vecConj z π⁻¹) π = z := by ext i; simp [vecConj]
    rw [hvc] at h
    exact h hz
  · intro z1 _ z2 _ heq
    ext i
    have := congr_fun heq (π i)
    simpa [vecConj] using this
  · intro z hz
    refine ⟨vecConj z π, ?_, ?_⟩
    · rw [mem_orbSet] at hz ⊢
      exact (mkOrb_conj A P π x z).mpr hz
    · ext i; simp [vecConj]

/-- Off-diagonal complementation of a symmetric zero-diagonal matrix. -/
def matComp (A : Mat) : Mat := fun i j => if i = j then 0 else A i j + 1

lemma matComp_symm {A : Mat} (hAsym : ∀ i j, A i j = A j i) (i j : V) :
    matComp A i j = matComp A j i := by
  by_cases h : i = j
  · subst h; simp [matComp]
  · simp [matComp, h, Ne.symm h, hAsym i j]

lemma matComp_diag (A : Mat) (i : V) : matComp A i i = 0 := by simp [matComp]

lemma mkT_comp {A : Mat} (hA0 : ∀ i, A i i = 0) (p : Equiv.Perm V) :
    (∀ i j k, mkT (matComp A) (p i) (p j) (p k) = mkT (matComp A) i j k) ↔
    (∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k) := by
  have hTcomp : ∀ a b c : V,
      mkT (matComp A) a b c = mkT A a b c +
        (if a = b then 0 else 1) + (if a = c then 0 else 1) + (if b = c then 0 else 1) := by
    intro a b c
    simp only [mkT, matComp]
    by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases hbc : b = c
    all_goals try subst hab
    all_goals try subst hac
    all_goals try subst hbc
    all_goals simp_all [Ne.symm] <;> ring
  have heq_p : ∀ a b : V, (if p a = p b then (0 : ZMod 2) else 1) = if a = b then 0 else 1 := by
    intro a b; simp [p.injective.eq_iff]
  constructor <;> intro h i j k
  · have h1 := h i j k
    rw [hTcomp, hTcomp, heq_p, heq_p, heq_p] at h1
    have h2 : mkT A (p i) (p j) (p k) +
        ((if i = j then (0 : ZMod 2) else 1) + (if i = k then 0 else 1) + (if j = k then 0 else 1)) =
        mkT A i j k +
        ((if i = j then (0 : ZMod 2) else 1) + (if i = k then 0 else 1) + (if j = k then 0 else 1)) := by
      simpa only [add_assoc] using h1
    exact add_right_cancel h2
  · rw [hTcomp, hTcomp, heq_p, heq_p, heq_p, h i j k]

lemma mkOrb_comp {A : Mat} (hA0 : ∀ i, A i i = 0) (P : Subgroup (Equiv.Perm V)) (x y : Vec) :
    mkOrb (matComp A) P x y ↔ mkOrb A P x y := by
  have hB : ∀ p : Equiv.Perm V,
      (∀ i j, mkB (matComp A) x i j = mkB (matComp A) y (p i) (p j)) ↔
      (∀ i j, mkB A x i j = mkB A y (p i) (p j)) := by
    intro p
    constructor <;> intro h i j
    · by_cases hij : i = j
      · subst hij; simp [mkB, hA0, zmod2_add_self]
      · have h1 := h i j
        have hpij : p i ≠ p j := fun heq => hij (p.injective heq)
        simp only [mkB, matComp, if_neg hij, if_neg hpij] at h1 ⊢
        have h2 : (A i j + x i + x j) + 1 = (A (p i) (p j) + y (p i) + y (p j)) + 1 := by
          calc (A i j + x i + x j) + 1 = A i j + 1 + x i + x j := by ring
            _ = A (p i) (p j) + 1 + y (p i) + y (p j) := h1
            _ = (A (p i) (p j) + y (p i) + y (p j)) + 1 := by ring
        exact add_right_cancel h2
    · by_cases hij : i = j
      · subst hij; simp [mkB, matComp, zmod2_add_self]
      · have h1 := h i j
        have hpij : p i ≠ p j := fun heq => hij (p.injective heq)
        simp only [mkB, matComp, if_neg hij, if_neg hpij] at h1 ⊢
        calc A i j + 1 + x i + x j = (A i j + x i + x j) + 1 := by ring
          _ = (A (p i) (p j) + y (p i) + y (p j)) + 1 := by rw [h1]
          _ = A (p i) (p j) + 1 + y (p i) + y (p j) := by ring
  simp only [mkOrb, hB]

/-! ### Universal Lemma 1: Any `P`-Invariant Twin Block of Size `≥ 3` Is Impossible -/

lemma sum_chi_powerset (S : Finset V) (z : Vec) :
    ∑ T ∈ S.powerset, chi T z = ∏ i ∈ S, (1 + sgnBit (z i)) := by
  induction S using Finset.induction_on with
  | empty => simp [chi]
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image, Finset.prod_insert ha]
    · have h1 : ∑ T ∈ s.powerset, chi (insert a T) z = sgnBit (z a) * ∑ T ∈ s.powerset, chi T z := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
        simp [chi, Finset.prod_insert haT]
      rw [h1, ih]; ring
    · intro T1 hT1 T2 hT2 heq
      have ha1 : a ∉ T1 := fun h => ha (Finset.mem_powerset.mp hT1 h)
      have ha2 : a ∉ T2 := fun h => ha (Finset.mem_powerset.mp hT2 h)
      have := congr_arg (fun U => U.erase a) heq
      simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rw [Finset.disjoint_left]
      intro U hU hUimg
      rcases Finset.mem_image.mp hUimg with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hU (Finset.mem_insert_self a T))

lemma prod_one_add_sgnBit_eq_zero {S : Finset V} {z : Vec} (i : V) (hi : i ∈ S) (hzi : z i = 1) :
    ∏ j ∈ S, (1 + sgnBit (z j)) = 0 := by
  apply Finset.prod_eq_zero hi
  simp [hzi, sgnBit]

/-- Any two subsets of `S` of the same cardinality are related by a composition of swaps in `S`. -/
lemma walsh_eq_of_card_eq_on_sym {Ft : Vec → ℤ} {S U_out : Finset V}
    (hdisj : Disjoint S U_out)
    (hswap : ∀ u ∈ S, ∀ v ∈ S, ∀ U : Finset V, walsh Ft (U.image (Equiv.swap u v)) = walsh Ft U) :
    ∀ T1 T2 : Finset V, T1 ⊆ S → T2 ⊆ S → T1.card = T2.card →
      walsh Ft (T1 ∪ U_out) = walsh Ft (T2 ∪ U_out) := by
  -- Induct on `(T1 \ T2).card`!
  suffices h : ∀ d : ℕ, ∀ T1 T2 : Finset V, T1 ⊆ S → T2 ⊆ S → T1.card = T2.card →
      (T1 \ T2).card = d → walsh Ft (T1 ∪ U_out) = walsh Ft (T2 ∪ U_out) by
    intro T1 T2 h1 h2 hc; exact h (T1 \ T2).card T1 T2 h1 h2 hc rfl
  intro d
  induction d with
  | zero =>
    intro T1 T2 _ _ hc h0
    have hsub : T1 ⊆ T2 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
    have heq : T1 = T2 := Finset.eq_of_subset_of_card_le hsub (le_of_eq hc.symm)
    rw [heq]
  | succ d ih =>
    intro T1 T2 h1 h2 hc hd
    have hne1 : (T1 \ T2).Nonempty := Finset.card_pos.mp (by omega)
    rcases hne1 with ⟨a, ha⟩
    have ha1 : a ∈ T1 := (Finset.mem_sdiff.mp ha).1
    have ha2 : a ∉ T2 := (Finset.mem_sdiff.mp ha).2
    have hne2 : (T2 \ T1).Nonempty := by
      have h12 := Finset.card_sdiff_add_card_inter T1 T2
      have h21 := Finset.card_sdiff_add_card_inter T2 T1
      rw [Finset.inter_comm] at h21
      exact Finset.card_pos.mp (by omega)
    rcases hne2 with ⟨b, hb⟩
    have hb2 : b ∈ T2 := (Finset.mem_sdiff.mp hb).1
    have hb1 : b ∉ T1 := (Finset.mem_sdiff.mp hb).2
    have haS : a ∈ S := h1 ha1
    have hbS : b ∈ S := h2 hb2
    let T1' := T1.image (Equiv.swap a b)
    have himg : (T1 ∪ U_out).image (Equiv.swap a b) = T1' ∪ U_out := by
      rw [Finset.image_union]
      congr 1
      ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hya : y ≠ a := fun h => Finset.disjoint_left.mp hdisj haS (h ▸ hy)
        have hyb : y ≠ b := fun h => Finset.disjoint_left.mp hdisj hbS (h ▸ hy)
        rwa [Equiv.swap_apply_of_ne_of_ne hya hyb]
      · intro hx
        have hxa : x ≠ a := fun h => Finset.disjoint_left.mp hdisj haS (h ▸ hx)
        have hxb : x ≠ b := fun h => Finset.disjoint_left.mp hdisj hbS (h ▸ hx)
        exact ⟨x, hx, Equiv.swap_apply_of_ne_of_ne hxa hxb⟩
    have hT1'_sub : T1' ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      by_cases hya : y = a
      · rw [hya, Equiv.swap_apply_left]; exact hbS
      · by_cases hyb : y = b
        · rw [hyb, Equiv.swap_apply_right]; exact haS
        · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]; exact h1 hy
    have hT1'_card : T1'.card = T2.card := by
      rw [Finset.card_image_of_injective _ (Equiv.swap a b).injective, hc]
    have hT1'_sdiff : T1' \ T2 = (T1 \ T2).erase a := by
      ext x
      simp only [T1', Finset.mem_sdiff, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hnot2⟩
        by_cases hya : y = a
        · rw [hya, Equiv.swap_apply_left] at hnot2; exact absurd hb2 hnot2
        · by_cases hyb : y = b
          · exact absurd (hyb ▸ hy) hb1
          · rw [Equiv.swap_apply_of_ne_of_ne hya hyb] at hnot2 ⊢
            exact ⟨hya, hy, hnot2⟩
      · rintro ⟨hxa, hx1, hx2⟩
        have hxb : x ≠ b := fun h => hb1 (h ▸ hx1)
        exact ⟨⟨x, hx1, Equiv.swap_apply_of_ne_of_ne hxa hxb⟩, hx2⟩
    have hT1'_sd_card : (T1' \ T2).card = d := by
      rw [hT1'_sdiff, Finset.card_erase_of_mem ha, hd]; simp
    rw [← hswap a haS b hbS (T1 ∪ U_out), himg]
    exact ih T1' T2 hT1'_sub h2 hT1'_card hT1'_sd_card

lemma sum_sgnBit_eq_card_sub_two_wt (S : Finset V) (z : Vec) :
    ∑ i ∈ S, sgnBit (z i) = (S.card : ℤ) - 2 * ((S.filter (fun i => z i = 1)).card : ℤ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Finset.filter_insert]
    rcases zmod2_eq_zero_or_one (z a) with hza | hza
    · have hne : z a ≠ 1 := by rw [hza]; decide
      rw [if_neg hne, ih, hza, sgnBit_zero]; push_cast; ring
    · rw [if_pos hza, Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1),
        ih, hza, sgnBit_one]; push_cast; ring

/-- Universal Lemma 1: ANY `P`-invariant twin block `S` of size `≥ 3` (including `S = univ`,
    i.e. trivial two-graphs!) is impossible when `¬ mkOrb A P x y` and `hdeck` holds. -/
theorem pinv_twin_ge3_false {A : Mat} (hAsym : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    {x y : Vec} (hne : ¬ mkOrb A P x y)
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v)))
    {S : Finset V} (hS3 : 3 ≤ S.card)
    (hSsw : ∀ i ∈ S, ∀ j ∈ S, Equiv.swap i j ∈ P)
    (hSinv : ∀ p ∈ P, ∀ i ∈ S, p i ∈ S) :
    False := by
  have hshift_exists : ∃ (sh : Vec → Vec) (α : ZMod 2),
      (∀ z, sh (sh z) = z) ∧
      (∀ z v, sh (mkFlip z v) = mkFlip (sh z) v) ∧
      (∀ z i j, i ∈ S → j ∈ S → i ≠ j → mkB A (sh z) i j = α + z i + z j) ∧
      (∀ u ∈ S, ∀ v ∈ S, ∀ z, mkOrb A P (sh z) (sh (fun i => z (Equiv.swap u v i)))) := by
    by_cases hSfull : S.card < 12
    · have hlt : S.card < (Finset.univ : Finset V).card := by
        rw [Finset.card_univ, Fintype.card_fin]; exact hSfull
      rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨w0, _, hw0⟩
      let At : Mat := fun i j => mkT A i j w0
      let sh : Vec → Vec := fun z i => z i + A i w0
      have hsh_inv : ∀ z, sh (sh z) = z := fun z => by
        ext i; simp only [sh, add_assoc, zmod2_add_self, add_zero]
      have hAt_B : ∀ z i j, mkB At (sh z) i j = mkB A z i j := fun z i j => by
        simp only [mkB, At, mkT, sh]
        calc A i j + A i w0 + A j w0 + (z i + A i w0) + (z j + A j w0)
            = A i j + z i + z j + (A i w0 + A i w0) + (A j w0 + A j w0) := by ring
          _ = A i j + z i + z j := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
      have hsw_At : ∀ u ∈ S, ∀ v ∈ S, ∀ i j, At (Equiv.swap u v i) (Equiv.swap u v j) = At i j := by
        intro u hu v hv i j
        have hT := (hP (Equiv.swap u v)).mp (hSsw u hu v hv) i j w0
        have hw0_fix : Equiv.swap u v w0 = w0 :=
          Equiv.swap_apply_of_ne_of_ne (fun h => hw0 (h ▸ hu)) (fun h => hw0 (h ▸ hv))
        simpa [At, hw0_fix] using hT
      have hAt_symm : ∀ i j, At i j = At j i := fun i j => by
        simp only [At, mkT, hAsym i j]; ring
      rcases Finset.one_lt_card.mp (by omega : 1 < S.card) with ⟨a0, ha0, b0, hb0, hab0⟩
      let α : ZMod 2 := At a0 b0
      have hAt_const : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → At i j = α := by
        intro i hi j hj hij
        by_cases hja : j = a0
        · rw [hja, hAt_symm i a0]
          by_cases hib : i = b0
          · rw [hib]
          · have h1 := hsw_At b0 hb0 i hi a0 b0
            have ha0i : a0 ≠ i := fun h => hij (h.symm.trans hja.symm)
            rw [Equiv.swap_apply_of_ne_of_ne hab0 ha0i, Equiv.swap_apply_left] at h1
            exact h1
        · have h1 : At i j = At a0 j := by
            by_cases hia : i = a0
            · rw [hia]
            · have h2 := hsw_At a0 ha0 i hi a0 j
              rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hja (Ne.symm hij)] at h2
              exact h2
          rw [h1]
          by_cases hjb : j = b0
          · rw [hjb]
          · have h3 := hsw_At b0 hb0 j hj a0 b0
            rw [Equiv.swap_apply_of_ne_of_ne hab0 (Ne.symm hja), Equiv.swap_apply_left] at h3
            exact h3
      refine ⟨sh, α, hsh_inv, fun z v => by ext i; simp [sh, mkFlip]; ring, ?_, ?_⟩
      · intro z i j hi hj hij
        rw [← hAt_B, hsh_inv]; simp only [mkB, hAt_const i hi j hj hij]
      · intro u hu v hv z
        refine ⟨⟨Equiv.swap u v, hSsw u hu v hv⟩, fun i j => ?_⟩
        rw [← hAt_B, ← hAt_B, hsh_inv, hsh_inv]
        simp only [mkB, hsw_At u hu v hv i j, Equiv.swap_apply_self]
    · have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by
        have hle : S.card ≤ 12 := by simpa [Fintype.card_fin] using Finset.card_le_univ S
        have hfc : Fintype.card V = 12 := Fintype.card_fin 12
        omega)
      have hall_sw : ∀ u v : V, Equiv.swap u v ∈ P := fun u v =>
        hSsw u (hSuniv ▸ Finset.mem_univ u) v (hSuniv ▸ Finset.mem_univ v)
      let α : ZMod 2 := mkT A 0 1 2
      have hT_const : ∀ i j k : V, i ≠ j → i ≠ k → j ≠ k → mkT A i j k = α := by
        intro i j k hij hik hjk
        have hallP : ∀ p : Equiv.Perm V, p ∈ P := fun p =>
          Equiv.Perm.swap_induction_on p P.one_mem (fun f x y _ hf => P.mul_mem (hall_sw x y) hf)
        let p1 : Equiv.Perm V := Equiv.swap 0 i
        let j1 := p1⁻¹ j
        have hj1_ne0 : j1 ≠ 0 := by
          intro h
          have : j = p1 0 := by rw [← h]; exact (perm_apply_inv p1 j).symm
          simp only [p1, Equiv.swap_apply_left] at this
          exact hij this.symm
        let p2 : Equiv.Perm V := p1 * Equiv.swap 1 j1
        have hp20 : p2 0 = i := by
          simp only [p2, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : V) ≠ 1) hj1_ne0.symm,
            p1, Equiv.swap_apply_left]
        have hp21 : p2 1 = j := by
          simp only [p2, Equiv.Perm.mul_apply, Equiv.swap_apply_left, j1, perm_apply_inv]
        let k2 := p2⁻¹ k
        have hk2_ne0 : k2 ≠ 0 := by
          intro h
          have : k = p2 0 := by rw [← h]; exact (perm_apply_inv p2 k).symm
          rw [hp20] at this; exact hik this.symm
        have hk2_ne1 : k2 ≠ 1 := by
          intro h
          have : k = p2 1 := by rw [← h]; exact (perm_apply_inv p2 k).symm
          rw [hp21] at this; exact hjk this.symm
        let p : Equiv.Perm V := p2 * Equiv.swap 2 k2
        have hp0 : p 0 = i := by
          simp only [p, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne (by decide : (0 : V) ≠ 2) hk2_ne0.symm, hp20]
        have hp1 : p 1 = j := by
          simp only [p, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne (by decide : (1 : V) ≠ 2) hk2_ne1.symm, hp21]
        have hp2 : p 2 = k := by
          simp only [p, Equiv.Perm.mul_apply, Equiv.swap_apply_left, k2, perm_apply_inv]
        have hT := (hP p).mp (hallP p) 0 1 2
        rw [hp0, hp1, hp2] at hT
        exact hT
      let s0 : Vec := fun i => A i 0 + if i = 0 then α else 0
      let sh : Vec → Vec := fun z i => z i + s0 i
      have hsh_inv : ∀ z, sh (sh z) = z := fun z => by
        ext i; simp only [sh, add_assoc, zmod2_add_self, add_zero]
      have hB_eq : ∀ z i j, i ≠ j → mkB A (sh z) i j = α + z i + z j := by
        intro z i j hij
        simp only [mkB, sh, s0]
        by_cases hi0 : i = 0
        · subst hi0
          have hj0 : j ≠ 0 := Ne.symm hij
          simp only [ite_true, if_neg hj0, hA0 0, zero_add, add_zero]
          rw [hAsym 0 j]
          calc A j 0 + (z 0 + α) + (z j + A j 0) = α + z 0 + z j + (A j 0 + A j 0) := by ring
            _ = α + z 0 + z j := by rw [zmod2_add_self, add_zero]
        · by_cases hj0 : j = 0
          · subst hj0
            simp only [ite_true, if_neg hi0, hA0 0, zero_add, add_zero]
            calc A i 0 + (z i + A i 0) + (z 0 + α) = α + z i + z 0 + (A i 0 + A i 0) := by ring
              _ = α + z i + z 0 := by rw [zmod2_add_self, add_zero]
          · simp only [if_neg hi0, if_neg hj0, add_zero]
            have hT := hT_const i j 0 hij hi0 hj0
            simp only [mkT] at hT
            calc A i j + (z i + A i 0) + (z j + A j 0)
                = (A i j + A i 0 + A j 0) + z i + z j := by ring
              _ = α + z i + z j := by rw [hT]
      refine ⟨sh, α, hsh_inv, fun z v => by ext i; simp [sh, mkFlip]; ring,
        fun z i j _ _ hij => hB_eq z i j hij, ?_⟩
      intro u _ v _ z
      refine ⟨⟨Equiv.swap u v, hall_sw u v⟩, fun i j => ?_⟩
      by_cases hij : i = j
      · subst hij; simp [mkB, hA0, zmod2_add_self]
      · have hsw_ne : Equiv.swap u v i ≠ Equiv.swap u v j := fun h => hij ((Equiv.swap u v).injective h)
        rw [hB_eq z i j hij, hB_eq _ _ _ hsw_ne, Equiv.swap_apply_self, Equiv.swap_apply_self]
  rcases hshift_exists with ⟨sh, α, hsh_inv, hsh_flip, hB_S, hOrb_sw⟩
  let Ft : Vec → ℤ := fun z => F_orb A P x y (sh z)
  have hFt_M1 : ∀ z, ∑ v : V, Ft (mkFlip z v) = 0 := fun z => by
    simp_rw [Ft, hsh_flip]
    exact sum_flip_F_eq_zero hdeck (sh z)
  have hFt_walsh : ∀ U : Finset V, U.card ≠ 6 → walsh Ft U = 0 := walsh_eq_zero_of_M1 hFt_M1
  have hFt_swap : ∀ u ∈ S, ∀ v ∈ S, ∀ z : Vec, Ft (fun i => z (Equiv.swap u v i)) = Ft z := by
    intro u hu v hv z
    have hself := hOrb_sw u hu v hv z
    have horb_sw : ∀ w : Vec, mkOrb A P w (sh (fun i => z (Equiv.swap u v i))) ↔ mkOrb A P w (sh z) :=
      fun w => ⟨fun h => mkOrb_trans h (mkOrb_symm hself), fun h => mkOrb_trans h hself⟩
    simp only [Ft, F_orb, mem_orbSet, horb_sw]
  have hwalsh_swap : ∀ u ∈ S, ∀ v ∈ S, ∀ U : Finset V, walsh Ft (U.image (Equiv.swap u v)) = walsh Ft U := by
    intro u hu v hv U
    simp only [walsh]
    refine Fintype.sum_equiv (Equiv.mk (fun z i => z (Equiv.swap u v i))
      (fun z i => z (Equiv.swap u v i))
      (fun z => by ext i; simp) (fun z => by ext i; simp)) _ _ (fun z => ?_)
    simp only [Equiv.coe_fn_mk, hFt_swap u hu v hv z]
    congr 1
    simp only [chi]
    rw [Finset.prod_image (fun _ _ _ _ h => (Equiv.swap u v).injective h)]
  let sS : Vec → ℤ := fun z => ∑ i ∈ S, ∑ j ∈ S.erase i, sgnBit (z i + z j)
  have hsS_edge : ∀ z : Vec, sgnBit α * sS z =
      ∑ i ∈ S, ∑ j ∈ S.erase i, sgnBit (mkB A (sh z) i j) := fun z => by
    simp only [sS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hjS : j ∈ S := Finset.mem_of_mem_erase hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [hB_S z i j hi hjS hij, add_assoc, sgnBit_add α (z i + z j)]
  have hsS_const : ∀ u w : Vec, mkOrb A P (sh u) (sh w) → sS w = sS u := by
    intro u w huw
    rcases huw with ⟨p, hp⟩
    have hsum_eq : ∑ i ∈ S, ∑ j ∈ S.erase i, sgnBit (mkB A (sh u) i j) =
        ∑ i ∈ S, ∑ j ∈ S.erase i, sgnBit (mkB A (sh w) i j) := by
      calc ∑ i ∈ S, ∑ j ∈ S.erase i, sgnBit (mkB A (sh u) i j)
          = ∑ i ∈ S, ∑ j ∈ S.erase i, sgnBit (mkB A (sh w) (p.val i) (p.val j)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hp i j]
        _ = ∑ i ∈ S, ∑ j ∈ S.erase (p.val i), sgnBit (mkB A (sh w) (p.val i) j) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            refine Finset.sum_bij (fun j _ => p.val j) ?_ (fun _ _ _ _ h => p.val.injective h) ?_ (fun _ _ => rfl)
            · intro j hj
              exact Finset.mem_erase.mpr ⟨fun h => Finset.ne_of_mem_erase hj (p.val.injective h),
                hSinv p.val p.prop j (Finset.mem_of_mem_erase hj)⟩
            · intro j hj
              refine ⟨p.val⁻¹ j, Finset.mem_erase.mpr ⟨fun h => Finset.ne_of_mem_erase hj (by rw [← h, perm_apply_inv]),
                hSinv (p⁻¹).val (p⁻¹).prop j (Finset.mem_of_mem_erase hj)⟩, perm_apply_inv p.val j⟩
        _ = ∑ i ∈ S, ∑ j ∈ S.erase i, sgnBit (mkB A (sh w) i j) := by
            refine Finset.sum_bij (fun i _ => p.val i)
              (fun i hi => hSinv p.val p.prop i hi)
              (fun _ _ _ _ h => p.val.injective h)
              (fun i hi => ⟨p.val⁻¹ i, hSinv (p⁻¹).val (p⁻¹).prop i hi, perm_apply_inv p.val i⟩)
              (fun _ _ => rfl)
    rw [← hsS_edge u, ← hsS_edge w] at hsum_eq
    have hαne : sgnBit α ≠ 0 := by rcases zmod2_eq_zero_or_one α with h | h <;> simp [h, sgnBit]
    exact (mul_left_cancel₀ hαne hsum_eq).symm
  have hsS_zero : ∑ z : Vec, Ft z * sS z = 0 := by
    have h1 : ∑ z : Vec, Ft z * sS z = ∑ i ∈ S, ∑ j ∈ S.erase i, walsh Ft {i, j} := by
      simp only [sS, Finset.mul_sum, walsh]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun z _ => ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [chi, Finset.prod_pair hij, sgnBit_add]
    rw [h1]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
    exact hFt_walsh {i, j} (by rw [Finset.card_pair (Finset.ne_of_mem_erase hj).symm]; decide)
  have hsS_xy : sS (sh x) = sS (sh y) := by
    have hsum : ∑ z : Vec, Ft z * sS z =
        ((orbSet A P x).card : ℤ) * (orbSet A P y).card * (sS (sh x) - sS (sh y)) := by
      have hbij : ∑ z : Vec, Ft z * sS z = ∑ w : Vec, F_orb A P x y w * sS (sh w) :=
        Fintype.sum_equiv (Equiv.mk sh sh hsh_inv hsh_inv) _ _ (fun z => by simp only [Equiv.coe_fn_mk, Ft, hsh_inv])
      rw [hbij, sum_F_orb_mul]
      have hx : ∑ w ∈ orbSet A P x, sS (sh w) = ((orbSet A P x).card : ℤ) * sS (sh x) := by
        have hconst : ∀ w ∈ orbSet A P x, sS (sh w) = sS (sh x) := fun w hw => by
          apply hsS_const (sh x) (sh w); rw [hsh_inv, hsh_inv]; exact mem_orbSet.mp hw
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hy : ∑ w ∈ orbSet A P y, sS (sh w) = ((orbSet A P y).card : ℤ) * sS (sh y) := by
        have hconst : ∀ w ∈ orbSet A P y, sS (sh w) = sS (sh y) := fun w hw => by
          apply hsS_const (sh y) (sh w); rw [hsh_inv, hsh_inv]; exact mem_orbSet.mp hw
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      rw [hx, hy]; ring
    rw [hsum] at hsS_zero
    have hpos : (0 : ℤ) < ((orbSet A P x).card : ℤ) * (orbSet A P y).card :=
      mul_pos (Nat.cast_pos.mpr (orbSet_card_pos A P x)) (Nat.cast_pos.mpr (orbSet_card_pos A P y))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsS_zero).resolve_left (ne_of_gt hpos))
  have hsS_supp : ∀ z : Vec, Ft z ≠ 0 → sS z = sS (sh x) := by
    intro z hz
    by_cases hzx : sh z ∈ orbSet A P x
    · apply hsS_const (sh x) z; rw [hsh_inv]; exact mem_orbSet.mp hzx
    · by_cases hzy : sh z ∈ orbSet A P y
      · rw [hsS_xy]; apply hsS_const (sh y) z; rw [hsh_inv]; exact mem_orbSet.mp hzy
      · exact absurd (by simp [Ft, F_orb, hzx, hzy]) hz
  have hsS_sq : ∀ z : Vec, sS z + (S.card : ℤ) = (∑ i ∈ S, sgnBit (z i)) ^ 2 := fun z => by
    have h1 : (∑ i ∈ S, sgnBit (z i)) ^ 2 = ∑ i ∈ S, ∑ j ∈ S, sgnBit (z i + z j) := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (sgnBit_add _ _).symm
    rw [h1]
    have h2 : ∑ i ∈ S, ∑ j ∈ S, sgnBit (z i + z j) =
        ∑ i ∈ S, (sgnBit (z i + z i) + ∑ j ∈ S.erase i, sgnBit (z i + z j)) :=
      Finset.sum_congr rfl fun i hi => (Finset.add_sum_erase S (fun j => sgnBit (z i + z j)) hi).symm
    rw [h2, Finset.sum_add_distrib]
    have hdiag : ∑ i ∈ S, sgnBit (z i + z i) = (S.card : ℤ) := by
      simp [zmod2_add_self, sgnBit]
    rw [hdiag, add_comm]
  have hwalsh_all_zero : ∀ U : Finset V, walsh Ft U = 0 := by
    by_cases hconst_x : ∀ i ∈ S, ∀ j ∈ S, sh x i = sh x j
    · have hsum_abs_x : (∑ i ∈ S, sgnBit (sh x i)) ^ 2 = (S.card : ℤ) ^ 2 := by
        rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨i0, hi0⟩
        have heq : ∑ i ∈ S, sgnBit (sh x i) = (S.card : ℤ) * sgnBit (sh x i0) := by
          rw [Finset.sum_congr rfl (fun i hi => congr_arg sgnBit (hconst_x i hi i0 hi0)),
            Finset.sum_const, nsmul_eq_mul]
        rw [heq, mul_pow]
        have h1 : sgnBit (sh x i0) ^ 2 = 1 := by
          rcases zmod2_eq_zero_or_one (sh x i0) with h | h <;> simp [h, sgnBit]
        rw [h1, mul_one]
      have hconst_z : ∀ z : Vec, Ft z ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, z u = z v := by
        intro z hz u hu v hv
        have hsq : (∑ i ∈ S, sgnBit (z i)) ^ 2 = (S.card : ℤ) ^ 2 := by
          rw [← hsS_sq z, hsS_supp z hz, hsS_sq (sh x), hsum_abs_x]
        have habs : ∑ i ∈ S, sgnBit (z i) = (S.card : ℤ) ∨ ∑ i ∈ S, sgnBit (z i) = -(S.card : ℤ) :=
          sq_eq_sq_iff_eq_or_eq_neg.mp hsq
        have hwt := sum_sgnBit_eq_card_sub_two_wt S z
        rcases habs with hpos | hneg
        · have hc0 : (S.filter (fun i => z i = 1)).card = 0 := by omega
          have he : S.filter (fun i => z i = 1) = ∅ := Finset.card_eq_zero.mp hc0
          have hu0 : z u = 0 := (zmod2_eq_zero_or_one (z u)).resolve_right fun h => by
            have : u ∈ S.filter (fun i => z i = 1) := Finset.mem_filter.mpr ⟨hu, h⟩
            rw [he] at this; exact Finset.notMem_empty u this
          have hv0 : z v = 0 := (zmod2_eq_zero_or_one (z v)).resolve_right fun h => by
            have : v ∈ S.filter (fun i => z i = 1) := Finset.mem_filter.mpr ⟨hv, h⟩
            rw [he] at this; exact Finset.notMem_empty v this
          rw [hu0, hv0]
        · have hcall : (S.filter (fun i => z i = 1)).card = S.card := by omega
          have he : S.filter (fun i => z i = 1) = S :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S) (le_of_eq hcall.symm)
          have hu1 : z u = 1 :=
            (Finset.mem_filter.mp (show u ∈ S.filter (fun i => z i = 1) from he.symm ▸ hu)).2
          have hv1 : z v = 1 :=
            (Finset.mem_filter.mp (show v ∈ S.filter (fun i => z i = 1) from he.symm ▸ hv)).2
          rw [hu1, hv1]
      rcases Finset.exists_subset_card_eq hS3 with ⟨S3, hS3_sub, hS3_card⟩
      rcases Finset.card_eq_three.mp hS3_card with ⟨a, b, c, hab, hac, hbc, rfl⟩
      have haS : a ∈ S := hS3_sub (by simp)
      have hbS : b ∈ S := hS3_sub (by simp)
      have hcS : c ∈ S := hS3_sub (by simp)
      intro U
      by_cases hU6 : U.card ≠ 6
      · exact hFt_walsh U hU6
      push Not at hU6
      have hsd_eq : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → walsh Ft (symmDiff U {u, v}) = walsh Ft U := by
        intro u hu v hv huv
        simp only [walsh]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : Ft z = 0
        · simp [hz]
        · have hcp : chi {u, v} z = 1 := by
            rw [chi, Finset.prod_pair huv, ← sgnBit_add, hconst_z z hz u hu v hv, zmod2_add_self, sgnBit_zero]
          rw [chi_symmDiff, hcp, mul_one]
      have hkill : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
          ((u ∈ U ∧ v ∈ U) ∨ (u ∉ U ∧ v ∉ U)) → walsh Ft U = 0 := by
        intro u hu v hv huv hsame
        rw [← hsd_eq u hu v hv huv]
        apply hFt_walsh
        have hdisj : Disjoint (U \ {u, v}) ({u, v} \ U) :=
          Finset.disjoint_left.mpr fun _ a b => (Finset.mem_sdiff.mp a).2 (Finset.mem_sdiff.mp b).1
        have h1 : (symmDiff U {u, v}).card = (U \ {u, v}).card + ({u, v} \ U).card :=
          Finset.card_union_of_disjoint hdisj
        have h2 := Finset.card_sdiff_add_card_inter U {u, v}
        have h3' := Finset.card_sdiff_add_card_inter {u, v} U
        rw [Finset.inter_comm] at h3'
        have hp2 : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
        rcases hsame with ⟨huU, hvU⟩ | ⟨huU, hvU⟩
        · have hint : U ∩ {u, v} = {u, v} := by
            ext t; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor; · exact fun h => h.2
            · rintro (rfl | rfl) <;> [exact ⟨huU, Or.inl rfl⟩; exact ⟨hvU, Or.inr rfl⟩]
          rw [hint, hp2] at h2 h3'; omega
        · have hint : U ∩ {u, v} = ∅ := by
            ext t; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
            rintro ht (rfl | rfl) <;> [exact huU ht; exact hvU ht]
          rw [hint, Finset.card_empty] at h2 h3'; rw [hp2] at h3'; omega
      by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U <;> by_cases hcU : c ∈ U
      · exact hkill a haS b hbS hab (Or.inl ⟨haU, hbU⟩)
      · exact hkill a haS b hbS hab (Or.inl ⟨haU, hbU⟩)
      · exact hkill a haS c hcS hac (Or.inl ⟨haU, hcU⟩)
      · exact hkill b hbS c hcS hbc (Or.inr ⟨hbU, hcU⟩)
      · exact hkill b hbS c hcS hbc (Or.inl ⟨hbU, hcU⟩)
      · exact hkill a haS c hcS hac (Or.inr ⟨haU, hcU⟩)
      · exact hkill a haS b hbS hab (Or.inr ⟨haU, hbU⟩)
      · exact hkill a haS b hbS hab (Or.inr ⟨haU, hbU⟩)
    · push Not at hconst_x
      rcases hconst_x with ⟨i1, hi1, i2, hi2, hne12⟩
      have hFt_zero_on_0 : ∀ z : Vec, (∀ i ∈ S, z i = 0) → Ft z = 0 := by
        intro z hz0
        by_contra hnz
        have hsq_z : (∑ i ∈ S, sgnBit (z i)) ^ 2 = (S.card : ℤ) ^ 2 := by
          have : ∑ i ∈ S, sgnBit (z i) = (S.card : ℤ) := by
            calc ∑ i ∈ S, sgnBit (z i) = ∑ _i ∈ S, (1 : ℤ) :=
                  Finset.sum_congr rfl fun i hi => by simp [hz0 i hi, sgnBit]
              _ = (S.card : ℤ) := by simp
          rw [this]
        have hsq_x : (∑ i ∈ S, sgnBit (sh x i)) ^ 2 = (S.card : ℤ) ^ 2 := by
          rw [← hsS_sq (sh x), ← hsS_supp z hnz, hsS_sq z, hsq_z]
        have habs : ∑ i ∈ S, sgnBit (sh x i) = (S.card : ℤ) ∨ ∑ i ∈ S, sgnBit (sh x i) = -(S.card : ℤ) :=
          sq_eq_sq_iff_eq_or_eq_neg.mp hsq_x
        have hwt := sum_sgnBit_eq_card_sub_two_wt S (sh x)
        have hpos1 : 0 < (S.filter (fun i => sh x i = 1)).card := by
          rcases zmod2_eq_zero_or_one (sh x i1) with h1 | h1
          · rcases zmod2_eq_zero_or_one (sh x i2) with h2 | h2
            · exact absurd (h1.trans h2.symm) hne12
            · exact Finset.card_pos.mpr ⟨i2, Finset.mem_filter.mpr ⟨hi2, h2⟩⟩
          · exact Finset.card_pos.mpr ⟨i1, Finset.mem_filter.mpr ⟨hi1, h1⟩⟩
        have hltS : (S.filter (fun i => sh x i = 1)).card < S.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ S)]
          rcases zmod2_eq_zero_or_one (sh x i1) with h1 | h1
          · exact ⟨i1, hi1, fun h => by have := (Finset.mem_filter.mp h).2; rw [h1] at this; exact (by decide : (0 : ZMod 2) ≠ 1) this⟩
          · rcases zmod2_eq_zero_or_one (sh x i2) with h2 | h2
            · exact ⟨i2, hi2, fun h => by have := (Finset.mem_filter.mp h).2; rw [h2] at this; exact (by decide : (0 : ZMod 2) ≠ 1) this⟩
            · exact absurd (h1.trans h2.symm) hne12
        rcases habs with hp | hn <;> omega
      intro U
      by_cases hU6 : U.card ≠ 6
      · exact hFt_walsh U hU6
      push Not at hU6
      let U_out := U \ S
      let U_in := U ∩ S
      let j := U_in.card
      have hdisj_S : Disjoint S U_out :=
        Finset.disjoint_left.mpr fun a ha h => (Finset.mem_sdiff.mp h).2 ha
      have hU_split : U_in ∪ U_out = U := by
        ext a; simp only [U_in, U_out, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      have hsum_zero : ∑ T ∈ S.powerset, walsh Ft (T ∪ U_out) = 0 := by
        have h1 : ∑ T ∈ S.powerset, walsh Ft (T ∪ U_out) =
            ∑ z : Vec, Ft z * chi U_out z * ∑ T ∈ S.powerset, chi T z := by
          simp only [walsh, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun T hT => ?_
          have hTdisj : Disjoint T U_out :=
            Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hT) hdisj_S
          have hchi : chi (T ∪ U_out) z = chi T z * chi U_out z := by
            simp only [chi, Finset.prod_union hTdisj]
          rw [hchi]; ring
        rw [h1]
        refine Finset.sum_eq_zero fun z _ => ?_
        rw [sum_chi_powerset]
        by_cases hall0 : ∀ i ∈ S, z i = 0
        · rw [hFt_zero_on_0 z hall0, zero_mul, zero_mul]
        · push Not at hall0
          rcases hall0 with ⟨i, hi, hzi⟩
          have hzi1 : z i = 1 := (zmod2_eq_zero_or_one (z i)).resolve_left hzi
          rw [prod_one_add_sgnBit_eq_zero i hi hzi1, mul_zero]
      have hcard_out : j + U_out.card = 6 := by
        have h1 := Finset.card_sdiff_add_card_inter U S
        dsimp only [j, U_in, U_out]; omega
      have hsum_eq : ∑ T ∈ S.powerset, walsh Ft (T ∪ U_out) =
          (Nat.choose S.card j : ℤ) * walsh Ft U := by
        have hsub_pc : S.powersetCard j ⊆ S.powerset := fun T hT =>
          Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hT).1
        have hfilt : ∑ T ∈ S.powerset, walsh Ft (T ∪ U_out) =
            ∑ T ∈ S.powersetCard j, walsh Ft (T ∪ U_out) := by
          rw [← Finset.sum_subset hsub_pc]
          intro T hT hTnot
          have hTsub : T ⊆ S := Finset.mem_powerset.mp hT
          have hTne : T.card ≠ j := fun h => hTnot (Finset.mem_powersetCard.mpr ⟨hTsub, h⟩)
          have hTdisj : Disjoint T U_out := Finset.disjoint_of_subset_left hTsub hdisj_S
          apply hFt_walsh
          rw [Finset.card_union_of_disjoint hTdisj]
          omega
        rw [hfilt]
        have hconst : ∀ T ∈ S.powersetCard j, walsh Ft (T ∪ U_out) = walsh Ft U := by
          intro T hT
          rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTc⟩
          rw [← hU_split]
          exact walsh_eq_of_card_eq_on_sym hdisj_S hwalsh_swap T U_in hTsub
            Finset.inter_subset_right hTc
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      rw [hsum_eq] at hsum_zero
      have hch_pos : (0 : ℤ) < Nat.choose S.card j :=
        Nat.cast_pos.mpr (Nat.choose_pos (Finset.card_le_card Finset.inter_subset_right))
      exact (mul_eq_zero.mp hsum_zero).resolve_left (ne_of_gt hch_pos)
  have hinv := walsh_inversion Ft (sh x)
  simp only [hwalsh_all_zero, zero_mul, Finset.sum_const_zero] at hinv
  have hFx : Ft (sh x) = ((orbSet A P y).card : ℤ) := by
    simp only [Ft, hsh_inv, F_orb, if_pos (self_mem_orbSet A P x)]
    have hxy : x ∉ orbSet A P y := fun h => hne (mkOrb_symm (mem_orbSet.mp h))
    simp [hxy]
  rw [hFx] at hinv
  have hpos : (0 : ℤ) < (orbSet A P y).card := Nat.cast_pos.mpr (orbSet_card_pos A P y)
  linarith

/-! ### Universal Lemma 2: `P`-Invariant 2-Twin Block + Disjoint Odd `P`-Invariant Set Is Impossible -/

theorem central_swap_odd_orb_false {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    {x y : Vec} (hne : ¬ mkOrb A P x y)
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v)))
    {a b : V} (hab : a ≠ b) (hsw : Equiv.swap a b ∈ P)
    (hSinv : ∀ p ∈ P, ∀ i ∈ ({a, b} : Finset V), p i ∈ ({a, b} : Finset V))
    {W : Finset V} (hWinv : ∀ p ∈ P, ∀ i ∈ W, p i ∈ W)
    (haW : a ∉ W) (hbW : b ∉ W) (hWodd : Odd W.card) :
    False := by
  let S : Finset V := {a, b}
  have hyS := (even_pinv_card2_orb hAsym hne hdeck hSinv (Finset.card_pair hab)).1
  have hsw_fix := central_swap_fixes_B hAsym hP hne hdeck hab hsw hSinv
  set x' : Vec := fun i => x i + if i ∈ S then 1 else 0
  have hsum_eq : ∑ w ∈ W, ∑ p : P, sgnBit (mkB A x (p.val a) (p.val w)) =
                 ∑ w ∈ W, ∑ p : P, sgnBit (mkB A y (p.val a) (p.val w)) :=
    Finset.sum_congr rfl fun w hw => weight2_avg_eq hAsym hP hdeck (fun h => haW (h ▸ hw))
  rcases hyS with ⟨q, hq⟩
  have hsum_y : ∑ w ∈ W, ∑ p : P, sgnBit (mkB A y (p.val a) (p.val w)) =
                ∑ w ∈ W, ∑ p : P, sgnBit (mkB A x' (p.val a) (p.val w)) := by
    refine Finset.sum_congr rfl fun w _ => ?_
    refine Fintype.sum_equiv (Equiv.mulLeft q) _ _ (fun p => ?_)
    have := hq (p.val a) (p.val w)
    simpa [Subgroup.coe_mul, Equiv.Perm.coe_mul] using congr_arg sgnBit this
  have hsum_neg : ∑ w ∈ W, ∑ p : P, sgnBit (mkB A x' (p.val a) (p.val w)) =
                  -(∑ w ∈ W, ∑ p : P, sgnBit (mkB A x (p.val a) (p.val w))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hpa : p.val a ∈ S := hSinv p.val p.prop a (Finset.mem_insert_self a {b})
    have hpw : p.val w ∈ W := hWinv p.val p.prop w hw
    have hpws : p.val w ∉ S := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => haW (h ▸ hpw), fun h => hbW (h ▸ hpw)⟩
    have hB : mkB A x' (p.val a) (p.val w) = mkB A x (p.val a) (p.val w) + 1 := by
      simp only [mkB, x', if_pos hpa, if_neg hpws]; ring
    rw [hB, sgnBit_add, sgnBit_one]; ring
  have hzero : ∑ w ∈ W, ∑ p : P, sgnBit (mkB A x (p.val a) (p.val w)) = 0 := by linarith
  have hB_ab : ∀ w ∈ W, mkB A x b w = mkB A x a w := by
    intro w hw
    have hwa : w ≠ a := fun h => haW (h ▸ hw)
    have hwb : w ≠ b := fun h => hbW (h ▸ hw)
    have h := hsw_fix a w
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hwa hwb] at h
  have hinner : ∑ w ∈ W, ∑ p : P, sgnBit (mkB A x (p.val a) (p.val w)) =
      (Nat.card P : ℤ) * ∑ w ∈ W, sgnBit (mkB A x a w) := by
    rw [Finset.sum_comm]
    calc ∑ p : P, ∑ w ∈ W, sgnBit (mkB A x (p.val a) (p.val w))
        = ∑ _p : P, ∑ w ∈ W, sgnBit (mkB A x a w) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          have hpa := hSinv p.val p.prop a (Finset.mem_insert_self a {b})
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpa
          have hrow : ∀ w ∈ W, mkB A x (p.val a) (p.val w) = mkB A x a (p.val w) := fun w hw => by
            rcases hpa with h1 | h1
            · rw [h1]
            · rw [h1, hB_ab _ (hWinv p.val p.prop w hw)]
          rw [Finset.sum_congr rfl (fun w hw => congr_arg sgnBit (hrow w hw))]
          exact Finset.sum_bij (fun w _ => p.val w)
            (fun w hw => hWinv p.val p.prop w hw)
            (fun _ _ _ _ h => p.val.injective h)
            (fun w hw => ⟨p.val⁻¹ w, hWinv (p⁻¹).val (p⁻¹).prop w hw, perm_apply_inv p.val w⟩)
            (fun _ _ => rfl)
      _ = (Nat.card P : ℤ) * ∑ w ∈ W, sgnBit (mkB A x a w) := by
          rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  rw [hinner] at hzero
  have hPpos : (0 : ℤ) < Nat.card P := Nat.cast_pos.mpr Nat.card_pos
  have hWzero : ∑ w ∈ W, sgnBit (mkB A x a w) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hPpos)
  have hparity := sum_sgnBit_parity (fun w => mkB A x a w) W
  rw [hWzero, zero_sub] at hparity
  rcases hparity with ⟨m, hm⟩
  rcases hWodd with ⟨k, hk⟩
  omega


/-! ### Stage 2: Universal Lemmas 3, 4, 5 & Deck-Invariant Engine -/

def wtS (S : Finset V) (u : Vec) : ℕ := (S.filter (fun i => u i = 1)).card

lemma wtS_add_one (S : Finset V) (u : Vec) :
    wtS S (fun i => u i + 1) = S.card - wtS S u := by
  have h1 : S.filter (fun i => u i + 1 = 1) = S.filter (fun i => u i ≠ 1) := by
    ext i
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hi, h⟩ <;> refine ⟨hi, ?_⟩
    · intro h1; rw [h1, zmod2_one_add_one] at h; exact (by decide : (0 : ZMod 2) ≠ 1) h
    · rcases zmod2_eq_zero_or_one (u i) with h0 | h1
      · simp [h0]
      · exact absurd h1 h
  have hsum := Finset.card_filter_add_card_filter_not (s := S) (p := fun i => u i = 1)
  have hne_eq : S.filter (fun i => u i ≠ 1) = S.filter (fun i => ¬ u i = 1) := rfl
  simp only [wtS, h1, hne_eq]
  omega

lemma wtS_perm (S : Finset V) (p : Equiv.Perm V) (hS : ∀ i ∈ S, p i ∈ S) (u : Vec) :
    wtS S (fun i => u (p i)) = wtS S u := by
  refine Finset.card_bij (fun i _ => p i) ?_ (fun _ _ _ _ h => p.injective h) ?_
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hiS, hui⟩
    exact Finset.mem_filter.mpr ⟨hS i hiS, hui⟩
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjS, huj⟩
    have hinv : p⁻¹ j ∈ S := by
      have himg : S.image p = S :=
        Finset.eq_of_subset_of_card_le
          (Finset.image_subset_iff.mpr hS)
          (by rw [Finset.card_image_of_injective _ p.injective])
      have : j ∈ S.image p := himg.symm ▸ hjS
      rcases Finset.mem_image.mp this with ⟨i, hiS, rfl⟩
      simpa using hiS
    refine ⟨p⁻¹ j, Finset.mem_filter.mpr ⟨hinv, by simpa [perm_apply_inv] using huj⟩, perm_apply_inv p j⟩

lemma wtS_flip_notMem {S : Finset V} {u : Vec} {v : V} (hv : v ∉ S) :
    wtS S (mkFlip u v) = wtS S u := by
  simp only [wtS]
  congr 1
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hi, h⟩
    have hiv : i ≠ v := fun heq => hv (heq ▸ hi)
    exact ⟨hi, by simpa [mkFlip, hiv] using h⟩
  · rintro ⟨hi, h⟩
    have hiv : i ≠ v := fun heq => hv (heq ▸ hi)
    exact ⟨hi, by simpa [mkFlip, hiv] using h⟩

lemma wtS_flip_mem_one {S : Finset V} {u : Vec} {v : V} (hv : v ∈ S) (huv : u v = 1) :
    wtS S (mkFlip u v) = wtS S u - 1 := by
  have hmem : v ∈ S.filter (fun i => u i = 1) := Finset.mem_filter.mpr ⟨hv, huv⟩
  have heq : S.filter (fun i => mkFlip u v i = 1) = (S.filter (fun i => u i = 1)).erase v := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase]
    by_cases hiv : i = v
    · subst hiv; simp [mkFlip, huv, zmod2_one_add_one]
    · simp [mkFlip, hiv]
  simp only [wtS, heq, Finset.card_erase_of_mem hmem]

lemma wtS_flip_mem_zero {S : Finset V} {u : Vec} {v : V} (hv : v ∈ S) (huv : u v = 0) :
    wtS S (mkFlip u v) = wtS S u + 1 := by
  have hnmem : v ∉ S.filter (fun i => u i = 1) := by
    intro h; have := (Finset.mem_filter.mp h).2; rw [huv] at this; exact (by decide : (0 : ZMod 2) ≠ 1) this
  have heq : S.filter (fun i => mkFlip u v i = 1) = insert v (S.filter (fun i => u i = 1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert]
    by_cases hiv : i = v
    · subst hiv; simp [mkFlip, hv, huv]
    · simp [mkFlip, hiv]
  simp only [wtS, heq, Finset.card_insert_of_notMem hnmem]

lemma sum_wtS_flips (S : Finset V) (u : Vec) :
    ∑ v ∈ S, wtS S (mkFlip u v) = wtS S u * (wtS S u - 1) + (S.card - wtS S u) * (wtS S u + 1) := by
  have hpart := (Finset.sum_filter_add_sum_filter_not S (fun v => u v = 1) (fun v => wtS S (mkFlip u v))).symm
  rw [hpart]
  have h1 : ∑ v ∈ S.filter (fun v => u v = 1), wtS S (mkFlip u v) = wtS S u * (wtS S u - 1) := by
    rw [Finset.sum_congr rfl fun v hv => wtS_flip_mem_one (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2,
      Finset.sum_const, smul_eq_mul]; rfl
  have h0 : ∑ v ∈ S.filter (fun v => u v ≠ 1), wtS S (mkFlip u v) = (S.card - wtS S u) * (wtS S u + 1) := by
    rw [Finset.sum_congr rfl fun v hv => wtS_flip_mem_zero (Finset.mem_filter.mp hv).1
        ((zmod2_eq_zero_or_one (u v)).resolve_right (Finset.mem_filter.mp hv).2),
      Finset.sum_const, smul_eq_mul]
    have hcsum := Finset.card_filter_add_card_filter_not (s := S) (p := fun v => u v = 1)
    have hle : wtS S u ≤ S.card := Finset.card_le_card (Finset.filter_subset _ S)
    congr 1; simp only [wtS] at hle ⊢; omega
  rw [h1, h0]

/-- Universal Lemma 3: Direct-product odd-odd block reconstruction (`|B|, |R|` odd `≥ 3`,
    `B` `P`-invariant, zero cross-edges between `B` and `R`). -/
theorem odd_odd_direct_product_recon {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    {B : Finset V} (hB_odd : Odd B.card) (hB3 : 3 ≤ B.card) (hB9 : B.card ≤ 9)
    (hBinv : ∀ p ∈ P, ∀ i ∈ B, p i ∈ B)
    (hcross : ∀ b ∈ B, ∀ r ∉ B, A b r = 0)
    {x y : Vec}
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v))) :
    mkOrb A P x y := by
  let R : Finset V := Finset.univ \ B
  have hmemR : ∀ i : V, i ∈ R ↔ i ∉ B := fun i => by simp [R]
  have hRinv : ∀ p ∈ P, ∀ i ∈ R, p i ∈ R := by
    intro p hp i hi
    rw [hmemR] at hi ⊢
    intro hpi
    have := hBinv p⁻¹ (P.inv_mem hp) (p i) hpi
    exact hi (by simpa using this)
  have hRcard : R.card = 12 - B.card := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) B
    have h2 : (Finset.univ : Finset V) ∩ B = B := Finset.univ_inter B
    rw [h2, Finset.card_univ, Fintype.card_fin] at h1
    dsimp only [R]; omega
  have hR3 : 3 ≤ R.card := by omega
  have hR_odd : Odd R.card := by rcases hB_odd with ⟨k, hk⟩; refine ⟨5 - k, ?_⟩; omega
  have hcross' : ∀ r ∉ B, ∀ b ∈ B, A r b = 0 := fun r hr b hb => by rw [hAsym, hcross b hb r hr]
  have hP_pres_A : ∀ p ∈ P, ∀ i j, A (p i) (p j) = A i j := by
    intro p hp i j
    have hpT := (hP p).mp hp
    by_cases hi : i ∈ B <;> by_cases hj : j ∈ B
    · rcases Finset.card_pos.mp (by omega : 0 < R.card) with ⟨r, hr⟩
      have hrB : r ∉ B := (hmemR r).mp hr
      have hprB : p r ∉ B := (hmemR (p r)).mp (hRinv p hp r hr)
      have h := hpT i j r
      simp only [mkT, hcross i hi r hrB, hcross j hj r hrB,
        hcross (p i) (hBinv p hp i hi) (p r) hprB, hcross (p j) (hBinv p hp j hj) (p r) hprB,
        add_zero] at h
      exact h
    · rw [hcross i hi j hj, hcross (p i) (hBinv p hp i hi) (p j) ((hmemR _).mp (hRinv p hp j ((hmemR j).mpr hj)))]
    · rw [hcross' i hi j hj, hcross' (p i) ((hmemR _).mp (hRinv p hp i ((hmemR i).mpr hi))) (p j) (hBinv p hp j hj)]
    · rcases Finset.card_pos.mp (by omega : 0 < B.card) with ⟨b, hb⟩
      have h := hpT i j b
      simp only [mkT, hcross' i hi b hb, hcross' j hj b hb,
        hcross' (p i) ((hmemR _).mp (hRinv p hp i ((hmemR i).mpr hi))) (p b) (hBinv p hp b hb),
        hcross' (p j) ((hmemR _).mp (hRinv p hp j ((hmemR j).mpr hj))) (p b) (hBinv p hp b hb),
        add_zero] at h
      exact h
  have hcomb : ∀ p ∈ P, ∀ q ∈ P, ∃ r ∈ P, (∀ i ∈ B, r i = p i) ∧ (∀ i ∉ B, r i = q i) := by
    intro p hp q hq
    let f : V → V := fun i => if i ∈ B then p i else q i
    let g : V → V := fun i => if i ∈ B then p⁻¹ i else q⁻¹ i
    have hfg : Function.LeftInverse g f ∧ Function.RightInverse g f := by
      constructor <;> intro i <;> by_cases hi : i ∈ B
      · simp only [f, g, if_pos hi, if_pos (hBinv p hp i hi), perm_inv_apply]
      · have hqi : q i ∉ B := (hmemR _).mp (hRinv q hq i ((hmemR i).mpr hi))
        simp only [f, g, if_neg hi, if_neg hqi, perm_inv_apply]
      · simp only [f, g, if_pos hi, if_pos (hBinv p⁻¹ (P.inv_mem hp) i hi), perm_apply_inv]
      · have hqi : q⁻¹ i ∉ B := (hmemR _).mp (hRinv q⁻¹ (P.inv_mem hq) i ((hmemR i).mpr hi))
        simp only [f, g, if_neg hi, if_neg hqi, perm_apply_inv]
    let r : Equiv.Perm V := Equiv.mk f g hfg.1 hfg.2
    have hrA : ∀ i j, A (r i) (r j) = A i j := by
      intro i j
      by_cases hi : i ∈ B <;> by_cases hj : j ∈ B
      · simpa [r, f, hi, hj] using hP_pres_A p hp i j
      · have hqj : q j ∉ B := (hmemR _).mp (hRinv q hq j ((hmemR j).mpr hj))
        simp only [r, Equiv.coe_fn_mk, f, if_pos hi, if_neg hj]
        rw [hcross (p i) (hBinv p hp i hi) (q j) hqj, hcross i hi j hj]
      · have hqi : q i ∉ B := (hmemR _).mp (hRinv q hq i ((hmemR i).mpr hi))
        simp only [r, Equiv.coe_fn_mk, f, if_neg hi, if_pos hj]
        rw [hcross' (q i) hqi (p j) (hBinv p hp j hj), hcross' i hi j hj]
      · simpa [r, f, hi, hj] using hP_pres_A q hq i j
    have hrP : r ∈ P := (hP r).mpr fun i j k => by simp only [mkT, hrA]
    exact ⟨r, hrP, fun i hi => by simp [r, f, hi], fun i hi => by simp [r, f, hi]⟩
  have horb_iff : ∀ u w : Vec,
      mkOrb A P u w ↔ ∃ p ∈ P, (∀ i, u i = w (p i)) ∨ (∀ i, u i = w (p i) + 1) := by
    intro u w
    constructor
    · rintro ⟨⟨p, hp⟩, hB⟩
      have hBeq : ∀ i j, mkB A u i j = mkB A (fun k => w (p k)) i j := fun i j => by
        rw [hB i j]; simp only [mkB, hP_pres_A p hp i j]
      rcases mkB_eq_iff.mp hBeq with heq | heq
      · exact ⟨p, hp, Or.inl (fun i => congr_fun heq i)⟩
      · exact ⟨p, hp, Or.inr (fun i => congr_fun heq i)⟩
    · rintro ⟨p, hp, heq | heq⟩
      · refine ⟨⟨p, hp⟩, fun i j => ?_⟩
        simp only [mkB, hP_pres_A p hp i j, heq]
      · refine ⟨⟨p, hp⟩, fun i j => ?_⟩
        simp only [mkB, hP_pres_A p hp i j, heq]
        calc A i j + (w (p i) + 1) + (w (p j) + 1) = A i j + w (p i) + w (p j) + (1 + 1) := by ring
          _ = A i j + w (p i) + w (p j) := by rw [zmod2_one_add_one, add_zero]
  let normB : Vec → Vec := fun u => if 2 * wtS B u < B.card then u else fun i => u i + 1
  have hnorm_orb : ∀ u : Vec, mkOrb A P u (normB u) := fun u => by
    dsimp only [normB]; split_ifs
    · exact mkOrb_refl A P u
    · exact mkOrb_add_one A P u
  have hnorm_lt : ∀ u : Vec, 2 * wtS B (normB u) < B.card := fun u => by
    dsimp only [normB]; split_ifs with h
    · exact h
    · rw [wtS_add_one]; rcases hB_odd with ⟨k, hk⟩; omega
  have hnorm_orb_iff : ∀ u w : Vec,
      mkOrb A P u w ↔ ∃ p ∈ P, ∀ i, normB u i = normB w (p i) := by
    intro u w
    have h1 : mkOrb A P u w ↔ mkOrb A P (normB u) (normB w) :=
      ⟨fun h => mkOrb_trans (mkOrb_symm (hnorm_orb u)) (mkOrb_trans h (hnorm_orb w)),
       fun h => mkOrb_trans (hnorm_orb u) (mkOrb_trans h (mkOrb_symm (hnorm_orb w)))⟩
    rw [h1, horb_iff]
    constructor
    · rintro ⟨p, hp, h | h⟩
      · exact ⟨p, hp, h⟩
      · exfalso
        have hwt1 : wtS B (normB u) = wtS B (fun i => normB w (p i) + 1) :=
          congr_arg (wtS B) (funext h)
        have hwt2 : wtS B (fun i => normB w (p i) + 1) = B.card - wtS B (normB w) := by
          rw [wtS_add_one B (fun i => normB w (p i)), wtS_perm B p (hBinv p hp)]
        have hlt1 := hnorm_lt u
        have hlt2 := hnorm_lt w
        omega
    · rintro ⟨p, hp, h⟩; exact ⟨p, hp, Or.inl h⟩
  let wb : Vec → ℕ := fun u => wtS B (normB u)
  let wr : Vec → ℕ := fun u => wtS R (normB u)
  have hwb_inv : ∀ u w : Vec, mkOrb A P u w → wb u = wb w := by
    intro u w h
    rcases (hnorm_orb_iff u w).mp h with ⟨p, hp, hpeq⟩
    calc wb u = wtS B (fun i => normB w (p i)) := congr_arg (wtS B) (funext hpeq)
      _ = wb w := wtS_perm B p (hBinv p hp) (normB w)
  have hwr_inv : ∀ u w : Vec, mkOrb A P u w → wr u = wr w := by
    intro u w h
    rcases (hnorm_orb_iff u w).mp h with ⟨p, hp, hpeq⟩
    calc wr u = wtS R (fun i => normB w (p i)) := congr_arg (wtS R) (funext hpeq)
      _ = wr w := wtS_perm R p (hRinv p hp) (normB w)
  let x0 := normB x
  let y0 := normB y
  have hx0_lt : 2 * wtS B x0 < B.card := hnorm_lt x
  have hy0_lt : 2 * wtS B y0 < B.card := hnorm_lt y
  suffices h0 : mkOrb A P x0 y0 by
    exact mkOrb_trans (hnorm_orb x) (mkOrb_trans h0 (mkOrb_symm (hnorm_orb y)))
  have hdeck0 : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x0 v) (mkFlip y0 (σ v)) := by
    rcases hdeck with ⟨σ, hσ⟩
    refine ⟨σ, fun v => ?_⟩
    have hfx : mkOrb A P (mkFlip x v) (mkFlip x0 v) := by
      dsimp only [x0, normB]; split_ifs
      · exact mkOrb_refl A P _
      · have : mkFlip (fun i => x i + 1) v = fun i => mkFlip x v i + 1 := by ext i; simp [mkFlip]; ring
        rw [this]; exact mkOrb_add_one A P _
    have hfy : mkOrb A P (mkFlip y (σ v)) (mkFlip y0 (σ v)) := by
      dsimp only [y0, normB]; split_ifs
      · exact mkOrb_refl A P _
      · have : mkFlip (fun i => y i + 1) (σ v) = fun i => mkFlip y (σ v) i + 1 := by ext i; simp [mkFlip]; ring
        rw [this]; exact mkOrb_add_one A P _
    exact mkOrb_trans (mkOrb_symm hfx) (mkOrb_trans (hσ v) hfy)
  rcases hdeck0 with ⟨σ, hσ⟩
  have hsum_wb : ∀ u : Vec, 2 * wtS B u < B.card →
      ∑ v : V, wb (mkFlip u v) =
        if 2 * (wtS B u + 1) < B.card then B.card + 10 * wtS B u else 11 * wtS B u := by
    intro u hult
    have hsplit : ∑ v : V, wb (mkFlip u v) =
        ∑ v ∈ B, wb (mkFlip u v) + ∑ v ∈ R, wb (mkFlip u v) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (· ∈ B) (fun v => wb (mkFlip u v))).symm
      have hBfilt : Finset.univ.filter (· ∈ B) = B := by ext v; simp
      have hRfilt : Finset.univ.filter (· ∉ B) = R := by ext v; simp [R]
      rw [h1, hBfilt, hRfilt]
    have hsumR : ∑ v ∈ R, wb (mkFlip u v) = R.card * wtS B u := by
      have hconst : ∀ v ∈ R, wb (mkFlip u v) = wtS B u := fun v hv => by
        have hwt := wtS_flip_notMem (u := u) ((hmemR v).mp hv)
        dsimp only [wb, normB]; rw [hwt, if_pos hult, hwt]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have hpartB := (Finset.sum_filter_add_sum_filter_not B (fun v => u v = 1) (fun v => wb (mkFlip u v))).symm
    have hsumB1 : ∑ v ∈ B.filter (fun v => u v = 1), wb (mkFlip u v) = wtS B u * (wtS B u - 1) := by
      have hconst : ∀ v ∈ B.filter (fun v => u v = 1), wb (mkFlip u v) = wtS B u - 1 := fun v hv => by
        have hwt := wtS_flip_mem_one (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2
        have hlt' : 2 * wtS B (mkFlip u v) < B.card := by omega
        dsimp only [wb, normB]; rw [if_pos hlt', hwt]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]; rfl
    have hsumB0_card : (B.filter (fun v => u v ≠ 1)).card = B.card - wtS B u := by
      have hcsum := Finset.card_filter_add_card_filter_not (s := B) (p := fun v => u v = 1)
      have hne_eq : B.filter (fun v => u v ≠ 1) = B.filter (fun v => ¬ u v = 1) := rfl
      simp only [wtS, hne_eq]; omega
    split_ifs with hlt2
    · have hsumB0 : ∑ v ∈ B.filter (fun v => u v ≠ 1), wb (mkFlip u v) = (B.card - wtS B u) * (wtS B u + 1) := by
        have hconst : ∀ v ∈ B.filter (fun v => u v ≠ 1), wb (mkFlip u v) = wtS B u + 1 := fun v hv => by
          have hwt := wtS_flip_mem_zero (Finset.mem_filter.mp hv).1
            ((zmod2_eq_zero_or_one (u v)).resolve_right (Finset.mem_filter.mp hv).2)
          have hlt' : 2 * wtS B (mkFlip u v) < B.card := by omega
          dsimp only [wb, normB]; rw [if_pos hlt', hwt]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hsumB0_card]
      rw [hsplit, hpartB, hsumB1, hsumB0, hsumR]
      have hle : wtS B u ≤ B.card := by omega
      cases hwu : wtS B u with
      | zero =>
        simp only [Nat.zero_sub, mul_zero, zero_add, Nat.sub_zero, mul_one, add_zero]
      | succ t =>
        have h1 : (t + 1) * t + (B.card - (t + 1)) * (t + 2) + R.card * (t + 1) =
            B.card + 10 * (t + 1) := by
          have hle' : t + 1 ≤ B.card := by omega
          zify [hle']
          have hRc : (R.card : ℤ) = 12 - B.card := by omega
          rw [hRc]; ring
        simpa using h1
    · have h2a : 2 * wtS B u + 1 = B.card := by rcases hB_odd with ⟨k, hk⟩; omega
      have hsumB0 : ∑ v ∈ B.filter (fun v => u v ≠ 1), wb (mkFlip u v) = (B.card - wtS B u) * wtS B u := by
        have hconst : ∀ v ∈ B.filter (fun v => u v ≠ 1), wb (mkFlip u v) = wtS B u := fun v hv => by
          have hwt := wtS_flip_mem_zero (Finset.mem_filter.mp hv).1
            ((zmod2_eq_zero_or_one (u v)).resolve_right (Finset.mem_filter.mp hv).2)
          have hnlt' : ¬ (2 * wtS B (mkFlip u v) < B.card) := by omega
          dsimp only [wb, normB]; rw [if_neg hnlt', wtS_add_one, hwt]; omega
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hsumB0_card]
      rw [hsplit, hpartB, hsumB1, hsumB0, hsumR]
      have hle : wtS B u ≤ B.card := by omega
      have ha1 : 1 ≤ wtS B u := by omega
      zify [hle, ha1] at *
      have hRc : (R.card : ℤ) = 12 - B.card := by omega
      rw [hRc]
      nlinarith
  have hsum_eq : ∑ v : V, wb (mkFlip x0 v) = ∑ v : V, wb (mkFlip y0 v) := by
    calc ∑ v : V, wb (mkFlip x0 v) = ∑ v : V, wb (mkFlip y0 (σ v)) :=
          Finset.sum_congr rfl fun v _ => hwb_inv _ _ (hσ v)
      _ = ∑ v : V, wb (mkFlip y0 v) := Fintype.sum_equiv σ _ _ (fun _ => rfl)
  rw [hsum_wb x0 hx0_lt, hsum_wb y0 hy0_lt] at hsum_eq
  have ha_eq : wtS B x0 = wtS B y0 := by
    split_ifs at hsum_eq with hx2 hy2
    · omega
    · have : 2 * wtS B y0 + 1 = B.card := by rcases hB_odd with ⟨k, hk⟩; omega
      omega
    · have : 2 * wtS B x0 + 1 = B.card := by rcases hB_odd with ⟨k, hk⟩; omega
      omega
    · omega
  have hfinish : (∃ p ∈ P, ∀ i ∈ B, x0 i = y0 (p i)) → (∃ q ∈ P, ∀ i ∉ B, x0 i = y0 (q i)) →
      mkOrb A P x0 y0 := by
    rintro ⟨p, hp, hBp⟩ ⟨q, hq, hRq⟩
    rcases hcomb p hp q hq with ⟨r, hrP, hrB, hrR⟩
    refine (horb_iff x0 y0).mpr ⟨r, hrP, Or.inl fun i => ?_⟩
    by_cases hi : i ∈ B
    · rw [hrB i hi]; exact hBp i hi
    · rw [hrR i hi]; exact hRq i hi
  by_cases ha_small : 2 * (wtS B x0 + 1) < B.card
  · have hy_small : 2 * (wtS B y0 + 1) < B.card := by omega
    have hwb_x_B : ∀ v ∈ B, wb (mkFlip x0 v) ≠ wtS B x0 := fun v hv => by
      rcases zmod2_eq_zero_or_one (x0 v) with h0 | h1
      · have hwt := wtS_flip_mem_zero hv h0
        have hlt' : 2 * wtS B (mkFlip x0 v) < B.card := by omega
        dsimp only [wb, normB]; rw [if_pos hlt', hwt]; omega
      · have hwt := wtS_flip_mem_one hv h1
        have hpos : 1 ≤ wtS B x0 := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, h1⟩⟩
        have hlt' : 2 * wtS B (mkFlip x0 v) < B.card := by omega
        dsimp only [wb, normB]; rw [if_pos hlt', hwt]; omega
    have hwb_x_R : ∀ v ∉ B, wb (mkFlip x0 v) = wtS B x0 := fun v hv => by
      have hwt := wtS_flip_notMem (u := x0) hv
      dsimp only [wb, normB]; rw [hwt, if_pos hx0_lt, hwt]
    have hwb_y_B : ∀ v ∈ B, wb (mkFlip y0 v) ≠ wtS B y0 := fun v hv => by
      rcases zmod2_eq_zero_or_one (y0 v) with h0 | h1
      · have hwt := wtS_flip_mem_zero hv h0
        have hlt' : 2 * wtS B (mkFlip y0 v) < B.card := by omega
        dsimp only [wb, normB]; rw [if_pos hlt', hwt]; omega
      · have hwt := wtS_flip_mem_one hv h1
        have hpos : 1 ≤ wtS B y0 := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, h1⟩⟩
        have hlt' : 2 * wtS B (mkFlip y0 v) < B.card := by omega
        dsimp only [wb, normB]; rw [if_pos hlt', hwt]; omega
    have hwb_y_R : ∀ v ∉ B, wb (mkFlip y0 v) = wtS B y0 := fun v hv => by
      have hwt := wtS_flip_notMem (u := y0) hv
      dsimp only [wb, normB]; rw [hwt, if_pos hy0_lt, hwt]
    apply hfinish
    · rcases Finset.card_pos.mp (by omega : 0 < R.card) with ⟨vR, hvR⟩
      have hvRB : vR ∉ B := (hmemR vR).mp hvR
      have hσR : σ vR ∉ B := by
        intro hmem
        have := hwb_inv _ _ (hσ vR)
        rw [hwb_x_R vR hvRB, ha_eq] at this
        exact hwb_y_B (σ vR) hmem this.symm
      rcases (hnorm_orb_iff _ _).mp (hσ vR) with ⟨p, hp, hpeq⟩
      have hnx : normB (mkFlip x0 vR) = mkFlip x0 vR := by
        dsimp only [normB]; rw [wtS_flip_notMem hvRB, if_pos hx0_lt]
      have hny : normB (mkFlip y0 (σ vR)) = mkFlip y0 (σ vR) := by
        dsimp only [normB]; rw [wtS_flip_notMem hσR, if_pos hy0_lt]
      rw [hnx, hny] at hpeq
      refine ⟨p, hp, fun i hi => ?_⟩
      have h1 : i ≠ vR := fun h => hvRB (h ▸ hi)
      have h2 : p i ≠ σ vR := fun h => hσR (h ▸ hBinv p hp i hi)
      simpa [mkFlip, h1, h2] using hpeq i
    · rcases Finset.card_pos.mp (by omega : 0 < B.card) with ⟨vB, hvB⟩
      have hσB : σ vB ∈ B := by
        by_contra hnot
        have := hwb_inv _ _ (hσ vB)
        rw [hwb_y_R (σ vB) hnot, ← ha_eq] at this
        exact hwb_x_B vB hvB this
      rcases (hnorm_orb_iff _ _).mp (hσ vB) with ⟨q, hq, hqeq⟩
      have hltx : 2 * wtS B (mkFlip x0 vB) < B.card := by
        rcases zmod2_eq_zero_or_one (x0 vB) with h0 | h1
        · rw [wtS_flip_mem_zero hvB h0]; omega
        · rw [wtS_flip_mem_one hvB h1]; omega
      have hlty : 2 * wtS B (mkFlip y0 (σ vB)) < B.card := by
        rcases zmod2_eq_zero_or_one (y0 (σ vB)) with h0 | h1
        · rw [wtS_flip_mem_zero hσB h0]; omega
        · rw [wtS_flip_mem_one hσB h1]; omega
      have hnx : normB (mkFlip x0 vB) = mkFlip x0 vB := by dsimp only [normB]; rw [if_pos hltx]
      have hny : normB (mkFlip y0 (σ vB)) = mkFlip y0 (σ vB) := by dsimp only [normB]; rw [if_pos hlty]
      rw [hnx, hny] at hqeq
      refine ⟨q, hq, fun i hi => ?_⟩
      have h1 : i ≠ vB := fun h => hi (h ▸ hvB)
      have h2 : q i ≠ σ vB := fun h => (hmemR _).mp (hRinv q hq i ((hmemR i).mpr hi)) (h ▸ hσB)
      simpa [mkFlip, h1, h2] using hqeq i
  · have h2a : 2 * wtS B x0 + 1 = B.card := by rcases hB_odd with ⟨k, hk⟩; omega
    have ha1 : 1 ≤ wtS B x0 := by omega
    have hwb_lt_iff : ∀ u : Vec, wtS B u = wtS B x0 → ∀ v : V,
        wb (mkFlip u v) < wtS B x0 ↔ v ∈ B ∧ u v = 1 := by
      intro u hu v
      by_cases hv : v ∈ B
      · rcases zmod2_eq_zero_or_one (u v) with h0 | h1
        · have hwt := wtS_flip_mem_zero hv h0
          have hnlt : ¬ (2 * wtS B (mkFlip u v) < B.card) := by omega
          have hwbv : wb (mkFlip u v) = wtS B x0 := by
            dsimp only [wb, normB]; rw [if_neg hnlt, wtS_add_one, hwt]; omega
          rw [hwbv]
          constructor <;> intro h
          · omega
          · exact absurd h.2 (by rw [h0]; decide)
        · have hwt := wtS_flip_mem_one hv h1
          have hlt : 2 * wtS B (mkFlip u v) < B.card := by omega
          have hwbv : wb (mkFlip u v) = wtS B x0 - 1 := by
            dsimp only [wb, normB]; rw [if_pos hlt, hwt]; omega
          rw [hwbv]
          exact ⟨fun _ => ⟨hv, h1⟩, fun _ => by omega⟩
      · have hwt := wtS_flip_notMem (u := u) hv
        have hlt : 2 * wtS B (mkFlip u v) < B.card := by omega
        have hwbv : wb (mkFlip u v) = wtS B x0 := by
          dsimp only [wb, normB]; rw [if_pos hlt, hwt]; exact hu
        rw [hwbv]
        exact ⟨fun h => by omega, fun h => absurd h.1 hv⟩
    have hR_match : ∃ q ∈ P, ∀ i ∉ B, x0 i = y0 (q i) := by
      rcases Finset.card_pos.mp (by omega : 0 < wtS B x0) with ⟨v1, hv1⟩
      rcases Finset.mem_filter.mp hv1 with ⟨hv1B, hv1_1⟩
      have hσ1 : σ v1 ∈ B ∧ y0 (σ v1) = 1 := by
        rw [← hwb_lt_iff y0 ha_eq.symm (σ v1), ← hwb_inv _ _ (hσ v1), hwb_lt_iff x0 rfl v1]
        exact ⟨hv1B, hv1_1⟩
      rcases (hnorm_orb_iff _ _).mp (hσ v1) with ⟨q, hq, hqeq⟩
      have hnx : normB (mkFlip x0 v1) = mkFlip x0 v1 := by
        dsimp only [normB]; rw [wtS_flip_mem_one hv1B hv1_1, if_pos (by omega : 2 * (wtS B x0 - 1) < B.card)]
      have hny : normB (mkFlip y0 (σ v1)) = mkFlip y0 (σ v1) := by
        dsimp only [normB]; rw [wtS_flip_mem_one hσ1.1 hσ1.2, if_pos (by omega : 2 * (wtS B y0 - 1) < B.card)]
      rw [hnx, hny] at hqeq
      refine ⟨q, hq, fun i hi => ?_⟩
      have h1 : i ≠ v1 := fun h => hi (h ▸ hv1B)
      have h2 : q i ≠ σ v1 := fun h => (hmemR _).mp (hRinv q hq i ((hmemR i).mpr hi)) (h ▸ hσ1.1)
      simpa [mkFlip, h1, h2] using hqeq i
    have hb_eq : wtS R x0 = wtS R y0 := by
      rcases hR_match with ⟨q, hq, hqeq⟩
      calc wtS R x0 = wtS R (fun i => y0 (q i)) := by
            simp only [wtS]; congr 1; ext i
            simp only [Finset.mem_filter]
            exact ⟨fun ⟨hi, h⟩ => ⟨hi, by rw [← hqeq i ((hmemR i).mp hi), h]⟩,
                   fun ⟨hi, h⟩ => ⟨hi, by rw [hqeq i ((hmemR i).mp hi), h]⟩⟩
        _ = wtS R y0 := wtS_perm R q (hRinv q hq) y0
    have hwr_B0 : ∀ u : Vec, wtS B u = wtS B x0 → ∀ v ∈ B, u v = 0 → wr (mkFlip u v) = R.card - wtS R u := by
      intro u hu v hv hv0
      have hwtB := wtS_flip_mem_zero hv hv0
      have hnlt : ¬ (2 * wtS B (mkFlip u v) < B.card) := by omega
      dsimp only [wr, normB]; rw [if_neg hnlt, wtS_add_one, wtS_flip_notMem (show v ∉ R by simp [R, hv])]
    have hwr_R1 : ∀ u : Vec, wtS B u = wtS B x0 → ∀ v ∈ R, u v = 1 → wr (mkFlip u v) = wtS R u - 1 := by
      intro u hu v hv hv1
      have hwtB := wtS_flip_notMem (u := u) ((hmemR v).mp hv)
      have hlt : 2 * wtS B (mkFlip u v) < B.card := by omega
      dsimp only [wr, normB]; rw [if_pos hlt, wtS_flip_mem_one hv hv1]
    have hwr_R0 : ∀ u : Vec, wtS B u = wtS B x0 → ∀ v ∈ R, u v = 0 → wr (mkFlip u v) = wtS R u + 1 := by
      intro u hu v hv hv0
      have hwtB := wtS_flip_notMem (u := u) ((hmemR v).mp hv)
      have hlt : 2 * wtS B (mkFlip u v) < B.card := by omega
      dsimp only [wr, normB]; rw [if_pos hlt, wtS_flip_mem_zero hv hv0]
    have hB_match : ∃ p ∈ P, ∀ i ∈ B, x0 i = y0 (p i) := by
      have hleR : wtS R x0 ≤ R.card := Finset.card_le_card (Finset.filter_subset _ R)
      have hcases : (1 ≤ wtS R x0 ∧ R.card - wtS R x0 ≠ wtS R x0 - 1) ∨
                    (wtS R x0 < R.card ∧ R.card - wtS R x0 ≠ wtS R x0 + 1) := by
        by_cases h0 : wtS R x0 = 0
        · exact Or.inr ⟨by omega, by omega⟩
        · by_cases htop : wtS R x0 = R.card
          · exact Or.inl ⟨by omega, by omega⟩
          · by_cases heq1 : R.card - wtS R x0 = wtS R x0 - 1
            · exact Or.inr ⟨by omega, by omega⟩
            · exact Or.inl ⟨by omega, heq1⟩
      rcases hcases with ⟨hpos, hne1⟩ | ⟨hltR, hne2⟩
      · rcases Finset.card_pos.mp (by omega : 0 < wtS R x0) with ⟨vR, hvR⟩
        rcases Finset.mem_filter.mp hvR with ⟨hvRR, hvR1⟩
        have hσR : σ vR ∉ B := by
          intro hmem
          rcases zmod2_eq_zero_or_one (y0 (σ vR)) with hy0 | hy1
          · have h1 := hwr_inv _ _ (hσ vR)
            rw [hwr_R1 x0 rfl vR hvRR hvR1, hwr_B0 y0 ha_eq.symm (σ vR) hmem hy0, ← hb_eq] at h1
            exact hne1 h1.symm
          · have h1 := hwb_inv _ _ (hσ vR)
            have hlt_y : wb (mkFlip y0 (σ vR)) < wtS B x0 := (hwb_lt_iff y0 ha_eq.symm (σ vR)).mpr ⟨hmem, hy1⟩
            have hnlt_x : ¬ (wb (mkFlip x0 vR) < wtS B x0) := fun h =>
              ((hmemR vR).mp hvRR) ((hwb_lt_iff x0 rfl vR).mp h).1
            exact hnlt_x (h1 ▸ hlt_y)
        rcases (hnorm_orb_iff _ _).mp (hσ vR) with ⟨p, hp, hpeq⟩
        have hnx : normB (mkFlip x0 vR) = mkFlip x0 vR := by
          dsimp only [normB]; rw [wtS_flip_notMem ((hmemR vR).mp hvRR), if_pos hx0_lt]
        have hny : normB (mkFlip y0 (σ vR)) = mkFlip y0 (σ vR) := by
          dsimp only [normB]; rw [wtS_flip_notMem hσR, if_pos hy0_lt]
        rw [hnx, hny] at hpeq
        refine ⟨p, hp, fun i hi => ?_⟩
        have h1 : i ≠ vR := fun h => ((hmemR vR).mp hvRR) (h ▸ hi)
        have h2 : p i ≠ σ vR := fun h => hσR (h ▸ hBinv p hp i hi)
        simpa [mkFlip, h1, h2] using hpeq i
      · have hpos0 : 0 < (R.filter (fun i => x0 i ≠ 1)).card := by
          have hcsum := Finset.card_filter_add_card_filter_not (s := R) (p := fun i => x0 i = 1)
          have hne_eq : R.filter (fun i => x0 i ≠ 1) = R.filter (fun i => ¬ x0 i = 1) := rfl
          have hltR' : (R.filter (fun i => x0 i = 1)).card < R.card := hltR
          rw [hne_eq]; omega
        rcases Finset.card_pos.mp hpos0 with ⟨vR, hvR⟩
        rcases Finset.mem_filter.mp hvR with ⟨hvRR, hvRn1⟩
        have hvR0 : x0 vR = 0 := (zmod2_eq_zero_or_one (x0 vR)).resolve_right hvRn1
        have hσR : σ vR ∉ B := by
          intro hmem
          rcases zmod2_eq_zero_or_one (y0 (σ vR)) with hy0 | hy1
          · have h1 := hwr_inv _ _ (hσ vR)
            rw [hwr_R0 x0 rfl vR hvRR hvR0, hwr_B0 y0 ha_eq.symm (σ vR) hmem hy0, ← hb_eq] at h1
            exact hne2 h1.symm
          · have h1 := hwb_inv _ _ (hσ vR)
            have hlt_y : wb (mkFlip y0 (σ vR)) < wtS B x0 := (hwb_lt_iff y0 ha_eq.symm (σ vR)).mpr ⟨hmem, hy1⟩
            have hnlt_x : ¬ (wb (mkFlip x0 vR) < wtS B x0) := fun h =>
              ((hmemR vR).mp hvRR) ((hwb_lt_iff x0 rfl vR).mp h).1
            exact hnlt_x (h1 ▸ hlt_y)
        rcases (hnorm_orb_iff _ _).mp (hσ vR) with ⟨p, hp, hpeq⟩
        have hnx : normB (mkFlip x0 vR) = mkFlip x0 vR := by
          dsimp only [normB]; rw [wtS_flip_notMem ((hmemR vR).mp hvRR), if_pos hx0_lt]
        have hny : normB (mkFlip y0 (σ vR)) = mkFlip y0 (σ vR) := by
          dsimp only [normB]; rw [wtS_flip_notMem hσR, if_pos hy0_lt]
        rw [hnx, hny] at hpeq
        refine ⟨p, hp, fun i hi => ?_⟩
        have h1 : i ≠ vR := fun h => ((hmemR vR).mp hvRR) (h ▸ hi)
        have h2 : p i ≠ σ vR := fun h => hσR (h ▸ hBinv p hp i hi)
        simpa [mkFlip, h1, h2] using hpeq i
    exact hfinish hB_match hR_match

/-! ### Universal Lemma 4: `P`-Invariant 2-Twin Block Weight-5 Reduction on `R = Fin 12 \ {a, b}` -/

def indDegMS (A : Mat) (U : Finset V) : Multiset ℕ :=
  U.val.map fun u => (U.filter fun v => v ≠ u ∧ A u v = 1).card

lemma indDegMS_image {A : Mat} {p : Equiv.Perm V} {U : Finset V}
    (hA : ∀ i ∈ U, ∀ j ∈ U, A (p i) (p j) = A i j) :
    indDegMS A (U.image p) = indDegMS A U := by
  simp only [indDegMS]
  have hval : (U.image p).val = U.val.map p := Finset.image_val_of_injOn (fun x _ y _ h => p.injective h)
  rw [hval, Multiset.map_map]
  refine Multiset.map_congr rfl fun u hu => ?_
  have huU : u ∈ U := Finset.mem_def.mpr hu
  simp only [Function.comp_apply]
  refine Finset.card_bij (fun v _ => p⁻¹ v) ?_ (fun _ _ _ _ h => p⁻¹.injective h) ?_
  · intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvimg, hne, hAv⟩
    rcases Finset.mem_image.mp hvimg with ⟨w, hwU, rfl⟩
    refine Finset.mem_filter.mpr ⟨by simpa using hwU, ?_, ?_⟩
    · intro h; exact hne (by simpa using congr_arg p h)
    · simpa [hA u huU w hwU] using hAv
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwU, hne, hAw⟩
    refine ⟨p w, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem p hwU,
      fun h => hne (p.injective h), by rw [hA u huU w hwU]; exact hAw⟩, by simp⟩

def deck4DegMS (A : Mat) (U : Finset V) : Multiset (Multiset ℕ) :=
  U.val.map fun v => indDegMS A (U.erase v)

theorem pinv_2twin_weight5_reduction {A : Mat} (hAsym : ∀ i j, A i j = A j i) (_hA0 : ∀ i, A i i = 0)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    {x y : Vec} (hne : ¬ mkOrb A P x y)
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v)))
    {a b : V} (hab : a ≠ b) (hsw : Equiv.swap a b ∈ P)
    (hSinv : ∀ p ∈ P, ∀ i ∈ ({a, b} : Finset V), p i ∈ ({a, b} : Finset V))
    (hAa : ∀ i, A a i = 0) (hAb : ∀ w, w ≠ a → w ≠ b → A b w = 0) :
    let R : Finset V := (Finset.univ.erase a).erase b
    ∃ U : Finset V, U ⊆ R ∧ U.card = 5 ∧
      (∀ p : Equiv.Perm V, p a = a → p b = b →
        (∀ i ∈ R, ∀ j ∈ R, A (p i) (p j) = A i j) → U.image p ≠ R \ U) ∧
      deck4DegMS A U = deck4DegMS A (R \ U) := by
  intro R
  have hmemR : ∀ i : V, i ∈ R ↔ i ≠ a ∧ i ≠ b := fun i => by
    simp only [R, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
  have hRcard : R.card = 10 := by
    have h1 : (Finset.univ.erase a : Finset V).card = 11 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    have hb_in : b ∈ (Finset.univ.erase a : Finset V) := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    dsimp only [R]
    rw [Finset.card_erase_of_mem hb_in, h1]
  have hRinv : ∀ p ∈ P, ∀ i ∈ R, p i ∈ R := by
    intro p hp i hi
    rw [hmemR] at hi ⊢
    constructor <;> intro h
    · have := hSinv p⁻¹ (P.inv_mem hp) (p i) (by rw [h]; simp)
      simp only [Finset.mem_insert, Finset.mem_singleton, perm_inv_apply] at this
      rcases this with rfl | rfl <;> tauto
    · have := hSinv p⁻¹ (P.inv_mem hp) (p i) (by rw [h]; simp)
      simp only [Finset.mem_insert, Finset.mem_singleton, perm_inv_apply] at this
      rcases this with rfl | rfl <;> tauto
  have hP_pres_R : ∀ p ∈ P, ∀ i ∈ R, ∀ j ∈ R, A (p i) (p j) = A i j := by
    intro p hp i hi j hj
    have hpa := hSinv p hp a (Finset.mem_insert_self a {b})
    have hpiR := (hmemR (p i)).mp (hRinv p hp i hi)
    have hpjR := (hmemR (p j)).mp (hRinv p hp j hj)
    have hApai : A (p a) (p i) = 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpa
      rcases hpa with h | h <;> rw [h]
      · exact hAa (p i)
      · exact hAb (p i) hpiR.1 hpiR.2
    have hApaj : A (p a) (p j) = 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpa
      rcases hpa with h | h <;> rw [h]
      · exact hAa (p j)
      · exact hAb (p j) hpjR.1 hpjR.2
    have hT := (hP p).mp hp i j a
    simp only [mkT, hAsym i a, hAsym j a, hAsym (p i) (p a), hAsym (p j) (p a),
      hAa i, hAa j, hApai, hApaj, add_zero] at hT
    exact hT
  have hab_diff_inv : ∀ z1 z2 : Vec, mkOrb A P z1 z2 → z1 a + z1 b = z2 a + z2 b := by
    intro z1 z2 ⟨⟨p, hp⟩, hB⟩
    rcases Finset.card_pos.mp (by omega : 0 < R.card) with ⟨w, hw⟩
    have hwR := (hmemR w).mp hw
    have hpwR := (hmemR (p w)).mp (hRinv p hp w hw)
    have h1 := hB a w
    have h2 := hB b w
    have hpa := hSinv p hp a (Finset.mem_insert_self a {b})
    have hpb := hSinv p hp b (by simp)
    have hpne : p a ≠ p b := fun h => hab (p.injective h)
    have hA_zero : ∀ s ∈ ({a, b} : Finset V), ∀ t, t ≠ a → t ≠ b → A s t = 0 := by
      intro s hs t hta htb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact hAa t
      · exact hAb t hta htb
    simp only [mkB, hAa w, hAb w hwR.1 hwR.2, hA_zero (p a) hpa (p w) hpwR.1 hpwR.2,
      hA_zero (p b) hpb (p w) hpwR.1 hpwR.2, zero_add] at h1 h2
    have hsum : z1 a + z1 b = z2 (p a) + z2 (p b) := by
      calc z1 a + z1 b = (z1 a + z1 w) + (z1 b + z1 w) := by
            calc z1 a + z1 b = z1 a + z1 b + (z1 w + z1 w) := by rw [zmod2_add_self, add_zero]
              _ = (z1 a + z1 w) + (z1 b + z1 w) := by ring
        _ = (z2 (p a) + z2 (p w)) + (z2 (p b) + z2 (p w)) := by rw [h1, h2]
        _ = z2 (p a) + z2 (p b) + (z2 (p w) + z2 (p w)) := by ring
        _ = z2 (p a) + z2 (p b) := by rw [zmod2_add_self, add_zero]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpa hpb
    rcases hpa with ha' | ha' <;> rcases hpb with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hpne
    · rw [ha', hb'] at hsum; exact hsum
    · rw [ha', hb', add_comm (z2 b) (z2 a)] at hsum; exact hsum
    · exact absurd (ha'.trans hb'.symm) hpne
  have horb_zero_ab : ∀ z1 z2 : Vec, z1 a = 0 → z1 b = 0 → z2 a = 0 → z2 b = 0 →
      mkOrb A P z1 z2 → ∃ p ∈ P, ∀ i ∈ R, z1 i = z2 (p i) := by
    intro z1 z2 h1a h1b h2a h2b ⟨⟨p, hp⟩, hB⟩
    refine ⟨p, hp, fun i hi => ?_⟩
    have hiR := (hmemR i).mp hi
    have hpiR := (hmemR (p i)).mp (hRinv p hp i hi)
    have h := hB a i
    have hpa := hSinv p hp a (Finset.mem_insert_self a {b})
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpa
    have hApai : A (p a) (p i) = 0 := by
      rcases hpa with h' | h' <;> rw [h']
      · exact hAa (p i)
      · exact hAb (p i) hpiR.1 hpiR.2
    have hz2pa : z2 (p a) = 0 := by rcases hpa with h' | h' <;> rw [h'] <;> assumption
    simpa [mkB, hAa i, h1a, hApai, hz2pa] using h
  have hsw_fix := central_swap_fixes_B hAsym hP hne hdeck hab hsw hSinv
  have hxab : x a = x b := by
    rcases Finset.card_pos.mp (by omega : 0 < R.card) with ⟨w, hw⟩
    have hwR := (hmemR w).mp hw
    have h := hsw_fix a w
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hwR.1 hwR.2] at h
    simp only [mkB, hAa w, hAb w hwR.1 hwR.2, zero_add] at h
    exact (add_right_cancel h).symm
  let u : Vec := if x a = 0 then x else fun i => x i + 1
  have hu_orb : mkOrb A P x u := by
    dsimp only [u]; split_ifs
    · exact mkOrb_refl A P x
    · exact mkOrb_add_one A P x
  have hua : u a = 0 := by
    dsimp only [u]; split_ifs with h
    · exact h
    · have h1 := (zmod2_eq_zero_or_one (x a)).resolve_left h; simp [h1, zmod2_one_add_one]
  have hub : u b = 0 := by
    dsimp only [u]; split_ifs with h
    · rw [← hxab]; exact h
    · have h1 := (zmod2_eq_zero_or_one (x a)).resolve_left h
      show x b + 1 = 0; rw [← hxab, h1]; exact zmod2_one_add_one
  have hyS := (even_pinv_card2_orb hAsym hne hdeck hSinv (Finset.card_pair hab)).1
  let v : Vec := fun i => u i + if i ∈ R then 1 else 0
  have hv_orb : mkOrb A P y v := by
    have h1 : mkOrb A P (fun i => x i + if i ∈ ({a, b} : Finset V) then 1 else 0)
        (fun i => u i + if i ∈ ({a, b} : Finset V) then 1 else 0) := by
      dsimp only [u]; split_ifs
      · exact mkOrb_refl A P _
      · have : (fun i => (x i + 1) + if i ∈ ({a, b} : Finset V) then 1 else 0) =
            fun i => (x i + if i ∈ ({a, b} : Finset V) then 1 else 0) + 1 := by ext i; ring
        rw [this]; exact mkOrb_add_one A P _
    have h2 : (fun i => (u i + if i ∈ ({a, b} : Finset V) then 1 else 0) + 1) = v := by
      ext i
      simp only [v, hmemR, Finset.mem_insert, Finset.mem_singleton]
      by_cases hia : i = a
      · simp [hia, add_assoc, zmod2_one_add_one]
      · by_cases hib : i = b
        · simp [hib, add_assoc, zmod2_one_add_one]
        · simp [hia, hib]
    have h3 : mkOrb A P (fun i => u i + if i ∈ ({a, b} : Finset V) then 1 else 0) v := by
      rw [← h2]; exact mkOrb_add_one A P _
    exact mkOrb_trans hyS (mkOrb_trans h1 h3)
  have hva : v a = 0 := by simp [v, hua, hmemR]
  have hvb : v b = 0 := by simp [v, hub, hmemR]
  have huv_ne : ¬ mkOrb A P u v := fun h =>
    hne (mkOrb_trans hu_orb (mkOrb_trans h (mkOrb_symm hv_orb)))
  have hdeck_uv : ∃ σ : Equiv.Perm V, ∀ i, mkOrb A P (mkFlip u i) (mkFlip v (σ i)) := by
    rcases hdeck with ⟨σ, hσ⟩
    rcases hu_orb with ⟨p1, hp1⟩
    rcases hv_orb with ⟨p2, hp2⟩
    have hτ1 : ∀ i, mkOrb A P (mkFlip x i) (mkFlip u (p1.val i)) := fun i =>
      mkOrb_flip_perm p1 hp1 i
    have hτ2 : ∀ i, mkOrb A P (mkFlip y i) (mkFlip v (p2.val i)) := fun i =>
      mkOrb_flip_perm p2 hp2 i
    refine ⟨p2.val * σ * p1.val⁻¹, fun i => ?_⟩
    have h1 := hτ1 (p1.val⁻¹ i)
    rw [perm_apply_inv] at h1
    have h2 := hσ (p1.val⁻¹ i)
    have h3 := hτ2 (σ (p1.val⁻¹ i))
    exact mkOrb_trans (mkOrb_symm h1) (mkOrb_trans h2 (by simpa [Equiv.Perm.mul_apply] using h3))
  rcases hdeck_uv with ⟨σ, hσ⟩
  have hσR : ∀ i ∈ R, σ i ∈ R := by
    intro i hi
    have hiR := (hmemR i).mp hi
    have hdiff := hab_diff_inv _ _ (hσ i)
    simp only [mkFlip, hua, hub, hva, hvb, if_neg hiR.1.symm, if_neg hiR.2.symm, add_zero, zero_add] at hdiff
    rw [hmemR]
    constructor <;> intro h
    · rw [h, if_pos rfl, if_neg hab.symm, add_zero] at hdiff; exact (by decide : (0 : ZMod 2) ≠ 1) hdiff
    · rw [h, if_neg hab, if_pos rfl, zero_add] at hdiff; exact (by decide : (0 : ZMod 2) ≠ 1) hdiff
  have hR_flip_orb : ∀ i ∈ R, ∃ p ∈ P, ∀ j ∈ R, mkFlip u i j = mkFlip v (σ i) (p j) := by
    intro i hi
    have hiR := (hmemR i).mp hi
    have hσiR := (hmemR (σ i)).mp (hσR i hi)
    exact horb_zero_ab _ _ (by simp [mkFlip, hua, hiR.1.symm]) (by simp [mkFlip, hub, hiR.2.symm])
      (by simp [mkFlip, hva, hσiR.1.symm]) (by simp [mkFlip, hvb, hσiR.2.symm]) (hσ i)
  have hwt_flip_eq : ∀ i ∈ R, wtS R (mkFlip u i) = wtS R (mkFlip v (σ i)) := by
    intro i hi
    rcases hR_flip_orb i hi with ⟨p, hp, hpeq⟩
    calc wtS R (mkFlip u i) = wtS R (fun j => mkFlip v (σ i) (p j)) := by
          simp only [wtS]; congr 1; ext j
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨hj, h⟩ => ⟨hj, by rw [← hpeq j hj, h]⟩, fun ⟨hj, h⟩ => ⟨hj, by rw [hpeq j hj, h]⟩⟩
      _ = wtS R (mkFlip v (σ i)) := wtS_perm R p (hRinv p hp) _
  have hsum_R : ∑ i ∈ R, wtS R (mkFlip u i) = ∑ i ∈ R, wtS R (mkFlip v i) := by
    calc ∑ i ∈ R, wtS R (mkFlip u i) = ∑ i ∈ R, wtS R (mkFlip v (σ i)) :=
          Finset.sum_congr rfl hwt_flip_eq
      _ = ∑ i ∈ R, wtS R (mkFlip v i) := by
          refine Finset.sum_bij (fun i _ => σ i) hσR (fun _ _ _ _ h => σ.injective h) ?_ (fun _ _ => rfl)
          intro j hj
          have himg : R.image σ = R :=
            Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hσR)
              (by rw [Finset.card_image_of_injective _ σ.injective])
          rcases Finset.mem_image.mp (himg.symm ▸ hj) with ⟨i, hi, rfl⟩
          exact ⟨i, hi, rfl⟩
  rw [sum_wtS_flips R u, sum_wtS_flips R v] at hsum_R
  have hwt_v : wtS R v = 10 - wtS R u := by
    have hv_eq : wtS R v = wtS R (fun i => u i + 1) := by
      simp only [wtS]; congr 1; ext i; simp only [Finset.mem_filter, v]
      constructor <;> rintro ⟨hi, h⟩ <;> exact ⟨hi, by simpa [hi] using h⟩
    rw [hv_eq, wtS_add_one, hRcard]
  have hwt_u_le : wtS R u ≤ 10 := by rw [← hRcard]; exact Finset.card_le_card (Finset.filter_subset _ R)
  have hwt_u5 : wtS R u = 5 := by
    rw [hRcard, hwt_v] at hsum_R
    generalize hw : wtS R u = w at hwt_u_le hsum_R
    interval_cases w <;> first | rfl | norm_num at hsum_R
  let U : Finset V := R.filter (fun i => u i = 1)
  have hRU : R \ U = R.filter (fun i => v i = 1) := by
    ext i
    simp only [U, Finset.mem_sdiff, Finset.mem_filter, v]
    constructor
    · rintro ⟨hiR, hnu⟩
      refine ⟨hiR, ?_⟩
      have hu0 : u i = 0 := (zmod2_eq_zero_or_one (u i)).resolve_right fun h => hnu ⟨hiR, h⟩
      simp [hiR, hu0]
    · rintro ⟨hiR, hv1⟩
      refine ⟨hiR, fun ⟨_, hu1⟩ => ?_⟩
      simp [hiR, hu1, zmod2_one_add_one] at hv1
  refine ⟨U, Finset.filter_subset _ R, hwt_u5, ?_, ?_⟩
  · intro p hpa hpb hpA himg
    have hpR : ∀ i ∈ R, p i ∈ R := fun i hi => by
      rw [hmemR] at hi ⊢
      exact ⟨fun h => hi.1 (p.injective (h.trans hpa.symm)), fun h => hi.2 (p.injective (h.trans hpb.symm))⟩
    have hp_allA : ∀ i j, A (p i) (p j) = A i j := by
      intro i j
      by_cases hi : i ∈ R <;> by_cases hj : j ∈ R
      · exact hpA i hi j hj
      · have hpiR := (hmemR (p i)).mp (hpR i hi)
        have hiR := (hmemR i).mp hi
        have hnotj : j = a ∨ j = b := by rw [hmemR] at hj; tauto
        rcases hnotj with hj' | hj'
        · rw [hj', hpa, hAsym _ a, hAsym i a, hAa, hAa]
        · rw [hj', hpb, hAsym _ b, hAsym i b, hAb _ hpiR.1 hpiR.2, hAb _ hiR.1 hiR.2]
      · have hpjR := (hmemR (p j)).mp (hpR j hj)
        have hjR := (hmemR j).mp hj
        have hnoti : i = a ∨ i = b := by rw [hmemR] at hi; tauto
        rcases hnoti with hi' | hi'
        · rw [hi', hpa, hAa, hAa]
        · rw [hi', hpb, hAb _ hpjR.1 hpjR.2, hAb _ hjR.1 hjR.2]
      · have hnoti : i = a ∨ i = b := by rw [hmemR] at hi; tauto
        have hnotj : j = a ∨ j = b := by rw [hmemR] at hj; tauto
        rcases hnoti with hi' | hi' <;> rcases hnotj with hj' | hj' <;> simp [hi', hj', hpa, hpb]
    have hpP : p ∈ P := (hP p).mpr fun i j k => by simp only [mkT, hp_allA]
    have huv_p : ∀ i, u i = v (p i) := by
      intro i
      by_cases hiR : i ∈ R
      · have hpiR := hpR i hiR
        by_cases hui : u i = 1
        · have hpi_mem : p i ∈ R \ U := himg ▸ Finset.mem_image_of_mem p (Finset.mem_filter.mpr ⟨hiR, hui⟩)
          have hpi_filt : p i ∈ R.filter (fun j => v j = 1) := hRU ▸ hpi_mem
          rw [hui, (Finset.mem_filter.mp hpi_filt).2]
        · have hu0 : u i = 0 := (zmod2_eq_zero_or_one (u i)).resolve_right hui
          have hpi_not : p i ∉ R \ U := by
            rw [← himg]
            intro hm
            rcases Finset.mem_image.mp hm with ⟨j, hjU, hjp⟩
            have hji : j = i := p.injective hjp
            subst hji
            exact hui (Finset.mem_filter.mp hjU).2
          rw [hRU] at hpi_not
          have hv0 : v (p i) = 0 := (zmod2_eq_zero_or_one (v (p i))).resolve_right fun h =>
            hpi_not (Finset.mem_filter.mpr ⟨hpiR, h⟩)
          rw [hu0, hv0]
      · have hnoti : i = a ∨ i = b := by rw [hmemR] at hiR; tauto
        rcases hnoti with hi' | hi' <;> simp [hi', hpa, hpb, hua, hub, hva, hvb]
    exact huv_ne ⟨⟨p, hpP⟩, fun i j => by simp only [mkB, hp_allA, huv_p]⟩
  · have hσU : ∀ i ∈ U, σ i ∈ R \ U := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiR, hui⟩
      have hσiR := hσR i hiR
      have hwt4 : wtS R (mkFlip v (σ i)) = 4 := by
        rw [← hwt_flip_eq i hiR, wtS_flip_mem_one hiR hui, hwt_u5]
      rw [hRU]
      refine Finset.mem_filter.mpr ⟨hσiR, ?_⟩
      rcases zmod2_eq_zero_or_one (v (σ i)) with h0 | h1
      · rw [wtS_flip_mem_zero hσiR h0, hwt_v, hwt_u5] at hwt4; omega
      · exact h1
    have hUimg : U.image σ = R \ U :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hσU) (by
        have hsd := Finset.card_sdiff_add_card_inter R U
        have hinter : R ∩ U = U := Finset.inter_eq_right.mpr (Finset.filter_subset _ R)
        rw [hinter] at hsd
        rw [Finset.card_image_of_injective _ σ.injective]
        have hUc : U.card = 5 := hwt_u5
        omega)
    have hstep : ∀ i ∈ U, indDegMS A (U.erase i) = indDegMS A ((R \ U).erase (σ i)) := by
      intro i hiU
      have hiR : i ∈ R := (Finset.mem_filter.mp hiU).1
      have hui : u i = 1 := (Finset.mem_filter.mp hiU).2
      have hσiRU : σ i ∈ R \ U := hσU i hiU
      have hvσi : v (σ i) = 1 :=
        (Finset.mem_filter.mp (show σ i ∈ R.filter (fun j => v j = 1) from hRU ▸ hσiRU)).2
      rcases hR_flip_orb i hiR with ⟨p, hp, hpeq⟩
      have himg4 : (U.erase i).image p = (R \ U).erase (σ i) := by
        ext w
        rw [Finset.mem_image, Finset.mem_erase, hRU, Finset.mem_filter]
        constructor
        · rintro ⟨j, hj, rfl⟩
          rcases Finset.mem_erase.mp hj with ⟨hji, hjU⟩
          rcases Finset.mem_filter.mp hjU with ⟨hjR, huj⟩
          have hfl : mkFlip u i j = 1 := by simp [mkFlip, hji, huj]
          rw [hpeq j hjR] at hfl
          have hpjR := hRinv p hp j hjR
          have hpne : p j ≠ σ i := by
            intro h; rw [h] at hfl
            simp [mkFlip, hvσi, zmod2_one_add_one] at hfl
          exact ⟨hpne, hpjR, by simpa [mkFlip, hpne] using hfl⟩
        · rintro ⟨hwne, hwR, hvw⟩
          have hpinvR : p⁻¹ w ∈ R := hRinv p⁻¹ (P.inv_mem hp) w hwR
          have hfl : mkFlip u i (p⁻¹ w) = 1 := by
            rw [hpeq (p⁻¹ w) hpinvR, perm_apply_inv]
            simpa [mkFlip, hwne] using hvw
          have hne_i : p⁻¹ w ≠ i := by
            intro h; rw [h] at hfl
            simp [mkFlip, hui, zmod2_one_add_one] at hfl
          refine ⟨p⁻¹ w, Finset.mem_erase.mpr ⟨hne_i, Finset.mem_filter.mpr ⟨hpinvR, ?_⟩⟩, perm_apply_inv p w⟩
          have hne_symm : p.symm w ≠ i := hne_i
          simpa [mkFlip, hne_symm] using hfl
      rw [← himg4, indDegMS_image]
      intro r hr s hs
      exact hP_pres_R p hp r (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).1
        s (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs)).1
    calc deck4DegMS A U
        = U.val.map (fun i => indDegMS A ((R \ U).erase (σ i))) :=
          Multiset.map_congr rfl fun i hi => hstep i (Finset.mem_def.mpr hi)
      _ = (U.val.map σ).map (fun j => indDegMS A ((R \ U).erase j)) := by
          rw [Multiset.map_map]; rfl
      _ = deck4DegMS A (R \ U) := by
          rw [← Finset.image_val_of_injOn (fun x _ y _ h => σ.injective h), hUimg]; rfl

/-! ### Universal Lemma 5: Module/Regularity Block Invariance for `C_7 / C_7^c` and `C_5` -/

lemma perm_conj_pow (p g : Equiv.Perm V) (k : ℕ) : (p * g * p⁻¹) ^ k = p * g ^ k * p⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    group

theorem block_no_partial_overlap_of_cycle {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    {B : Finset V} (hB_le10 : B.card ≤ 10) {g : Equiv.Perm V} (hgP : g ∈ P)
    (hg_fix : ∀ r ∉ B, g r = r)
    (hg_trans : ∀ u ∈ B, ∀ v ∈ B, ∃ k : ℕ, (g ^ k) u = v)
    (hcross : ∀ b ∈ B, ∀ r ∉ B, A b r = 0)
    (hno_split : ∀ W : Finset V, W ⊆ B → 2 ≤ W.card → W.card < B.card →
      ¬ (∀ u ∈ B \ W, (∀ w ∈ W, A u w = 1) ∨ (∀ w ∈ W, A u w = 0)))
    (hno_homog_m1 : ∀ w ∈ B,
      (∃ u1 ∈ B.erase w, ∃ u2 ∈ B.erase w, u1 ≠ u2 ∧ A u1 u2 = 1) ∧
      (∃ u1 ∈ B.erase w, ∃ u2 ∈ B.erase w, u1 ≠ u2 ∧ A u1 u2 = 0))
    (p : Equiv.Perm V) (hpP : p ∈ P) :
    B.image p = B ∨ Disjoint (B.image p) B := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hne_eq, hnot_disj⟩
  let B' := B.image p
  let U := B ∩ B'
  let W := B \ B'
  have hU_pos : 0 < U.card := by
    rw [Finset.not_disjoint_iff] at hnot_disj
    rcases hnot_disj with ⟨u, huB', huB⟩
    exact Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨huB, huB'⟩⟩
  have hW_pos : 0 < W.card := by
    by_contra h0
    have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
    have hsub : B ⊆ B' := Finset.sdiff_eq_empty_iff_subset.mp hW0
    have heq : B' = B := (Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_image_of_injective _ p.injective])).symm
    exact hne_eq heq
  have hUW_sum : W.card + U.card = B.card := by
    have := Finset.card_sdiff_add_card_inter B B'
    dsimp only [W, U]; omega
  have hW_lt : W.card < B.card := by omega
  let g' : Equiv.Perm V := p * g * p⁻¹
  have hg'P : g' ∈ P := P.mul_mem (P.mul_mem hpP hgP) (P.inv_mem hpP)
  have hg'_fix : ∀ x ∉ B', g' x = x := by
    intro x hx
    have hpinvx : p⁻¹ x ∉ B := fun h => hx (Finset.mem_image.mpr ⟨p⁻¹ x, h, perm_apply_inv p x⟩)
    simp only [g', Equiv.Perm.mul_apply, hg_fix (p⁻¹ x) hpinvx, perm_apply_inv]
  have hg'_pow_fix : ∀ x ∉ B', ∀ m : ℕ, (g' ^ m) x = x := by
    intro x hx m
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hg'_fix x hx]
  have hg'_trans : ∀ u ∈ B', ∀ v ∈ B', ∃ k : ℕ, (g' ^ k) u = v := by
    intro u hu v hv
    rcases Finset.mem_image.mp hu with ⟨u0, hu0, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨v0, hv0, rfl⟩
    rcases hg_trans u0 hu0 v0 hv0 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [perm_conj_pow]
    simp only [Equiv.Perm.mul_apply, perm_inv_apply, hk]
  have hV_nonempty : (B' \ B).Nonempty := by
    have h1 := Finset.card_sdiff_add_card_inter B' B
    have h2 : B' ∩ B = U := Finset.inter_comm B' B
    rw [h2, Finset.card_image_of_injective _ p.injective] at h1
    exact Finset.card_pos.mp (by omega)
  rcases hV_nonempty with ⟨v0, hv0⟩
  have hv0B' : v0 ∈ B' := (Finset.mem_sdiff.mp hv0).1
  have hv0nB : v0 ∉ B := (Finset.mem_sdiff.mp hv0).2
  by_cases hex_r : ∃ r : V, r ∉ B ∧ r ∉ B'
  · rcases hex_r with ⟨r, hrB, hrB'⟩
    have hg'_Gr : ∀ k : ℕ, ∀ i j, mkT A r ((g' ^ k) i) ((g' ^ k) j) = mkT A r i j := by
      intro k i j
      have h := (hP (g' ^ k)).mp (P.pow_mem hg'P k) r i j
      rwa [hg'_pow_fix r hrB' k] at h
    have hGr_B : ∀ u ∈ B, ∀ w ∈ B, mkT A r u w = A u w := fun u hu w hw => by
      simp only [mkT, hAsym r u, hAsym r w, hcross u hu r hrB, hcross w hw r hrB, zero_add]
    have hGr_vB : ∀ y ∉ B, ∀ w ∈ B, mkT A r y w = A r y := fun y hy w hw => by
      simp only [mkT, hAsym r w, hcross w hw r hrB, hAsym y w, hcross w hw y hy, add_zero]
    by_cases hW2 : 2 ≤ W.card
    · apply hno_split W Finset.sdiff_subset hW2 hW_lt
      intro u hu
      have huB : u ∈ B := (Finset.mem_sdiff.mp hu).1
      have huB' : u ∈ B' := by
        have hnotW := (Finset.mem_sdiff.mp hu).2
        by_contra hnB'; exact hnotW (Finset.mem_sdiff.mpr ⟨huB, hnB'⟩)
      rcases hg'_trans u huB' v0 hv0B' with ⟨k, hk⟩
      have hconst : ∀ w ∈ W, A u w = A r v0 := by
        intro w hw
        have hwB : w ∈ B := (Finset.mem_sdiff.mp hw).1
        have hwB' : w ∉ B' := (Finset.mem_sdiff.mp hw).2
        rw [← hGr_B u huB w hwB, ← hg'_Gr k u w, hk, hg'_pow_fix w hwB' k, hGr_vB v0 hv0nB w hwB]
      rcases zmod2_eq_zero_or_one (A r v0) with hc | hc
      · exact Or.inr fun w hw => (hconst w hw).trans hc
      · exact Or.inl fun w hw => (hconst w hw).trans hc
    · have hW1 : W.card = 1 := by omega
      rcases Finset.card_eq_one.mp hW1 with ⟨w0, hW_eq⟩
      have hw0B : w0 ∈ B := (Finset.mem_sdiff.mp (hW_eq ▸ Finset.mem_singleton_self w0)).1
      have hU_eq : U = B.erase w0 := by
        ext x; simp only [U, Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨hxB, hxB'⟩
          refine ⟨fun h => ?_, hxB⟩
          have : x ∈ W := hW_eq ▸ Finset.mem_singleton.mpr h
          exact (Finset.mem_sdiff.mp this).2 hxB'
        · rintro ⟨hxne, hxB⟩
          refine ⟨hxB, ?_⟩
          by_contra hxB'
          have : x ∈ W := Finset.mem_sdiff.mpr ⟨hxB, hxB'⟩
          rw [hW_eq, Finset.mem_singleton] at this
          exact hxne this
      have hB'_eq : B' = insert v0 U := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          by_cases hxB : x ∈ B
          · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hxB, hx⟩)
          · have hcard1 : (B' \ B).card = 1 := by
              have h1 := Finset.card_sdiff_add_card_inter B' B
              have h2 : B' ∩ B = U := Finset.inter_comm B' B
              rw [h2, Finset.card_image_of_injective _ p.injective] at h1
              omega
            rcases Finset.card_eq_one.mp hcard1 with ⟨v1, hv1⟩
            have hv01 : v0 = v1 := Finset.mem_singleton.mp (hv1 ▸ hv0)
            have hx1 : x = v1 := Finset.mem_singleton.mp (hv1 ▸ Finset.mem_sdiff.mpr ⟨hx, hxB⟩)
            exact Finset.mem_insert.mpr (Or.inl (hx1.trans hv01.symm))
        · have hv0U : v0 ∉ U := fun h => hv0nB (Finset.mem_inter.mp h).1
          rw [Finset.card_insert_of_notMem hv0U, Finset.card_image_of_injective _ p.injective]
          omega
      have hdeg_eq : ∀ u ∈ U,
          (B'.filter fun z => z ≠ u ∧ mkT A r u z = 1).card =
          (B'.filter fun z => z ≠ v0 ∧ mkT A r v0 z = 1).card := by
        intro u hu
        have huB' : u ∈ B' := (Finset.mem_inter.mp hu).2
        rcases hg'_trans u huB' v0 hv0B' with ⟨k, hk⟩
        have hgkB' : ∀ z ∈ B', (g' ^ k) z ∈ B' := by
          intro z hz
          have h1 : ∀ m : ℕ, ∀ t ∈ B', (g' ^ m) t ∈ B' := by
            intro m; induction m with
            | zero => intro t ht; exact ht
            | succ m ih =>
              intro t ht
              have htm := ih t ht
              rcases Finset.mem_image.mp htm with ⟨t0, ht0, ht0eq⟩
              have hgt0 : g t0 ∈ B := by
                by_contra hnB
                have hfix := hg_fix (g t0) hnB
                have hgt0_eq : g t0 = t0 := g.injective hfix
                exact hnB (hgt0_eq.symm ▸ ht0)
              have hgp : g' (p t0) = p (g t0) := by simp [g', Equiv.Perm.mul_apply]
              rw [pow_succ', Equiv.Perm.mul_apply, ← ht0eq, hgp]
              exact Finset.mem_image_of_mem p hgt0
          exact h1 k z hz
        refine Finset.card_bij (fun z _ => (g' ^ k) z) ?_ (fun _ _ _ _ h => (g' ^ k).injective h) ?_
        · intro z hz
          rcases Finset.mem_filter.mp hz with ⟨hzB', hzne, hT⟩
          refine Finset.mem_filter.mpr ⟨hgkB' z hzB', fun h => hzne ((g' ^ k).injective (h.trans hk.symm)), ?_⟩
          rw [← hk, hg'_Gr k u z]; exact hT
        · intro z hz
          rcases Finset.mem_filter.mp hz with ⟨hzB', hzne, hT⟩
          have hinvB' : (g' ^ k)⁻¹ z ∈ B' := by
            have himg : B'.image (g' ^ k) = B' :=
              Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hgkB')
                (by rw [Finset.card_image_of_injective _ (g' ^ k).injective])
            rcases Finset.mem_image.mp (himg.symm ▸ hzB') with ⟨t, ht, rfl⟩
            simpa using ht
          refine ⟨(g' ^ k)⁻¹ z, Finset.mem_filter.mpr ⟨hinvB',
            fun h => hzne (by rw [← hk, ← h, perm_apply_inv]), ?_⟩, perm_apply_inv (g' ^ k) z⟩
          rw [← hg'_Gr k u ((g' ^ k)⁻¹ z), hk, perm_apply_inv]; exact hT
      rcases zmod2_eq_zero_or_one (A r v0) with hc | hc
      · have hdeg0 : (B'.filter fun z => z ≠ v0 ∧ mkT A r v0 z = 1).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z hz ⟨hzne, hT⟩
          rw [hB'_eq, Finset.mem_insert] at hz
          have hzU : z ∈ U := hz.resolve_left hzne
          rw [hGr_vB v0 hv0nB z (Finset.mem_inter.mp hzU).1, hc] at hT
          exact (by decide : (0 : ZMod 2) ≠ 1) hT
        rcases (hno_homog_m1 w0 hw0B).1 with ⟨u1, hu1, u2, hu2, hne12, hA12⟩
        have hu1U : u1 ∈ U := hU_eq ▸ hu1
        have hu2U : u2 ∈ U := hU_eq ▸ hu2
        have hd := hdeg_eq u1 hu1U
        rw [hdeg0, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hd
        exact hd (hB'_eq ▸ Finset.mem_insert_of_mem hu2U)
          ⟨hne12.symm, by rw [hGr_B u1 (Finset.mem_inter.mp hu1U).1 u2 (Finset.mem_inter.mp hu2U).1]; exact hA12⟩
      · have hv0U : v0 ∉ U := fun h => hv0nB (Finset.mem_inter.mp h).1
        have hdegU : (B'.filter fun z => z ≠ v0 ∧ mkT A r v0 z = 1).card = U.card := by
          have heq : B'.filter (fun z => z ≠ v0 ∧ mkT A r v0 z = 1) = U := by
            ext z
            simp only [Finset.mem_filter, hB'_eq, Finset.mem_insert]
            constructor
            · rintro ⟨hz | hzU, hzne, _⟩
              · exact absurd hz hzne
              · exact hzU
            · intro hzU
              exact ⟨Or.inr hzU, fun h => hv0U (h ▸ hzU),
                by rw [hGr_vB v0 hv0nB z (Finset.mem_inter.mp hzU).1, hc]⟩
          rw [heq]
        rcases (hno_homog_m1 w0 hw0B).2 with ⟨u1, hu1, u2, hu2, hne12, hA12⟩
        have hu1U : u1 ∈ U := hU_eq ▸ hu1
        have hu2U : u2 ∈ U := hU_eq ▸ hu2
        have hd := hdeg_eq u1 hu1U
        rw [hdegU] at hd
        have hsub : B'.filter (fun z => z ≠ u1 ∧ mkT A r u1 z = 1) ⊆ B'.erase u1 := fun z hz =>
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hz).2.1, (Finset.mem_filter.mp hz).1⟩
        have hcard_er : (B'.erase u1).card = U.card := by
          rw [Finset.card_erase_of_mem (hB'_eq ▸ Finset.mem_insert_of_mem hu1U), hB'_eq,
            Finset.card_insert_of_notMem hv0U]; simp
        have heq_er : B'.filter (fun z => z ≠ u1 ∧ mkT A r u1 z = 1) = B'.erase u1 :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        have hu2_er : u2 ∈ B'.erase u1 :=
          Finset.mem_erase.mpr ⟨hne12.symm, hB'_eq ▸ Finset.mem_insert_of_mem hu2U⟩
        have hu2_filt : u2 ∈ B'.filter (fun z => z ≠ u1 ∧ mkT A r u1 z = 1) := heq_er.symm ▸ hu2_er
        have hT1 := (Finset.mem_filter.mp hu2_filt).2.2
        rw [hGr_B u1 (Finset.mem_inter.mp hu1U).1 u2 (Finset.mem_inter.mp hu2U).1, hA12] at hT1
        exact (by decide : (0 : ZMod 2) ≠ 1) hT1
  · push Not at hex_r
    have hW_card : W.card = 12 - B.card := by
      have hcov : B ∪ B' = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        by_cases hx : x ∈ B
        · exact Or.inl hx
        · exact Or.inr (hex_r x hx)
      have h1 := Finset.card_union_add_card_inter B B'
      rw [hcov, Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injective _ p.injective] at h1
      dsimp only [U] at hUW_sum; omega
    have hW2 : 2 ≤ W.card := by omega
    apply hno_split W Finset.sdiff_subset hW2 hW_lt
    intro u hu
    have huB : u ∈ B := (Finset.mem_sdiff.mp hu).1
    have huB' : u ∈ B' := by
      have hnotW := (Finset.mem_sdiff.mp hu).2
      by_contra hnB'; exact hnotW (Finset.mem_sdiff.mpr ⟨huB, hnB'⟩)
    rcases hg'_trans u huB' v0 hv0B' with ⟨k, hk⟩
    rcases Finset.card_pos.mp (by omega : 0 < W.card) with ⟨b0, hb0W⟩
    have hb0B : b0 ∈ B := (Finset.mem_sdiff.mp hb0W).1
    have hb0B' : b0 ∉ B' := (Finset.mem_sdiff.mp hb0W).2
    have hconst : ∀ w ∈ W, A u w = A u b0 := by
      intro w hw
      by_cases hwb : w = b0
      · rw [hwb]
      · have hwB : w ∈ B := (Finset.mem_sdiff.mp hw).1
        have hwB' : w ∉ B' := (Finset.mem_sdiff.mp hw).2
        have hT := (hP (g' ^ k)).mp (P.pow_mem hg'P k) b0 u w
        rw [hg'_pow_fix b0 hb0B' k, hk, hg'_pow_fix w hwB' k] at hT
        simp only [mkT, hAsym b0 u, hcross b0 hb0B v0 hv0nB,
          hAsym v0 w, hcross w hwB v0 hv0nB, zero_add, add_zero] at hT
        have h1 : A u b0 + A u w + A b0 w = 0 + A b0 w := by
          calc A u b0 + A u w + A b0 w = A u b0 + A b0 w + A u w := by ring
            _ = A b0 w := hT.symm
            _ = 0 + A b0 w := by ring
        have h2 : A u b0 + A u w = 0 := add_right_cancel h1
        calc A u w = (A u b0 + A u w) + A u b0 := by
              calc A u w = A u w + (A u b0 + A u b0) := by rw [zmod2_add_self, add_zero]
                _ = (A u b0 + A u w) + A u b0 := by ring
          _ = A u b0 := by rw [h2, zero_add]
    rcases zmod2_eq_zero_or_one (A u b0) with hc | hc
    · exact Or.inr fun w hw => (hconst w hw).trans hc
    · exact Or.inl fun w hw => (hconst w hw).trans hc

/-! ### Universal Deck-Invariant Engine (`B_degseq` + `B_edp`) -/

def degB (A : Mat) (x : Vec) (i : V) : ℕ :=
  (Finset.univ.filter fun j : V => j ≠ i ∧ mkB A x i j = 1).card

def invB_degMS (A : Mat) (x : Vec) : Multiset ℕ :=
  (Finset.univ : Finset V).val.map (degB A x)

def invB_edp (A : Mat) (x : Vec) : ℕ :=
  ∑ i : V, ∑ j : V, if i ≠ j ∧ mkB A x i j = 1 then degB A x i * degB A x j else 0

lemma degB_iso {A : Mat} {x y : Vec} {p : Equiv.Perm V}
    (hB : ∀ i j, mkB A x i j = mkB A y (p i) (p j)) (i : V) :
    degB A x i = degB A y (p i) := by
  refine Finset.card_bij (fun j _ => p j) ?_ (fun _ _ _ _ h => p.injective h) ?_
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨_, hne, h1⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne (p.injective h), by rw [← hB i j]; exact h1⟩
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨_, hne, h1⟩
    refine ⟨p⁻¹ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun h => hne (by rw [← h, perm_apply_inv]), ?_⟩, perm_apply_inv p k⟩
    rw [hB i (p⁻¹ k), perm_apply_inv]; exact h1

lemma invB_degMS_eq_of_mkOrb {A : Mat} {P : Subgroup (Equiv.Perm V)} {x y : Vec}
    (h : mkOrb A P x y) : invB_degMS A x = invB_degMS A y := by
  rcases h with ⟨p, hB⟩
  simp only [invB_degMS]
  have h1 : (Finset.univ : Finset V).val.map (degB A x) =
      (Finset.univ : Finset V).val.map ((degB A y) ∘ p.val) :=
    Multiset.map_congr rfl fun i _ => degB_iso hB i
  rw [h1, ← Multiset.map_map]
  have h2 : (Finset.univ : Finset V).val.map p.val = (Finset.univ : Finset V).val := by
    have : (Finset.univ : Finset V).image p.val = Finset.univ := by
      ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨p.val⁻¹ v, perm_apply_inv p.val v⟩
    calc (Finset.univ : Finset V).val.map p.val
        = ((Finset.univ : Finset V).image p.val).val :=
          (Finset.image_val_of_injOn (fun a _ b _ h => p.val.injective h)).symm
      _ = (Finset.univ : Finset V).val := congr_arg Finset.val this
  rw [h2]

lemma invB_edp_eq_of_mkOrb {A : Mat} {P : Subgroup (Equiv.Perm V)} {x y : Vec}
    (h : mkOrb A P x y) : invB_edp A x = invB_edp A y := by
  rcases h with ⟨p, hB⟩
  simp only [invB_edp]
  refine Fintype.sum_equiv p.val _ _ fun i => Fintype.sum_equiv p.val _ _ fun j => ?_
  have hne : (i ≠ j) ↔ (p.val i ≠ p.val j) := ⟨fun h1 h2 => h1 (p.val.injective h2), fun h1 h2 => h1 (congr_arg p.val h2)⟩
  simp only [hne, hB i j, degB_iso hB i, degB_iso hB j]

def deckInvMS (A : Mat) (x : Vec) : Multiset (Multiset ℕ × ℕ) :=
  (Finset.univ : Finset V).val.map fun v => (invB_degMS A (mkFlip x v), invB_edp A (mkFlip x v))

lemma deckInvMS_eq_of_deck {A : Mat} {P : Subgroup (Equiv.Perm V)} {x y : Vec}
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v))) :
    deckInvMS A x = deckInvMS A y := by
  rcases hdeck with ⟨σ, hσ⟩
  simp only [deckInvMS]
  have h1 : (Finset.univ : Finset V).val.map (fun v => (invB_degMS A (mkFlip x v), invB_edp A (mkFlip x v))) =
      (Finset.univ : Finset V).val.map ((fun v => (invB_degMS A (mkFlip y v), invB_edp A (mkFlip y v))) ∘ σ) :=
    Multiset.map_congr rfl fun v _ => Prod.ext (invB_degMS_eq_of_mkOrb (hσ v)) (invB_edp_eq_of_mkOrb (hσ v))
  rw [h1, ← Multiset.map_map]
  have h2 : (Finset.univ : Finset V).val.map σ = (Finset.univ : Finset V).val := by
    have : (Finset.univ : Finset V).image σ = Finset.univ := by
      ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨σ⁻¹ v, perm_apply_inv σ v⟩
    calc (Finset.univ : Finset V).val.map σ
        = ((Finset.univ : Finset V).image σ).val :=
          (Finset.image_val_of_injOn (fun a _ b _ h => σ.injective h)).symm
      _ = (Finset.univ : Finset V).val := congr_arg Finset.val this
  rw [h2]




/-! ### Stage 3: Fast Bridge, Cycle Conjugation, `q = 11`, `q = 7`, and `q = 5 (5, 1^7) → (5, 5, 1, 1)` -/

open SwitchH1Decide

lemma sum_fin12_nat (f : Fin 12 → ℕ) :
    ∑ i : Fin 12, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  rfl

lemma bool_xor_zmod2 (a b : Bool) :
    (if (a != b) then (1 : ZMod 2) else 0) = (if a then 1 else 0) + (if b then 1 else 0) := by
  cases a <;> cases b <;> decide

lemma zmod2_eq_one_iff_bool (b : Bool) :
    ((if b then (1 : ZMod 2) else 0) = 1) ↔ b = true := by
  cases b <;> decide

def vecOfB12 (b : B12) : Vec := fun i => if b.get i then 1 else 0
def vecOfMask (m : ℕ) : Vec := vecOfB12 (ofMask m)

lemma ofMask_get_lt (m : ℕ) (i : V) :
    (ofMask m).get i = ((m / 2 ^ i.val) % 2 == 1) := by
  rcases i with ⟨i, hi⟩
  interval_cases i <;> simp [ofMask, B12.get]

lemma exists_mask_of_vec11 (x : Vec) (hx11 : x 11 = 0) :
    ∃ m : ℕ, m < 2048 ∧ vecOfMask m = x := by
  let b : ℕ → ℕ := fun k => if h : k < 12 then if x ⟨k, h⟩ = 1 then 1 else 0 else 0
  let m : ℕ :=
    b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 + 32 * b 5 +
    64 * b 6 + 128 * b 7 + 256 * b 8 + 512 * b 9 + 1024 * b 10
  have hb_le : ∀ k : ℕ, b k ≤ 1 := fun k => by dsimp only [b]; split_ifs <;> omega
  have hm_lt : m < 2048 := by
    have h0 := hb_le 0; have h1 := hb_le 1; have h2 := hb_le 2; have h3 := hb_le 3
    have h4 := hb_le 4; have h5 := hb_le 5; have h6 := hb_le 6; have h7 := hb_le 7
    have h8 := hb_le 8; have h9 := hb_le 9; have h10 := hb_le 10
    dsimp only [m]; omega
  refine ⟨m, hm_lt, ?_⟩
  ext i
  simp only [vecOfMask, vecOfB12, ofMask_get_lt]
  have hbit : ∀ k : ℕ, k < 11 → (m / 2 ^ k) % 2 = b k := by
    intro k hk
    have h0 := hb_le 0; have h1 := hb_le 1; have h2 := hb_le 2; have h3 := hb_le 3
    have h4 := hb_le 4; have h5 := hb_le 5; have h6 := hb_le 6; have h7 := hb_le 7
    have h8 := hb_le 8; have h9 := hb_le 9; have h10 := hb_le 10
    interval_cases k <;> (dsimp only [m]; omega)
  by_cases hi11 : i = 11
  · subst hi11
    have hdiv : m / 2048 = 0 := Nat.div_eq_of_lt hm_lt
    change (if (m / 2048 % 2 == 1) then (1 : ZMod 2) else 0) = x 11
    simp [hdiv, hx11]
  · have hilt : i.val < 11 := by
      have hi12 : i.val < 12 := i.isLt
      have hne : i.val ≠ 11 := fun h => hi11 (Fin.ext h)
      omega
    rw [hbit i.val hilt]
    have hbi : b i.val = if x i = 1 then 1 else 0 := by
      simp only [b, dif_pos i.isLt, Fin.eta]
    rw [hbi]
    rcases zmod2_eq_zero_or_one (x i) with h0 | h1
    · simp [h0]
    · simp [h1]

lemma flipB12_vec (x : B12) (v : V) :
    vecOfB12 (flipB12 x v) = mkFlip (vecOfB12 x) v := by
  ext i
  simp only [vecOfB12, mkFlip]
  fin_cases v <;> fin_cases i <;>
    simp only [flipB12, B12.get, Fin.isValue] <;>
    first | (cases x.b0 <;> decide) | (cases x.b1 <;> decide) | (cases x.b2 <;> decide) |
            (cases x.b3 <;> decide) | (cases x.b4 <;> decide) | (cases x.b5 <;> decide) |
            (cases x.b6 <;> decide) | (cases x.b7 <;> decide) | (cases x.b8 <;> decide) |
            (cases x.b9 <;> decide) | (cases x.b10 <;> decide) | (cases x.b11 <;> decide) |
            simp

lemma rowB_get (r x : B12) (xi : Bool) (j : V) :
    (rowB r x xi).get j = (r.get j != (xi != x.get j)) := by
  fin_cases j <;> rfl

lemma rowB_iff_mkB {A : Mat} {rows : Fin 12 → B12}
    (hrows : ∀ i j : V, (A i j = 1) ↔ (rows i).get j = true)
    (x : B12) (i j : V) :
    (rowB (rows i) x (x.get i)).get j = true ↔ mkB A (vecOfB12 x) i j = 1 := by
  rw [rowB_get]
  have hA : A i j = if (rows i).get j then 1 else 0 := by
    rcases zmod2_eq_zero_or_one (A i j) with h0 | h1
    · have hf : (rows i).get j = false := by
        cases hb : (rows i).get j
        · rfl
        · exact absurd ((hrows i j).mpr hb) (by rw [h0]; decide)
      rw [h0, hf]; rfl
    · rw [h1, (hrows i j).mp h1]; rfl
  rw [mkB, hA, vecOfB12, vecOfB12, ← zmod2_eq_one_iff_bool, bool_xor_zmod2, bool_xor_zmod2, add_assoc]

lemma popB12_eq_card (e : B12) :
    popB12 e = (Finset.univ.filter fun j : V => e.get j = true).card := by
  have h1 : (Finset.univ.filter fun j : V => e.get j = true).card =
      ∑ j : V, if e.get j = true then 1 else 0 := by
    rw [Finset.card_filter]
  rw [h1, sum_fin12_nat]
  simp only [popB12, bi, B12.get, Fin.isValue, Bool.if_true_left, Bool.or_false]
  rfl

lemma popB12_rowB_eq_degB {A : Mat} (hA0 : ∀ i, A i i = 0) {rows : Fin 12 → B12}
    (hrows : ∀ i j : V, (A i j = 1) ↔ (rows i).get j = true)
    (x : B12) (i : V) :
    popB12 (rowB (rows i) x (x.get i)) = degB A (vecOfB12 x) i := by
  rw [popB12_eq_card, degB]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowB_iff_mkB hrows]
  constructor
  · intro h1
    refine ⟨?_, h1⟩
    rintro rfl
    simp [mkB, hA0, zmod2_add_self] at h1
  · exact fun ⟨_, h1⟩ => h1

lemma degB_flip_self {A : Mat} (hA0 : ∀ i, A i i = 0) (z : Vec) (v : V) :
    degB A (mkFlip z v) v = 11 - degB A z v := by
  have hpart : (Finset.univ.erase v : Finset V).card = 11 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have h1 : Finset.univ.filter (fun j : V => j ≠ v ∧ mkB A (mkFlip z v) v j = 1) =
      (Finset.univ.erase v).filter (fun j : V => ¬ (mkB A z v j = 1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨hjv, hB⟩
      refine ⟨hjv, fun h0 => ?_⟩
      simp only [mkB, mkFlip, ite_true, if_neg hjv, add_zero] at hB
      have hB' : (A v j + z v + z j) + 1 = 1 := by
        calc (A v j + z v + z j) + 1 = A v j + (z v + 1) + z j := by ring
          _ = 1 := hB
      rw [show A v j + z v + z j = 1 from h0, zmod2_one_add_one] at hB'
      exact (by decide : (0 : ZMod 2) ≠ 1) hB'
    · rintro ⟨hjv, hnot⟩
      refine ⟨hjv, ?_⟩
      have h0 : mkB A z v j = 0 := (zmod2_eq_zero_or_one _).resolve_right hnot
      simp only [mkB, mkFlip, ite_true, if_neg hjv, add_zero]
      calc A v j + (z v + 1) + z j = (A v j + z v + z j) + 1 := by ring
        _ = 1 := by rw [show A v j + z v + z j = 0 from h0, zero_add]
  have h2 : Finset.univ.filter (fun j : V => j ≠ v ∧ mkB A z v j = 1) =
      (Finset.univ.erase v).filter (fun j : V => mkB A z v j = 1) := by
    ext j; simp [Finset.mem_erase]
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ.erase v : Finset V))
    (p := fun j : V => mkB A z v j = 1)
  rw [hpart] at hsum
  simp only [degB, h1, h2]
  omega

lemma degB_flip_ne {A : Mat} (hAsym : ∀ i j, A i j = A j i) (z : Vec) {v i : V} (hiv : i ≠ v) :
    degB A (mkFlip z v) i = if mkB A z v i = 1 then degB A z i - 1 else degB A z i + 1 := by
  have hsym : mkB A z v i = mkB A z i v := by simp only [mkB, hAsym v i]; ring
  let S := Finset.univ.filter (fun j : V => j ≠ i ∧ mkB A z i j = 1)
  let S' := Finset.univ.filter (fun j : V => j ≠ i ∧ mkB A (mkFlip z v) i j = 1)
  have hflip_ne : ∀ j : V, j ≠ v → mkB A (mkFlip z v) i j = mkB A z i j := fun j hjv => by
    simp [mkB, mkFlip, if_neg hiv, if_neg hjv]
  have hflip_v : mkB A (mkFlip z v) i v = mkB A z i v + 1 := by
    simp only [mkB, mkFlip, if_neg hiv, ite_true, add_zero]; ring
  split_ifs with h1
  · have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiv.symm, hsym ▸ h1⟩
    have hS' : S' = S.erase v := by
      ext j
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hjv : j = v
      · subst hjv
        have h1' : mkB A z i j = 1 := hsym ▸ h1
        rw [hflip_v, h1', zmod2_one_add_one]
        simp
      · rw [hflip_ne j hjv]; simp [hjv]
    change S'.card = S.card - 1
    rw [hS', Finset.card_erase_of_mem hvS]
  · have h0 : mkB A z i v = 0 := (zmod2_eq_zero_or_one _).resolve_right (by rwa [← hsym])
    have hvnotS : v ∉ S := by
      intro h; have := (Finset.mem_filter.mp h).2.2; rw [h0] at this; exact (by decide : (0 : ZMod 2) ≠ 1) this
    have hS' : S' = insert v S := by
      ext j
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hjv : j = v
      · subst hjv
        rw [hflip_v, h0, zero_add]
        simp [hiv.symm]
      · rw [hflip_ne j hjv]; simp [hjv]
    change S'.card = S.card + 1
    rw [hS', Finset.card_insert_of_notMem hvnotS]

lemma deckKeyFast_eq_deckInvMS {A : Mat} (hAsym : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0)
    {rows : Fin 12 → B12} (hrows : ∀ i j : V, (A i j = 1) ↔ (rows i).get j = true)
    (x : B12) :
    deckKeyFast rows x =
      ((deckInvMS A (vecOfB12 x)).map (fun p => hashOne (p.1.map pow13).sum)).sum := by
  have hfl : ∀ v : V,
      flipHash
        (popB12 (rowB (rows 0) x x.b0)) (popB12 (rowB (rows 1) x x.b1))
        (popB12 (rowB (rows 2) x x.b2)) (popB12 (rowB (rows 3) x x.b3))
        (popB12 (rowB (rows 4) x x.b4)) (popB12 (rowB (rows 5) x x.b5))
        (popB12 (rowB (rows 6) x x.b6)) (popB12 (rowB (rows 7) x x.b7))
        (popB12 (rowB (rows 8) x x.b8)) (popB12 (rowB (rows 9) x x.b9))
        (popB12 (rowB (rows 10) x x.b10)) (popB12 (rowB (rows 11) x x.b11))
        (rowB (rows v) x (x.get v)) v.val =
      hashOne ((invB_degMS A (mkFlip (vecOfB12 x) v)).map pow13).sum := by
    intro v
    have hms : ((invB_degMS A (mkFlip (vecOfB12 x) v)).map pow13).sum =
        ∑ i : V, pow13 (degB A (mkFlip (vecOfB12 x) v) i) := by
      simp only [invB_degMS, Multiset.map_map]
      rfl
    rw [hms, sum_fin12_nat]
    have hd : ∀ i : V, popB12 (rowB (rows i) x (x.get i)) = degB A (vecOfB12 x) i :=
      popB12_rowB_eq_degB hA0 hrows x
    have hterm : ∀ i : V,
        (if v.val == i.val then 11 - popB12 (rowB (rows i) x (x.get i))
         else upd (popB12 (rowB (rows i) x (x.get i))) ((rowB (rows v) x (x.get v)).get i)) =
        degB A (mkFlip (vecOfB12 x) v) i := by
      intro i
      rw [hd i]
      by_cases hiv : i = v
      · subst hiv; simp [degB_flip_self hA0]
      · have hne_val : (v.val == i.val) = false := by
          simp [beq_iff_eq]; exact fun h => hiv (Fin.ext h.symm)
        rw [hne_val, if_neg Bool.false_ne_true, upd, degB_flip_ne hAsym _ hiv]
        by_cases h1 : mkB A (vecOfB12 x) v i = 1
        · rw [if_pos h1, if_pos ((rowB_iff_mkB hrows x v i).mpr h1)]
        · have hf : (rowB (rows v) x (x.get v)).get i = false := by
            cases hb : (rowB (rows v) x (x.get v)).get i
            · rfl
            · exact absurd ((rowB_iff_mkB hrows x v i).mp hb) h1
          rw [if_neg h1, hf]; rfl
    have h0 := hterm 0; have h1 := hterm 1; have h2 := hterm 2; have h3 := hterm 3
    have h4 := hterm 4; have h5 := hterm 5; have h6 := hterm 6; have h7 := hterm 7
    have h8 := hterm 8; have h9 := hterm 9; have h10 := hterm 10; have h11 := hterm 11
    change (if v.val == 0 then 11 - popB12 (rowB (rows 0) x x.b0) else upd (popB12 (rowB (rows 0) x x.b0)) (rowB (rows v) x (x.get v)).b0) = _ at h0
    change (if v.val == 1 then 11 - popB12 (rowB (rows 1) x x.b1) else upd (popB12 (rowB (rows 1) x x.b1)) (rowB (rows v) x (x.get v)).b1) = _ at h1
    change (if v.val == 2 then 11 - popB12 (rowB (rows 2) x x.b2) else upd (popB12 (rowB (rows 2) x x.b2)) (rowB (rows v) x (x.get v)).b2) = _ at h2
    change (if v.val == 3 then 11 - popB12 (rowB (rows 3) x x.b3) else upd (popB12 (rowB (rows 3) x x.b3)) (rowB (rows v) x (x.get v)).b3) = _ at h3
    change (if v.val == 4 then 11 - popB12 (rowB (rows 4) x x.b4) else upd (popB12 (rowB (rows 4) x x.b4)) (rowB (rows v) x (x.get v)).b4) = _ at h4
    change (if v.val == 5 then 11 - popB12 (rowB (rows 5) x x.b5) else upd (popB12 (rowB (rows 5) x x.b5)) (rowB (rows v) x (x.get v)).b5) = _ at h5
    change (if v.val == 6 then 11 - popB12 (rowB (rows 6) x x.b6) else upd (popB12 (rowB (rows 6) x x.b6)) (rowB (rows v) x (x.get v)).b6) = _ at h6
    change (if v.val == 7 then 11 - popB12 (rowB (rows 7) x x.b7) else upd (popB12 (rowB (rows 7) x x.b7)) (rowB (rows v) x (x.get v)).b7) = _ at h7
    change (if v.val == 8 then 11 - popB12 (rowB (rows 8) x x.b8) else upd (popB12 (rowB (rows 8) x x.b8)) (rowB (rows v) x (x.get v)).b8) = _ at h8
    change (if v.val == 9 then 11 - popB12 (rowB (rows 9) x x.b9) else upd (popB12 (rowB (rows 9) x x.b9)) (rowB (rows v) x (x.get v)).b9) = _ at h9
    change (if v.val == 10 then 11 - popB12 (rowB (rows 10) x x.b10) else upd (popB12 (rowB (rows 10) x x.b10)) (rowB (rows v) x (x.get v)).b10) = _ at h10
    change (if v.val == 11 then 11 - popB12 (rowB (rows 11) x x.b11) else upd (popB12 (rowB (rows 11) x x.b11)) (rowB (rows v) x (x.get v)).b11) = _ at h11
    simp only [flipHash]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  have hrhs : ((deckInvMS A (vecOfB12 x)).map (fun p => hashOne (p.1.map pow13).sum)).sum =
      ∑ v : V, hashOne ((invB_degMS A (mkFlip (vecOfB12 x) v)).map pow13).sum := by
    simp only [deckInvMS, Multiset.map_map]
    rfl
  rw [hrhs, sum_fin12_nat]
  simp only [deckKeyFast, deckKeyFastR]
  rw [← hfl 0, ← hfl 1, ← hfl 2, ← hfl 3, ← hfl 4, ← hfl 5,
      ← hfl 6, ← hfl 7, ← hfl 8, ← hfl 9, ← hfl 10, ← hfl 11]
  rfl

lemma foldl_finRange12_add (f : V → ℕ) (init : ℕ) :
    (List.finRange 12).foldl (fun acc i => acc + f i) init = init + ∑ i : V, f i := by
  have h : ∀ (l : List V) (a : ℕ), l.foldl (fun acc i => acc + f i) a = a + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x xs ih => intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [h]
  congr 1

lemma edpOne_eq_invB_edp {A : Mat} (hA0 : ∀ i, A i i = 0) {rows : Fin 12 → B12}
    (hrows : ∀ i j : V, (A i j = 1) ↔ (rows i).get j = true)
    (x : B12) :
    edpOne rows x = invB_edp A (vecOfB12 x) := by
  simp only [edpOne, invB_edp]
  have hinner : ∀ i : V,
      (List.finRange 12).foldl (fun acc2 j =>
        if (rowB (rows i) x (x.get i)).get j then
          acc2 + popB12 (rowB (rows i) x (x.get i)) * popB12 (rowB (rows j) x (x.get j))
        else acc2) 0 =
      ∑ j : V, if i ≠ j ∧ mkB A (vecOfB12 x) i j = 1 then
        degB A (vecOfB12 x) i * degB A (vecOfB12 x) j else 0 := by
    intro i
    have hfold : (List.finRange 12).foldl (fun acc2 j =>
        if (rowB (rows i) x (x.get i)).get j then
          acc2 + popB12 (rowB (rows i) x (x.get i)) * popB12 (rowB (rows j) x (x.get j))
        else acc2) 0 =
        (List.finRange 12).foldl (fun acc2 j =>
          acc2 + if (rowB (rows i) x (x.get i)).get j then
            popB12 (rowB (rows i) x (x.get i)) * popB12 (rowB (rows j) x (x.get j)) else 0) 0 := by
      congr 1; ext acc2 j; split_ifs <;> omega
    rw [hfold, foldl_finRange12_add, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [popB12_rowB_eq_degB hA0 hrows, popB12_rowB_eq_degB hA0 hrows]
    by_cases h1 : (rowB (rows i) x (x.get i)).get j = true
    · have hB := (rowB_iff_mkB hrows x i j).mp h1
      have hne : i ≠ j := by rintro rfl; simp [mkB, hA0, zmod2_add_self] at hB
      simp [h1, hne, hB]
    · have hnotB : ¬ (i ≠ j ∧ mkB A (vecOfB12 x) i j = 1) := fun ⟨_, hB⟩ =>
        h1 ((rowB_iff_mkB hrows x i j).mpr hB)
      simp [h1, hnotB]
  simp_rw [hinner]
  rw [foldl_finRange12_add, zero_add]

lemma deckEdpSqKey_eq_deckInvMS {A : Mat} (hA0 : ∀ i, A i i = 0) {rows : Fin 12 → B12}
    (hrows : ∀ i j : V, (A i j = 1) ↔ (rows i).get j = true)
    (x : B12) :
    deckEdpSqKey rows x = ((deckInvMS A (vecOfB12 x)).map (fun p => p.2 * p.2)).sum := by
  simp only [deckEdpSqKey]
  rw [foldl_finRange12_add, zero_add]
  have hrhs : ((deckInvMS A (vecOfB12 x)).map (fun p => p.2 * p.2)).sum =
      ∑ v : V, invB_edp A (mkFlip (vecOfB12 x) v) * invB_edp A (mkFlip (vecOfB12 x) v) := by
    simp only [deckInvMS, Multiset.map_map]; rfl
  rw [hrhs]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [edpOne_eq_invB_edp hA0 hrows, flipB12_vec]

/-! ### `degHashGv` Invariance under `P` -/

lemma degHashGv_eq_sum {A : Mat} (hA0 : ∀ i, A i i = 0) {rows : Fin 12 → B12}
    (hrows : ∀ i j : V, (A i j = 1) ↔ (rows i).get j = true)
    (v : V) :
    degHashGv rows v =
      ∑ i : V, pow13 ((Finset.univ.filter fun j : V => j ≠ i ∧ mkT A v i j = 1).card) := by
  have hvec : vecOfB12 (rows v) = fun t => A v t := by
    ext t
    simp only [vecOfB12]
    rcases zmod2_eq_zero_or_one (A v t) with h0 | h1
    · have hf : (rows v).get t = false := by
        cases hb : (rows v).get t
        · rfl
        · exact absurd ((hrows v t).mpr hb) (by rw [h0]; decide)
      rw [h0, hf]; rfl
    · rw [h1, (hrows v t).mp h1]; rfl
  have hdeg : ∀ i : V,
      popB12 (rowB (rows i) (rows v) ((rows v).get i)) =
      (Finset.univ.filter fun j : V => j ≠ i ∧ mkT A v i j = 1).card := by
    intro i
    rw [popB12_rowB_eq_degB hA0 hrows (rows v) i, degB, hvec]
    congr 1
    refine Finset.filter_congr fun j _ => ?_
    simp only [mkB, mkT]
    have hring : A i j + A v i + A v j = A v i + A v j + A i j := by ring
    rw [hring]
  rw [sum_fin12_nat]
  have h0 := hdeg 0; have h1 := hdeg 1; have h2 := hdeg 2; have h3 := hdeg 3
  have h4 := hdeg 4; have h5 := hdeg 5; have h6 := hdeg 6; have h7 := hdeg 7
  have h8 := hdeg 8; have h9 := hdeg 9; have h10 := hdeg 10; have h11 := hdeg 11
  change popB12 (rowB (rows 0) (rows v) (rows v).b0) = _ at h0
  change popB12 (rowB (rows 1) (rows v) (rows v).b1) = _ at h1
  change popB12 (rowB (rows 2) (rows v) (rows v).b2) = _ at h2
  change popB12 (rowB (rows 3) (rows v) (rows v).b3) = _ at h3
  change popB12 (rowB (rows 4) (rows v) (rows v).b4) = _ at h4
  change popB12 (rowB (rows 5) (rows v) (rows v).b5) = _ at h5
  change popB12 (rowB (rows 6) (rows v) (rows v).b6) = _ at h6
  change popB12 (rowB (rows 7) (rows v) (rows v).b7) = _ at h7
  change popB12 (rowB (rows 8) (rows v) (rows v).b8) = _ at h8
  change popB12 (rowB (rows 9) (rows v) (rows v).b9) = _ at h9
  change popB12 (rowB (rows 10) (rows v) (rows v).b10) = _ at h10
  change popB12 (rowB (rows 11) (rows v) (rows v).b11) = _ at h11
  simp only [degHashGv]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

lemma degHashGv_eq_of_mem_P {A : Mat} (hA0 : ∀ i, A i i = 0)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    {rows : Fin 12 → B12} (hrows : ∀ i j : V, (A i j = 1) ↔ (rows i).get j = true)
    {p : Equiv.Perm V} (hp : p ∈ P) (v : V) :
    degHashGv rows (p v) = degHashGv rows v := by
  rw [degHashGv_eq_sum hA0 hrows, degHashGv_eq_sum hA0 hrows]
  refine (Fintype.sum_equiv p _ _ fun i => ?_).symm
  congr 1
  refine Finset.card_bij (fun j _ => p j) ?_ (fun _ _ _ _ h => p.injective h) ?_
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨_, hne, hT⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne (p.injective h),
      by rw [(hP p).mp hp v i j]; exact hT⟩
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨_, hne, hT⟩
    refine ⟨p⁻¹ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun h => hne (by rw [← h, perm_apply_inv]), ?_⟩, perm_apply_inv p k⟩
    rw [← (hP p).mp hp v i (p⁻¹ k), perm_apply_inv]; exact hT

/-! ### `Perm12` Bridge & Universal BFS Deck-Orbit Reconstruction -/

lemma Perm12_inj {p : Perm12} (hp : isPerm12 p = true) : Function.Injective p.app := by
  intro i j hij
  have h1 := List.all_eq_true.mp hp i (List.mem_finRange i)
  have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
  rw [if_pos (by simp [hij])] at h2
  exact eq_of_beq h2

noncomputable def toPerm12 (p : Perm12) (hp : isPerm12 p = true) : Equiv.Perm V :=
  Equiv.ofBijective p.app ((Finite.injective_iff_bijective).mp (Perm12_inj hp))

lemma toPerm12_apply (p : Perm12) (hp : isPerm12 p = true) (i : V) :
    toPerm12 p hp i = p.app i := rfl

lemma mkT_symm_ab {A : Mat} (hAsym : ∀ i j, A i j = A j i) (a b c : V) :
    mkT A b a c = mkT A a b c := by simp only [mkT, hAsym b a]; ring

lemma mkT_symm_bc {A : Mat} (hAsym : ∀ i j, A i j = A j i) (a b c : V) :
    mkT A a c b = mkT A a b c := by simp only [mkT, hAsym c b]; ring

lemma mkT_diag_zero {A : Mat} (hAsym : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0)
    (a b c : V) (h : a = b ∨ a = c ∨ b = c) : mkT A a b c = 0 := by
  rcases h with rfl | rfl | rfl
  · simp [mkT, hA0, zmod2_add_self]
  · simp only [mkT, hA0]
    calc A a b + 0 + A b a = (A a b + A a b) + 0 := by rw [hAsym b a]; ring
      _ = 0 := by rw [zmod2_add_self, add_zero]
  · simp only [mkT, hA0]; calc A a b + A a b + 0 = (A a b + A a b) + 0 := by ring
      _ = 0 := by rw [zmod2_add_self, add_zero]

lemma Perm12_mem_P {A : Mat} (hAsym : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    {rows : Fin 12 → B12} (hrows : ∀ i j : V, (A i j = 1) ↔ (rows i).get j = true)
    (p : Perm12) (hp : isPerm12 p = true) (hT : presT12 rows p = true) :
    toPerm12 p hp ∈ P := by
  have hA_eq : ∀ i j : V, A i j = if (rows i).get j then 1 else 0 := fun i j => by
    rcases zmod2_eq_zero_or_one (A i j) with h0 | h1
    · cases hb : (rows i).get j
      · exact h0
      · exact absurd ((hrows i j).mpr hb) (by rw [h0]; decide)
    · rw [h1, (hrows i j).mp h1]; rfl
  have hlt : ∀ a b c : V, a.val < b.val → b.val < c.val →
      mkT A (p.app a) (p.app b) (p.app c) = mkT A a b c := by
    intro a b c hab hbc
    have h1 := List.all_eq_true.mp hT a (List.mem_finRange a)
    have h2 := List.all_eq_true.mp h1 b (List.mem_finRange b)
    rw [if_pos hab] at h2
    have h3 := List.all_eq_true.mp h2 c (List.mem_finRange c)
    rw [if_pos hbc] at h3
    have hbeq := eq_of_beq h3
    simp only [mkT, hA_eq]
    rw [← bool_xor_zmod2, ← bool_xor_zmod2, ← bool_xor_zmod2, ← bool_xor_zmod2, hbeq]
  rw [hP]
  intro i j k
  change mkT A (p.app i) (p.app j) (p.app k) = mkT A i j k
  by_cases hdup : i = j ∨ i = k ∨ j = k
  · rw [mkT_diag_zero hAsym hA0 _ _ _ hdup]
    apply mkT_diag_zero hAsym hA0
    rcases hdup with rfl | rfl | rfl <;> simp
  · push Not at hdup
    rcases hdup with ⟨hij, hik, hjk⟩
    have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hik' : i.val ≠ k.val := fun h => hik (Fin.ext h)
    have hjk' : j.val ≠ k.val := fun h => hjk (Fin.ext h)
    rcases lt_or_gt_of_ne hij' with h1 | h1 <;>
    rcases lt_or_gt_of_ne hjk' with h2 | h2 <;>
    rcases lt_or_gt_of_ne hik' with h3 | h3
    · exact hlt i j k h1 h2
    · omega
    · rw [mkT_symm_bc hAsym (p.app i) (p.app k) (p.app j), mkT_symm_bc hAsym i k j]
      exact hlt i k j h3 h2
    · rw [mkT_symm_bc hAsym (p.app i) (p.app k) (p.app j), mkT_symm_ab hAsym (p.app k) (p.app i) (p.app j),
          mkT_symm_bc hAsym i k j, mkT_symm_ab hAsym k i j]
      exact hlt k i j h3 h1
    · rw [mkT_symm_ab hAsym (p.app j) (p.app i) (p.app k), mkT_symm_ab hAsym j i k]
      exact hlt j i k h1 h3
    · rw [mkT_symm_ab hAsym (p.app j) (p.app i) (p.app k), mkT_symm_bc hAsym (p.app j) (p.app k) (p.app i),
          mkT_symm_ab hAsym j i k, mkT_symm_bc hAsym j k i]
      exact hlt j k i h2 h3
    · omega
    · rw [mkT_symm_ab hAsym (p.app j) (p.app i) (p.app k), mkT_symm_bc hAsym (p.app j) (p.app k) (p.app i),
          mkT_symm_ab hAsym (p.app k) (p.app j) (p.app i),
          mkT_symm_ab hAsym j i k, mkT_symm_bc hAsym j k i, mkT_symm_ab hAsym k j i]
      exact hlt k j i h2 h1

lemma qAct11_mkOrb {A : Mat} (hA0 : ∀ i, A i i = 0)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    {rows : Fin 12 → B12} (hrows : ∀ i j : V, (A i j = 1) ↔ (rows i).get j = true)
    (q : Perm12) (hq : isPerm12 q = true) (hqP : toPerm12 q hq ∈ P)
    (m : ℕ) :
    mkOrb A P (vecOfMask m) (vecOfMask (qAct11Bool rows q m)) := by
  have hA_eq : ∀ i j : V, A i j = if (rows i).get j then 1 else 0 := fun i j => by
    rcases zmod2_eq_zero_or_one (A i j) with h0 | h1
    · cases hb : (rows i).get j
      · exact h0
      · exact absurd ((hrows i j).mpr hb) (by rw [h0]; decide)
    · rw [h1, (hrows i j).mp h1]; rfl
  let y : Vec := fun i =>
    A (q.app 11) (q.app i) + vecOfMask m (q.app i) + vecOfMask m (q.app 11) + A 11 i
  have hy_eq : vecOfMask (qAct11Bool rows q m) = y := by
    let bit : ℕ → ℕ := fun k =>
      if h : k < 12 then
        bi ((((rows q.p11).get (q.app ⟨k, h⟩) != (ofMask m).get (q.app ⟨k, h⟩)) != (ofMask m).get q.p11) != (rows 11).get ⟨k, h⟩)
      else 0
    have hbit_le : ∀ k : ℕ, bit k ≤ 1 := fun k => by dsimp only [bit]; split_ifs <;> simp [bi] <;> split_ifs <;> omega
    have hq_eq : qAct11Bool rows q m =
        bit 0 + 2 * bit 1 + 4 * bit 2 + 8 * bit 3 + 16 * bit 4 + 32 * bit 5 +
        64 * bit 6 + 128 * bit 7 + 256 * bit 8 + 512 * bit 9 + 1024 * bit 10 := rfl
    have hq_lt : qAct11Bool rows q m < 2048 := by
      have h0 := hbit_le 0; have h1 := hbit_le 1; have h2 := hbit_le 2; have h3 := hbit_le 3
      have h4 := hbit_le 4; have h5 := hbit_le 5; have h6 := hbit_le 6; have h7 := hbit_le 7
      have h8 := hbit_le 8; have h9 := hbit_le 9; have h10 := hbit_le 10
      rw [hq_eq]; omega
    ext i
    simp only [vecOfMask, vecOfB12, ofMask_get_lt, y]
    by_cases hi11 : i = 11
    · subst hi11
      have hdiv : qAct11Bool rows q m / 2048 = 0 := Nat.div_eq_of_lt hq_lt
      change (if (qAct11Bool rows q m / 2048 % 2 == 1) then (1 : ZMod 2) else 0) = _
      simp only [hdiv, Nat.zero_mod, beq_iff_eq, zero_ne_one, ↓reduceIte, hA0, zero_add, add_zero,
        zmod2_add_self]
    · have hdiv_bit : (qAct11Bool rows q m / 2 ^ i.val) % 2 = bit i.val := by
        have h0 := hbit_le 0; have h1 := hbit_le 1; have h2 := hbit_le 2; have h3 := hbit_le 3
        have h4 := hbit_le 4; have h5 := hbit_le 5; have h6 := hbit_le 6; have h7 := hbit_le 7
        have h8 := hbit_le 8; have h9 := hbit_le 9; have h10 := hbit_le 10
        have hi11' : i.val ≠ 11 := fun h => hi11 (Fin.ext h)
        rcases i with ⟨i, hil⟩
        dsimp only at hi11' ⊢
        rw [hq_eq]
        interval_cases i
        all_goals first | exact absurd rfl hi11' | omega
      rw [hdiv_bit]
      have hbi_eq : ∀ b : Bool, (if (bi b == 1) then (1 : ZMod 2) else 0) = if b then 1 else 0 := by
        intro b; cases b <;> decide
      have hq11 : q.app 11 = q.p11 := rfl
      simp only [bit, dif_pos i.isLt, Fin.eta, hbi_eq, bool_xor_zmod2, hA_eq, hq11, ofMask_get_lt]
  rw [hy_eq]
  apply mkOrb_symm
  refine ⟨⟨toPerm12 q hq, hqP⟩, fun i j => ?_⟩
  have hT := (hP (toPerm12 q hq)).mp hqP 11 i j
  simp only [toPerm12_apply, mkT] at hT
  simp only [mkB, toPerm12_apply, y]
  calc A i j + (A (q.app 11) (q.app i) + vecOfMask m (q.app i) + vecOfMask m (q.app 11) + A 11 i) +
      (A (q.app 11) (q.app j) + vecOfMask m (q.app j) + vecOfMask m (q.app 11) + A 11 j)
      = (A 11 i + A 11 j + A i j) + A (q.app 11) (q.app i) + A (q.app 11) (q.app j) +
        vecOfMask m (q.app i) + vecOfMask m (q.app j) +
        (vecOfMask m (q.app 11) + vecOfMask m (q.app 11)) := by ring
    _ = (A (q.app 11) (q.app i) + A (q.app 11) (q.app j) + A (q.app i) (q.app j)) +
        A (q.app 11) (q.app i) + A (q.app 11) (q.app j) +
        vecOfMask m (q.app i) + vecOfMask m (q.app j) + 0 := by rw [← hT, zmod2_add_self]
    _ = A (q.app i) (q.app j) + vecOfMask m (q.app i) + vecOfMask m (q.app j) +
        (A (q.app 11) (q.app i) + A (q.app 11) (q.app i)) +
        (A (q.app 11) (q.app j) + A (q.app 11) (q.app j)) := by ring
    _ = A (q.app i) (q.app j) + vecOfMask m (q.app i) + vecOfMask m (q.app j) := by
        rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]

lemma qAct11Bool_lt (rows : Fin 12 → B12) (q : Perm12) (m : ℕ) :
    qAct11Bool rows q m < 2048 := by
  have hbi : ∀ b : Bool, bi b ≤ 1 := fun b => by cases b <;> decide
  dsimp only [qAct11Bool]
  have h0 := hbi ((((rows q.p11).get (q.app 0) != (ofMask m).get (q.app 0)) != (ofMask m).get q.p11) != (rows 11).get 0)
  have h1 := hbi ((((rows q.p11).get (q.app 1) != (ofMask m).get (q.app 1)) != (ofMask m).get q.p11) != (rows 11).get 1)
  have h2 := hbi ((((rows q.p11).get (q.app 2) != (ofMask m).get (q.app 2)) != (ofMask m).get q.p11) != (rows 11).get 2)
  have h3 := hbi ((((rows q.p11).get (q.app 3) != (ofMask m).get (q.app 3)) != (ofMask m).get q.p11) != (rows 11).get 3)
  have h4 := hbi ((((rows q.p11).get (q.app 4) != (ofMask m).get (q.app 4)) != (ofMask m).get q.p11) != (rows 11).get 4)
  have h5 := hbi ((((rows q.p11).get (q.app 5) != (ofMask m).get (q.app 5)) != (ofMask m).get q.p11) != (rows 11).get 5)
  have h6 := hbi ((((rows q.p11).get (q.app 6) != (ofMask m).get (q.app 6)) != (ofMask m).get q.p11) != (rows 11).get 6)
  have h7 := hbi ((((rows q.p11).get (q.app 7) != (ofMask m).get (q.app 7)) != (ofMask m).get q.p11) != (rows 11).get 7)
  have h8 := hbi ((((rows q.p11).get (q.app 8) != (ofMask m).get (q.app 8)) != (ofMask m).get q.p11) != (rows 11).get 8)
  have h9 := hbi ((((rows q.p11).get (q.app 9) != (ofMask m).get (q.app 9)) != (ofMask m).get q.p11) != (rows 11).get 9)
  have h10 := hbi ((((rows q.p11).get (q.app 10) != (ofMask m).get (q.app 10)) != (ofMask m).get q.p11) != (rows 11).get 10)
  omega

lemma bfs_reaches_rep {A : Mat} (hAsym : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    {rows : Fin 12 → B12} (hrows : ∀ i j : V, (A i j = 1) ↔ (rows i).get j = true)
    {gens : List Perm12}
    (hgp : gens.all isPerm12 = true) (hgT : gens.all (presT12 rows) = true)
    {bfs : BT ℕ} {reps : List ℕ}
    (hbfs : checkBFS rows gens bfs reps = true) :
    ∀ x : Vec, ∃ r ∈ reps, mkOrb A P x (vecOfMask r) := by
  have hall : ∀ m < 2048,
      let v := getPack bfs m
      let d := v / 8
      let gi := v % 8
      (if gi == 0 then reps.contains m
       else if gi - 1 < gens.length then
         getPack bfs (qAct11Bool rows (gens.getD (gi - 1) idPerm12) m) / 8 < d
       else false) = true := by
    intro m hm
    have h1 := allMask_true 11 0 _ hbfs m (by omega) (by norm_num; exact hm)
    exact h1
  have hind : ∀ d : ℕ, ∀ m < 2048, getPack bfs m / 8 = d →
      ∃ r ∈ reps, mkOrb A P (vecOfMask m) (vecOfMask r) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro m hm hd
      have hchk := hall m hm
      dsimp only at hchk
      rw [hd] at hchk
      by_cases hgi : getPack bfs m % 8 = 0
      · rw [if_pos (by simp [hgi])] at hchk
        exact ⟨m, List.contains_iff_mem.mp hchk, mkOrb_refl A P _⟩
      · rw [if_neg (by simp [hgi])] at hchk
        by_cases hlt : getPack bfs m % 8 - 1 < gens.length
        · rw [if_pos hlt] at hchk
          have hd' : getPack bfs (qAct11Bool rows (gens.getD (getPack bfs m % 8 - 1) idPerm12) m) / 8 < d :=
            of_decide_eq_true hchk
          let g := gens.getD (getPack bfs m % 8 - 1) idPerm12
          have hg_mem : g ∈ gens := by
            dsimp only [g]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
            exact List.getElem_mem hlt
          have hgp1 : isPerm12 g = true := List.all_eq_true.mp hgp g hg_mem
          have hgT1 : presT12 rows g = true := List.all_eq_true.mp hgT g hg_mem
          have hgP : toPerm12 g hgp1 ∈ P := Perm12_mem_P hAsym hA0 hP hrows g hgp1 hgT1
          have hstep := qAct11_mkOrb hA0 hP hrows g hgp1 hgP m
          rcases ih _ hd' (qAct11Bool rows g m) (qAct11Bool_lt rows g m) rfl with ⟨r, hr, hrest⟩
          exact ⟨r, hr, mkOrb_trans hstep hrest⟩
        · rw [if_neg hlt] at hchk; exact Bool.noConfusion hchk
  intro x
  let x' : Vec := if x 11 = 0 then x else fun i => x i + 1
  have hx'_orb : mkOrb A P x x' := by
    dsimp only [x']; split_ifs
    · exact mkOrb_refl A P x
    · exact mkOrb_add_one A P x
  have hx'11 : x' 11 = 0 := by
    dsimp only [x']; split_ifs with h
    · exact h
    · have h1 := (zmod2_eq_zero_or_one (x 11)).resolve_left h; simp [h1, zmod2_one_add_one]
  rcases exists_mask_of_vec11 x' hx'11 with ⟨m, hm, hmx⟩
  rcases hind (getPack bfs m / 8) m hm rfl with ⟨r, hr, hmr⟩
  exact ⟨r, hr, mkOrb_trans hx'_orb (hmx ▸ hmr)⟩

lemma checkSortedAux_spec (rows : Fin 12 → B12) :
    ∀ (l : List ℕ) (prev : ℕ), checkSortedAux rows prev l = true →
      (∀ r ∈ l, prev < deckKeyFast rows (ofMask r)) ∧
      (∀ r1 ∈ l, ∀ r2 ∈ l, deckKeyFast rows (ofMask r1) = deckKeyFast rows (ofMask r2) → r1 = r2) := by
  intro l
  induction l with
  | nil => intro prev _; exact ⟨fun _ h => absurd h (List.not_mem_nil), fun _ h => absurd h (List.not_mem_nil)⟩
  | cons a t ih =>
    intro prev h
    simp only [checkSortedAux, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases ih (deckKeyFast rows (ofMask a)) h.2 with ⟨hgt, hinj⟩
    refine ⟨?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hrt
      · exact h.1
      · exact lt_trans h.1 (hgt r hrt)
    · intro r1 hr1 r2 hr2 heq
      rcases List.mem_cons.mp hr1 with rfl | hr1t <;> rcases List.mem_cons.mp hr2 with rfl | hr2t
      · rfl
      · exact absurd heq (ne_of_lt (hgt r2 hr2t))
      · exact absurd heq.symm (ne_of_lt (hgt r1 hr1t))
      · exact hinj r1 hr1t r2 hr2t heq

lemma checkSortedDeckKeys_inj {rows : Fin 12 → B12} {reps : List ℕ}
    (h : checkSortedDeckKeys rows reps = true) :
    ∀ r1 ∈ reps, ∀ r2 ∈ reps,
      deckKeyFast rows (ofMask r1) = deckKeyFast rows (ofMask r2) → r1 = r2 := by
  cases reps with
  | nil => intro _ h1; exact absurd h1 List.not_mem_nil
  | cons a t =>
    rcases checkSortedAux_spec rows t (deckKeyFast rows (ofMask a)) h with ⟨hgt, hinj⟩
    intro r1 hr1 r2 hr2 heq
    rcases List.mem_cons.mp hr1 with rfl | hr1t <;> rcases List.mem_cons.mp hr2 with rfl | hr2t
    · rfl
    · exact absurd heq (ne_of_lt (hgt r2 hr2t))
    · exact absurd heq.symm (ne_of_lt (hgt r1 hr1t))
    · exact hinj r1 hr1t r2 hr2t heq

lemma checkSortedTieAux_spec (rows : Fin 12 → B12) (t1 t2 : ℕ) :
    ∀ (l : List ℕ) (prevR prevK : ℕ), checkSortedTieAux rows t1 t2 prevR prevK l = true →
      (∀ r ∈ l, prevK ≤ deckKeyFast rows (ofMask r)) ∧
      (∀ r ∈ l, prevK = deckKeyFast rows (ofMask r) → prevR = t1 ∧ r = t2) ∧
      (∀ r1 ∈ l, ∀ r2 ∈ l, deckKeyFast rows (ofMask r1) = deckKeyFast rows (ofMask r2) →
        r1 = r2 ∨ (r1 = t1 ∧ r2 = t2) ∨ (r1 = t2 ∧ r2 = t1)) := by
  intro l
  induction l with
  | nil =>
    intro _ _ _
    exact ⟨fun _ h => absurd h List.not_mem_nil,
           fun _ h => absurd h List.not_mem_nil,
           fun _ h => absurd h List.not_mem_nil⟩
  | cons a t ih =>
    intro prevR prevK h
    simp only [checkSortedTieAux, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases ih a (deckKeyFast rows (ofMask a)) h.2 with ⟨hle, htie, hinj⟩
    have hstep_le : prevK ≤ deckKeyFast rows (ofMask a) := by
      rcases h.1 with hlt | ⟨⟨_, _⟩, heq⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hrt
      · exact hstep_le
      · exact le_trans hstep_le (hle r hrt)
    · intro r hr heq
      rcases List.mem_cons.mp hr with rfl | hrt
      · rcases h.1 with hlt | ⟨⟨h1, h2⟩, _⟩
        · omega
        · exact ⟨h1, h2⟩
      · have hle_r := hle r hrt
        have hka : prevK = deckKeyFast rows (ofMask a) := by omega
        rcases h.1 with hlt | ⟨⟨hp1, _⟩, _⟩
        · omega
        · have har : deckKeyFast rows (ofMask a) = deckKeyFast rows (ofMask r) := by omega
          exact ⟨hp1, (htie r hrt har).2⟩
    · intro r1 hr1 r2 hr2 heq
      rcases List.mem_cons.mp hr1 with rfl | hr1t <;> rcases List.mem_cons.mp hr2 with rfl | hr2t
      · exact Or.inl rfl
      · rcases htie r2 hr2t heq with ⟨h1, h2⟩; exact Or.inr (Or.inl ⟨h1, h2⟩)
      · rcases htie r1 hr1t heq.symm with ⟨h1, h2⟩; exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact hinj r1 hr1t r2 hr2t heq

lemma deck_transport_orb {A : Mat} {P : Subgroup (Equiv.Perm V)} {x y x' y' : Vec}
    (hx : mkOrb A P x x') (hy : mkOrb A P y y')
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v))) :
    ∃ σ' : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x' v) (mkFlip y' (σ' v)) := by
  rcases hdeck with ⟨σ, hσ⟩
  rcases hx with ⟨p1, hp1⟩
  rcases hy with ⟨p2, hp2⟩
  refine ⟨p2.val * σ * p1.val⁻¹, fun v => ?_⟩
  have h1 := mkOrb_flip_perm p1 hp1 (p1.val⁻¹ v)
  rw [perm_apply_inv] at h1
  have h2 := hσ (p1.val⁻¹ v)
  have h3 := mkOrb_flip_perm p2 hp2 (σ (p1.val⁻¹ v))
  exact mkOrb_trans (mkOrb_symm h1) (mkOrb_trans h2 (by simpa [Equiv.Perm.mul_apply] using h3))

theorem deck_orbit_recon_degOnly
    {A : Mat} (hAsym : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    {rows : Fin 12 → B12} (hrows : ∀ i j : V, (A i j = 1) ↔ (rows i).get j = true)
    {gens : List Perm12}
    (hgp : gens.all isPerm12 = true) (hgT : gens.all (presT12 rows) = true)
    {bfs : BT ℕ} {reps : List ℕ}
    (hbfs : checkBFS rows gens bfs reps = true)
    (hkeys : checkSortedDeckKeys rows reps = true)
    {x y : Vec}
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v))) :
    mkOrb A P x y := by
  rcases bfs_reaches_rep hAsym hA0 hP hrows hgp hgT hbfs x with ⟨rx, hrx, horbx⟩
  rcases bfs_reaches_rep hAsym hA0 hP hrows hgp hgT hbfs y with ⟨ry, hry, horby⟩
  have hdeck' := deck_transport_orb horbx horby hdeck
  have hms := deckInvMS_eq_of_deck hdeck'
  have hk : deckKeyFast rows (ofMask rx) = deckKeyFast rows (ofMask ry) := by
    rw [deckKeyFast_eq_deckInvMS hAsym hA0 hrows, deckKeyFast_eq_deckInvMS hAsym hA0 hrows]
    exact congr_arg (fun ms => (ms.map (fun p => hashOne (p.1.map pow13).sum)).sum) hms
  have hreq : rx = ry := checkSortedDeckKeys_inj hkeys rx hrx ry hry hk
  subst hreq
  exact mkOrb_trans horbx (mkOrb_symm horby)

theorem deck_orbit_recon_oneTie
    {A : Mat} (hAsym : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    {rows : Fin 12 → B12} (hrows : ∀ i j : V, (A i j = 1) ↔ (rows i).get j = true)
    {gens : List Perm12}
    (hgp : gens.all isPerm12 = true) (hgT : gens.all (presT12 rows) = true)
    {bfs : BT ℕ} {reps : List ℕ} {t1 t2 : ℕ}
    (hbfs : checkBFS rows gens bfs reps = true)
    (hkeys : checkSortedDeckKeysTie rows t1 t2 reps = true)
    (hedp : deckEdpSqKey rows (ofMask t1) ≠ deckEdpSqKey rows (ofMask t2))
    {x y : Vec}
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v))) :
    mkOrb A P x y := by
  rcases bfs_reaches_rep hAsym hA0 hP hrows hgp hgT hbfs x with ⟨rx, hrx, horbx⟩
  rcases bfs_reaches_rep hAsym hA0 hP hrows hgp hgT hbfs y with ⟨ry, hry, horby⟩
  have hdeck' := deck_transport_orb horbx horby hdeck
  have hms := deckInvMS_eq_of_deck hdeck'
  have hk : deckKeyFast rows (ofMask rx) = deckKeyFast rows (ofMask ry) := by
    rw [deckKeyFast_eq_deckInvMS hAsym hA0 hrows, deckKeyFast_eq_deckInvMS hAsym hA0 hrows]
    exact congr_arg (fun ms => (ms.map (fun p => hashOne (p.1.map pow13).sum)).sum) hms
  have hedp_eq : deckEdpSqKey rows (ofMask rx) = deckEdpSqKey rows (ofMask ry) := by
    rw [deckEdpSqKey_eq_deckInvMS hA0 hrows, deckEdpSqKey_eq_deckInvMS hA0 hrows]
    exact congr_arg (fun ms => (ms.map (fun p => p.2 * p.2)).sum) hms
  have hcases : rx = ry ∨ (rx = t1 ∧ ry = t2) ∨ (rx = t2 ∧ ry = t1) := by
    cases reps with
    | nil => exact absurd hrx List.not_mem_nil
    | cons a t =>
      rcases checkSortedTieAux_spec rows t1 t2 t a (deckKeyFast rows (ofMask a)) hkeys with ⟨_, htie, hinj⟩
      rcases List.mem_cons.mp hrx with rfl | hrxt <;> rcases List.mem_cons.mp hry with rfl | hryt
      · exact Or.inl rfl
      · rcases htie ry hryt hk with ⟨h1, h2⟩; exact Or.inr (Or.inl ⟨h1, h2⟩)
      · rcases htie rx hrxt hk.symm with ⟨h1, h2⟩; exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact hinj rx hrxt ry hryt hk
  rcases hcases with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact mkOrb_trans horbx (mkOrb_symm horby)
  · exact absurd hedp_eq hedp
  · exact absurd hedp_eq.symm hedp

/-! ### Cycle Conjugation via Cauchy's Theorem -/

def cycle11P : Perm12 := ⟨1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 11⟩
def cycle7P : Perm12 := ⟨1, 2, 3, 4, 5, 6, 0, 7, 8, 9, 10, 11⟩
def cycle5P : Perm12 := ⟨1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 11⟩
def cycle5bP : Perm12 := ⟨0, 1, 2, 3, 4, 6, 7, 8, 9, 5, 10, 11⟩

lemma isPerm_cycle11P : isPerm12 cycle11P = true := by decide
lemma isPerm_cycle7P : isPerm12 cycle7P = true := by decide
lemma isPerm_cycle5P : isPerm12 cycle5P = true := by decide
lemma isPerm_cycle5bP : isPerm12 cycle5bP = true := by decide

noncomputable def cycle11 : Equiv.Perm V := toPerm12 cycle11P isPerm_cycle11P
noncomputable def cycle7 : Equiv.Perm V := toPerm12 cycle7P isPerm_cycle7P
noncomputable def cycle5 : Equiv.Perm V := toPerm12 cycle5P isPerm_cycle5P
noncomputable def cycle5b : Equiv.Perm V := toPerm12 cycle5bP isPerm_cycle5bP
noncomputable def cycle55 : Equiv.Perm V := cycle5 * cycle5b

lemma cycle11_apply (i : V) : cycle11 i = cycle11P.app i := rfl
lemma cycle7_apply (i : V) : cycle7 i = cycle7P.app i := rfl
lemma cycle5_apply (i : V) : cycle5 i = cycle5P.app i := rfl
lemma cycle5b_apply (i : V) : cycle5b i = cycle5bP.app i := rfl

lemma cycle11_pow_zero (k : ℕ) (hk : k < 11) : (cycle11 ^ k) 0 = ⟨k, by omega⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), cycle11_apply]
    have hk' : k < 10 := by omega
    interval_cases k <;> rfl

lemma cycle7_pow_zero (k : ℕ) (hk : k < 7) : (cycle7 ^ k) 0 = ⟨k, by omega⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), cycle7_apply]
    have hk' : k < 6 := by omega
    interval_cases k <;> rfl

lemma cycle5_pow_zero (k : ℕ) (hk : k < 5) : (cycle5 ^ k) 0 = ⟨k, by omega⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), cycle5_apply]
    have hk' : k < 4 := by omega
    interval_cases k <;> rfl

lemma cycle5b_pow_five (k : ℕ) (hk : k < 5) : (cycle5b ^ k) 5 = ⟨5 + k, by omega⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), cycle5b_apply]
    have hk' : k < 4 := by omega
    interval_cases k <;> rfl

lemma cycle11_isCycle : cycle11.IsCycle := by
  rw [Equiv.Perm.isCycle_iff_sameCycle (x := (0 : V)) (by simp [cycle11_apply, cycle11P, Perm12.app])]
  intro y
  constructor
  · rintro ⟨k, hk⟩
    have h11 : cycle11 11 = 11 := rfl
    intro hy
    have hfix : ∀ m : ℤ, (cycle11 ^ m) 11 = 11 := fun m => by
      induction m using Int.induction_on with
      | zero => rfl
      | succ n ih => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, h11, ih]
      | pred n ih =>
        have hinv : cycle11⁻¹ 11 = 11 := by
          have := congr_arg (⇑(cycle11⁻¹)) h11; simpa using this.symm
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv, ih]
    have hy11 : y = 11 := by
      rcases y with ⟨y, hyl⟩
      interval_cases y <;> first | rfl | (simp [cycle11_apply, cycle11P, Perm12.app] at hy)
    subst hy11
    have := congr_arg (⇑(cycle11 ^ (-k))) hk
    simp only [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply,
      hfix (-k)] at this
    exact (by decide : (0 : V) ≠ 11) this
  · intro hy
    have hylt : y.val < 11 := by
      by_contra h
      have hy11 : y = 11 := Fin.ext (by omega)
      exact hy (by rw [hy11]; rfl)
    exact ⟨(y.val : ℤ), by simpa [zpow_natCast] using cycle11_pow_zero y.val hylt⟩

lemma cycle7_isCycle : cycle7.IsCycle := by
  rw [Equiv.Perm.isCycle_iff_sameCycle (x := (0 : V)) (by simp [cycle7_apply, cycle7P, Perm12.app])]
  intro y
  constructor
  · rintro ⟨k, hk⟩ hy
    have hylt : y.val ≥ 7 := by
      by_contra h; push Not at h
      rcases y with ⟨y, hyl⟩; dsimp only at h
      interval_cases y <;> (simp [cycle7_apply, cycle7P, Perm12.app] at hy)
    have hfix : ∀ m : ℤ, (cycle7 ^ m) y = y := fun m => by
      induction m using Int.induction_on with
      | zero => rfl
      | succ n ih => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hy, ih]
      | pred n ih =>
        have hinv : cycle7⁻¹ y = y := by have := congr_arg (⇑(cycle7⁻¹)) hy; simpa using this.symm
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv, ih]
    have := congr_arg (⇑(cycle7 ^ (-k))) hk
    simp only [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply,
      hfix (-k)] at this
    have h0val : (0 : V).val = y.val := congr_arg Fin.val this
    simp at h0val; omega
  · intro hy
    have hylt : y.val < 7 := by
      by_contra h; push Not at h
      rcases y with ⟨y, hyl⟩; dsimp only at h
      interval_cases y <;> exact hy rfl
    exact ⟨(y.val : ℤ), by simpa [zpow_natCast] using cycle7_pow_zero y.val hylt⟩

lemma cycle5_isCycle : cycle5.IsCycle := by
  rw [Equiv.Perm.isCycle_iff_sameCycle (x := (0 : V)) (by simp [cycle5_apply, cycle5P, Perm12.app])]
  intro y
  constructor
  · rintro ⟨k, hk⟩ hy
    have hylt : y.val ≥ 5 := by
      by_contra h; push Not at h
      rcases y with ⟨y, hyl⟩; dsimp only at h
      interval_cases y <;> (simp [cycle5_apply, cycle5P, Perm12.app] at hy)
    have hfix : ∀ m : ℤ, (cycle5 ^ m) y = y := fun m => by
      induction m using Int.induction_on with
      | zero => rfl
      | succ n ih => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hy, ih]
      | pred n ih =>
        have hinv : cycle5⁻¹ y = y := by have := congr_arg (⇑(cycle5⁻¹)) hy; simpa using this.symm
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv, ih]
    have := congr_arg (⇑(cycle5 ^ (-k))) hk
    simp only [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply,
      hfix (-k)] at this
    have h0val : (0 : V).val = y.val := congr_arg Fin.val this
    simp at h0val; omega
  · intro hy
    have hylt : y.val < 5 := by
      by_contra h; push Not at h
      rcases y with ⟨y, hyl⟩; dsimp only at h
      interval_cases y <;> exact hy rfl
    exact ⟨(y.val : ℤ), by simpa [zpow_natCast] using cycle5_pow_zero y.val hylt⟩

lemma cycle5b_isCycle : cycle5b.IsCycle := by
  rw [Equiv.Perm.isCycle_iff_sameCycle (x := (5 : V)) (by simp [cycle5b_apply, cycle5bP, Perm12.app])]
  intro y
  constructor
  · rintro ⟨k, hk⟩ hy
    have hfix : ∀ m : ℤ, (cycle5b ^ m) y = y := fun m => by
      induction m using Int.induction_on with
      | zero => rfl
      | succ n ih => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hy, ih]
      | pred n ih =>
        have hinv : cycle5b⁻¹ y = y := by have := congr_arg (⇑(cycle5b⁻¹)) hy; simpa using this.symm
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv, ih]
    have := congr_arg (⇑(cycle5b ^ (-k))) hk
    simp only [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply,
      hfix (-k)] at this
    rw [← this] at hy
    have h56 : cycle5b 5 = 6 := rfl
    rw [h56] at hy
    exact (by decide : (6 : V) ≠ 5) hy
  · intro hy
    have hylt : 5 ≤ y.val ∧ y.val < 10 := by
      rcases y with ⟨y, hyl⟩
      interval_cases y <;> first | exact absurd rfl hy | (dsimp only; omega)
    refine ⟨((y.val - 5 : ℕ) : ℤ), ?_⟩
    have h := cycle5b_pow_five (y.val - 5) (by omega)
    have hval : (⟨5 + (y.val - 5), by omega⟩ : V) = y := Fin.ext (by dsimp only; omega)
    simpa [zpow_natCast, hval] using h

lemma cycle11_support : cycle11.support = Finset.univ.filter (fun i : V => i.val < 11) := by
  ext i; simp only [Equiv.Perm.mem_support, Finset.mem_filter, Finset.mem_univ, true_and, cycle11_apply]
  rcases i with ⟨i, hi⟩; interval_cases i <;> simp [cycle11P, Perm12.app]

lemma cycle7_support : cycle7.support = Finset.univ.filter (fun i : V => i.val < 7) := by
  ext i; simp only [Equiv.Perm.mem_support, Finset.mem_filter, Finset.mem_univ, true_and, cycle7_apply]
  rcases i with ⟨i, hi⟩; interval_cases i <;> simp [cycle7P, Perm12.app]

lemma cycle5_support : cycle5.support = Finset.univ.filter (fun i : V => i.val < 5) := by
  ext i; simp only [Equiv.Perm.mem_support, Finset.mem_filter, Finset.mem_univ, true_and, cycle5_apply]
  rcases i with ⟨i, hi⟩; interval_cases i <;> simp [cycle5P, Perm12.app]

lemma cycle5b_support : cycle5b.support = Finset.univ.filter (fun i : V => 5 ≤ i.val ∧ i.val < 10) := by
  ext i; simp only [Equiv.Perm.mem_support, Finset.mem_filter, Finset.mem_univ, true_and, cycle5b_apply]
  rcases i with ⟨i, hi⟩; interval_cases i <;> simp [cycle5bP, Perm12.app]

lemma card_filter_lt_V (k : ℕ) (hk : k ≤ 12) :
    (Finset.univ.filter fun i : V => i.val < k).card = k := by
  trans (Finset.univ : Finset (Fin k)).card
  · refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congr_arg Fin.val h))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
  · simp

lemma card_filter_5_10 : (Finset.univ.filter fun i : V => 5 ≤ i.val ∧ i.val < 10).card = 5 := by
  trans (Finset.univ : Finset (Fin 5)).card
  · refine Finset.card_bij (fun i hi => ⟨i.val - 5, by have := (Finset.mem_filter.mp hi).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => Fin.ext (by have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; have := congr_arg Fin.val h; dsimp only at this; omega))
      (fun j _ => ⟨⟨5 + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Fin.ext (by dsimp only; omega)⟩)
  · simp

lemma cycle11_cycleType : cycle11.cycleType = {11} := by
  rw [cycle11_isCycle.cycleType, cycle11_support, card_filter_lt_V 11 (by omega)]

lemma cycle7_cycleType : cycle7.cycleType = {7} := by
  rw [cycle7_isCycle.cycleType, cycle7_support, card_filter_lt_V 7 (by omega)]

lemma cycle5_cycleType : cycle5.cycleType = {5} := by
  rw [cycle5_isCycle.cycleType, cycle5_support, card_filter_lt_V 5 (by omega)]

lemma cycle55_cycleType : cycle55.cycleType = {5, 5} := by
  have hdisj : cycle5.Disjoint cycle5b := by
    rw [Equiv.Perm.disjoint_iff_disjoint_support, cycle5_support, cycle5b_support, Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2; omega
  rw [cycle55, hdisj.cycleType_mul, cycle5_cycleType, cycle5b_isCycle.cycleType,
      cycle5b_support, card_filter_5_10]
  rfl

lemma multiset_eq_replicate_of_all_eq {s : Multiset ℕ} {q : ℕ} (h : ∀ x ∈ s, x = q) :
    s = Multiset.replicate s.card q := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : a = q := h a (Multiset.mem_cons_self a t)
    have ht : t = Multiset.replicate t.card q := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.card_cons, Multiset.replicate_succ, ha, ← ht]

lemma exists_prime_cycleType {P : Subgroup (Equiv.Perm V)} {q : ℕ} (hq : Nat.Prime q)
    (hdvd : q ∣ Nat.card P) :
    ∃ σ ∈ P, ∃ k : ℕ, 1 ≤ k ∧ k * q ≤ 12 ∧ σ.cycleType = Multiset.replicate k q := by
  haveI : Fact (Nat.Prime q) := ⟨hq⟩
  rw [Nat.card_eq_fintype_card] at hdvd
  rcases exists_prime_orderOf_dvd_card q hdvd with ⟨g, hg⟩
  have hord : orderOf g.val = q := by rw [Subgroup.orderOf_coe, hg]
  have hne1 : g.val ≠ 1 := by intro h1; rw [h1, orderOf_one] at hord; exact hq.ne_one hord.symm
  have hct_ne0 : g.val.cycleType ≠ 0 := mt Equiv.Perm.cycleType_eq_zero.mp hne1
  have hall : ∀ m ∈ g.val.cycleType, m = q := by
    intro m hm
    have h2 := Equiv.Perm.two_le_of_mem_cycleType hm
    have hd : m ∣ q := by rw [← hord, ← Equiv.Perm.lcm_cycleType]; exact Multiset.dvd_lcm hm
    rcases (Nat.dvd_prime hq).mp hd with h1 | hmq
    · omega
    · exact hmq
  have hrep := multiset_eq_replicate_of_all_eq hall
  have hsum : g.val.cycleType.card * q ≤ 12 := by
    have h1 : g.val.cycleType.sum = g.val.cycleType.card * q := by
      conv_lhs => rw [hrep]
      simp
    rw [← h1, Equiv.Perm.sum_cycleType]
    simpa [Fintype.card_fin] using Finset.card_le_univ g.val.support
  have hpos : 1 ≤ g.val.cycleType.card := Nat.one_le_iff_ne_zero.mpr (mt Multiset.card_eq_zero.mp hct_ne0)
  exact ⟨g.val, g.prop, g.val.cycleType.card, hpos, hsum, hrep⟩

lemma exists_conj_of_cycleType {P : Subgroup (Equiv.Perm V)} {σ target : Equiv.Perm V}
    (hσ : σ ∈ P) (hct : σ.cycleType = target.cycleType) :
    ∃ π : Equiv.Perm V, target ∈ grpConj P π := by
  rcases isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr hct) with ⟨c, hc⟩
  refine ⟨c⁻¹, mem_grpConj.mpr ?_⟩
  have h1 : c⁻¹ * target * (c⁻¹)⁻¹ = σ := by
    rw [inv_inv, ← hc]; group
  rwa [h1]

lemma exists_conj_cycle11 {P : Subgroup (Equiv.Perm V)} (hdvd : 11 ∣ Nat.card P) :
    ∃ π : Equiv.Perm V, cycle11 ∈ grpConj P π := by
  rcases exists_prime_cycleType (by decide : Nat.Prime 11) hdvd with ⟨σ, hσ, k, hk1, hkle, hrep⟩
  have hk : k = 1 := by omega
  subst hk
  exact exists_conj_of_cycleType hσ (by simpa [cycle11_cycleType] using hrep)

lemma exists_conj_cycle7 {P : Subgroup (Equiv.Perm V)} (hdvd : 7 ∣ Nat.card P) :
    ∃ π : Equiv.Perm V, cycle7 ∈ grpConj P π := by
  rcases exists_prime_cycleType (by decide : Nat.Prime 7) hdvd with ⟨σ, hσ, k, hk1, hkle, hrep⟩
  have hk : k = 1 := by omega
  subst hk
  exact exists_conj_of_cycleType hσ (by simpa [cycle7_cycleType] using hrep)

lemma exists_conj_cycle5_or_55 {P : Subgroup (Equiv.Perm V)} (hdvd : 5 ∣ Nat.card P) :
    (∃ π : Equiv.Perm V, cycle5 ∈ grpConj P π) ∨ (∃ π : Equiv.Perm V, cycle55 ∈ grpConj P π) := by
  rcases exists_prime_cycleType (by decide : Nat.Prime 5) hdvd with ⟨σ, hσ, k, hk1, hkle, hrep⟩
  have hk : k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl
  · exact Or.inl (exists_conj_of_cycleType hσ (by simpa [cycle5_cycleType] using hrep))
  · exact Or.inr (exists_conj_of_cycleType hσ (by simpa [cycle55_cycleType] using hrep))

/-! ### Complete Proof of `q = 11` (`11 ∣ Nat.card P`) -/

lemma adjQ11_0_1 (b : ℕ) : adjQ11 b 0 1 = (b / 1 % 2 == 1) := by simp [adjQ11]
lemma adjQ11_0_2 (b : ℕ) : adjQ11 b 0 2 = (b / 2 % 2 == 1) := by simp [adjQ11]
lemma adjQ11_0_3 (b : ℕ) : adjQ11 b 0 3 = (b / 4 % 2 == 1) := by simp [adjQ11]
lemma adjQ11_0_4 (b : ℕ) : adjQ11 b 0 4 = (b / 8 % 2 == 1) := by simp [adjQ11]
lemma adjQ11_0_5 (b : ℕ) : adjQ11 b 0 5 = (b / 16 % 2 == 1) := by simp [adjQ11]

lemma circ7Adj_0_1 (b : Fin 8) : circ7Adj b 0 1 = (b.val >>> 0 % 2 == 1) := by simp [circ7Adj]
lemma circ7Adj_0_2 (b : Fin 8) : circ7Adj b 0 2 = (b.val >>> 1 % 2 == 1) := by simp [circ7Adj]
lemma circ7Adj_0_3 (b : Fin 8) : circ7Adj b 0 3 = (b.val >>> 2 % 2 == 1) := by simp [circ7Adj]

lemma min_mod11_eq (d : ℕ) (h1 : 1 ≤ d) (h5 : d ≤ 5) :
    min ((d + 11 - 0) % 11) ((0 + 11 - d) % 11) = d := by interval_cases d <;> rfl

lemma min_mod7_eq (d : ℕ) (h1 : 1 ≤ d) (h3 : d ≤ 3) :
    min ((d + 7 - 0) % 7) ((0 + 7 - d) % 7) = d := by interval_cases d <;> rfl

lemma solve_q11_std {A : Mat} (hAsym : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    (hc11 : cycle11 ∈ P) (hA11 : ∀ i, A 11 i = 0)
    {x y : Vec}
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v))) :
    mkOrb A P x y := by
  have hc11_A : ∀ i j : V, A (cycle11 i) (cycle11 j) = A i j := by
    intro i j
    have hT := (hP cycle11).mp hc11 11 i j
    have h11 : cycle11 11 = 11 := rfl
    simp only [mkT, h11, hA11, zero_add] at hT
    exact hT
  have hc11_pow_A : ∀ k : ℕ, ∀ i j : V, A ((cycle11 ^ k) i) ((cycle11 ^ k) j) = A i j := by
    intro k; induction k with
    | zero => intro i j; rfl
    | succ k ih => intro i j; rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hc11_A, ih]
  let b1 : ℕ := if A 0 1 = 1 then 1 else 0
  let b2 : ℕ := if A 0 2 = 1 then 1 else 0
  let b3 : ℕ := if A 0 3 = 1 then 1 else 0
  let b4 : ℕ := if A 0 4 = 1 then 1 else 0
  let b5 : ℕ := if A 0 5 = 1 then 1 else 0
  let bits : Fin 32 := ⟨b1 + 2 * b2 + 4 * b3 + 8 * b4 + 16 * b5, by
    have h1 : b1 ≤ 1 := by dsimp only [b1]; split_ifs <;> omega
    have h2 : b2 ≤ 1 := by dsimp only [b2]; split_ifs <;> omega
    have h3 : b3 ≤ 1 := by dsimp only [b3]; split_ifs <;> omega
    have h4 : b4 ≤ 1 := by dsimp only [b4]; split_ifs <;> omega
    have h5 : b5 ≤ 1 := by dsimp only [b5]; split_ifs <;> omega
    omega⟩
  have hA_eq_adj : ∀ i j : V, (A i j = 1) ↔ adjQ11 bits.val i j = true := by
    have h0d : ∀ (d : ℕ) (hd1 : 1 ≤ d) (hd5 : d ≤ 5),
        (A 0 ⟨d, by omega⟩ = 1) ↔ adjQ11 bits.val 0 ⟨d, by omega⟩ = true := by
      intro d hd1 hd5
      have h1 : b1 ≤ 1 := by dsimp only [b1]; split_ifs <;> omega
      have h2 : b2 ≤ 1 := by dsimp only [b2]; split_ifs <;> omega
      have h3 : b3 ≤ 1 := by dsimp only [b3]; split_ifs <;> omega
      have h4 : b4 ≤ 1 := by dsimp only [b4]; split_ifs <;> omega
      have h5 : b5 ≤ 1 := by dsimp only [b5]; split_ifs <;> omega
      interval_cases d
      · rw [show (⟨1, by omega⟩ : V) = 1 from rfl, adjQ11_0_1]
        have hdiv : bits.val / 1 % 2 = b1 := by dsimp only [bits]; omega
        rw [hdiv]; dsimp only [b1]; split_ifs <;> simp_all
      · rw [show (⟨2, by omega⟩ : V) = 2 from rfl, adjQ11_0_2]
        have hdiv : bits.val / 2 % 2 = b2 := by dsimp only [bits]; omega
        rw [hdiv]; dsimp only [b2]; split_ifs <;> simp_all
      · rw [show (⟨3, by omega⟩ : V) = 3 from rfl, adjQ11_0_3]
        have hdiv : bits.val / 4 % 2 = b3 := by dsimp only [bits]; omega
        rw [hdiv]; dsimp only [b3]; split_ifs <;> simp_all
      · rw [show (⟨4, by omega⟩ : V) = 4 from rfl, adjQ11_0_4]
        have hdiv : bits.val / 8 % 2 = b4 := by dsimp only [bits]; omega
        rw [hdiv]; dsimp only [b4]; split_ifs <;> simp_all
      · rw [show (⟨5, by omega⟩ : V) = 5 from rfl, adjQ11_0_5]
        have hdiv : bits.val / 16 % 2 = b5 := by dsimp only [bits]; omega
        rw [hdiv]; dsimp only [b5]; split_ifs <;> simp_all
    have hc11_step : ∀ (r : ℕ) (hr : r < 11), cycle11P.app ⟨r, by omega⟩ = ⟨(r + 1) % 11, by omega⟩ := by
      intro r hr; interval_cases r <;> rfl
    have hpow_gen : ∀ (k : ℕ) (i : V), i.val < 11 → (cycle11 ^ k) i = ⟨(i.val + k) % 11, by omega⟩ := by
      intro k
      induction k with
      | zero => intro i hi; simp [Nat.mod_eq_of_lt hi]
      | succ k ih =>
        intro i hi
        rw [pow_succ', Equiv.Perm.mul_apply, ih i hi, cycle11_apply,
            hc11_step ((i.val + k) % 11) (Nat.mod_lt _ (by omega))]
        exact Fin.ext (by dsimp only; omega)
    intro i j
    by_cases hi11 : i = 11
    · subst hi11; simp [hA11, adjQ11]
    · by_cases hj11 : j = 11
      · subst hj11; rw [hAsym]; simp [hA11, adjQ11]
      · by_cases hij : i = j
        · subst hij; simp [hA0, adjQ11]
        · have hilt : i.val < 11 := by
            have := i.isLt; have : i.val ≠ 11 := fun h => hi11 (Fin.ext h); omega
          have hjlt : j.val < 11 := by
            have := j.isLt; have : j.val ≠ 11 := fun h => hj11 (Fin.ext h); omega
          have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
          let d := min ((j.val + 11 - i.val) % 11) ((i.val + 11 - j.val) % 11)
          have hd1 : 1 ≤ d := by dsimp only [d]; omega
          have hd5 : d ≤ 5 := by dsimp only [d]; omega
          have hAij_d : A i j = A 0 ⟨d, by omega⟩ := by
            by_cases hle : (j.val + 11 - i.val) % 11 ≤ (i.val + 11 - j.val) % 11
            · have hd_eq : d = (j.val + 11 - i.val) % 11 := min_eq_left hle
              have h := hc11_pow_A (11 - i.val) i j
              rw [hpow_gen (11 - i.val) i hilt, hpow_gen (11 - i.val) j hjlt] at h
              have h0i : (⟨(i.val + (11 - i.val)) % 11, by omega⟩ : V) = 0 := Fin.ext (by dsimp only; omega)
              have hdj : (⟨(j.val + (11 - i.val)) % 11, by omega⟩ : V) = ⟨d, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [h0i, hdj] at h; exact h.symm
            · have hd_eq : d = (i.val + 11 - j.val) % 11 := min_eq_right (le_of_not_ge hle)
              rw [hAsym i j]
              have h := hc11_pow_A (11 - j.val) j i
              rw [hpow_gen (11 - j.val) j hjlt, hpow_gen (11 - j.val) i hilt] at h
              have h0j : (⟨(j.val + (11 - j.val)) % 11, by omega⟩ : V) = 0 := Fin.ext (by dsimp only; omega)
              have hdi : (⟨(i.val + (11 - j.val)) % 11, by omega⟩ : V) = ⟨d, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [h0j, hdi] at h; exact h.symm
          have hadj_d : adjQ11 bits.val i j = adjQ11 bits.val 0 ⟨d, by omega⟩ := by
            have hi_ne : (i.val == 11) = false := by simp; omega
            have hj_ne : (j.val == 11) = false := by simp; omega
            have hij_ne : (i == j) = false := by simp [hij]
            have h0d_ne : ((0 : V) == ⟨d, by omega⟩) = false := by simp [Fin.ext_iff]; omega
            have hd_ne11 : (d == 11) = false := by simp; omega
            have hmind : min ((d + 11 - 0) % 11) ((0 + 11 - d) % 11) = d := min_mod11_eq d hd1 hd5
            dsimp only [adjQ11]
            simp only [hi_ne, hj_ne, hij_ne, h0d_ne, hd_ne11, Bool.or_false, Bool.false_or, ite_false]
            have h0v : (0 : V).val = 0 := rfl
            simp only [h0v, show ((0 : ℕ) == 11) = false from rfl, Bool.false_or, ite_false, hmind]
            rfl
          rw [hAij_d, hadj_d]
          exact h0d d hd1 hd5
  by_cases hb0 : bits.val = 0
  · by_contra hne
    have hAzero : ∀ i j : V, A i j = 0 := fun i j => by
      rcases zmod2_eq_zero_or_one (A i j) with h | h
      · exact h
      · have h1 := (hA_eq_adj i j).mp h
        rw [hb0, adjQ11_zero] at h1
        exact Bool.noConfusion h1
    exact pinv_twin_ge3_false hAsym hA0 hP hne hdeck (S := Finset.univ)
      (by simp) (fun i _ j _ => (hP _).mpr fun a b c => by simp [mkT, hAzero]) (fun _ _ _ _ => Finset.mem_univ _)
  · by_cases hb31 : bits.val = 31
    · by_contra hne
      let s11 : Vec := fun i => if i = 11 then 1 else 0
      let A1 : Mat := fun i j => A i j + s11 i + s11 j
      have hA1_one : ∀ i j : V, i ≠ j → A1 i j = 1 := by
        intro i j hij
        by_cases hi11 : i = 11
        · subst hi11; simp [A1, s11, hA11, if_neg (Ne.symm hij)]
        · by_cases hj11 : j = 11
          · subst hj11; rw [show A1 i 11 = A 11 i + s11 i + s11 11 by simp [A1, hAsym i 11]]
            simp [s11, hA11, if_neg hi11]
          · have hadj1 : adjQ11 31 i j = true := adjQ11_31 i j hi11 hj11 hij
            have hAij : A i j = 1 := (hA_eq_adj i j).mpr (hb31 ▸ hadj1)
            simp [A1, s11, if_neg hi11, if_neg hj11, hAij]
      have hT1 : ∀ i j k, mkT A1 i j k = mkT A i j k := mkT_switch A s11
      have hswP : ∀ u v : V, Equiv.swap u v ∈ P := fun u v => (hP _).mpr fun a b c => by
        rw [← hT1, ← hT1]
        by_cases hdup : a = b ∨ a = c ∨ b = c
        · have hA1sym : ∀ p q, A1 p q = A1 q p := fun p q => by simp only [A1, hAsym p q]; ring
          have hA10 : ∀ p, A1 p p = 0 := fun p => by simp only [A1, hA0, zero_add, zmod2_add_self]
          rw [mkT_diag_zero hA1sym hA10 _ _ _ hdup]
          apply mkT_diag_zero hA1sym hA10
          rcases hdup with rfl | rfl | rfl <;> simp
        · push Not at hdup
          rcases hdup with ⟨hab, hac, hbc⟩
          simp only [mkT, hA1_one a b hab, hA1_one a c hac, hA1_one b c hbc,
            hA1_one _ _ (fun h => hab ((Equiv.swap u v).injective h)),
            hA1_one _ _ (fun h => hac ((Equiv.swap u v).injective h)),
            hA1_one _ _ (fun h => hbc ((Equiv.swap u v).injective h))]
      exact pinv_twin_ge3_false hAsym hA0 hP hne hdeck (S := Finset.univ)
        (by simp) (fun i _ j _ => hswP i j) (fun _ _ _ _ => Finset.mem_univ _)
    · have hcan := List.all_eq_true.mp checkCanonQ11_ok bits (List.mem_finRange bits)
      have hb_ne : (bits.val == 0 || bits.val == 31) = false := by
        simp [hb0, hb31]
      rw [if_neg (by rw [hb_ne]; decide)] at hcan
      generalize hce : canonQ11 bits = cmt at hcan
      rcases cmt with ⟨comp, m, target⟩
      dsimp only at hcan
      simp only [Bool.and_eq_true] at hcan
      rcases hcan with ⟨⟨htgt, hpm⟩, hmatch⟩
      let s_c : Vec := fun i => if i = 11 then 0 else 1
      let A1 : Mat := if comp then (fun i j => matComp A i j + s_c i + s_c j) else A
      let x1 : Vec := if comp then (fun i => x i + s_c i) else x
      let y1 : Vec := if comp then (fun i => y i + s_c i) else y
      have hA1_sym : ∀ i j, A1 i j = A1 j i := fun i j => by
        dsimp only [A1]; split_ifs
        · simp only [matComp_symm hAsym i j]; ring
        · exact hAsym i j
      have hA1_0 : ∀ i, A1 i i = 0 := fun i => by
        dsimp only [A1]; split_ifs
        · simp only [matComp_diag, zero_add, zmod2_add_self]
        · exact hA0 i
      have hP1 : ∀ p, p ∈ P ↔ ∀ i j k, mkT A1 (p i) (p j) (p k) = mkT A1 i j k := fun p => by
        dsimp only [A1]; split_ifs
        · simp only [mkT_switch, mkT_comp hA0, hP p]
        · exact hP p
      have horb1 : mkOrb A1 P x1 y1 ↔ mkOrb A P x y := by
        dsimp only [A1, x1, y1]; split_ifs
        · rw [mkOrb_switch, mkOrb_comp hA0]
        · rfl
      have hdeck1 : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A1 P (mkFlip x1 v) (mkFlip y1 (σ v)) := by
        rcases hdeck with ⟨σ, hσ⟩
        refine ⟨σ, fun v => ?_⟩
        dsimp only [A1, x1, y1]; split_ifs
        · rw [mkFlip_add, mkFlip_add, mkOrb_switch, mkOrb_comp hA0]; exact hσ v
        · exact hσ v
      have hA1_adj : ∀ i j : V, (A1 i j = 1) ↔ adjQ11 (if comp then 31 - bits.val else bits.val) i j = true := by
        intro i j
        dsimp only [A1]
        cases comp
        · simpa using hA_eq_adj i j
        · simp only [↓reduceIte]
          by_cases hij : i = j
          · subst hij; simp [matComp_diag, zmod2_add_self, adjQ11]
          · by_cases hi11 : i = 11
            · subst hi11
              simp [matComp, if_neg hij, hA11, s_c, if_neg (Ne.symm hij), zmod2_one_add_one, adjQ11]
            · by_cases hj11 : j = 11
              · subst hj11
                simp [matComp, if_neg hij, hAsym i 11, hA11, s_c, if_neg hi11, zmod2_one_add_one, adjQ11]
              · simp only [matComp, if_neg hij, s_c, if_neg hi11, if_neg hj11]
                have hadd : A i j + 1 + 1 + 1 = A i j + 1 := by
                  calc A i j + 1 + 1 + 1 = A i j + (1 + 1) + 1 := by ring
                    _ = A i j + 1 := by rw [zmod2_one_add_one, add_zero]
                rw [hadd]
                have hneg_adj : adjQ11 (31 - bits.val) i j = !adjQ11 bits.val i j :=
                  adjQ11_comp_eq bits i j hi11 hj11 hij
                rw [hneg_adj]
                rcases zmod2_eq_zero_or_one (A i j) with h0 | h1
                · have hf : adjQ11 bits.val i j = false := by
                    cases hb : adjQ11 bits.val i j
                    · rfl
                    · exact absurd ((hA_eq_adj i j).mpr hb) (by rw [h0]; decide)
                  simp [h0, hf]
                · rw [h1, (hA_eq_adj i j).mp h1]; decide
      let π : Equiv.Perm V := toPerm12 (mult11Perm m) hpm
      rw [← horb1, ← mkOrb_conj A1 P π x1 y1]
      have hrows_t : ∀ i j : V, (matConj A1 π i j = 1) ↔ (rowsQ11 target i).get j = true := by
        intro i j
        have hrows_get : (rowsQ11 target i).get j = adjQ11 target i j := by
          rcases j with ⟨j, hj⟩; interval_cases j <;> rfl
        rw [hrows_get, matConj, hA1_adj]
        simp only [π, toPerm12_apply]
        have hm1 := List.all_eq_true.mp hmatch i (List.mem_finRange i)
        have hm2 := List.all_eq_true.mp hm1 j (List.mem_finRange j)
        cases comp <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hm2 ⊢ <;> rw [eq_of_beq hm2]
      have hAsym2 : ∀ i j, matConj A1 π i j = matConj A1 π j i := fun i j => hA1_sym (π i) (π j)
      have hA02 : ∀ i, matConj A1 π i i = 0 := fun i => hA1_0 (π i)
      have hP2 := grpConj_aut hP1 π
      have hdeck2 := deck_conj hdeck1 π
      simp only [Bool.or_eq_true, beq_iff_eq] at htgt
      rcases htgt with (rfl | rfl) | rfl
      · exact deck_orbit_recon_degOnly hAsym2 hA02 hP2 (fun i j => by rw [rowsQ11Lit_1_eq]; exact hrows_t i j)
          q11_gens_perm q11_gens_T1 q11_bfs_1_ok q11_keys_1_ok hdeck2
      · exact deck_orbit_recon_degOnly hAsym2 hA02 hP2 (fun i j => by rw [rowsQ11Lit_3_eq]; exact hrows_t i j)
          q11_gens_perm q11_gens_T3 q11_bfs_3_ok q11_keys_3_ok hdeck2
      · exact deck_orbit_recon_oneTie hAsym2 hA02 hP2 (fun i j => by rw [rowsQ11Lit_5_eq]; exact hrows_t i j)
          q11_gens_perm q11_gens_T5 q11_bfs_5_ok q11_keys_5_ok q11_tie_5_ok hdeck2

theorem solve_q11 {A : Mat} (hAsym : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    (hdvd : 11 ∣ Nat.card P)
    {x y : Vec}
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v))) :
    mkOrb A P x y := by
  rcases exists_conj_cycle11 hdvd with ⟨π, hπ⟩
  rw [← mkOrb_conj A P π x y]
  let A1 := matConj A π
  let P1 := grpConj P π
  let x1 := vecConj x π
  let y1 := vecConj y π
  have hA1sym : ∀ i j, A1 i j = A1 j i := fun i j => hAsym (π i) (π j)
  have hA10 : ∀ i, A1 i i = 0 := fun i => hA0 (π i)
  have hP1 := grpConj_aut hP π
  have hdeck1 := deck_conj hdeck π
  let s : Vec := fun i => A1 11 i
  rw [← mkOrb_switch A1 P1 s x1 y1]
  refine solve_q11_std
    (fun i j => by simp only [hA1sym i j]; ring)
    (fun i => by simp only [hA10 i, zero_add, zmod2_add_self])
    (fun p => by simp only [mkT_switch]; exact hP1 p)
    hπ
    (fun i => by simp only [s, hA10 11, add_zero, zmod2_add_self])
    ?_
  rcases hdeck1 with ⟨σ, hσ⟩
  exact ⟨σ, fun v => by rw [mkFlip_add, mkFlip_add, mkOrb_switch]; exact hσ v⟩

/-! ### Twin-Block Dichotomy & Zero-Cross-Edge Switch for `q = 7` and `q = 5 (5, 1^7)` -/

lemma swap_conj_triple {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Equiv.swap b c = Equiv.swap a b * Equiv.swap a c * Equiv.swap a b := by
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

lemma max_twin_class_props {P : Subgroup (Equiv.Perm V)} :
    let S : Finset V := Finset.univ.filter fun v => v = 0 ∨ Equiv.swap (0 : V) v ∈ P
    (∀ u ∈ S, ∀ v ∈ S, Equiv.swap u v ∈ P) ∧
    (∀ p ∈ P, S.image p = S ∨ Disjoint (S.image p) S) := by
  intro S
  have hsw : ∀ u ∈ S, ∀ v ∈ S, Equiv.swap u v ∈ P := by
    intro u hu v hv
    rcases (Finset.mem_filter.mp hu).2 with rfl | huP
    · rcases (Finset.mem_filter.mp hv).2 with rfl | hvP
      · rw [Equiv.swap_self]; exact P.one_mem
      · exact hvP
    · rcases (Finset.mem_filter.mp hv).2 with rfl | hvP
      · rw [Equiv.swap_comm]; exact huP
      · by_cases huv : u = v
        · rw [huv, Equiv.swap_self]; exact P.one_mem
        · by_cases hu0 : u = 0
          · rw [hu0]; exact hvP
          · by_cases hv0 : v = 0
            · rw [hv0, Equiv.swap_comm]; exact huP
            · rw [swap_conj_triple (Ne.symm hu0) (Ne.symm hv0) huv]
              exact P.mul_mem (P.mul_mem huP hvP) huP
  refine ⟨hsw, fun p hp => ?_⟩
  by_cases hdisj : Disjoint (S.image p) S
  · exact Or.inr hdisj
  · left
    rw [Finset.not_disjoint_iff] at hdisj
    rcases hdisj with ⟨w, hwimg, hwS⟩
    rcases Finset.mem_image.mp hwimg with ⟨w0, hw0S, rfl⟩
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_image_of_injective _ p.injective])
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, huS, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases hpu0 : p u = 0
    · exact Or.inl hpu0
    · right
      have hsw_uw0 : Equiv.swap u w0 ∈ P := hsw u huS w0 hw0S
      have hsw_pu_pw0 : Equiv.swap (p u) (p w0) ∈ P := by
        have hEq : Equiv.swap (p u) (p w0) = p * Equiv.swap u w0 * p⁻¹ := by
          ext z
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
          by_cases h1 : z = p u
          · subst h1; simp [perm_inv_apply]
          · by_cases h2 : z = p w0
            · subst h2
              have hne : w0 ≠ u := fun h => h1 (congr_arg p h)
              rw [if_neg h1, if_pos rfl, perm_inv_apply, if_neg hne, if_pos rfl]
            · have h1' : p⁻¹ z ≠ u := fun h => h1 (by rw [← h, perm_apply_inv])
              have h2' : p⁻¹ z ≠ w0 := fun h => h2 (by rw [← h, perm_apply_inv])
              rw [if_neg h1, if_neg h2, if_neg h1', if_neg h2', perm_apply_inv]
        rw [hEq]; exact P.mul_mem (P.mul_mem hp hsw_uw0) (P.inv_mem hp)
      rcases (Finset.mem_filter.mp hwS).2 with hpw0 | h0pw0
      · rw [hpw0, Equiv.swap_comm] at hsw_pu_pw0; exact hsw_pu_pw0
      · by_cases hEq : p u = p w0
        · rw [hEq]; exact h0pw0
        · by_cases hpw00 : p w0 = 0
          · rw [hpw00, Equiv.swap_comm] at hsw_pu_pw0; exact hsw_pu_pw0
          · rw [swap_conj_triple hpw00 (Ne.symm hEq) (Ne.symm hpu0), Equiv.swap_comm (p w0) 0,
                Equiv.swap_comm (p w0) (p u)]
            exact P.mul_mem (P.mul_mem h0pw0 hsw_pu_pw0) h0pw0

lemma zero_cross_switch_of_cycle {A : Mat} (hAsym : ∀ i j, A i j = A j i)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    {B : Finset V} {g : Equiv.Perm V} (hgP : g ∈ P)
    (h0B : (0 : V) ∈ B) {r0 : V} (hr0 : r0 ∉ B)
    (hg_fix : ∀ r ∉ B, g r = r)
    (hg_reach : ∀ b ∈ B, ∃ k : ℕ, (g ^ k) 0 = b) :
    ∃ s : Vec, ∀ b ∈ B, ∀ r ∉ B, A b r + s b + s r = 0 := by
  let s : Vec := fun i => if i ∈ B then A r0 i else A i 0 + A r0 0
  refine ⟨s, fun b hb r hr => ?_⟩
  have hdiff : ∀ k : ℕ, A r ((g ^ k) 0) + A r0 ((g ^ k) 0) = A r 0 + A r0 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hT := (hP g).mp hgP r r0 ((g ^ k) 0)
      rw [hg_fix r hr, hg_fix r0 hr0] at hT
      simp only [mkT] at hT
      have h1 : A r (g ((g ^ k) 0)) + A r0 (g ((g ^ k) 0)) = A r ((g ^ k) 0) + A r0 ((g ^ k) 0) := by
        have h2 : A r r0 + (A r (g ((g ^ k) 0)) + A r0 (g ((g ^ k) 0))) =
            A r r0 + (A r ((g ^ k) 0) + A r0 ((g ^ k) 0)) := by
          simpa only [add_assoc] using hT
        exact add_left_cancel h2
      rw [pow_succ', Equiv.Perm.mul_apply, h1, ih]
  rcases hg_reach b hb with ⟨k, rfl⟩
  simp only [s, if_pos hb, if_neg hr, hAsym ((g ^ k) 0) r]
  calc A r ((g ^ k) 0) + A r0 ((g ^ k) 0) + (A r 0 + A r0 0)
      = (A r 0 + A r0 0) + (A r 0 + A r0 0) := by rw [hdiff k]
    _ = 0 := zmod2_add_self _

/-! ### Complete Proof of `q = 7` (`7 ∣ Nat.card P`) -/

theorem solve_q7 {A : Mat} (hAsym : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    (hdvd : 7 ∣ Nat.card P)
    {x y : Vec}
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v))) :
    mkOrb A P x y := by
  rcases exists_conj_cycle7 hdvd with ⟨π, hπ⟩
  rw [← mkOrb_conj A P π x y]
  let A1 := matConj A π
  let P1 := grpConj P π
  let x1 := vecConj x π
  let y1 := vecConj y π
  have hA1sym : ∀ i j, A1 i j = A1 j i := fun i j => hAsym (π i) (π j)
  have hA10 : ∀ i, A1 i i = 0 := fun i => hA0 (π i)
  have hP1 := grpConj_aut hP π
  have hdeck1 := deck_conj hdeck π
  let B7 : Finset V := Finset.univ.filter (fun i : V => i.val < 7)
  have hB7_card : B7.card = 7 := card_filter_lt_V 7 (by omega)
  have h0B7 : (0 : V) ∈ B7 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have h7nB7 : (7 : V) ∉ B7 := by simp [B7]
  have hc7_fix : ∀ r ∉ B7, cycle7 r = r := by
    intro r hr
    have hge : 7 ≤ r.val := by simp [B7] at hr; exact hr
    rcases r with ⟨r, hr'⟩; dsimp only at hge
    interval_cases r <;> rfl
  have hc7_reach : ∀ b ∈ B7, ∃ k : ℕ, (cycle7 ^ k) 0 = b := by
    intro b hb
    have hlt : b.val < 7 := (Finset.mem_filter.mp hb).2
    exact ⟨b.val, cycle7_pow_zero b.val hlt⟩
  rcases zero_cross_switch_of_cycle hA1sym hP1 hπ h0B7 h7nB7 hc7_fix hc7_reach with ⟨s, hcross⟩
  let A2 : Mat := fun i j => A1 i j + s i + s j
  let x2 : Vec := fun i => x1 i + s i
  let y2 : Vec := fun i => y1 i + s i
  rw [← mkOrb_switch A1 P1 s x1 y1]
  have hA2sym : ∀ i j, A2 i j = A2 j i := fun i j => by simp only [A2, hA1sym i j]; ring
  have hA20 : ∀ i, A2 i i = 0 := fun i => by simp only [A2, hA10 i, zero_add, zmod2_add_self]
  have hP2 : ∀ p, p ∈ P1 ↔ ∀ i j k, mkT A2 (p i) (p j) (p k) = mkT A2 i j k := fun p => by
    simp only [A2, mkT_switch]; exact hP1 p
  have hdeck2 : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A2 P1 (mkFlip x2 v) (mkFlip y2 (σ v)) := by
    rcases hdeck1 with ⟨σ, hσ⟩
    exact ⟨σ, fun v => by rw [mkFlip_add, mkFlip_add, mkOrb_switch]; exact hσ v⟩
  have hcross2 : ∀ b ∈ B7, ∀ r ∉ B7, A2 b r = 0 := hcross
  have hc7_step : ∀ (r : ℕ) (hr : r < 7), cycle7P.app ⟨r, by omega⟩ = ⟨(r + 1) % 7, by omega⟩ := by
    intro r hr; interval_cases r <;> rfl
  have hc7_A2 : ∀ b1 ∈ B7, ∀ b2 ∈ B7, A2 (cycle7 b1) (cycle7 b2) = A2 b1 b2 := by
    intro b1 hb1 b2 hb2
    have hc7b1 : cycle7 b1 ∈ B7 := by
      have h1 : b1.val < 7 := (Finset.mem_filter.mp hb1).2
      rw [cycle7_apply, show b1 = ⟨b1.val, b1.isLt⟩ from rfl, hc7_step b1.val h1]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.mod_lt _ (by omega)⟩
    have hc7b2 : cycle7 b2 ∈ B7 := by
      have h2 : b2.val < 7 := (Finset.mem_filter.mp hb2).2
      rw [cycle7_apply, show b2 = ⟨b2.val, b2.isLt⟩ from rfl, hc7_step b2.val h2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.mod_lt _ (by omega)⟩
    have hT := (hP2 cycle7).mp hπ 7 b1 b2
    rw [hc7_fix 7 h7nB7] at hT
    simp only [mkT, hA2sym 7 _, hcross2 b1 hb1 7 h7nB7, hcross2 b2 hb2 7 h7nB7,
      hcross2 (cycle7 b1) hc7b1 7 h7nB7, hcross2 (cycle7 b2) hc7b2 7 h7nB7, zero_add] at hT
    exact hT
  have hc7_pow_gen : ∀ (k : ℕ) (i : V), i.val < 7 → (cycle7 ^ k) i = ⟨(i.val + k) % 7, by omega⟩ := by
    intro k; induction k with
    | zero => intro i hi; simp [Nat.mod_eq_of_lt hi]
    | succ k ih =>
      intro i hi
      rw [pow_succ', Equiv.Perm.mul_apply, ih i hi, cycle7_apply,
          hc7_step ((i.val + k) % 7) (Nat.mod_lt _ (by omega))]
      exact Fin.ext (by dsimp only; omega)
  have hc7_pow_A2 : ∀ k : ℕ, ∀ b1 ∈ B7, ∀ b2 ∈ B7, A2 ((cycle7 ^ k) b1) ((cycle7 ^ k) b2) = A2 b1 b2 := by
    intro k; induction k with
    | zero => intro _ _ _ _; rfl
    | succ k ih =>
      intro b1 hb1 b2 hb2
      have hk1 : (cycle7 ^ k) b1 ∈ B7 := by
        rw [hc7_pow_gen k b1 (Finset.mem_filter.mp hb1).2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.mod_lt _ (by omega)⟩
      have hk2 : (cycle7 ^ k) b2 ∈ B7 := by
        rw [hc7_pow_gen k b2 (Finset.mem_filter.mp hb2).2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.mod_lt _ (by omega)⟩
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hc7_A2 _ hk1 _ hk2, ih b1 hb1 b2 hb2]
  let b1 : ℕ := if A2 0 1 = 1 then 1 else 0
  let b2 : ℕ := if A2 0 2 = 1 then 1 else 0
  let b3 : ℕ := if A2 0 3 = 1 then 1 else 0
  let bits : Fin 8 := ⟨b1 + 2 * b2 + 4 * b3, by
    have h1 : b1 ≤ 1 := by dsimp only [b1]; split_ifs <;> omega
    have h2 : b2 ≤ 1 := by dsimp only [b2]; split_ifs <;> omega
    have h3 : b3 ≤ 1 := by dsimp only [b3]; split_ifs <;> omega
    omega⟩
  have hA2_circ : ∀ i j : Fin 7,
      (A2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = 1) ↔ circ7Adj bits i j = true := by
    have h0d : ∀ (d : ℕ) (hd1 : 1 ≤ d) (hd3 : d ≤ 3),
        (A2 0 ⟨d, by omega⟩ = 1) ↔ circ7Adj bits 0 ⟨d, by omega⟩ = true := by
      intro d hd1 hd3
      have h1 : b1 ≤ 1 := by dsimp only [b1]; split_ifs <;> omega
      have h2 : b2 ≤ 1 := by dsimp only [b2]; split_ifs <;> omega
      have h3 : b3 ≤ 1 := by dsimp only [b3]; split_ifs <;> omega
      interval_cases d
      · rw [show (⟨1, by omega⟩ : Fin 7) = 1 from rfl, circ7Adj_0_1]
        have hdiv : bits.val >>> 0 % 2 = b1 := by dsimp only [bits]; simp [Nat.shiftRight_zero]; omega
        rw [hdiv]; change (A2 0 1 = 1) ↔ (b1 == 1) = true
        dsimp only [b1]; split_ifs <;> simp_all
      · rw [show (⟨2, by omega⟩ : Fin 7) = 2 from rfl, circ7Adj_0_2]
        have hdiv : bits.val >>> 1 % 2 = b2 := by dsimp only [bits]; rw [Nat.shiftRight_eq_div_pow]; omega
        rw [hdiv]; change (A2 0 2 = 1) ↔ (b2 == 1) = true
        dsimp only [b2]; split_ifs <;> simp_all
      · rw [show (⟨3, by omega⟩ : Fin 7) = 3 from rfl, circ7Adj_0_3]
        have hdiv : bits.val >>> 2 % 2 = b3 := by dsimp only [bits]; rw [Nat.shiftRight_eq_div_pow]; omega
        rw [hdiv]; change (A2 0 3 = 1) ↔ (b3 == 1) = true
        dsimp only [b3]; split_ifs <;> simp_all
    intro i j
    by_cases hij : i = j
    · subst hij; simp [hA20, circ7Adj]
    · let iv : V := ⟨i.val, by omega⟩
      let jv : V := ⟨j.val, by omega⟩
      have hivB : iv ∈ B7 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
      have hjvB : jv ∈ B7 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
      have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      let d := min ((j.val + 7 - i.val) % 7) ((i.val + 7 - j.val) % 7)
      have hd1 : 1 ≤ d := by dsimp only [d]; omega
      have hd3 : d ≤ 3 := by dsimp only [d]; omega
      have hAij_d : A2 iv jv = A2 0 ⟨d, by omega⟩ := by
        by_cases hle : (j.val + 7 - i.val) % 7 ≤ (i.val + 7 - j.val) % 7
        · have hd_eq : d = (j.val + 7 - i.val) % 7 := min_eq_left hle
          have h := hc7_pow_A2 (7 - i.val) iv hivB jv hjvB
          rw [hc7_pow_gen (7 - i.val) iv i.isLt, hc7_pow_gen (7 - i.val) jv j.isLt] at h
          have h0i : (⟨(iv.val + (7 - i.val)) % 7, by omega⟩ : V) = 0 := Fin.ext (by dsimp only [iv]; omega)
          have hdj : (⟨(jv.val + (7 - i.val)) % 7, by omega⟩ : V) = ⟨d, by omega⟩ :=
            Fin.ext (by dsimp only [jv]; omega)
          rw [h0i, hdj] at h; exact h.symm
        · have hd_eq : d = (i.val + 7 - j.val) % 7 := min_eq_right (le_of_not_ge hle)
          rw [hA2sym iv jv]
          have h := hc7_pow_A2 (7 - j.val) jv hjvB iv hivB
          rw [hc7_pow_gen (7 - j.val) jv j.isLt, hc7_pow_gen (7 - j.val) iv i.isLt] at h
          have h0j : (⟨(jv.val + (7 - j.val)) % 7, by omega⟩ : V) = 0 := Fin.ext (by dsimp only [jv]; omega)
          have hdi : (⟨(iv.val + (7 - j.val)) % 7, by omega⟩ : V) = ⟨d, by omega⟩ :=
            Fin.ext (by dsimp only [iv]; omega)
          rw [h0j, hdi] at h; exact h.symm
      have hcirc_d : circ7Adj bits i j = circ7Adj bits 0 ⟨d, by omega⟩ := by
        have hij_ne : (i == j) = false := by simp [hij]
        have h0d_ne : ((0 : Fin 7) == ⟨d, by omega⟩) = false := by simp [Fin.ext_iff]; omega
        have hmind : min ((d + 7 - 0) % 7) ((0 + 7 - d) % 7) = d := min_mod7_eq d hd1 hd3
        dsimp only [circ7Adj]
        simp only [hij_ne, h0d_ne, ite_false]
        have h0v : (0 : Fin 7).val = 0 := rfl
        simp only [h0v, hmind]
        rfl
      rw [hAij_d, hcirc_d]
      exact h0d d hd1 hd3
  by_cases htriv : bits = 0 ∨ bits = 7
  · by_contra hne
    let S : Finset V := Finset.univ.filter fun v => v = 0 ∨ Equiv.swap (0 : V) v ∈ P1
    have hB7_sub_S : B7 ⊆ S := by
      intro v hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases hv0 : v = 0
      · exact Or.inl hv0
      · right
        rw [hP2]
        have hvlt : v.val < 7 := (Finset.mem_filter.mp hv).2
        have hswA2 : ∀ a b : V, A2 (Equiv.swap 0 v a) (Equiv.swap 0 v b) = A2 a b := by
          intro a b
          by_cases hab : a = b
          · subst hab; simp [hA20]
          · by_cases haB : a ∈ B7 <;> by_cases hbB : b ∈ B7
            · have hsaB : Equiv.swap 0 v a ∈ B7 := by
                by_cases h1 : a = 0
                · rw [h1, Equiv.swap_apply_left]; exact hv
                · by_cases h2 : a = v
                  · rw [h2, Equiv.swap_apply_right]; exact h0B7
                  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact haB
              have hsbB : Equiv.swap 0 v b ∈ B7 := by
                by_cases h1 : b = 0
                · rw [h1, Equiv.swap_apply_left]; exact hv
                · by_cases h2 : b = v
                  · rw [h2, Equiv.swap_apply_right]; exact h0B7
                  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hbB
              have hconst : ∀ p ∈ B7, ∀ q ∈ B7, p ≠ q → A2 p q = if bits = 0 then 0 else 1 := by
                intro p hp q hq hpq
                let p7 : Fin 7 := ⟨p.val, (Finset.mem_filter.mp hp).2⟩
                let q7 : Fin 7 := ⟨q.val, (Finset.mem_filter.mp hq).2⟩
                have hpq7 : p7 ≠ q7 := fun h => hpq (Fin.ext (by simpa [p7, q7] using congr_arg Fin.val h))
                rcases htriv with h0 | h7
                · rw [if_pos h0]
                  rcases zmod2_eq_zero_or_one (A2 p q) with h | h
                  · exact h
                  · have hc := (hA2_circ p7 q7).mp h
                    rw [h0, circ7Adj_zero] at hc; exact Bool.noConfusion hc
                · rw [if_neg (by rw [h7]; decide)]
                  exact (hA2_circ p7 q7).mpr (h7 ▸ circ7Adj_seven p7 q7 hpq7)
              rw [hconst _ hsaB _ hsbB (fun h => hab ((Equiv.swap 0 v).injective h)),
                  hconst a haB b hbB hab]
            · have hsaB : Equiv.swap 0 v a ∈ B7 := by
                by_cases h1 : a = 0
                · rw [h1, Equiv.swap_apply_left]; exact hv
                · by_cases h2 : a = v
                  · rw [h2, Equiv.swap_apply_right]; exact h0B7
                  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact haB
              have hsb : Equiv.swap 0 v b = b := Equiv.swap_apply_of_ne_of_ne
                (fun h => hbB (h ▸ h0B7)) (fun h => hbB (h ▸ hv))
              rw [hsb, hcross2 _ hsaB b hbB, hcross2 a haB b hbB]
            · have hsbB : Equiv.swap 0 v b ∈ B7 := by
                by_cases h1 : b = 0
                · rw [h1, Equiv.swap_apply_left]; exact hv
                · by_cases h2 : b = v
                  · rw [h2, Equiv.swap_apply_right]; exact h0B7
                  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hbB
              have hsa : Equiv.swap 0 v a = a := Equiv.swap_apply_of_ne_of_ne
                (fun h => haB (h ▸ h0B7)) (fun h => haB (h ▸ hv))
              rw [hsa, hA2sym a _, hA2sym a b, hcross2 _ hsbB a haB, hcross2 b hbB a haB]
            · have hsa : Equiv.swap 0 v a = a := Equiv.swap_apply_of_ne_of_ne
                (fun h => haB (h ▸ h0B7)) (fun h => haB (h ▸ hv))
              have hsb : Equiv.swap 0 v b = b := Equiv.swap_apply_of_ne_of_ne
                (fun h => hbB (h ▸ h0B7)) (fun h => hbB (h ▸ hv))
              rw [hsa, hsb]
        intro i j k; simp only [mkT, hswA2]
    have hS_ge7 : 7 ≤ S.card := hB7_card ▸ Finset.card_le_card hB7_sub_S
    rcases max_twin_class_props (P := P1) with ⟨hSsw, hSdich⟩
    have hSinv : ∀ p ∈ P1, ∀ i ∈ S, p i ∈ S := by
      intro p hp i hi
      rcases hSdich p hp with heq | hdisj
      · change p i ∈ Finset.univ.filter (fun v => v = 0 ∨ Equiv.swap (0 : V) v ∈ P1)
        rw [← heq]; exact Finset.mem_image_of_mem p hi
      · exfalso
        have h1 := Finset.card_union_of_disjoint hdisj
        rw [Finset.card_image_of_injective _ p.injective] at h1
        have h2 : (S.image p ∪ S).card ≤ 12 := by simpa [V, Fintype.card_fin] using Finset.card_le_univ (S.image p ∪ S)
        have h1' : (S.image p ∪ S).card = S.card + S.card := h1
        omega
    exact pinv_twin_ge3_false hA2sym hA20 hP2 hne hdeck2 (by omega : 3 ≤ S.card) hSsw hSinv
  · push Not at htriv
    have hB7_trans : ∀ u ∈ B7, ∀ v ∈ B7, ∃ k : ℕ, (cycle7 ^ k) u = v := by
      intro u hu v hv
      have hu7 : u.val < 7 := (Finset.mem_filter.mp hu).2
      have hv7 : v.val < 7 := (Finset.mem_filter.mp hv).2
      refine ⟨(v.val + 7 - u.val) % 7, ?_⟩
      rw [hc7_pow_gen _ u hu7]
      exact Fin.ext (by dsimp only; omega)
    have hno_split : ∀ W : Finset V, W ⊆ B7 → 2 ≤ W.card → W.card < B7.card →
        ¬ (∀ u ∈ B7 \ W, (∀ w ∈ W, A2 u w = 1) ∨ (∀ w ∈ W, A2 u w = 0)) := by
      intro W hWB hW2 hWlt hall
      let bW : ℕ → ℕ := fun k => if h : k < 12 then if (⟨k, h⟩ : V) ∈ W then 1 else 0 else 0
      let mask : Fin 128 := ⟨bW 0 + 2 * bW 1 + 4 * bW 2 + 8 * bW 3 + 16 * bW 4 + 32 * bW 5 + 64 * bW 6, by
        have h0 : bW 0 ≤ 1 := by dsimp only [bW]; split_ifs <;> omega
        have h1 : bW 1 ≤ 1 := by dsimp only [bW]; split_ifs <;> omega
        have h2 : bW 2 ≤ 1 := by dsimp only [bW]; split_ifs <;> omega
        have h3 : bW 3 ≤ 1 := by dsimp only [bW]; split_ifs <;> omega
        have h4 : bW 4 ≤ 1 := by dsimp only [bW]; split_ifs <;> omega
        have h5 : bW 5 ≤ 1 := by dsimp only [bW]; split_ifs <;> omega
        have h6 : bW 6 ≤ 1 := by dsimp only [bW]; split_ifs <;> omega
        omega⟩
      have hinMask : ∀ i : Fin 7, inMask7 mask i = true ↔ (⟨i.val, by omega⟩ : V) ∈ W := by
        intro i
        have h0 : bW 0 ≤ 1 := by dsimp only [bW]; split_ifs <;> omega
        have h1 : bW 1 ≤ 1 := by dsimp only [bW]; split_ifs <;> omega
        have h2 : bW 2 ≤ 1 := by dsimp only [bW]; split_ifs <;> omega
        have h3 : bW 3 ≤ 1 := by dsimp only [bW]; split_ifs <;> omega
        have h4 : bW 4 ≤ 1 := by dsimp only [bW]; split_ifs <;> omega
        have h5 : bW 5 ≤ 1 := by dsimp only [bW]; split_ifs <;> omega
        have h6 : bW 6 ≤ 1 := by dsimp only [bW]; split_ifs <;> omega
        have hbit : (mask.val >>> i.val) % 2 = bW i.val := by
          rw [Nat.shiftRight_eq_div_pow]
          rcases i with ⟨i, hil⟩; dsimp only [mask]
          interval_cases i <;> omega
        simp only [inMask7, hbit, beq_iff_eq, bW, dif_pos (by omega : i.val < 12)]
        split_ifs <;> simp_all
      have hcnt : (List.finRange 7).countP (inMask7 mask) = W.card := by
        rw [List.countP_eq_length_filter]
        have h1 : ((List.finRange 7).filter (inMask7 mask)).length =
            (Finset.univ.filter fun i : Fin 7 => inMask7 mask i = true).card := by
          have : (Finset.univ.filter fun i : Fin 7 => inMask7 mask i = true).val =
              ((List.finRange 7).filter (inMask7 mask) : Multiset (Fin 7)) := by
            have huniv : (Finset.univ : Finset (Fin 7)).val = (List.finRange 7 : Multiset (Fin 7)) := by
              have : (Finset.univ : Finset (Fin 7)) = ⟨(List.finRange 7 : Multiset (Fin 7)), List.nodup_finRange 7⟩ := by
                ext i; exact ⟨fun _ => List.mem_finRange i, fun _ => Finset.mem_univ i⟩
              exact congr_arg Finset.val this
            simp only [Finset.filter_val, huniv, Multiset.filter_coe]
            congr 1; ext i; simp
          rw [Finset.card_def, this, Multiset.coe_card]
        rw [h1]
        refine Finset.card_bij (fun i _ => (⟨i.val, by omega⟩ : V)) ?_
          (fun a _ b _ h => Fin.ext (by simpa using congr_arg Fin.val h)) ?_
        · intro i hi; exact (hinMask i).mp (Finset.mem_filter.mp hi).2
        · intro w hw
          have hw7 : w.val < 7 := (Finset.mem_filter.mp (hWB hw)).2
          exact ⟨⟨w.val, hw7⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hinMask ⟨w.val, hw7⟩).mpr hw⟩, Fin.ext rfl⟩
      by_cases hW6 : W.card = 6
      · have hsd : (B7 \ W).card = 1 := by
          have := Finset.card_sdiff_add_card_inter B7 W
          rw [Finset.inter_eq_right.mpr hWB, hB7_card, hW6] at this; omega
        rcases Finset.card_eq_one.mp hsd with ⟨u, hu⟩
        have huMem : u ∈ B7 \ W := hu ▸ Finset.mem_singleton_self u
        have hu7 : u.val < 7 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp huMem).1).2
        have hW_er : W = B7.erase u := by
          ext z; simp only [Finset.mem_erase]
          constructor
          · intro hz; exact ⟨fun h => (Finset.mem_sdiff.mp huMem).2 (h ▸ hz), hWB hz⟩
          · rintro ⟨hzu, hzB⟩
            by_contra hzW
            have : z ∈ B7 \ W := Finset.mem_sdiff.mpr ⟨hzB, hzW⟩
            rw [hu, Finset.mem_singleton] at this; exact hzu this
        have hex_deg : ∃ w1 ∈ W, ∃ w2 ∈ W, A2 u w1 = 1 ∧ A2 u w2 = 0 := by
          rcases circ7_has_edge_and_nonedge bits htriv ⟨u.val, hu7⟩ with ⟨⟨j1, hj1ne, hj1T⟩, ⟨j2, hj2ne, hj2F⟩⟩
          let w1 : V := ⟨j1.val, by omega⟩
          let w2 : V := ⟨j2.val, by omega⟩
          have hw1W : w1 ∈ W := hW_er ▸ Finset.mem_erase.mpr
            ⟨fun h => hj1ne (Fin.ext (by simpa [w1] using congr_arg Fin.val h)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, j1.isLt⟩⟩
          have hw2W : w2 ∈ W := hW_er ▸ Finset.mem_erase.mpr
            ⟨fun h => hj2ne (Fin.ext (by simpa [w2] using congr_arg Fin.val h)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, j2.isLt⟩⟩
          refine ⟨w1, hw1W, w2, hw2W, (hA2_circ ⟨u.val, hu7⟩ j1).mpr hj1T, ?_⟩
          exact (zmod2_eq_zero_or_one _).resolve_right fun h => by
            have := (hA2_circ ⟨u.val, hu7⟩ j2).mp h; rw [hj2F] at this; exact Bool.noConfusion this
        rcases hex_deg with ⟨w1, hw1W, w2, hw2W, h1, h0⟩
        rcases hall u huMem with hall1 | hall0
        · rw [hall1 w2 hw2W] at h0; exact (by decide : (1 : ZMod 2) ≠ 0) h0
        · rw [hall0 w1 hw1W] at h1; exact (by decide : (0 : ZMod 2) ≠ 1) h1
      · apply circ7_no_homogeneous_split_mask bits htriv mask (by omega) (by omega)
        intro u huF
        have huW : (⟨u.val, by omega⟩ : V) ∉ W := fun h => by
          rw [(hinMask u).mpr h] at huF; exact Bool.noConfusion huF
        have huMem : (⟨u.val, by omega⟩ : V) ∈ B7 \ W :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩, huW⟩
        rcases hall _ huMem with hall1 | hall0
        · exact Or.inl fun w hwT => (hA2_circ u w).mp (hall1 _ ((hinMask w).mp hwT))
        · refine Or.inr fun w hwT => ?_
          cases hb : circ7Adj bits u w
          · rfl
          · have h1 := (hA2_circ u w).mpr hb
            rw [hall0 _ ((hinMask w).mp hwT)] at h1
            exact absurd h1 (by decide)
    have hno_homog_m1 : ∀ w ∈ B7,
        (∃ u1 ∈ B7.erase w, ∃ u2 ∈ B7.erase w, u1 ≠ u2 ∧ A2 u1 u2 = 1) ∧
        (∃ u1 ∈ B7.erase w, ∃ u2 ∈ B7.erase w, u1 ≠ u2 ∧ A2 u1 u2 = 0) := by
      intro w hw
      have hw7 : w.val < 7 := (Finset.mem_filter.mp hw).2
      rcases circ7_sub6_not_homogeneous bits htriv ⟨w.val, hw7⟩ with
        ⟨⟨u1, u2, h1, h2, h12, hT⟩, ⟨v1, v2, g1, g2, g12, hF⟩⟩
      refine ⟨⟨⟨u1.val, by omega⟩, Finset.mem_erase.mpr ⟨fun h => h1 (Fin.ext (by simpa using congr_arg Fin.val h)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, u1.isLt⟩⟩,
        ⟨u2.val, by omega⟩, Finset.mem_erase.mpr ⟨fun h => h2 (Fin.ext (by simpa using congr_arg Fin.val h)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, u2.isLt⟩⟩,
        fun h => h12 (Fin.ext (by simpa using congr_arg Fin.val h)), (hA2_circ u1 u2).mpr hT⟩,
        ⟨⟨v1.val, by omega⟩, Finset.mem_erase.mpr ⟨fun h => g1 (Fin.ext (by simpa using congr_arg Fin.val h)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, v1.isLt⟩⟩,
        ⟨v2.val, by omega⟩, Finset.mem_erase.mpr ⟨fun h => g2 (Fin.ext (by simpa using congr_arg Fin.val h)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, v2.isLt⟩⟩,
        fun h => g12 (Fin.ext (by simpa using congr_arg Fin.val h)), ?_⟩⟩
      exact (zmod2_eq_zero_or_one _).resolve_right fun h => by
        have := (hA2_circ v1 v2).mp h; rw [hF] at this; exact Bool.noConfusion this
    have hB7_inv : ∀ p ∈ P1, ∀ i ∈ B7, p i ∈ B7 := by
      intro p hp i hi
      rcases block_no_partial_overlap_of_cycle hA2sym hP2 (by omega) hπ hc7_fix hB7_trans hcross2
        hno_split hno_homog_m1 p hp with heq | hdisj
      · rw [← heq]; exact Finset.mem_image_of_mem p hi
      · exfalso
        have h1 := Finset.card_union_of_disjoint hdisj
        rw [Finset.card_image_of_injective _ p.injective, hB7_card] at h1
        have h2 : (B7.image p ∪ B7).card ≤ 12 := by simpa [V, Fintype.card_fin] using Finset.card_le_univ (B7.image p ∪ B7)
        omega
    exact odd_odd_direct_product_recon hA2sym hP2 (by rw [hB7_card]; exact ⟨3, rfl⟩)
      (by omega) (by omega) hB7_inv hcross2 hdeck2

/-! ### Complete Reduction of `q = 5 (5, 1^7)` → `q = 5 (5, 5, 1, 1)` (or Direct Reconstruction) -/

def mult2B5P : Perm12 := ⟨0, 2, 4, 1, 3, 5, 6, 7, 8, 9, 10, 11⟩
lemma isPerm_mult2B5P : isPerm12 mult2B5P = true := by decide

lemma exists_cycle55_of_disjoint_B5 {P : Subgroup (Equiv.Perm V)} (hc5 : cycle5 ∈ P)
    {p : Equiv.Perm V} (hp : p ∈ P)
    (hdisj : Disjoint ((Finset.univ.filter fun i : V => i.val < 5).image p)
                      (Finset.univ.filter fun i : V => i.val < 5)) :
    ∃ π : Equiv.Perm V, cycle55 ∈ grpConj P π := by
  let g2 : Equiv.Perm V := p * cycle5 * p⁻¹
  have hg2P : g2 ∈ P := P.mul_mem (P.mul_mem hp hc5) (P.inv_mem hp)
  have hg2_supp : g2.support = (Finset.univ.filter fun i : V => i.val < 5).image p := by
    rw [Equiv.Perm.support_conj, cycle5_support]
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Equiv.coe_toEmbedding]
  have hdj : cycle5.Disjoint g2 := by
    rw [Equiv.Perm.disjoint_iff_disjoint_support, cycle5_support, hg2_supp]
    exact hdisj.symm
  have hct : (cycle5 * g2).cycleType = cycle55.cycleType := by
    rw [hdj.cycleType_mul, cycle5_cycleType, (cycle5_isCycle.conj).cycleType,
        hg2_supp, Finset.card_image_of_injective _ p.injective, card_filter_lt_V 5 (by omega),
        cycle55_cycleType]
    rfl
  exact exists_conj_of_cycleType (P.mul_mem hc5 hg2P) hct

theorem reduce_5_to_55 {A : Mat} (hAsym : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    (hc5 : cycle5 ∈ P)
    {x y : Vec}
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v))) :
    (∃ π : Equiv.Perm V, cycle55 ∈ grpConj P π) ∨ mkOrb A P x y := by
  let B5 : Finset V := Finset.univ.filter (fun i : V => i.val < 5)
  have hB5_card : B5.card = 5 := card_filter_lt_V 5 (by omega)
  have h0B5 : (0 : V) ∈ B5 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
  have h5nB5 : (5 : V) ∉ B5 := by simp [B5]
  have hc5_fix : ∀ r ∉ B5, cycle5 r = r := by
    intro r hr
    have hge : 5 ≤ r.val := by simp [B5] at hr; exact hr
    rcases r with ⟨r, hr'⟩; dsimp only at hge
    interval_cases r <;> rfl
  have hc5_reach : ∀ b ∈ B5, ∃ k : ℕ, (cycle5 ^ k) 0 = b := by
    intro b hb
    exact ⟨b.val, cycle5_pow_zero b.val (Finset.mem_filter.mp hb).2⟩
  rcases zero_cross_switch_of_cycle hAsym hP hc5 h0B5 h5nB5 hc5_fix hc5_reach with ⟨s, hcross⟩
  let A2 : Mat := fun i j => A i j + s i + s j
  let x2 : Vec := fun i => x i + s i
  let y2 : Vec := fun i => y i + s i
  have hA2sym : ∀ i j, A2 i j = A2 j i := fun i j => by simp only [A2, hAsym i j]; ring
  have hA20 : ∀ i, A2 i i = 0 := fun i => by simp only [A2, hA0 i, zero_add, zmod2_add_self]
  have hP2 : ∀ p, p ∈ P ↔ ∀ i j k, mkT A2 (p i) (p j) (p k) = mkT A2 i j k := fun p => by
    simp only [A2, mkT_switch, hP p]
  have hdeck2 : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A2 P (mkFlip x2 v) (mkFlip y2 (σ v)) := by
    rcases hdeck with ⟨σ, hσ⟩
    exact ⟨σ, fun v => by rw [mkFlip_add, mkFlip_add, mkOrb_switch]; exact hσ v⟩
  have hcross2 : ∀ b ∈ B5, ∀ r ∉ B5, A2 b r = 0 := hcross
  have hc5_step : ∀ (r : ℕ) (hr : r < 5), cycle5P.app ⟨r, by omega⟩ = ⟨(r + 1) % 5, by omega⟩ := by
    intro r hr; interval_cases r <;> rfl
  have hc5_A2 : ∀ b1 ∈ B5, ∀ b2 ∈ B5, A2 (cycle5 b1) (cycle5 b2) = A2 b1 b2 := by
    intro b1 hb1 b2 hb2
    have hc5b1 : cycle5 b1 ∈ B5 := by
      have h1 : b1.val < 5 := (Finset.mem_filter.mp hb1).2
      rw [cycle5_apply, show b1 = ⟨b1.val, b1.isLt⟩ from rfl, hc5_step b1.val h1]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.mod_lt _ (by omega)⟩
    have hc5b2 : cycle5 b2 ∈ B5 := by
      have h2 : b2.val < 5 := (Finset.mem_filter.mp hb2).2
      rw [cycle5_apply, show b2 = ⟨b2.val, b2.isLt⟩ from rfl, hc5_step b2.val h2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.mod_lt _ (by omega)⟩
    have hT := (hP2 cycle5).mp hc5 5 b1 b2
    rw [hc5_fix 5 h5nB5] at hT
    simp only [mkT, hA2sym 5 _, hcross2 b1 hb1 5 h5nB5, hcross2 b2 hb2 5 h5nB5,
      hcross2 (cycle5 b1) hc5b1 5 h5nB5, hcross2 (cycle5 b2) hc5b2 5 h5nB5, zero_add] at hT
    exact hT
  have hc5_pow_gen : ∀ (k : ℕ) (i : V), i.val < 5 → (cycle5 ^ k) i = ⟨(i.val + k) % 5, by omega⟩ := by
    intro k; induction k with
    | zero => intro i hi; simp [Nat.mod_eq_of_lt hi]
    | succ k ih =>
      intro i hi
      rw [pow_succ', Equiv.Perm.mul_apply, ih i hi, cycle5_apply,
          hc5_step ((i.val + k) % 5) (Nat.mod_lt _ (by omega))]
      exact Fin.ext (by dsimp only; omega)
  have hc5_pow_A2 : ∀ k : ℕ, ∀ b1 ∈ B5, ∀ b2 ∈ B5, A2 ((cycle5 ^ k) b1) ((cycle5 ^ k) b2) = A2 b1 b2 := by
    intro k; induction k with
    | zero => intro _ _ _ _; rfl
    | succ k ih =>
      intro b1 hb1 b2 hb2
      have hk1 : (cycle5 ^ k) b1 ∈ B5 := by
        rw [hc5_pow_gen k b1 (Finset.mem_filter.mp hb1).2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.mod_lt _ (by omega)⟩
      have hk2 : (cycle5 ^ k) b2 ∈ B5 := by
        rw [hc5_pow_gen k b2 (Finset.mem_filter.mp hb2).2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.mod_lt _ (by omega)⟩
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hc5_A2 _ hk1 _ hk2, ih b1 hb1 b2 hb2]
  have hA2_dist : ∀ i j : Fin 5, i ≠ j →
      A2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ =
        if min ((j.val + 5 - i.val) % 5) ((i.val + 5 - j.val) % 5) = 1 then A2 0 1 else A2 0 2 := by
    intro i j hij
    let iv : V := ⟨i.val, by omega⟩
    let jv : V := ⟨j.val, by omega⟩
    have hivB : iv ∈ B5 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
    have hjvB : jv ∈ B5 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩
    have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    let d := min ((j.val + 5 - i.val) % 5) ((i.val + 5 - j.val) % 5)
    have hd12 : d = 1 ∨ d = 2 := by dsimp only [d]; omega
    have hAij_d : A2 iv jv = A2 0 ⟨d, by omega⟩ := by
      by_cases hle : (j.val + 5 - i.val) % 5 ≤ (i.val + 5 - j.val) % 5
      · have hd_eq : d = (j.val + 5 - i.val) % 5 := min_eq_left hle
        have h := hc5_pow_A2 (5 - i.val) iv hivB jv hjvB
        rw [hc5_pow_gen (5 - i.val) iv i.isLt, hc5_pow_gen (5 - i.val) jv j.isLt] at h
        have h0i : (⟨(iv.val + (5 - i.val)) % 5, by omega⟩ : V) = 0 := Fin.ext (by dsimp only [iv]; omega)
        have hdj : (⟨(jv.val + (5 - i.val)) % 5, by omega⟩ : V) = ⟨d, by omega⟩ :=
          Fin.ext (by dsimp only [jv]; omega)
        rw [h0i, hdj] at h; exact h.symm
      · have hd_eq : d = (i.val + 5 - j.val) % 5 := min_eq_right (le_of_not_ge hle)
        rw [hA2sym iv jv]
        have h := hc5_pow_A2 (5 - j.val) jv hjvB iv hivB
        rw [hc5_pow_gen (5 - j.val) jv j.isLt, hc5_pow_gen (5 - j.val) iv i.isLt] at h
        have h0j : (⟨(jv.val + (5 - j.val)) % 5, by omega⟩ : V) = 0 := Fin.ext (by dsimp only [jv]; omega)
        have hdi : (⟨(iv.val + (5 - j.val)) % 5, by omega⟩ : V) = ⟨d, by omega⟩ :=
          Fin.ext (by dsimp only [iv]; omega)
        rw [h0j, hdi] at h; exact h.symm
    rw [hAij_d]
    rcases hd12 with h1 | h2
    · simp only [d] at h1; rw [if_pos h1]; congr 1; exact Fin.ext h1
    · simp only [d] at h2; rw [if_neg (by omega)]; congr 1; exact Fin.ext h2
  by_cases hhom : A2 0 1 = A2 0 2
  · let S : Finset V := Finset.univ.filter fun v => v = 0 ∨ Equiv.swap (0 : V) v ∈ P
    have hB5_sub_S : B5 ⊆ S := by
      intro v hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases hv0 : v = 0
      · exact Or.inl hv0
      · right
        rw [hP2]
        have hswA2 : ∀ a b : V, A2 (Equiv.swap 0 v a) (Equiv.swap 0 v b) = A2 a b := by
          intro a b
          by_cases hab : a = b
          · subst hab; simp [hA20]
          · by_cases haB : a ∈ B5 <;> by_cases hbB : b ∈ B5
            · have hsaB : Equiv.swap 0 v a ∈ B5 := by
                by_cases h1 : a = 0
                · rw [h1, Equiv.swap_apply_left]; exact hv
                · by_cases h2 : a = v
                  · rw [h2, Equiv.swap_apply_right]; exact h0B5
                  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact haB
              have hsbB : Equiv.swap 0 v b ∈ B5 := by
                by_cases h1 : b = 0
                · rw [h1, Equiv.swap_apply_left]; exact hv
                · by_cases h2 : b = v
                  · rw [h2, Equiv.swap_apply_right]; exact h0B5
                  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hbB
              have hconst : ∀ p ∈ B5, ∀ q ∈ B5, p ≠ q → A2 p q = A2 0 1 := by
                intro p hp q hq hpq
                have := hA2_dist ⟨p.val, (Finset.mem_filter.mp hp).2⟩ ⟨q.val, (Finset.mem_filter.mp hq).2⟩
                  (fun h => hpq (Fin.ext (by simpa using congr_arg Fin.val h)))
                rw [hhom, ite_self, ← hhom] at this
                simpa [Fin.eta] using this
              rw [hconst _ hsaB _ hsbB (fun h => hab ((Equiv.swap 0 v).injective h)),
                  hconst a haB b hbB hab]
            · have hsaB : Equiv.swap 0 v a ∈ B5 := by
                by_cases h1 : a = 0
                · rw [h1, Equiv.swap_apply_left]; exact hv
                · by_cases h2 : a = v
                  · rw [h2, Equiv.swap_apply_right]; exact h0B5
                  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact haB
              have hsb : Equiv.swap 0 v b = b := Equiv.swap_apply_of_ne_of_ne
                (fun h => hbB (h ▸ h0B5)) (fun h => hbB (h ▸ hv))
              rw [hsb, hcross2 _ hsaB b hbB, hcross2 a haB b hbB]
            · have hsbB : Equiv.swap 0 v b ∈ B5 := by
                by_cases h1 : b = 0
                · rw [h1, Equiv.swap_apply_left]; exact hv
                · by_cases h2 : b = v
                  · rw [h2, Equiv.swap_apply_right]; exact h0B5
                  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hbB
              have hsa : Equiv.swap 0 v a = a := Equiv.swap_apply_of_ne_of_ne
                (fun h => haB (h ▸ h0B5)) (fun h => haB (h ▸ hv))
              rw [hsa, hA2sym a _, hA2sym a b, hcross2 _ hsbB a haB, hcross2 b hbB a haB]
            · have hsa : Equiv.swap 0 v a = a := Equiv.swap_apply_of_ne_of_ne
                (fun h => haB (h ▸ h0B5)) (fun h => haB (h ▸ hv))
              have hsb : Equiv.swap 0 v b = b := Equiv.swap_apply_of_ne_of_ne
                (fun h => hbB (h ▸ h0B5)) (fun h => hbB (h ▸ hv))
              rw [hsa, hsb]
        intro i j k; simp only [mkT, hswA2]
    rcases max_twin_class_props (P := P) with ⟨hSsw, hSdich⟩
    by_cases hSinv : ∀ p ∈ P, S.image p = S
    · right
      rw [← mkOrb_switch A P s x y]
      by_contra hne
      have hS3 : 3 ≤ S.card := by have := Finset.card_le_card hB5_sub_S; rw [hB5_card] at this; omega
      exact pinv_twin_ge3_false hA2sym hA20 hP2 hne hdeck2 hS3 hSsw
        (fun p hp i hi => by rw [← hSinv p hp]; exact Finset.mem_image_of_mem p hi)
    · push Not at hSinv
      rcases hSinv with ⟨p, hp, hpne⟩
      have hdisjS : Disjoint (S.image p) S := (hSdich p hp).resolve_left hpne
      have hdisjB : Disjoint (B5.image p) B5 :=
        hdisjS.mono (Finset.image_subset_image hB5_sub_S) hB5_sub_S
      exact Or.inl (exists_cycle55_of_disjoint_B5 hc5 hp hdisjB)
  · -- Non-homogeneous on B5: C_5 (dist 1 or dist 2)!
    have hc5_case : ∀ (A' : Mat) (P' : Subgroup (Equiv.Perm V)) (x' y' : Vec),
        (∀ i j, A' i j = A' j i) →
        (∀ p, p ∈ P' ↔ ∀ i j k, mkT A' (p i) (p j) (p k) = mkT A' i j k) →
        cycle5 ∈ P' →
        (∀ b ∈ B5, ∀ r ∉ B5, A' b r = 0) →
        (∀ i j : Fin 5, (A' ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ = 1) ↔ c5Adj i j = true) →
        (∃ σ : Equiv.Perm V, ∀ v, mkOrb A' P' (mkFlip x' v) (mkFlip y' (σ v))) →
        (∃ π : Equiv.Perm V, cycle55 ∈ grpConj P' π) ∨ mkOrb A' P' x' y' := by
      intro A' P' x' y' hAs' hP' hc5' hcr' hc5adj hdk'
      have hB5_trans : ∀ u ∈ B5, ∀ v ∈ B5, ∃ k : ℕ, (cycle5 ^ k) u = v := by
        intro u hu v hv
        have hu5 : u.val < 5 := (Finset.mem_filter.mp hu).2
        have hv5 : v.val < 5 := (Finset.mem_filter.mp hv).2
        refine ⟨(v.val + 5 - u.val) % 5, ?_⟩
        rw [hc5_pow_gen _ u hu5]; exact Fin.ext (by dsimp only; omega)
      have hno_split : ∀ W : Finset V, W ⊆ B5 → 2 ≤ W.card → W.card < B5.card →
          ¬ (∀ u ∈ B5 \ W, (∀ w ∈ W, A' u w = 1) ∨ (∀ w ∈ W, A' u w = 0)) := by
        intro W hWB hW2 hWlt hall
        let bW : ℕ → ℕ := fun k => if h : k < 12 then if (⟨k, h⟩ : V) ∈ W then 1 else 0 else 0
        let mask : Fin 32 := ⟨bW 0 + 2 * bW 1 + 4 * bW 2 + 8 * bW 3 + 16 * bW 4, by
          have h0 : bW 0 ≤ 1 := by dsimp only [bW]; split_ifs <;> omega
          have h1 : bW 1 ≤ 1 := by dsimp only [bW]; split_ifs <;> omega
          have h2 : bW 2 ≤ 1 := by dsimp only [bW]; split_ifs <;> omega
          have h3 : bW 3 ≤ 1 := by dsimp only [bW]; split_ifs <;> omega
          have h4 : bW 4 ≤ 1 := by dsimp only [bW]; split_ifs <;> omega
          omega⟩
        have hinMask : ∀ i : Fin 5, inMask5 mask i = true ↔ (⟨i.val, by omega⟩ : V) ∈ W := by
          intro i
          have h0 : bW 0 ≤ 1 := by dsimp only [bW]; split_ifs <;> omega
          have h1 : bW 1 ≤ 1 := by dsimp only [bW]; split_ifs <;> omega
          have h2 : bW 2 ≤ 1 := by dsimp only [bW]; split_ifs <;> omega
          have h3 : bW 3 ≤ 1 := by dsimp only [bW]; split_ifs <;> omega
          have h4 : bW 4 ≤ 1 := by dsimp only [bW]; split_ifs <;> omega
          have hbit : (mask.val >>> i.val) % 2 = bW i.val := by
            rw [Nat.shiftRight_eq_div_pow]
            rcases i with ⟨i, hil⟩; dsimp only [mask]
            interval_cases i <;> omega
          simp only [inMask5, hbit, beq_iff_eq, bW, dif_pos (by omega : i.val < 12)]
          split_ifs <;> simp_all
        have hcnt : (List.finRange 5).countP (inMask5 mask) = W.card := by
          rw [List.countP_eq_length_filter]
          have h1 : ((List.finRange 5).filter (inMask5 mask)).length =
              (Finset.univ.filter fun i : Fin 5 => inMask5 mask i = true).card := by
            have : (Finset.univ.filter fun i : Fin 5 => inMask5 mask i = true).val =
                ((List.finRange 5).filter (inMask5 mask) : Multiset (Fin 5)) := by
              have huniv : (Finset.univ : Finset (Fin 5)).val = (List.finRange 5 : Multiset (Fin 5)) := by
                have : (Finset.univ : Finset (Fin 5)) = ⟨(List.finRange 5 : Multiset (Fin 5)), List.nodup_finRange 5⟩ := by
                  ext i; exact ⟨fun _ => List.mem_finRange i, fun _ => Finset.mem_univ i⟩
                exact congr_arg Finset.val this
              simp only [Finset.filter_val, huniv, Multiset.filter_coe]
              congr 1; ext i; simp
            rw [Finset.card_def, this, Multiset.coe_card]
          rw [h1]
          refine Finset.card_bij (fun i _ => (⟨i.val, by omega⟩ : V)) ?_
            (fun a _ b _ h => Fin.ext (by simpa using congr_arg Fin.val h)) ?_
          · intro i hi; exact (hinMask i).mp (Finset.mem_filter.mp hi).2
          · intro w hw
            have hw5 : w.val < 5 := (Finset.mem_filter.mp (hWB hw)).2
            exact ⟨⟨w.val, hw5⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hinMask ⟨w.val, hw5⟩).mpr hw⟩, Fin.ext rfl⟩
        apply c5_no_homogeneous_split_mask mask (by omega) (by rw [hcnt]; omega)
        intro u huF
        have huW : (⟨u.val, by omega⟩ : V) ∉ W := fun h => by
          rw [(hinMask u).mpr h] at huF; exact Bool.noConfusion huF
        have huMem : (⟨u.val, by omega⟩ : V) ∈ B5 \ W :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩, huW⟩
        rcases hall _ huMem with hall1 | hall0
        · exact Or.inl fun w hwT => (hc5adj u w).mp (hall1 _ ((hinMask w).mp hwT))
        · refine Or.inr fun w hwT => ?_
          cases hb : c5Adj u w
          · rfl
          · have h1 := (hc5adj u w).mpr hb
            rw [hall0 _ ((hinMask w).mp hwT)] at h1
            exact absurd h1 (by decide)
      have hno_homog_m1 : ∀ w ∈ B5,
          (∃ u1 ∈ B5.erase w, ∃ u2 ∈ B5.erase w, u1 ≠ u2 ∧ A' u1 u2 = 1) ∧
          (∃ u1 ∈ B5.erase w, ∃ u2 ∈ B5.erase w, u1 ≠ u2 ∧ A' u1 u2 = 0) := by
        intro w hw
        have hw5 : w.val < 5 := (Finset.mem_filter.mp hw).2
        rcases c5_sub4_not_homogeneous ⟨w.val, hw5⟩ with
          ⟨⟨u1, u2, h1, h2, h12, hT⟩, ⟨v1, v2, g1, g2, g12, hF⟩⟩
        refine ⟨⟨⟨u1.val, by omega⟩, Finset.mem_erase.mpr ⟨fun h => h1 (Fin.ext (by simpa using congr_arg Fin.val h)),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, u1.isLt⟩⟩,
          ⟨u2.val, by omega⟩, Finset.mem_erase.mpr ⟨fun h => h2 (Fin.ext (by simpa using congr_arg Fin.val h)),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, u2.isLt⟩⟩,
          fun h => h12 (Fin.ext (by simpa using congr_arg Fin.val h)), (hc5adj u1 u2).mpr hT⟩,
          ⟨⟨v1.val, by omega⟩, Finset.mem_erase.mpr ⟨fun h => g1 (Fin.ext (by simpa using congr_arg Fin.val h)),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, v1.isLt⟩⟩,
          ⟨v2.val, by omega⟩, Finset.mem_erase.mpr ⟨fun h => g2 (Fin.ext (by simpa using congr_arg Fin.val h)),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, v2.isLt⟩⟩,
          fun h => g12 (Fin.ext (by simpa using congr_arg Fin.val h)), ?_⟩⟩
        exact (zmod2_eq_zero_or_one _).resolve_right fun h => by
          have := (hc5adj v1 v2).mp h; rw [hF] at this; exact Bool.noConfusion this
      by_cases hB5_inv : ∀ p ∈ P', B5.image p = B5
      · exact Or.inr (odd_odd_direct_product_recon hAs' hP' (by rw [hB5_card]; exact ⟨2, rfl⟩)
          (by omega) (by omega) (fun p hp i hi => by rw [← hB5_inv p hp]; exact Finset.mem_image_of_mem p hi)
          hcr' hdk')
      · push Not at hB5_inv
        rcases hB5_inv with ⟨p, hp, hpne⟩
        have hdisj := (block_no_partial_overlap_of_cycle hAs' hP' (by omega) hc5' hc5_fix hB5_trans
          hcr' hno_split hno_homog_m1 p hp).resolve_left hpne
        exact Or.inl (exists_cycle55_of_disjoint_B5 hc5' hp hdisj)
    rcases zmod2_eq_zero_or_one (A2 0 1) with h01 | h01
    · -- A2 0 1 = 0, A2 0 2 = 1 -> conjugate by mult2B5P so dist-2 becomes dist-1!
      have h02 : A2 0 2 = 1 := (zmod2_eq_zero_or_one _).resolve_left (fun h => hhom (h01.trans h.symm))
      let π2 : Equiv.Perm V := toPerm12 mult2B5P isPerm_mult2B5P
      have hπ2_c5 : cycle5 ∈ grpConj P π2 := by
        rw [mem_grpConj]
        have hcomm : π2 * cycle5 = cycle5 ^ 2 * π2 := by
          ext i
          simp only [Equiv.Perm.mul_apply, sq, cycle5_apply, π2, toPerm12_apply]
          rcases i with ⟨i, hi⟩; interval_cases i <;> rfl
        have hEq : π2 * cycle5 * π2⁻¹ = cycle5 ^ 2 := by
          rw [hcomm, mul_inv_cancel_right]
        rw [hEq]; exact P.pow_mem hc5 2
      have hπ2_B5 : ∀ i : V, π2 i ∈ B5 ↔ i ∈ B5 := fun i => by
        simp only [B5, Finset.mem_filter, Finset.mem_univ, true_and, π2, toPerm12_apply]
        rcases i with ⟨i, hi⟩; interval_cases i <;> simp [mult2B5P, Perm12.app]
      have hres := hc5_case (matConj A2 π2) (grpConj P π2) (vecConj x2 π2) (vecConj y2 π2)
        (fun i j => hA2sym (π2 i) (π2 j)) (grpConj_aut hP2 π2) hπ2_c5
        (fun b hb r hr => hcross2 (π2 b) ((hπ2_B5 b).mpr hb) (π2 r) (fun h => hr ((hπ2_B5 r).mp h)))
        (fun i j => by
          change (A2 (mult2B5P.app ⟨i.val, by omega⟩) (mult2B5P.app ⟨j.val, by omega⟩) = 1) ↔ c5Adj i j = true
          by_cases hij : i = j
          · subst hij; simp [hA20, c5Adj]
          · have hlt_i : (mult2B5P.app ⟨i.val, by omega⟩).val < 5 := by
              rcases i with ⟨i, hi⟩; interval_cases i <;> simp [mult2B5P, Perm12.app]
            have hlt_j : (mult2B5P.app ⟨j.val, by omega⟩).val < 5 := by
              rcases j with ⟨j, hj⟩; interval_cases j <;> simp [mult2B5P, Perm12.app]
            have hne' : (⟨(mult2B5P.app ⟨i.val, by omega⟩).val, hlt_i⟩ : Fin 5) ≠
                ⟨(mult2B5P.app ⟨j.val, by omega⟩).val, hlt_j⟩ := by
              rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
              interval_cases i <;> interval_cases j <;> first | exact absurd rfl hij | simp [mult2B5P, Perm12.app, Fin.ext_iff]
            have hd := hA2_dist ⟨(mult2B5P.app ⟨i.val, by omega⟩).val, hlt_i⟩
              ⟨(mult2B5P.app ⟨j.val, by omega⟩).val, hlt_j⟩ hne'
            rw [h01, h02] at hd
            have hd_eq : (A2 (mult2B5P.app ⟨i.val, by omega⟩) (mult2B5P.app ⟨j.val, by omega⟩) = 1) ↔
                min (((mult2B5P.app ⟨j.val, by omega⟩).val + 5 - (mult2B5P.app ⟨i.val, by omega⟩).val) % 5)
                    (((mult2B5P.app ⟨i.val, by omega⟩).val + 5 - (mult2B5P.app ⟨j.val, by omega⟩).val) % 5) ≠ 1 := by
              rw [hd]; split_ifs with h <;> simp [h]
            rw [hd_eq]
            rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
            interval_cases i <;> interval_cases j <;> first | exact absurd rfl hij | simp [mult2B5P, Perm12.app, c5Adj])
        (deck_conj hdeck2 π2)
      rcases hres with ⟨π', hπ'⟩ | horb
      · refine Or.inl ⟨π2 * π', mem_grpConj.mpr ?_⟩
        have h1 := mem_grpConj.mp (mem_grpConj.mp hπ')
        have hEq : (π2 * π') * cycle55 * (π2 * π')⁻¹ = π2 * (π' * cycle55 * π'⁻¹) * π2⁻¹ := by group
        rwa [hEq]
      · rw [mkOrb_conj, mkOrb_switch] at horb; exact Or.inr horb
    · -- A2 0 1 = 1, A2 0 2 = 0 -> directly c5Adj!
      have h02 : A2 0 2 = 0 := (zmod2_eq_zero_or_one _).resolve_right (fun h => hhom (h01.trans h.symm))
      have hres := hc5_case A2 P x2 y2 hA2sym hP2 hc5 hcross2
        (fun i j => by
          by_cases hij : i = j
          · subst hij; simp [hA20, c5Adj]
          · have hd := hA2_dist i j hij
            rw [h01, h02] at hd
            rw [hd]
            simp only [c5Adj, beq_iff_eq]
            split_ifs with h <;> simp [h])
        hdeck2
      rcases hres with h55 | horb
      · exact Or.inl h55
      · rw [mkOrb_switch] at horb; exact Or.inr horb




/-! ### Stage 4: Complete Proof of `q = 5 (5, 5, 1, 1)` and `H1_core` -/

lemma checkTwinPair_mem_P {A : Mat} (hAsym : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    {rows : Fin 12 → B12} (hrows : ∀ i j : V, (A i j = 1) ↔ (rows i).get j = true)
    {a b : V} (htw : checkTwinPair rows a b = true) :
    Equiv.swap a b ∈ P := by
  by_cases hab : a = b
  · rw [hab, Equiv.swap_self]; exact P.one_mem
  have hA_eq : ∀ i j : V, A i j = if (rows i).get j then 1 else 0 := fun i j => by
    rcases zmod2_eq_zero_or_one (A i j) with h0 | h1
    · cases hb : (rows i).get j
      · exact h0
      · exact absurd ((hrows i j).mpr hb) (by rw [h0]; decide)
    · rw [h1, (hrows i j).mp h1]; rfl
  let w0 : V := if a != 0 && b != 0 then 0 else if a != 1 && b != 1 then 1 else 2
  let c : ZMod 2 := if ((rows a).get w0 != (rows b).get w0) then 1 else 0
  have hdiff : ∀ w : V, w ≠ a → w ≠ b → A a w + A b w = c := by
    intro w hwa hwb
    have h1 := List.all_eq_true.mp htw w (List.mem_finRange w)
    have hne : (w == a || w == b) = false := by simp [hwa, hwb]
    rw [if_neg (by rw [hne]; decide)] at h1
    have hbeq := eq_of_beq h1
    rw [hA_eq a w, hA_eq b w, ← bool_xor_zmod2, hbeq]
  have hpair : ∀ x y : V, x ≠ a → x ≠ b → y ≠ a → y ≠ b →
      mkT A b x y = mkT A a x y := by
    intro x y hxa hxb hya hyb
    have hx := hdiff x hxa hxb
    have hy := hdiff y hya hyb
    have hsum : A b x + A b y = A a x + A a y := by
      calc A b x + A b y
          = (A a x + A b x) + (A a y + A b y) + (A a x + A a y) := by
            calc A b x + A b y = A b x + A b y + (A a x + A a x) + (A a y + A a y) := by
                  rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
              _ = (A a x + A b x) + (A a y + A b y) + (A a x + A a y) := by ring
        _ = (c + c) + (A a x + A a y) := by rw [hx, hy]
        _ = A a x + A a y := by rw [zmod2_add_self, zero_add]
    simp only [mkT, hsum]
  rw [hP]
  intro i j k
  by_cases hdup : i = j ∨ i = k ∨ j = k
  · rw [mkT_diag_zero hAsym hA0 _ _ _ hdup]
    apply mkT_diag_zero hAsym hA0
    rcases hdup with rfl | rfl | rfl <;> simp
  push Not at hdup
  rcases hdup with ⟨hij, hik, hjk⟩
  let s := Equiv.swap a b
  have hs_ne : ∀ w : V, w ≠ a → w ≠ b → s w = w := fun w h1 h2 => Equiv.swap_apply_of_ne_of_ne h1 h2
  have h_one : ∀ u v w : V, (u = a ∨ u = b) → v ≠ a → v ≠ b → w ≠ a → w ≠ b →
      mkT A (s u) (s v) (s w) = mkT A u v w := by
    intro u v w hu hv1 hv2 hw1 hw2
    rw [hs_ne v hv1 hv2, hs_ne w hw1 hw2]
    rcases hu with rfl | rfl
    · simp only [s, Equiv.swap_apply_left]; exact hpair v w hv1 hv2 hw1 hw2
    · simp only [s, Equiv.swap_apply_right]; exact (hpair v w hv1 hv2 hw1 hw2).symm
  have h_two : ∀ u v w : V, ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) → w ≠ a → w ≠ b →
      mkT A (s u) (s v) (s w) = mkT A u v w := by
    intro u v w huv hw1 hw2
    rw [hs_ne w hw1 hw2]
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_right]; exact mkT_symm_ab hAsym _ _ w
    · simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_right]; exact mkT_symm_ab hAsym _ _ w
  by_cases hi : i = a ∨ i = b <;> by_cases hj : j = a ∨ j = b <;> by_cases hk : k = a ∨ k = b
  · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;>
      first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk
  · push Not at hk
    have huv : (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by rcases hi with h1 | h1 <;> rcases hj with h2 | h2 <;> simp_all
    exact h_two i j k huv hk.1 hk.2
  · push Not at hj
    have huv : (i = a ∧ k = b) ∨ (i = b ∧ k = a) := by rcases hi with h1 | h1 <;> rcases hk with h2 | h2 <;> simp_all
    rw [mkT_symm_bc hAsym (s i) (s k) (s j), mkT_symm_bc hAsym i k j]
    exact h_two i k j huv hj.1 hj.2
  · push Not at hj hk
    exact h_one i j k hi hj.1 hj.2 hk.1 hk.2
  · push Not at hi
    have huv : (j = a ∧ k = b) ∨ (j = b ∧ k = a) := by rcases hj with h1 | h1 <;> rcases hk with h2 | h2 <;> simp_all
    rw [mkT_symm_ab hAsym (s j) (s i) (s k), mkT_symm_bc hAsym (s j) (s k) (s i),
        mkT_symm_ab hAsym j i k, mkT_symm_bc hAsym j k i]
    exact h_two j k i huv hi.1 hi.2
  · push Not at hi hk
    rw [mkT_symm_ab hAsym (s j) (s i) (s k), mkT_symm_ab hAsym j i k]
    exact h_one j i k hj hi.1 hi.2 hk.1 hk.2
  · push Not at hi hj
    rw [mkT_symm_bc hAsym (s i) (s k) (s j), mkT_symm_ab hAsym (s k) (s i) (s j),
        mkT_symm_bc hAsym i k j, mkT_symm_ab hAsym k i j]
    exact h_one k i j hk hi.1 hi.2 hj.1 hj.2
  · push Not at hi hj hk
    rw [hs_ne i hi.1 hi.2, hs_ne j hj.1 hj.2, hs_ne k hk.1 hk.2]

/-! ### Representation of `cycle55`-Invariant Zero-Row-10 Matrices by `Fin 2048` -/

lemma cycle55_apply_eq (i : V) : cycle55 i = cycle55PowApp 1 i := by
  simp only [cycle55, Equiv.Perm.mul_apply, cycle5_apply, cycle5b_apply]
  rcases i with ⟨i, hi⟩; interval_cases i <;> simp [cycle5P, cycle5bP, Perm12.app, cycle55PowApp]

lemma cycle55PowApp_add (k m : ℕ) (i : V) :
    cycle55PowApp m (cycle55PowApp k i) = cycle55PowApp (k + m) i := by
  by_cases h1 : i.val < 5
  · have hk : cycle55PowApp k i = ⟨(i.val + k) % 5, by omega⟩ := by
      simp only [cycle55PowApp, if_pos h1]
    rw [hk]; simp only [cycle55PowApp, if_pos h1]
    rw [if_pos (by omega)]
    exact Fin.ext (by dsimp only; omega)
  · by_cases h2 : i.val < 10
    · have hk : cycle55PowApp k i = ⟨5 + (i.val - 5 + k) % 5, by omega⟩ := by
        simp only [cycle55PowApp, if_neg h1, if_pos h2]
      rw [hk]; simp only [cycle55PowApp, if_neg h1, if_pos h2]
      rw [if_neg (by omega), if_pos (by omega)]
      exact Fin.ext (by dsimp only; omega)
    · have hk : cycle55PowApp k i = i := by
        simp only [cycle55PowApp, if_neg h1, if_neg h2]
      rw [hk]; simp only [cycle55PowApp, if_neg h1, if_neg h2]

lemma cycle55_pow_eq (k : ℕ) (i : V) : (cycle55 ^ k) i = cycle55PowApp k i := by
  induction k with
  | zero =>
    simp only [pow_zero, Equiv.Perm.one_apply, cycle55PowApp]
    split_ifs <;> first | rfl | exact Fin.ext (by dsimp only; omega)
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, cycle55_apply_eq, cycle55PowApp_add]

noncomputable def extractBits5511 (A : Mat) : Fin 2048 :=
  let b : V → V → ℕ := fun i j => if A i j = 1 then 1 else 0
  ⟨b 0 1 + 2 * b 0 2 + 4 * b 5 6 + 8 * b 5 7 +
   16 * b 0 5 + 32 * b 0 6 + 64 * b 0 7 + 128 * b 0 8 + 256 * b 0 9 +
   512 * b 11 0 + 1024 * b 11 5, by
    have hle : ∀ i j, b i j ≤ 1 := fun i j => by dsimp only [b]; split_ifs <;> omega
    have h0 := hle 0 1; have h1 := hle 0 2; have h2 := hle 5 6; have h3 := hle 5 7
    have h4 := hle 0 5; have h5 := hle 0 6; have h6 := hle 0 7; have h7 := hle 0 8
    have h8 := hle 0 9; have h9 := hle 11 0; have h10 := hle 11 5
    omega⟩

lemma mat_eq_adj5511 {A : Mat} (hAsym : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    (hc55 : cycle55 ∈ P) (hA10 : ∀ i, A 10 i = 0) :
    ∀ i j : V, (A i j = 1) ↔ adj5511 (extractBits5511 A).val i j = true := by
  have hc55_A : ∀ i j : V, A (cycle55 i) (cycle55 j) = A i j := by
    intro i j
    have hT := (hP cycle55).mp hc55 10 i j
    have h10 : cycle55 10 = 10 := by rw [cycle55_apply_eq]; rfl
    simp only [mkT, h10, hA10, zero_add] at hT
    exact hT
  have hc55_pow_A : ∀ k : ℕ, ∀ i j : V, A (cycle55PowApp k i) (cycle55PowApp k j) = A i j := by
    intro k
    have hpow : ∀ i j, A ((cycle55 ^ k) i) ((cycle55 ^ k) j) = A i j := by
      induction k with
      | zero => intro i j; rfl
      | succ k ih => intro i j; rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hc55_A, ih]
    intro i j; simpa [cycle55_pow_eq] using hpow i j
  let b : V → V → ℕ := fun i j => if A i j = 1 then 1 else 0
  have hble : ∀ i j, b i j ≤ 1 := fun i j => by dsimp only [b]; split_ifs <;> omega
  have h0 := hble 0 1; have h1 := hble 0 2; have h2 := hble 5 6; have h3 := hble 5 7
  have h4 := hble 0 5; have h5 := hble 0 6; have h6 := hble 0 7; have h7 := hble 0 8
  have h8 := hble 0 9; have h9 := hble 11 0; have h10 := hble 11 5
  have hbits_eq : (extractBits5511 A).val =
      b 0 1 + 2 * b 0 2 + 4 * b 5 6 + 8 * b 5 7 +
      16 * b 0 5 + 32 * b 0 6 + 64 * b 0 7 + 128 * b 0 8 + 256 * b 0 9 +
      512 * b 11 0 + 1024 * b 11 5 := rfl
  have hb_iff : ∀ u v : V, (A u v = 1) ↔ (b u v == 1) = true := fun u v => by
    dsimp only [b]; split_ifs with h <;> simp [h]
  -- Reduce every (i, j) to one of the 11 defining entries!
  have hA11_lo : ∀ j : V, j.val < 5 → A 11 j = A 11 0 := by
    intro j hj
    have h := hc55_pow_A (5 - j.val) 11 j
    have h11 : cycle55PowApp (5 - j.val) 11 = 11 := rfl
    have hj0 : cycle55PowApp (5 - j.val) j = 0 := by
      simp only [cycle55PowApp, if_pos hj]; exact Fin.ext (by dsimp only; omega)
    rw [h11, hj0] at h; exact h.symm
  have hA11_hi : ∀ j : V, 5 ≤ j.val → j.val < 10 → A 11 j = A 11 5 := by
    intro j hj1 hj2
    have h := hc55_pow_A (10 - j.val) 11 j
    have h11 : cycle55PowApp (10 - j.val) 11 = 11 := rfl
    have hj5 : cycle55PowApp (10 - j.val) j = 5 := by
      simp only [cycle55PowApp, if_neg (by omega : ¬ j.val < 5), if_pos hj2]
      exact Fin.ext (by dsimp only; omega)
    rw [h11, hj5] at h; exact h.symm
  have hA_lo : ∀ i j : V, i.val < 5 → j.val < 5 → i ≠ j →
      A i j = if min ((j.val + 5 - i.val) % 5) ((i.val + 5 - j.val) % 5) = 1 then A 0 1 else A 0 2 := by
    intro i j hi hj hij
    have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    let d := min ((j.val + 5 - i.val) % 5) ((i.val + 5 - j.val) % 5)
    have hd12 : d = 1 ∨ d = 2 := by dsimp only [d]; omega
    have hAij : A i j = A 0 ⟨d, by omega⟩ := by
      by_cases hle : (j.val + 5 - i.val) % 5 ≤ (i.val + 5 - j.val) % 5
      · have hd_eq : d = (j.val + 5 - i.val) % 5 := min_eq_left hle
        have h := hc55_pow_A (5 - i.val) i j
        have hi0 : cycle55PowApp (5 - i.val) i = 0 := by
          simp only [cycle55PowApp, if_pos hi]; exact Fin.ext (by dsimp only; omega)
        have hjd : cycle55PowApp (5 - i.val) j = ⟨d, by omega⟩ := by
          simp only [cycle55PowApp, if_pos hj]; exact Fin.ext (by dsimp only; omega)
        rw [hi0, hjd] at h; exact h.symm
      · have hd_eq : d = (i.val + 5 - j.val) % 5 := min_eq_right (le_of_not_ge hle)
        rw [hAsym i j]
        have h := hc55_pow_A (5 - j.val) j i
        have hj0 : cycle55PowApp (5 - j.val) j = 0 := by
          simp only [cycle55PowApp, if_pos hj]; exact Fin.ext (by dsimp only; omega)
        have hid : cycle55PowApp (5 - j.val) i = ⟨d, by omega⟩ := by
          simp only [cycle55PowApp, if_pos hi]; exact Fin.ext (by dsimp only; omega)
        rw [hj0, hid] at h; exact h.symm
    rw [hAij]
    rcases hd12 with hd1 | hd2
    · simp only [d] at hd1; rw [if_pos hd1]; congr 1; exact Fin.ext hd1
    · simp only [d] at hd2; rw [if_neg (by omega)]; congr 1; exact Fin.ext hd2
  have hA_hi : ∀ i j : V, 5 ≤ i.val → i.val < 10 → 5 ≤ j.val → j.val < 10 → i ≠ j →
      A i j = if min ((j.val + 5 - i.val) % 5) ((i.val + 5 - j.val) % 5) = 1 then A 5 6 else A 5 7 := by
    intro i j hi1 hi2 hj1 hj2 hij
    have hijv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    let d := min ((j.val + 5 - i.val) % 5) ((i.val + 5 - j.val) % 5)
    have hd12 : d = 1 ∨ d = 2 := by dsimp only [d]; omega
    have hAij : A i j = A 5 ⟨5 + d, by omega⟩ := by
      by_cases hle : (j.val + 5 - i.val) % 5 ≤ (i.val + 5 - j.val) % 5
      · have hd_eq : d = (j.val + 5 - i.val) % 5 := min_eq_left hle
        have h := hc55_pow_A (10 - i.val) i j
        have hi5 : cycle55PowApp (10 - i.val) i = 5 := by
          simp only [cycle55PowApp, if_neg (by omega : ¬ i.val < 5), if_pos hi2]
          exact Fin.ext (by dsimp only; omega)
        have hjd : cycle55PowApp (10 - i.val) j = ⟨5 + d, by omega⟩ := by
          simp only [cycle55PowApp, if_neg (by omega : ¬ j.val < 5), if_pos hj2]
          exact Fin.ext (by dsimp only; omega)
        rw [hi5, hjd] at h; exact h.symm
      · have hd_eq : d = (i.val + 5 - j.val) % 5 := min_eq_right (le_of_not_ge hle)
        rw [hAsym i j]
        have h := hc55_pow_A (10 - j.val) j i
        have hj5 : cycle55PowApp (10 - j.val) j = 5 := by
          simp only [cycle55PowApp, if_neg (by omega : ¬ j.val < 5), if_pos hj2]
          exact Fin.ext (by dsimp only; omega)
        have hid : cycle55PowApp (10 - j.val) i = ⟨5 + d, by omega⟩ := by
          simp only [cycle55PowApp, if_neg (by omega : ¬ i.val < 5), if_pos hi2]
          exact Fin.ext (by dsimp only; omega)
        rw [hj5, hid] at h; exact h.symm
    rw [hAij]
    rcases hd12 with hd1 | hd2
    · simp only [d] at hd1; rw [if_pos hd1]; congr 1; exact Fin.ext (by dsimp only; omega)
    · simp only [d] at hd2; rw [if_neg (by omega)]; congr 1; exact Fin.ext (by dsimp only; omega)
  have hA_cross : ∀ i j : V, i.val < 5 → 5 ≤ j.val → j.val < 10 →
      A i j = A 0 ⟨5 + (j.val - 5 + 5 - i.val) % 5, by omega⟩ := by
    intro i j hi hj1 hj2
    have h := hc55_pow_A (5 - i.val) i j
    have hi0 : cycle55PowApp (5 - i.val) i = 0 := by
      simp only [cycle55PowApp, if_pos hi]; exact Fin.ext (by dsimp only; omega)
    have hjd : cycle55PowApp (5 - i.val) j = ⟨5 + (j.val - 5 + 5 - i.val) % 5, by omega⟩ := by
      simp only [cycle55PowApp, if_neg (by omega : ¬ j.val < 5), if_pos hj2]
      exact Fin.ext (by dsimp only; omega)
    rw [hi0, hjd] at h; exact h.symm
  intro i j
  by_cases hi10 : i = 10
  · subst hi10; simp [hA10, adj5511]
  by_cases hj10 : j = 10
  · subst hj10; rw [hAsym]; simp [hA10, adj5511]
  by_cases hij : i = j
  · subst hij; simp [hA0, adj5511]
  have hi10' : (i.val == 10) = false := by simp; exact fun h => hi10 (Fin.ext h)
  have hj10' : (j.val == 10) = false := by simp; exact fun h => hj10 (Fin.ext h)
  have hij' : (i == j) = false := by simp [hij]
  have h10_false : (i.val == 10 || j.val == 10 || i == j) = false := by simp [hi10', hj10', hij']
  unfold adj5511
  rw [if_neg (by rw [h10_false]; decide)]
  by_cases hi11 : i = 11
  · subst hi11
    have hj10lt : j.val < 10 := by
      have := j.isLt; have : j.val ≠ 10 := fun h => hj10 (Fin.ext h)
      have : j.val ≠ 11 := fun h => hij (Fin.ext h.symm); omega
    rw [if_pos (by decide : ((11 : V).val == 11) = true)]
    by_cases hj5 : j.val < 5
    · rw [if_pos hj5, hA11_lo j hj5, hb_iff 11 0, hbits_eq]
      have hdiv : (b 0 1 + 2 * b 0 2 + 4 * b 5 6 + 8 * b 5 7 +
          16 * b 0 5 + 32 * b 0 6 + 64 * b 0 7 + 128 * b 0 8 + 256 * b 0 9 +
          512 * b 11 0 + 1024 * b 11 5) / 512 % 2 = b 11 0 := by omega
      rw [hdiv]
    · rw [if_neg hj5, hA11_hi j (by omega) hj10lt, hb_iff 11 5, hbits_eq]
      have hdiv : (b 0 1 + 2 * b 0 2 + 4 * b 5 6 + 8 * b 5 7 +
          16 * b 0 5 + 32 * b 0 6 + 64 * b 0 7 + 128 * b 0 8 + 256 * b 0 9 +
          512 * b 11 0 + 1024 * b 11 5) / 1024 % 2 = b 11 5 := by omega
      rw [hdiv]
  have hi11' : (i.val == 11) = false := by simp; exact fun h => hi11 (Fin.ext h)
  rw [if_neg (by rw [hi11']; decide)]
  by_cases hj11 : j = 11
  · subst hj11
    have hi10lt : i.val < 10 := by
      have := i.isLt; have : i.val ≠ 10 := fun h => hi10 (Fin.ext h)
      have : i.val ≠ 11 := fun h => hi11 (Fin.ext h); omega
    rw [if_pos (by decide : ((11 : V).val == 11) = true), hAsym i 11]
    by_cases hi5 : i.val < 5
    · rw [if_pos hi5, hA11_lo i hi5, hb_iff 11 0, hbits_eq]
      have hdiv : (b 0 1 + 2 * b 0 2 + 4 * b 5 6 + 8 * b 5 7 +
          16 * b 0 5 + 32 * b 0 6 + 64 * b 0 7 + 128 * b 0 8 + 256 * b 0 9 +
          512 * b 11 0 + 1024 * b 11 5) / 512 % 2 = b 11 0 := by omega
      rw [hdiv]
    · rw [if_neg hi5, hA11_hi i (by omega) hi10lt, hb_iff 11 5, hbits_eq]
      have hdiv : (b 0 1 + 2 * b 0 2 + 4 * b 5 6 + 8 * b 5 7 +
          16 * b 0 5 + 32 * b 0 6 + 64 * b 0 7 + 128 * b 0 8 + 256 * b 0 9 +
          512 * b 11 0 + 1024 * b 11 5) / 1024 % 2 = b 11 5 := by omega
      rw [hdiv]
  have hj11' : (j.val == 11) = false := by simp; exact fun h => hj11 (Fin.ext h)
  rw [if_neg (by rw [hj11']; decide)]
  have hi10lt : i.val < 10 := by
    have := i.isLt; have : i.val ≠ 10 := fun h => hi10 (Fin.ext h)
    have : i.val ≠ 11 := fun h => hi11 (Fin.ext h); omega
  have hj10lt : j.val < 10 := by
    have := j.isLt; have : j.val ≠ 10 := fun h => hj10 (Fin.ext h)
    have : j.val ≠ 11 := fun h => hj11 (Fin.ext h); omega
  have hcross_bit : ∀ (d : ℕ) (hd : d < 5),
      (A 0 ⟨5 + d, by omega⟩ = 1) ↔ ((extractBits5511 A).val / (16 * pow2_5 d) % 2 == 1) = true := by
    intro d hd
    rw [hbits_eq]
    interval_cases d
    · change (A 0 5 = 1) ↔ ((_ / 16) % 2 == 1) = true
      rw [hb_iff 0 5]; have hdiv : (b 0 1 + 2 * b 0 2 + 4 * b 5 6 + 8 * b 5 7 +
          16 * b 0 5 + 32 * b 0 6 + 64 * b 0 7 + 128 * b 0 8 + 256 * b 0 9 +
          512 * b 11 0 + 1024 * b 11 5) / 16 % 2 = b 0 5 := by omega
      rw [hdiv]
    · change (A 0 6 = 1) ↔ ((_ / 32) % 2 == 1) = true
      rw [hb_iff 0 6]; have hdiv : (b 0 1 + 2 * b 0 2 + 4 * b 5 6 + 8 * b 5 7 +
          16 * b 0 5 + 32 * b 0 6 + 64 * b 0 7 + 128 * b 0 8 + 256 * b 0 9 +
          512 * b 11 0 + 1024 * b 11 5) / 32 % 2 = b 0 6 := by omega
      rw [hdiv]
    · change (A 0 7 = 1) ↔ ((_ / 64) % 2 == 1) = true
      rw [hb_iff 0 7]; have hdiv : (b 0 1 + 2 * b 0 2 + 4 * b 5 6 + 8 * b 5 7 +
          16 * b 0 5 + 32 * b 0 6 + 64 * b 0 7 + 128 * b 0 8 + 256 * b 0 9 +
          512 * b 11 0 + 1024 * b 11 5) / 64 % 2 = b 0 7 := by omega
      rw [hdiv]
    · change (A 0 8 = 1) ↔ ((_ / 128) % 2 == 1) = true
      rw [hb_iff 0 8]; have hdiv : (b 0 1 + 2 * b 0 2 + 4 * b 5 6 + 8 * b 5 7 +
          16 * b 0 5 + 32 * b 0 6 + 64 * b 0 7 + 128 * b 0 8 + 256 * b 0 9 +
          512 * b 11 0 + 1024 * b 11 5) / 128 % 2 = b 0 8 := by omega
      rw [hdiv]
    · change (A 0 9 = 1) ↔ ((_ / 256) % 2 == 1) = true
      rw [hb_iff 0 9]; have hdiv : (b 0 1 + 2 * b 0 2 + 4 * b 5 6 + 8 * b 5 7 +
          16 * b 0 5 + 32 * b 0 6 + 64 * b 0 7 + 128 * b 0 8 + 256 * b 0 9 +
          512 * b 11 0 + 1024 * b 11 5) / 256 % 2 = b 0 9 := by omega
      rw [hdiv]
  by_cases hi5 : i.val < 5 <;> by_cases hj5 : j.val < 5
  · rw [if_pos (by simp [hi5, hj5]), hA_lo i j hi5 hj5 hij]
    dsimp only
    by_cases hd1 : min ((j.val + 5 - i.val) % 5) ((i.val + 5 - j.val) % 5) = 1
    · rw [if_pos hd1, if_pos (by simp [hd1]), hb_iff 0 1, hbits_eq]
      have hdiv : (b 0 1 + 2 * b 0 2 + 4 * b 5 6 + 8 * b 5 7 +
          16 * b 0 5 + 32 * b 0 6 + 64 * b 0 7 + 128 * b 0 8 + 256 * b 0 9 +
          512 * b 11 0 + 1024 * b 11 5) % 2 = b 0 1 := by omega
      rw [hdiv]
    · rw [if_neg hd1, if_neg (by simp [hd1]), hb_iff 0 2, hbits_eq]
      have hdiv : (b 0 1 + 2 * b 0 2 + 4 * b 5 6 + 8 * b 5 7 +
          16 * b 0 5 + 32 * b 0 6 + 64 * b 0 7 + 128 * b 0 8 + 256 * b 0 9 +
          512 * b 11 0 + 1024 * b 11 5) / 2 % 2 = b 0 2 := by omega
      rw [hdiv]
  · have hjge5 : 5 ≤ j.val := by omega
    rw [if_neg (by simp [hi5, hj5]), if_neg (by simp; omega), if_pos hi5]
    rw [hA_cross i j hi5 hjge5 hj10lt]
    exact hcross_bit _ (Nat.mod_lt _ (by omega))
  · have hige5 : 5 ≤ i.val := by omega
    rw [if_neg (by simp [hi5, hj5]), if_neg (by simp; omega), if_neg hi5]
    rw [hAsym i j, hA_cross j i hj5 hige5 hi10lt]
    exact hcross_bit _ (Nat.mod_lt _ (by omega))
  · have hige5 : 5 ≤ i.val := by omega
    have hjge5 : 5 ≤ j.val := by omega
    rw [if_neg (by simp [hi5, hj5]), if_pos (by simp [hige5, hjge5]), hA_hi i j hige5 hi10lt hjge5 hj10lt hij]
    dsimp only
    by_cases hd1 : min ((j.val + 5 - i.val) % 5) ((i.val + 5 - j.val) % 5) = 1
    · rw [if_pos hd1, if_pos (by simp [hd1]), hb_iff 5 6, hbits_eq]
      have hdiv : (b 0 1 + 2 * b 0 2 + 4 * b 5 6 + 8 * b 5 7 +
          16 * b 0 5 + 32 * b 0 6 + 64 * b 0 7 + 128 * b 0 8 + 256 * b 0 9 +
          512 * b 11 0 + 1024 * b 11 5) / 4 % 2 = b 5 6 := by omega
      rw [hdiv]
    · rw [if_neg hd1, if_neg (by simp [hd1]), hb_iff 5 7, hbits_eq]
      have hdiv : (b 0 1 + 2 * b 0 2 + 4 * b 5 6 + 8 * b 5 7 +
          16 * b 0 5 + 32 * b 0 6 + 64 * b 0 7 + 128 * b 0 8 + 256 * b 0 9 +
          512 * b 11 0 + 1024 * b 11 5) / 8 % 2 = b 5 7 := by omega
      rw [hdiv]

/-! ### Algebraic Solvers for the 3 Huge `(2, 10)` Reps (`15`, `496`, `16`) -/

lemma solve_2twin_15_496 {A : Mat} {rep : ℕ} (hrep : rep = 15 ∨ rep = 496)
    (hrows : ∀ i j : V, (A i j = 1) ↔ (rows5511 rep i).get j = true)
    (U : Finset V) (hUR : U ⊆ (Finset.univ.erase (10 : V)).erase 11) (hU5 : U.card = 5) :
    ∃ p : Equiv.Perm V, p 10 = 10 ∧ p 11 = 11 ∧
      (∀ i ∈ (Finset.univ.erase (10 : V)).erase 11,
       ∀ j ∈ (Finset.univ.erase (10 : V)).erase 11, A (p i) (p j) = A i j) ∧
      U.image p = ((Finset.univ.erase (10 : V)).erase 11) \ U := by
  let R : Finset V := (Finset.univ.erase (10 : V)).erase 11
  let B0 : Finset V := Finset.univ.filter fun i : V => i.val < 5
  let B1 : Finset V := Finset.univ.filter fun i : V => 5 ≤ i.val ∧ i.val < 10
  have hB0_card : B0.card = 5 := card_filter_lt_V 5 (by omega)
  have hB1_card : B1.card = 5 := card_filter_5_10
  have hR_eq : R = B0 ∪ B1 := by
    ext i; simp only [R, B0, B1, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter]
    rcases i with ⟨i, hi⟩; interval_cases i <;> simp
  have hdisjB : Disjoint B0 B1 := by
    rw [Finset.disjoint_left]; intro i h0 h1
    simp only [B0, B1, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1; omega
  let A0 := U ∩ B0; let A1 := U ∩ B1
  let C0 := (R \ U) ∩ B0; let C1 := (R \ U) ∩ B1
  have hU_part : U = A0 ∪ A1 := by
    ext i; simp only [A0, A1, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hi
      have hiR : i ∈ R := hUR hi
      rcases Finset.mem_union.mp (hR_eq ▸ hiR) with h0 | h1
      · exact Or.inl ⟨hi, h0⟩
      · exact Or.inr ⟨hi, h1⟩
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  have hB0_part : B0 = A0 ∪ C0 := by
    ext i; simp only [A0, C0, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · intro hi
      have hiR : i ∈ R := hR_eq ▸ Finset.mem_union_left B1 hi
      by_cases hiU : i ∈ U
      · exact Or.inl ⟨hiU, hi⟩
      · exact Or.inr ⟨⟨hiR, hiU⟩, hi⟩
    · rintro (⟨_, hi⟩ | ⟨_, hi⟩) <;> exact hi
  have hB1_part : B1 = A1 ∪ C1 := by
    ext i; simp only [A1, C1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · intro hi
      have hiR : i ∈ R := hR_eq ▸ Finset.mem_union_right B0 hi
      by_cases hiU : i ∈ U
      · exact Or.inl ⟨hiU, hi⟩
      · exact Or.inr ⟨⟨hiR, hiU⟩, hi⟩
    · rintro (⟨_, hi⟩ | ⟨_, hi⟩) <;> exact hi
  have hA0_A1_card : A0.card + A1.card = 5 := by
    rw [← Finset.card_union_of_disjoint (hdisjB.mono Finset.inter_subset_right
      Finset.inter_subset_right), ← hU_part, hU5]
  have hA0_C0_card : A0.card + C0.card = 5 := by
    have hd : Disjoint A0 C0 := Finset.disjoint_left.mpr fun i h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
    rw [← Finset.card_union_of_disjoint hd, ← hB0_part, hB0_card]
  have hA1_C1_card : A1.card + C1.card = 5 := by
    have hd : Disjoint A1 C1 := Finset.disjoint_left.mpr fun i h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
    rw [← Finset.card_union_of_disjoint hd, ← hB1_part, hB1_card]
  let e1 : A0 ≃ C1 := Finset.equivOfCardEq (by omega)
  let e2 : C0 ≃ A1 := Finset.equivOfCardEq (by omega)
  -- Define an involution p swapping A0 ↔ C1 and C0 ↔ A1 and fixing 10, 11!
  let f : V → V := fun i =>
    if h1 : i ∈ A0 then (e1 ⟨i, h1⟩).val
    else if h2 : i ∈ C1 then (e1.symm ⟨i, h2⟩).val
    else if h3 : i ∈ C0 then (e2 ⟨i, h3⟩).val
    else if h4 : i ∈ A1 then (e2.symm ⟨i, h4⟩).val
    else i
  have hf_inv : Function.Involutive f := by
    intro i
    dsimp only [f]
    by_cases h1 : i ∈ A0
    · have hm : (e1 ⟨i, h1⟩).val ∈ C1 := (e1 ⟨i, h1⟩).prop
      have hn1 : (e1 ⟨i, h1⟩).val ∉ A0 := fun h =>
        Finset.disjoint_left.mp hdisjB (Finset.mem_inter.mp h).2 (Finset.mem_inter.mp hm).2
      simp [h1, hn1, hm]
    · by_cases h2 : i ∈ C1
      · have hm : (e1.symm ⟨i, h2⟩).val ∈ A0 := (e1.symm ⟨i, h2⟩).prop
        simp [h1, h2, hm]
      · by_cases h3 : i ∈ C0
        · have hm : (e2 ⟨i, h3⟩).val ∈ A1 := (e2 ⟨i, h3⟩).prop
          have hn1 : (e2 ⟨i, h3⟩).val ∉ A0 := fun h =>
            Finset.disjoint_left.mp hdisjB (Finset.mem_inter.mp h).2 (Finset.mem_inter.mp hm).2
          have hn2 : (e2 ⟨i, h3⟩).val ∉ C1 := fun h =>
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).2 (Finset.mem_inter.mp hm).1
          have hn3 : (e2 ⟨i, h3⟩).val ∉ C0 := fun h =>
            Finset.disjoint_left.mp hdisjB (Finset.mem_inter.mp h).2 (Finset.mem_inter.mp hm).2
          simp [h1, h2, h3, hn1, hn2, hn3, hm]
        · by_cases h4 : i ∈ A1
          · have hm : (e2.symm ⟨i, h4⟩).val ∈ C0 := (e2.symm ⟨i, h4⟩).prop
            have hn1 : (e2.symm ⟨i, h4⟩).val ∉ A0 := fun h =>
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp hm).1).2 (Finset.mem_inter.mp h).1
            have hn2 : (e2.symm ⟨i, h4⟩).val ∉ C1 := fun h =>
              Finset.disjoint_left.mp hdisjB (Finset.mem_inter.mp hm).2 (Finset.mem_inter.mp h).2
            simp [h1, h2, h3, h4, hn1, hn2, hm]
          · simp [h1, h2, h3, h4]
  let p : Equiv.Perm V := hf_inv.toPerm f
  have hp10 : p 10 = 10 := by
    change f 10 = 10; dsimp only [f]
    have h10nR : (10 : V) ∉ R := by simp [R]
    have h1 : (10 : V) ∉ A0 := fun h => h10nR (hUR (Finset.mem_inter.mp h).1)
    have h2 : (10 : V) ∉ C1 := fun h => h10nR (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).1
    have h3 : (10 : V) ∉ C0 := fun h => h10nR (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).1
    have h4 : (10 : V) ∉ A1 := fun h => h10nR (hUR (Finset.mem_inter.mp h).1)
    simp [h1, h2, h3, h4]
  have hp11 : p 11 = 11 := by
    change f 11 = 11; dsimp only [f]
    have h11nR : (11 : V) ∉ R := by simp [R]
    have h1 : (11 : V) ∉ A0 := fun h => h11nR (hUR (Finset.mem_inter.mp h).1)
    have h2 : (11 : V) ∉ C1 := fun h => h11nR (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).1
    have h3 : (11 : V) ∉ C0 := fun h => h11nR (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).1
    have h4 : (11 : V) ∉ A1 := fun h => h11nR (hUR (Finset.mem_inter.mp h).1)
    simp [h1, h2, h3, h4]
  have hp_swapB : ∀ i ∈ R, (p i ∈ B0 ↔ i ∈ B1) ∧ (p i ∈ B1 ↔ i ∈ B0) := by
    intro i hiR
    have hsw : (i ∈ B0 → p i ∈ B1) ∧ (i ∈ B1 → p i ∈ B0) := by
      constructor
      · intro hi0
        rcases Finset.mem_union.mp (hB0_part ▸ hi0) with h1 | h3
        · change f i ∈ B1; dsimp only [f]; rw [dif_pos h1]; exact (Finset.mem_inter.mp (e1 ⟨i, h1⟩).prop).2
        · change f i ∈ B1; dsimp only [f]
          have hn1 : i ∉ A0 := fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h3).1).2 (Finset.mem_inter.mp h).1
          have hn2 : i ∉ C1 := fun h => Finset.disjoint_left.mp hdisjB hi0 (Finset.mem_inter.mp h).2
          rw [dif_neg hn1, dif_neg hn2, dif_pos h3]; exact (Finset.mem_inter.mp (e2 ⟨i, h3⟩).prop).2
      · intro hi1
        rcases Finset.mem_union.mp (hB1_part ▸ hi1) with h4 | h2
        · change f i ∈ B0; dsimp only [f]
          have hn1 : i ∉ A0 := fun h => Finset.disjoint_left.mp hdisjB (Finset.mem_inter.mp h).2 hi1
          have hn2 : i ∉ C1 := fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).2 (Finset.mem_inter.mp h4).1
          have hn3 : i ∉ C0 := fun h => Finset.disjoint_left.mp hdisjB (Finset.mem_inter.mp h).2 hi1
          rw [dif_neg hn1, dif_neg hn2, dif_neg hn3, dif_pos h4]; exact (Finset.mem_inter.mp (e2.symm ⟨i, h4⟩).prop).2
        · change f i ∈ B0; dsimp only [f]
          have hn1 : i ∉ A0 := fun h => Finset.disjoint_left.mp hdisjB (Finset.mem_inter.mp h).2 hi1
          rw [dif_neg hn1, dif_pos h2]; exact (Finset.mem_inter.mp (e1.symm ⟨i, h2⟩).prop).2
    rcases Finset.mem_union.mp (hR_eq ▸ hiR) with h0 | h1
    · have hp1 := hsw.1 h0
      have hnp0 : p i ∉ B0 := fun h => Finset.disjoint_left.mp hdisjB h hp1
      have hn1 : i ∉ B1 := fun h => Finset.disjoint_left.mp hdisjB h0 h
      exact ⟨by simp [hnp0, hn1], by simp [hp1, h0]⟩
    · have hp0 := hsw.2 h1
      have hnp1 : p i ∉ B1 := fun h => Finset.disjoint_left.mp hdisjB hp0 h
      have hn0 : i ∉ B0 := fun h => Finset.disjoint_left.mp hdisjB h h1
      exact ⟨by simp [hp0, h1], by simp [hnp1, hn0]⟩
  have hp_pres : ∀ i ∈ R, ∀ j ∈ R, A (p i) (p j) = A i j := by
    have h15_char : ∀ u v : V, u.val < 10 → v.val < 10 →
        (rows5511 15 u).get v = (u != v && ((u.val < 5 && v.val < 5) || (5 ≤ u.val && 5 ≤ v.val))) := by
      intro u v hu hv
      have hdec := adj5511_15_char u v hu hv
      simpa [rows5511_get] using hdec
    have h496_char : ∀ u v : V, u.val < 10 → v.val < 10 →
        (rows5511 496 u).get v = ((u.val < 5 && 5 ≤ v.val) || (5 ≤ u.val && v.val < 5)) := by
      intro u v hu hv
      have hdec := adj5511_496_char u v hu hv
      simpa [rows5511_get] using hdec
    intro i hi j hj
    have hi10 : i.val < 10 := by
      rcases Finset.mem_union.mp (hR_eq ▸ hi) with h | h <;>
        simp only [B0, B1, Finset.mem_filter, Finset.mem_univ, true_and] at h <;> omega
    have hj10 : j.val < 10 := by
      rcases Finset.mem_union.mp (hR_eq ▸ hj) with h | h <;>
        simp only [B0, B1, Finset.mem_filter, Finset.mem_univ, true_and] at h <;> omega
    have hpiR : p i ∈ R := by
      rw [hR_eq]
      rcases Finset.mem_union.mp (hR_eq ▸ hi) with h | h
      · exact Finset.mem_union_right B0 ((hp_swapB i hi).2.mpr h)
      · exact Finset.mem_union_left B1 ((hp_swapB i hi).1.mpr h)
    have hpjR : p j ∈ R := by
      rw [hR_eq]
      rcases Finset.mem_union.mp (hR_eq ▸ hj) with h | h
      · exact Finset.mem_union_right B0 ((hp_swapB j hj).2.mpr h)
      · exact Finset.mem_union_left B1 ((hp_swapB j hj).1.mpr h)
    have hpi10 : (p i).val < 10 := by
      rcases Finset.mem_union.mp (hR_eq ▸ hpiR) with h | h <;>
        simp only [B0, B1, Finset.mem_filter, Finset.mem_univ, true_and] at h <;> omega
    have hpj10 : (p j).val < 10 := by
      rcases Finset.mem_union.mp (hR_eq ▸ hpjR) with h | h <;>
        simp only [B0, B1, Finset.mem_filter, Finset.mem_univ, true_and] at h <;> omega
    have hiff : (A (p i) (p j) = 1) ↔ (A i j = 1) := by
      rw [hrows (p i) (p j), hrows i j]
      have hbi0 : (p i).val < 5 ↔ 5 ≤ i.val := by
        have := (hp_swapB i hi).1; simp only [B0, B1, Finset.mem_filter, Finset.mem_univ, true_and] at this; omega
      have hbj0 : (p j).val < 5 ↔ 5 ≤ j.val := by
        have := (hp_swapB j hj).1; simp only [B0, B1, Finset.mem_filter, Finset.mem_univ, true_and] at this; omega
      rcases hrep with rfl | rfl
      · rw [h15_char _ _ hpi10 hpj10, h15_char _ _ hi10 hj10]
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, p.injective.ne_iff]
        refine and_congr Iff.rfl ?_; omega
      · rw [h496_char _ _ hpi10 hpj10, h496_char _ _ hi10 hj10]
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        omega
    rcases zmod2_eq_zero_or_one (A i j) with h0 | h1
    · rw [h0]; exact (zmod2_eq_zero_or_one _).resolve_right fun h => by
        have := hiff.mp h; rw [h0] at this; exact (by decide : (0 : ZMod 2) ≠ 1) this
    · rw [h1, hiff.mpr h1]
  have himg : U.image p = R \ U := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, hiU, rfl⟩
      rcases Finset.mem_union.mp (hU_part ▸ hiU) with h1 | h4
      · change f i ∈ R \ U; dsimp only [f]; rw [dif_pos h1]; exact (Finset.mem_inter.mp (e1 ⟨i, h1⟩).prop).1
      · change f i ∈ R \ U; dsimp only [f]
        have hi1 : i ∈ B1 := (Finset.mem_inter.mp h4).2
        have hn1 : i ∉ A0 := fun h => Finset.disjoint_left.mp hdisjB (Finset.mem_inter.mp h).2 hi1
        have hn2 : i ∉ C1 := fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).2 hiU
        have hn3 : i ∉ C0 := fun h => Finset.disjoint_left.mp hdisjB (Finset.mem_inter.mp h).2 hi1
        rw [dif_neg hn1, dif_neg hn2, dif_neg hn3, dif_pos h4]; exact (Finset.mem_inter.mp (e2.symm ⟨i, h4⟩).prop).1
    · have hsd := Finset.card_sdiff_add_card_inter R U
      have hRcard : R.card = 10 := by
        rw [hR_eq, Finset.card_union_of_disjoint hdisjB, hB0_card, hB1_card]
      rw [Finset.inter_eq_right.mpr hUR, hRcard, hU5] at hsd
      rw [Finset.card_image_of_injective _ p.injective, hU5]; omega
  exact ⟨p, hp10, hp11, hp_pres, himg⟩

lemma solve_2twin_16 {A : Mat}
    (hrows : ∀ i j : V, (A i j = 1) ↔ (rows5511 16 i).get j = true)
    (U : Finset V) (hUR : U ⊆ (Finset.univ.erase (10 : V)).erase 11) (hU5 : U.card = 5) :
    ∃ p : Equiv.Perm V, p 10 = 10 ∧ p 11 = 11 ∧
      (∀ i ∈ (Finset.univ.erase (10 : V)).erase 11,
       ∀ j ∈ (Finset.univ.erase (10 : V)).erase 11, A (p i) (p j) = A i j) ∧
      U.image p = ((Finset.univ.erase (10 : V)).erase 11) \ U := by
  let R : Finset V := (Finset.univ.erase (10 : V)).erase 11
  let Full : Finset (Fin 5) := Finset.univ.filter fun k => (⟨k.val, by omega⟩ : V) ∈ U ∧ (⟨5 + k.val, by omega⟩ : V) ∈ U
  let Empty : Finset (Fin 5) := Finset.univ.filter fun k => (⟨k.val, by omega⟩ : V) ∉ U ∧ (⟨5 + k.val, by omega⟩ : V) ∉ U
  let Half : Finset (Fin 5) := Finset.univ.filter fun k =>
    ((⟨k.val, by omega⟩ : V) ∈ U ∧ (⟨5 + k.val, by omega⟩ : V) ∉ U) ∨
    ((⟨k.val, by omega⟩ : V) ∉ U ∧ (⟨5 + k.val, by omega⟩ : V) ∈ U)
  have hsum5 : Full.card + Empty.card + Half.card = 5 := by
    have hdisjFE : Disjoint Full Empty := Finset.disjoint_left.mpr fun k h1 h2 =>
      (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
    have hdisjFEH : Disjoint (Full ∪ Empty) Half := Finset.disjoint_left.mpr fun k h1 h2 => by
      rcases Finset.mem_union.mp h1 with hF | hE
      · have hF' := (Finset.mem_filter.mp hF).2
        have hH' := (Finset.mem_filter.mp h2).2; tauto
      · have hE' := (Finset.mem_filter.mp hE).2
        have hH' := (Finset.mem_filter.mp h2).2; tauto
    have hcov : (Full ∪ Empty) ∪ Half = Finset.univ := by
      ext k; simp only [Full, Empty, Half, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h1 : (⟨k.val, by omega⟩ : V) ∈ U <;> by_cases h2 : (⟨5 + k.val, by omega⟩ : V) ∈ U <;> tauto
    rw [← Finset.card_union_of_disjoint hdisjFE, ← Finset.card_union_of_disjoint hdisjFEH, hcov]
    simp
  have hU_count : 2 * Full.card + Half.card = 5 := by
    have h1 : U.card = ∑ k : Fin 5, ((if (⟨k.val, by omega⟩ : V) ∈ U then 1 else 0) +
                                     (if (⟨5 + k.val, by omega⟩ : V) ∈ U then 1 else 0)) := by
      rw [Finset.sum_add_distrib]
      have hlo : (∑ k : Fin 5, if (⟨k.val, by omega⟩ : V) ∈ U then 1 else 0) =
          (U.filter fun i : V => i.val < 5).card := by
        rw [← Finset.card_filter]
        refine Finset.card_bij (fun k _ => (⟨k.val, by omega⟩ : V))
          (fun k hk => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).2, k.isLt⟩)
          (fun a _ b _ h => Fin.ext (by simpa using congr_arg Fin.val h))
          (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).1⟩, Fin.ext rfl⟩)
      have hhi : (∑ k : Fin 5, if (⟨5 + k.val, by omega⟩ : V) ∈ U then 1 else 0) =
          (U.filter fun i : V => ¬ i.val < 5).card := by
        rw [← Finset.card_filter]
        refine Finset.card_bij (fun k _ => (⟨5 + k.val, by omega⟩ : V))
          (fun k hk => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).2, by dsimp only; omega⟩)
          (fun a _ b _ h => Fin.ext (by have := congr_arg Fin.val h; dsimp only at this; omega))
          (fun i hi => by
            have hiU : i ∈ U := (Finset.mem_filter.mp hi).1
            have hige : 5 ≤ i.val := by have := (Finset.mem_filter.mp hi).2; omega
            have hilt : i.val < 10 := by
              have hiR := hUR hiU
              simp only [R, Finset.mem_erase, Finset.mem_univ, and_true] at hiR
              have := i.isLt; have : i.val ≠ 10 := fun h => hiR.2 (Fin.ext h)
              have : i.val ≠ 11 := fun h => hiR.1 (Fin.ext h); omega
            exact ⟨⟨i.val - 5, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert hiU using 1; exact Fin.ext (by dsimp only; omega)⟩,
              Fin.ext (by dsimp only; omega)⟩)
      rw [hlo, hhi, Finset.card_filter_add_card_filter_not]
    have h2 : ∑ k : Fin 5, ((if (⟨k.val, by omega⟩ : V) ∈ U then 1 else 0) +
                            (if (⟨5 + k.val, by omega⟩ : V) ∈ U then 1 else 0)) =
        2 * Full.card + Half.card := by
      have hterm : ∀ k : Fin 5,
          (if (⟨k.val, by omega⟩ : V) ∈ U then 1 else 0) + (if (⟨5 + k.val, by omega⟩ : V) ∈ U then 1 else 0) =
          (if k ∈ Full then 2 else 0) + (if k ∈ Half then 1 else 0) := fun k => by
        simp only [Full, Half, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h1 : (⟨k.val, by omega⟩ : V) ∈ U <;> by_cases h2 : (⟨5 + k.val, by omega⟩ : V) ∈ U <;> simp [h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, smul_eq_mul]
      have hF : Finset.univ.filter (fun k : Fin 5 => k ∈ Full) = Full := by ext k; simp
      have hH : Finset.univ.filter (fun k : Fin 5 => k ∈ Half) = Half := by ext k; simp
      rw [hF, hH]; omega
    omega
  let e : Full ≃ Empty := Finset.equivOfCardEq (by omega)
  let swapK : Fin 5 → Fin 5 := fun k =>
    if hF : k ∈ Full then (e ⟨k, hF⟩).val
    else if hE : k ∈ Empty then (e.symm ⟨k, hE⟩).val
    else k
  have hswapK_inv : Function.Involutive swapK := fun k => by
    dsimp only [swapK]
    by_cases hF : k ∈ Full
    · have hE : (e ⟨k, hF⟩).val ∈ Empty := (e ⟨k, hF⟩).prop
      have hnF : (e ⟨k, hF⟩).val ∉ Full := fun h =>
        (Finset.mem_filter.mp hE).2.1 (Finset.mem_filter.mp h).2.1
      simp [hF, hnF, hE]
    · by_cases hE : k ∈ Empty
      · have hF' : (e.symm ⟨k, hE⟩).val ∈ Full := (e.symm ⟨k, hE⟩).prop
        simp [hF, hE, hF']
      · simp [hF, hE]
  let f : V → V := fun i =>
    if hi5 : i.val < 5 then
      let k : Fin 5 := ⟨i.val, hi5⟩
      if k ∈ Half then ⟨5 + k.val, by omega⟩ else ⟨(swapK k).val, by omega⟩
    else if hi10 : i.val < 10 then
      let k : Fin 5 := ⟨i.val - 5, by omega⟩
      if k ∈ Half then ⟨k.val, by omega⟩ else ⟨5 + (swapK k).val, by omega⟩
    else i
  have hswapK_notHalf : ∀ k : Fin 5, k ∉ Half → swapK k ∉ Half := fun k hk => by
    dsimp only [swapK]
    split_ifs with hF hE
    · intro hH; have hE' := (Finset.mem_filter.mp (e ⟨k, hF⟩).prop).2
      rcases (Finset.mem_filter.mp hH).2 with ⟨h, _⟩ | ⟨_, h⟩ <;> tauto
    · intro hH; have hF' := (Finset.mem_filter.mp (e.symm ⟨k, hE⟩).prop).2
      rcases (Finset.mem_filter.mp hH).2 with ⟨_, h⟩ | ⟨h, _⟩ <;> tauto
    · exact hk
  have hf_inv : Function.Involutive f := by
    intro i
    dsimp only [f]
    by_cases hi5 : i.val < 5
    · rw [dif_pos hi5]
      by_cases hH : (⟨i.val, hi5⟩ : Fin 5) ∈ Half
      · rw [if_pos hH, dif_neg (by dsimp only; omega), dif_pos (by dsimp only; omega)]
        have hkeq : (⟨(⟨5 + i.val, by omega⟩ : V).val - 5, by dsimp only; omega⟩ : Fin 5) = ⟨i.val, hi5⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [if_pos (by rwa [hkeq])]
        exact Fin.ext (by dsimp only; omega)
      · rw [if_neg hH, dif_pos (by dsimp only; exact (swapK ⟨i.val, hi5⟩).isLt)]
        have hnH := hswapK_notHalf ⟨i.val, hi5⟩ hH
        have hkeq : (⟨(⟨(swapK ⟨i.val, hi5⟩).val, by omega⟩ : V).val, by dsimp only; exact (swapK ⟨i.val, hi5⟩).isLt⟩ : Fin 5) = swapK ⟨i.val, hi5⟩ :=
          Fin.ext rfl
        rw [if_neg (by rwa [hkeq])]
        exact Fin.ext (by dsimp only; rw [hkeq, hswapK_inv])
    · by_cases hi10 : i.val < 10
      · rw [dif_neg hi5, dif_pos hi10]
        by_cases hH : (⟨i.val - 5, by omega⟩ : Fin 5) ∈ Half
        · rw [if_pos hH, dif_pos (by dsimp only; omega)]
          rw [if_pos hH]
          exact Fin.ext (by dsimp only; omega)
        · rw [if_neg hH, dif_neg (by dsimp only; omega), dif_pos (by dsimp only; omega)]
          have hnH := hswapK_notHalf ⟨i.val - 5, by omega⟩ hH
          have hkeq : (⟨(⟨5 + (swapK ⟨i.val - 5, by omega⟩).val, by omega⟩ : V).val - 5, by dsimp only; omega⟩ : Fin 5) = swapK ⟨i.val - 5, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [if_neg (by rwa [hkeq])]
          exact Fin.ext (by dsimp only; rw [hkeq, hswapK_inv]; dsimp only; omega)
      · rw [dif_neg hi5, dif_neg hi10, dif_neg hi5, dif_neg hi10]
  let p : Equiv.Perm V := hf_inv.toPerm f
  have hp10 : p 10 = 10 := by change f 10 = 10; dsimp only [f]; rw [dif_neg (by decide), dif_neg (by decide)]
  have hp11 : p 11 = 11 := by change f 11 = 11; dsimp only [f]; rw [dif_neg (by decide), dif_neg (by decide)]
  have h16_char : ∀ u v : V, u.val < 10 → v.val < 10 →
      (rows5511 16 u).get v = ((u.val < 5 && v.val == u.val + 5) || (5 ≤ u.val && u.val == v.val + 5)) := by
    intro u v hu hv
    simpa [rows5511_get] using adj5511_16_char u v hu hv
  have hp_mate : ∀ (i : V) (hi5 : i.val < 5),
      (p ⟨5 + i.val, by omega⟩).val = if (p i).val < 5 then 5 + (p i).val else (p i).val - 5 := by
    intro i hi5
    change (f ⟨5 + i.val, by omega⟩).val = if (f i).val < 5 then 5 + (f i).val else (f i).val - 5
    have hfi : f i = if (⟨i.val, hi5⟩ : Fin 5) ∈ Half then ⟨5 + i.val, by omega⟩
                     else ⟨(swapK ⟨i.val, hi5⟩).val, Nat.lt_trans (swapK ⟨i.val, hi5⟩).isLt (by omega)⟩ := by
      dsimp only [f]; rw [dif_pos hi5]
    have hfi5 : f ⟨5 + i.val, by omega⟩ =
        if (⟨i.val, hi5⟩ : Fin 5) ∈ Half then ⟨i.val, by omega⟩
        else ⟨5 + (swapK ⟨i.val, hi5⟩).val, by have := (swapK ⟨i.val, hi5⟩).isLt; omega⟩ := by
      dsimp only [f]; rw [dif_neg (by omega), dif_pos (by omega)]
      have hkeq : (⟨(⟨5 + i.val, by omega⟩ : V).val - 5, by dsimp only; omega⟩ : Fin 5) = ⟨i.val, hi5⟩ :=
        Fin.ext (by dsimp only; omega)
      by_cases hH : (⟨i.val, hi5⟩ : Fin 5) ∈ Half
      · rw [if_pos (by rwa [hkeq]), if_pos hH]; exact Fin.ext (by dsimp only; omega)
      · rw [if_neg (by rwa [hkeq]), if_neg hH]; exact Fin.ext (by dsimp only; rw [hkeq])
    rw [hfi, hfi5]
    by_cases hH : (⟨i.val, hi5⟩ : Fin 5) ∈ Half
    · rw [if_pos hH, if_pos hH, if_neg (by dsimp only; omega)]; dsimp only; omega
    · rw [if_neg hH, if_neg hH, if_pos (swapK ⟨i.val, hi5⟩).isLt]
  have hp_pres : ∀ i ∈ R, ∀ j ∈ R, A (p i) (p j) = A i j := by
    have hpair_iff : ∀ u v : V, u.val < 10 → v.val < 10 →
        (A u v = 1 ↔ (u.val < 5 ∧ v.val = u.val + 5) ∨ (5 ≤ u.val ∧ u.val = v.val + 5)) := by
      intro u v hu hv
      rw [hrows u v, h16_char u v hu hv]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    intro i hi j hj
    have hi10 : i.val < 10 := by
      simp only [R, Finset.mem_erase, Finset.mem_univ, and_true] at hi
      have := i.isLt; have : i.val ≠ 10 := fun h => hi.2 (Fin.ext h)
      have : i.val ≠ 11 := fun h => hi.1 (Fin.ext h); omega
    have hj10 : j.val < 10 := by
      simp only [R, Finset.mem_erase, Finset.mem_univ, and_true] at hj
      have := j.isLt; have : j.val ≠ 10 := fun h => hj.2 (Fin.ext h)
      have : j.val ≠ 11 := fun h => hj.1 (Fin.ext h); omega
    have hpi10 : (p i).val < 10 := by
      have h1 : p i ≠ 10 := fun h => by have := p.injective (h.trans hp10.symm); simp [R] at hi; exact hi.2 this
      have h2 : p i ≠ 11 := fun h => by have := p.injective (h.trans hp11.symm); simp [R] at hi; exact hi.1 this
      have := (p i).isLt; have : (p i).val ≠ 10 := fun h => h1 (Fin.ext h)
      have : (p i).val ≠ 11 := fun h => h2 (Fin.ext h); omega
    have hpj10 : (p j).val < 10 := by
      have h1 : p j ≠ 10 := fun h => by have := p.injective (h.trans hp10.symm); simp [R] at hj; exact hj.2 this
      have h2 : p j ≠ 11 := fun h => by have := p.injective (h.trans hp11.symm); simp [R] at hj; exact hj.1 this
      have := (p j).isLt; have : (p j).val ≠ 10 := fun h => h1 (Fin.ext h)
      have : (p j).val ≠ 11 := fun h => h2 (Fin.ext h); omega
    have hiff : A (p i) (p j) = 1 ↔ A i j = 1 := by
      rw [hpair_iff _ _ hpi10 hpj10, hpair_iff _ _ hi10 hj10]
      constructor
      · intro h
        -- Apply hp_mate on p i / p j (since p is involutive!)
        have hpinv : ∀ z, p (p z) = z := hf_inv
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hj_eq : p j = ⟨5 + (p i).val, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hmt := hp_mate (p i) h1
          rw [← hj_eq, hpinv, hpinv] at hmt
          by_cases hi5 : i.val < 5
          · rw [if_pos hi5] at hmt; exact Or.inl ⟨hi5, by omega⟩
          · rw [if_neg hi5] at hmt; exact Or.inr ⟨by omega, by omega⟩
        · have hi_eq : p i = ⟨5 + (p j).val, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hmt := hp_mate (p j) (by omega)
          rw [← hi_eq, hpinv, hpinv] at hmt
          by_cases hj5 : j.val < 5
          · rw [if_pos hj5] at hmt; exact Or.inr ⟨by omega, by omega⟩
          · rw [if_neg hj5] at hmt; exact Or.inl ⟨by omega, by omega⟩
      · intro h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hj_eq : j = ⟨5 + i.val, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hmt := hp_mate i h1
          rw [← hj_eq] at hmt
          split_ifs at hmt with hp5
          · exact Or.inl ⟨hp5, by omega⟩
          · exact Or.inr ⟨by omega, by omega⟩
        · have hi_eq : i = ⟨5 + j.val, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hmt := hp_mate j (by omega)
          rw [← hi_eq] at hmt
          split_ifs at hmt with hp5
          · exact Or.inr ⟨by omega, by omega⟩
          · exact Or.inl ⟨by omega, by omega⟩
    rcases zmod2_eq_zero_or_one (A i j) with h0 | h1
    · rw [h0]; exact (zmod2_eq_zero_or_one _).resolve_right fun h => by
        have := hiff.mp h; rw [h0] at this; exact (by decide : (0 : ZMod 2) ≠ 1) this
    · rw [h1, hiff.mpr h1]
  have himg : U.image p = R \ U := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, hiU, rfl⟩
      have hiR := hUR hiU
      have hi10 : i.val < 10 := by
        simp only [R, Finset.mem_erase, Finset.mem_univ, and_true] at hiR
        have := i.isLt; have : i.val ≠ 10 := fun h => hiR.2 (Fin.ext h)
        have : i.val ≠ 11 := fun h => hiR.1 (Fin.ext h); omega
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · simp only [R, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => by have := p.injective (h.trans hp11.symm); simp [R] at hiR; exact hiR.1 this,
               fun h => by have := p.injective (h.trans hp10.symm); simp [R] at hiR; exact hiR.2 this⟩
      · change f i ∉ U; dsimp only [f]
        by_cases hi5 : i.val < 5
        · rw [dif_pos hi5]
          by_cases hH : (⟨i.val, hi5⟩ : Fin 5) ∈ Half
          · rw [if_pos hH]
            rcases (Finset.mem_filter.mp hH).2 with ⟨_, hnot⟩ | ⟨hnot, _⟩
            · exact hnot
            · exact absurd hiU hnot
          · rw [if_neg hH]
            have hF : (⟨i.val, hi5⟩ : Fin 5) ∈ Full := by
              simp only [Full, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨hiU, ?_⟩
              by_contra hnot
              exact hH (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hiU, hnot⟩⟩)
            have hsw_eq : swapK ⟨i.val, hi5⟩ = (e ⟨⟨i.val, hi5⟩, hF⟩).val := by
              dsimp only [swapK]; rw [dif_pos hF]
            have hnotU := (Finset.mem_filter.mp (e ⟨⟨i.val, hi5⟩, hF⟩).prop).2.1
            have heqV : (⟨(swapK ⟨i.val, hi5⟩).val, Nat.lt_trans (swapK ⟨i.val, hi5⟩).isLt (by omega)⟩ : V) =
                ⟨(e ⟨⟨i.val, hi5⟩, hF⟩).val.val, Nat.lt_trans (e ⟨⟨i.val, hi5⟩, hF⟩).val.isLt (by omega)⟩ :=
              Fin.ext (by dsimp only; rw [hsw_eq])
            rwa [heqV]
        · rw [dif_neg hi5, dif_pos hi10]
          by_cases hH : (⟨i.val - 5, by omega⟩ : Fin 5) ∈ Half
          · rw [if_pos hH]
            have hi_eq : (⟨5 + (i.val - 5), by omega⟩ : V) = i := Fin.ext (by dsimp only; omega)
            rcases (Finset.mem_filter.mp hH).2 with ⟨_, hnot⟩ | ⟨hnot, _⟩
            · rw [hi_eq] at hnot; exact absurd hiU hnot
            · exact hnot
          · rw [if_neg hH]
            have hi_eq : (⟨5 + (i.val - 5), by omega⟩ : V) = i := Fin.ext (by dsimp only; omega)
            have hF : (⟨i.val - 5, by omega⟩ : Fin 5) ∈ Full := by
              simp only [Full, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨?_, hi_eq.symm ▸ hiU⟩
              by_contra hnot
              exact hH (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hnot, hi_eq.symm ▸ hiU⟩⟩)
            have hsw_eq : swapK ⟨i.val - 5, by omega⟩ = (e ⟨⟨i.val - 5, by omega⟩, hF⟩).val := by
              dsimp only [swapK]; rw [dif_pos hF]
            have hnotU := (Finset.mem_filter.mp (e ⟨⟨i.val - 5, by omega⟩, hF⟩).prop).2.2
            have heqV : (⟨5 + (swapK ⟨i.val - 5, by omega⟩).val, by have := (swapK ⟨i.val - 5, by omega⟩).isLt; omega⟩ : V) =
                ⟨5 + (e ⟨⟨i.val - 5, by omega⟩, hF⟩).val.val, by have := (e ⟨⟨i.val - 5, by omega⟩, hF⟩).val.isLt; omega⟩ :=
              Fin.ext (by dsimp only; rw [hsw_eq])
            rwa [heqV]
    · have hsd := Finset.card_sdiff_add_card_inter R U
      have hRcard : R.card = 10 := by
        have h1 : (Finset.univ.erase (10 : V) : Finset V).card = 11 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have h11in : (11 : V) ∈ (Finset.univ.erase (10 : V) : Finset V) :=
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩
        dsimp only [R]; rw [Finset.card_erase_of_mem h11in, h1]
      rw [Finset.inter_eq_right.mpr hUR, hRcard, hU5] at hsd
      rw [Finset.card_image_of_injective _ p.injective, hU5]; omega
  exact ⟨p, hp10, hp11, hp_pres, himg⟩

/-! ### Bridge for the 17 Finite-Witness `(2, 10)` Reps -/

lemma deck4Key10_eq_deck4DegMS {A : Mat} {rows : Fin 12 → B12}
    (hrows : ∀ i j : V, (A i j = 1) ↔ (rows i).get j = true)
    {U : Finset V} (hUR : U ⊆ (Finset.univ.erase (10 : V)).erase 11)
    {mask : ℕ} (hmask_lt : mask < 1024)
    (hmask : ∀ i : V, i.val < 10 → ((ofMask mask).get i = true ↔ i ∈ U)) :
    deck4Key10 rows mask =
      ((deck4DegMS A U).map fun dms => let h := (dms.map pow5).sum; h * h * h + 17 * h * h + 3 * h).sum := by
  let verts : List V := (List.finRange 10).filterMap fun i =>
    let fi : V := ⟨i.val, by omega⟩
    if (ofMask mask).get fi then some fi else none
  have hverts_nodup : verts.Nodup := by
    refine List.Nodup.filterMap ?_ (List.nodup_finRange 10)
    intro a b v ha hb
    dsimp only at ha hb
    split_ifs at ha hb <;> simp_all [Fin.ext_iff]
  have hverts_mem : ∀ v : V, v ∈ verts ↔ v ∈ U := by
    intro v
    simp only [verts, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with hget
      · injection hi with heq; subst heq; exact (hmask ⟨i.val, by omega⟩ i.isLt).mp hget
    · intro hvU
      have hvR := hUR hvU
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hvR
      have hv10 : v.val < 10 := by
        have := v.isLt; have : v.val ≠ 10 := fun h => hvR.2 (Fin.ext h)
        have : v.val ≠ 11 := fun h => hvR.1 (Fin.ext h); omega
      refine ⟨⟨v.val, hv10⟩, ?_⟩
      have hvget : (ofMask mask).get ⟨v.val, by omega⟩ = true := (hmask ⟨v.val, by omega⟩ hv10).mpr (by simpa using hvU)
      rw [if_pos hvget]
  have hverts_val : (verts : Multiset V) = U.val := by
    have hfeq : (⟨(verts : Multiset V), hverts_nodup⟩ : Finset V) = U := by
      ext v; exact hverts_mem v
    exact congr_arg Finset.val hfeq
  have hfold_add : ∀ {α : Type} (l : List α) (f : α → ℕ) (init : ℕ),
      l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
    intro α l f; induction l with
    | nil => intro a; simp
    | cons x xs ih => intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  have hdeg4 : ∀ v ∈ verts, deg4Hash10 rows (verts.filter fun u => u != v) =
      ((indDegMS A (U.erase v)).map pow5).sum := by
    intro v hv
    let sub := verts.filter fun u => u != v
    have hsub_nodup : sub.Nodup := hverts_nodup.filter _
    have hsub_mem : ∀ u : V, u ∈ sub ↔ u ∈ U.erase v := fun u => by
      simp only [sub, List.mem_filter, bne_iff_ne, hverts_mem, Finset.mem_erase, and_comm]
    have hsub_val : (sub : Multiset V) = (U.erase v).val := by
      have hfeq : (⟨(sub : Multiset V), hsub_nodup⟩ : Finset V) = U.erase v := by
        ext u; exact hsub_mem u
      exact congr_arg Finset.val hfeq
    dsimp only [deg4Hash10]
    rw [hfold_add, zero_add]
    have hcnt : ∀ u ∈ sub, (sub.countP fun w => w != u && (rows u).get w) =
        ((U.erase v).filter fun w => w ≠ u ∧ A u w = 1).card := by
      intro u _
      rw [List.countP_eq_length_filter]
      have hf_nodup : (sub.filter fun w => w != u && (rows u).get w).Nodup := hsub_nodup.filter _
      have hfeq : (⟨((sub.filter fun w => w != u && (rows u).get w) : Multiset V), hf_nodup⟩ : Finset V) =
          (U.erase v).filter fun w => w ≠ u ∧ A u w = 1 := by
        ext w
        change w ∈ (sub.filter fun w => w != u && (rows u).get w) ↔ _
        simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne, Finset.mem_filter, hsub_mem, hrows]
      have hc := congr_arg Finset.card hfeq
      simpa [Finset.card_def] using hc
    have hmap : sub.map (fun u => pow5 (sub.countP fun w => w != u && (rows u).get w)) =
        sub.map (fun u => pow5 ((U.erase v).filter fun w => w ≠ u ∧ A u w = 1).card) :=
      List.map_congr_left fun u hu => congr_arg pow5 (hcnt u hu)
    rw [hmap]
    simp only [indDegMS, Multiset.map_map, Function.comp_def]
    change ((sub : Multiset V).map _).sum = ((U.erase v).val.map _).sum
    rw [hsub_val]
  change verts.foldl (fun acc v =>
    let sub := verts.filter fun u => u != v
    let h := deg4Hash10 rows sub
    acc + (h * h * h + 17 * h * h + 3 * h)) 0 = _
  rw [hfold_add, zero_add]
  have hmap : verts.map (fun v => let h := deg4Hash10 rows (verts.filter fun u => u != v); h * h * h + 17 * h * h + 3 * h) =
      verts.map (fun v => let h := ((indDegMS A (U.erase v)).map pow5).sum; h * h * h + 17 * h * h + 3 * h) :=
    List.map_congr_left fun v hv => by simp only [hdeg4 v hv]
  rw [hmap]
  change ((verts : Multiset V).map _).sum = _
  rw [hverts_val]; simp only [deck4DegMS, Multiset.map_map]; rfl

lemma solve_2twin_wit {A : Mat} {rows : Fin 12 → B12} {wits : List Perm12}
    (hrows : ∀ i j : V, (A i j = 1) ↔ (rows i).get j = true)
    (hchk : check2TwinRep rows wits = true)
    (U : Finset V) (hUR : U ⊆ (Finset.univ.erase (10 : V)).erase 11) (hU5 : U.card = 5)
    (hno_aut : ∀ p : Equiv.Perm V, p 10 = 10 → p 11 = 11 →
      (∀ i ∈ (Finset.univ.erase (10 : V)).erase 11,
       ∀ j ∈ (Finset.univ.erase (10 : V)).erase 11, A (p i) (p j) = A i j) →
      U.image p ≠ ((Finset.univ.erase (10 : V)).erase 11) \ U)
    (hdeck4 : deck4DegMS A U = deck4DegMS A (((Finset.univ.erase (10 : V)).erase 11) \ U)) :
    False := by
  let R : Finset V := (Finset.univ.erase (10 : V)).erase 11
  simp only [check2TwinRep, Bool.and_eq_true] at hchk
  rcases hchk with ⟨hwits_aut, hmasks_ok⟩
  have hmkMask : ∀ S : Finset V, S ⊆ R →
      ∃ m : ℕ, m < 1024 ∧ ∀ i : V, i.val < 10 → ((ofMask m).get i = true ↔ i ∈ S) := by
    intro S hSR
    let b : ℕ → ℕ := fun k => if h : k < 12 then if (⟨k, h⟩ : V) ∈ S then 1 else 0 else 0
    have hble : ∀ k, b k ≤ 1 := fun k => by dsimp only [b]; split_ifs <;> omega
    let m : ℕ := b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 +
                 32 * b 5 + 64 * b 6 + 128 * b 7 + 256 * b 8 + 512 * b 9
    have h0 := hble 0; have h1 := hble 1; have h2 := hble 2; have h3 := hble 3; have h4 := hble 4
    have h5 := hble 5; have h6 := hble 6; have h7 := hble 7; have h8 := hble 8; have h9 := hble 9
    refine ⟨m, by dsimp only [m]; omega, fun i hi10 => ?_⟩
    rw [ofMask_get_lt]
    have hbit : (m / 2 ^ i.val) % 2 = b i.val := by
      rcases i with ⟨i, hil⟩; dsimp only at hi10 ⊢
      interval_cases i <;> (dsimp only [m]; omega)
    rw [hbit]; simp only [b, dif_pos i.isLt, Fin.eta]
    split_ifs with h <;> simp [h]
  rcases hmkMask U hUR with ⟨mU, hmU_lt, hmU⟩
  have hmRU : ∀ i : V, i.val < 10 → ((ofMask (1023 - mU)).get i = true ↔ i ∈ R \ U) := by
    intro i hi10
    have hiR : i ∈ R := by
      simp only [R, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => by have := congr_arg Fin.val h; dsimp at this; omega,
             fun h => by have := congr_arg Fin.val h; dsimp at this; omega⟩
    have hcomp : (ofMask (1023 - mU)).get i = !(ofMask mU).get i := by
      rw [ofMask_get_lt, ofMask_get_lt]
      rcases i with ⟨i, hil⟩; dsimp only at hi10 ⊢
      interval_cases i <;> (cases h : (mU / _ % 2 == 1) <;> simp at h ⊢ <;> omega)
    rw [hcomp, Bool.not_eq_true', Finset.mem_sdiff]
    simp only [hiR, true_and]
    constructor
    · intro hf hU; rw [(hmU i hi10).mpr hU] at hf; exact Bool.noConfusion hf
    · intro hnU; cases hb : (ofMask mU).get i
      · rfl
      · exact absurd ((hmU i hi10).mp hb) hnU
  have hmem_masks5 : ∀ S : Finset V, S ⊆ R → S.card = 5 →
      ∀ m < 512, (∀ i : V, i.val < 10 → ((ofMask m).get i = true ↔ i ∈ S)) → m ∈ masks5Half := by
    intro S hSR hS5 m hm512 hmS
    have hpop : popB12 (ofMask m) = 5 := by
      rw [popB12_eq_card]
      have hfeq : (Finset.univ.filter fun i : V => (ofMask m).get i = true) = S := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi10 : i.val < 10
        · exact hmS i hi10
        · have hf : (ofMask m).get i = false := by
            rw [ofMask_get_lt]; rcases i with ⟨i, hil⟩; dsimp only at hi10 ⊢
            interval_cases i <;> first | omega | (simp; omega)
          have hnS : i ∉ S := fun h => by
            have hiR := hSR h; simp only [R, Finset.mem_erase, Finset.mem_univ, and_true] at hiR
            have : i.val ≠ 10 := fun h' => hiR.2 (Fin.ext h')
            have : i.val ≠ 11 := fun h' => hiR.1 (Fin.ext h'); omega
          simp [hf, hnS]
      rw [hfeq, hS5]
    exact masks5Half_complete m hm512 hpop
  have hkill_pair : ∀ (S1 S2 : Finset V) (m : ℕ),
      S1 ⊆ R → S2 = R \ S1 → S1.card = 5 → m < 512 →
      (∀ i : V, i.val < 10 → ((ofMask m).get i = true ↔ i ∈ S1)) →
      (∀ i : V, i.val < 10 → ((ofMask (1023 - m)).get i = true ↔ i ∈ S2)) →
      deck4DegMS A S1 = deck4DegMS A S2 →
      ∃ p : Equiv.Perm V, p 10 = 10 ∧ p 11 = 11 ∧
        (∀ i ∈ R, ∀ j ∈ R, A (p i) (p j) = A i j) ∧ S1.image p = S2 := by
    intro S1 S2 m hS1R hS2 hS15 hm512 hm1 hm2 hdk
    have hm_in : m ∈ masks5Half := hmem_masks5 S1 hS1R hS15 m hm512 hm1
    have hchk_m := List.all_eq_true.mp hmasks_ok m hm_in
    simp only [Bool.or_eq_true, bne_iff_ne] at hchk_m
    rcases hchk_m with hne_key | hex_wit
    · exfalso
      have heq_key : deck4Key10 rows m = deck4Key10 rows (1023 - m) := by
        rw [deck4Key10_eq_deck4DegMS hrows hS1R (by omega) hm1,
            deck4Key10_eq_deck4DegMS hrows (hS2 ▸ Finset.sdiff_subset) (by omega) hm2, hdk]
      exact hne_key heq_key
    · rcases List.any_eq_true.mp hex_wit with ⟨p, hp_mem, hp_img⟩
      have hp_aut := List.all_eq_true.mp hwits_aut p hp_mem
      simp only [isAut10, Bool.and_eq_true, beq_iff_eq] at hp_aut
      rcases hp_aut with ⟨⟨⟨hp_perm, hp10⟩, hp11⟩, hp_adj⟩
      let q : Equiv.Perm V := toPerm12 p hp_perm
      have hq10 : q 10 = 10 := hp10
      have hq11 : q 11 = 11 := hp11
      have hq_pres : ∀ i ∈ R, ∀ j ∈ R, A (q i) (q j) = A i j := by
        intro i hi j hj
        have hi10 : i.val < 10 := by
          simp only [R, Finset.mem_erase, Finset.mem_univ, and_true] at hi
          have := i.isLt; have : i.val ≠ 10 := fun h => hi.2 (Fin.ext h)
          have : i.val ≠ 11 := fun h => hi.1 (Fin.ext h); omega
        have hj10 : j.val < 10 := by
          simp only [R, Finset.mem_erase, Finset.mem_univ, and_true] at hj
          have := j.isLt; have : j.val ≠ 10 := fun h => hj.2 (Fin.ext h)
          have : j.val ≠ 11 := fun h => hj.1 (Fin.ext h); omega
        have h1 := List.all_eq_true.mp hp_adj ⟨i.val, hi10⟩ (List.mem_finRange _)
        have h2 := List.all_eq_true.mp h1 ⟨j.val, hj10⟩ (List.mem_finRange _)
        have hbeq := eq_of_beq h2
        have hiff : A (q i) (q j) = 1 ↔ A i j = 1 := by
          rw [hrows (q i) (q j), hrows i j, toPerm12_apply, toPerm12_apply]
          simpa using congr_arg (· = true) hbeq
        rcases zmod2_eq_zero_or_one (A i j) with h0 | h1
        · rw [h0]; exact (zmod2_eq_zero_or_one _).resolve_right fun h => by
            have := hiff.mp h; rw [h0] at this; exact (by decide : (0 : ZMod 2) ≠ 1) this
        · rw [h1, hiff.mpr h1]
      have hq_img : S1.image q = S2 := by
        have himg_eq : imgMask10 p m = 1023 - m := eq_of_beq hp_img
        -- Prove ∀ i ∈ S1, q i ∈ S2 using imgMask10 = ∑_{i ∈ S1} 2^(p i)!
        have hbit_img : ∀ k : V, k.val < 10 →
            ((imgMask10 p m / 2 ^ k.val) % 2 == 1) = (ofMask m).get (q⁻¹ k) := by
          intro k hk10
          have hqR : ∀ i : V, i.val < 10 → (q i).val < 10 := fun i hi10 => by
            have h1 : q i ≠ 10 := fun h => by
              have := q.injective (h.trans hq10.symm); have := congr_arg Fin.val this; dsimp at this; omega
            have h2 : q i ≠ 11 := fun h => by
              have := q.injective (h.trans hq11.symm); have := congr_arg Fin.val this; dsimp at this; omega
            have := (q i).isLt; have : (q i).val ≠ 10 := fun h => h1 (Fin.ext h)
            have : (q i).val ≠ 11 := fun h => h2 (Fin.ext h); omega
          have hfold_sum : imgMask10 p m = ∑ i : Fin 10,
              if (ofMask m).get ⟨i.val, by omega⟩ then 2 ^ (q ⟨i.val, by omega⟩).val else 0 := by
            dsimp only [imgMask10]
            have hf : ∀ (l : List (Fin 10)) (acc : ℕ),
                l.foldl (fun acc i =>
                  let fi : V := ⟨i.val, by omega⟩
                  if (ofMask m).get fi then acc + (match (p.app fi).val with
                    | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16
                    | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256 | _ => 512) else acc) acc =
                acc + (l.map fun i => if (ofMask m).get ⟨i.val, by omega⟩ then 2 ^ (q ⟨i.val, by omega⟩).val else 0).sum := by
              intro l; induction l with
              | nil => intro a; simp
              | cons x xs ih =>
                intro a
                have hpow2_aux : ∀ r < 10, (match r with
                    | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16
                    | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256 | _ => 512) = 2 ^ r := by
                  intro r hr; interval_cases r <;> rfl
                have hpow2 : (match (p.app ⟨x.val, by omega⟩).val with
                    | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16
                    | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256 | _ => 512) = 2 ^ (q ⟨x.val, by omega⟩).val :=
                  hpow2_aux (q ⟨x.val, by omega⟩).val (hqR ⟨x.val, by omega⟩ x.isLt)
                simp only [List.foldl_cons, List.map_cons, List.sum_cons]
                split_ifs with h
                · rw [ih, hpow2]; omega
                · rw [ih]; omega
            rw [hf, zero_add]
            have huniv : (Finset.univ : Finset (Fin 10)).val = (List.finRange 10 : Multiset (Fin 10)) := by
              have : (Finset.univ : Finset (Fin 10)) = ⟨(List.finRange 10 : Multiset (Fin 10)), List.nodup_finRange 10⟩ := by
                ext i; exact ⟨fun _ => List.mem_finRange i, fun _ => Finset.mem_univ i⟩
              exact congr_arg Finset.val this
            change ((List.finRange 10).map _).sum = ((Finset.univ : Finset (Fin 10)).val.map _).sum
            rw [huniv]; rfl
          have hbij : ∑ i : Fin 10, (if (ofMask m).get ⟨i.val, by omega⟩ then 2 ^ (q ⟨i.val, by omega⟩).val else 0) =
              ∑ j : Fin 10, (if (ofMask m).get (q⁻¹ ⟨j.val, by omega⟩) then 2 ^ j.val else 0) := by
            refine Finset.sum_bij (fun i _ => ⟨(q ⟨i.val, by omega⟩).val, hqR ⟨i.val, by omega⟩ i.isLt⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => Fin.ext (by
                have h1 := congr_arg Fin.val h; dsimp only at h1
                have h2 : (⟨a.val, by omega⟩ : V) = ⟨b.val, by omega⟩ := q.injective (Fin.ext h1)
                exact congr_arg (Fin.val : V → ℕ) h2))
              (fun j _ => by
                have hinv10 : (q⁻¹ ⟨j.val, by omega⟩).val < 10 := by
                  have h1 : q⁻¹ ⟨j.val, by omega⟩ ≠ 10 := fun h => by
                    have := congr_arg q h; rw [perm_apply_inv, hq10] at this; have := congr_arg Fin.val this; dsimp at this; omega
                  have h2 : q⁻¹ ⟨j.val, by omega⟩ ≠ 11 := fun h => by
                    have := congr_arg q h; rw [perm_apply_inv, hq11] at this; have := congr_arg Fin.val this; dsimp at this; omega
                  have := (q⁻¹ ⟨j.val, by omega⟩).isLt
                  have : (q⁻¹ ⟨j.val, by omega⟩).val ≠ 10 := fun h => h1 (Fin.ext h)
                  have : (q⁻¹ ⟨j.val, by omega⟩).val ≠ 11 := fun h => h2 (Fin.ext h); omega
                exact ⟨⟨(q⁻¹ ⟨j.val, by omega⟩).val, hinv10⟩, Finset.mem_univ _,
                  Fin.ext (by dsimp only; rw [show (⟨(q⁻¹ ⟨j.val, by omega⟩).val, by omega⟩ : V) = q⁻¹ ⟨j.val, by omega⟩ from Fin.ext rfl, perm_apply_inv])⟩)
              (fun i _ => by dsimp only; rw [show (⟨(q ⟨i.val, by omega⟩).val, by omega⟩ : V) = q ⟨i.val, by omega⟩ from Fin.ext rfl, perm_inv_apply])
          rw [hfold_sum, hbij]
          let c : ℕ → ℕ := fun r => if hr : r < 10 then if (ofMask m).get (q⁻¹ ⟨r, by omega⟩) then 1 else 0 else 0
          have hcle : ∀ r, c r ≤ 1 := fun r => by dsimp only [c]; split_ifs <;> omega
          have hsum10 : (∑ j : Fin 10, if (ofMask m).get (q⁻¹ ⟨j.val, by omega⟩) then 2 ^ j.val else 0) =
              c 0 + 2 * c 1 + 4 * c 2 + 8 * c 3 + 16 * c 4 +
              32 * c 5 + 64 * c 6 + 128 * c 7 + 256 * c 8 + 512 * c 9 := by
            have hterm : ∀ j : Fin 10, (if (ofMask m).get (q⁻¹ ⟨j.val, by omega⟩) then 2 ^ j.val else 0) =
                2 ^ j.val * c j.val := fun j => by
              simp only [c, dif_pos j.isLt]; split_ifs <;> simp
            simp_rw [hterm, Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
            dsimp only [Fin.val_castSucc, Fin.val_last]; ring
          rw [hsum10]
          have h0 := hcle 0; have h1 := hcle 1; have h2 := hcle 2; have h3 := hcle 3; have h4 := hcle 4
          have h5 := hcle 5; have h6 := hcle 6; have h7 := hcle 7; have h8 := hcle 8; have h9 := hcle 9
          have hdiv : ((c 0 + 2 * c 1 + 4 * c 2 + 8 * c 3 + 16 * c 4 +
              32 * c 5 + 64 * c 6 + 128 * c 7 + 256 * c 8 + 512 * c 9) / 2 ^ k.val) % 2 = c k.val := by
            have hdiv_gen : ∀ r < 10, ((c 0 + 2 * c 1 + 4 * c 2 + 8 * c 3 + 16 * c 4 +
                32 * c 5 + 64 * c 6 + 128 * c 7 + 256 * c 8 + 512 * c 9) / 2 ^ r) % 2 = c r := by
              intro r hr; interval_cases r <;> omega
            exact hdiv_gen k.val hk10
          rw [hdiv]
          simp only [c, dif_pos hk10, Fin.eta]
          cases (ofMask m).get (q⁻¹ k) <;> decide
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨i, hiS1, rfl⟩
          have hiR := hS1R hiS1
          have hi10 : i.val < 10 := by
            simp only [R, Finset.mem_erase, Finset.mem_univ, and_true] at hiR
            have := i.isLt; have : i.val ≠ 10 := fun h => hiR.2 (Fin.ext h)
            have : i.val ≠ 11 := fun h => hiR.1 (Fin.ext h); omega
          have hqi10 : (q i).val < 10 := by
            have h1 : q i ≠ 10 := fun h => by
              have := q.injective (h.trans hq10.symm); simp [R] at hiR; exact hiR.2 this
            have h2 : q i ≠ 11 := fun h => by
              have := q.injective (h.trans hq11.symm); simp [R] at hiR; exact hiR.1 this
            have := (q i).isLt; have : (q i).val ≠ 10 := fun h => h1 (Fin.ext h)
            have : (q i).val ≠ 11 := fun h => h2 (Fin.ext h); omega
          rw [← hm2 (q i) hqi10, ofMask_get_lt, ← himg_eq, hbit_img (q i) hqi10, perm_inv_apply]
          exact (hm1 i hi10).mpr hiS1
        · have hsd := Finset.card_sdiff_add_card_inter R S1
          have hRcard : R.card = 10 := by
            have h1 : (Finset.univ.erase (10 : V) : Finset V).card = 11 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            have h11in : (11 : V) ∈ (Finset.univ.erase (10 : V) : Finset V) :=
              Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩
            dsimp only [R]; rw [Finset.card_erase_of_mem h11in, h1]
          rw [Finset.inter_eq_right.mpr hS1R, hRcard, hS15] at hsd
          rw [Finset.card_image_of_injective _ q.injective, hS2, hS15]; omega
      exact ⟨q, hq10, hq11, hq_pres, hq_img⟩
  by_cases hlt512 : mU < 512
  · rcases hkill_pair U (R \ U) mU hUR rfl hU5 hlt512 hmU hmRU hdeck4 with ⟨p, hp10, hp11, hpA, hpimg⟩
    exact hno_aut p hp10 hp11 hpA hpimg
  · have hRU_card : (R \ U).card = 5 := by
      have hsd := Finset.card_sdiff_add_card_inter R U
      have hRcard : R.card = 10 := by
        have h1 : (Finset.univ.erase (10 : V) : Finset V).card = 11 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have h11in : (11 : V) ∈ (Finset.univ.erase (10 : V) : Finset V) :=
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩
        dsimp only [R]; rw [Finset.card_erase_of_mem h11in, h1]
      rw [Finset.inter_eq_right.mpr hUR, hRcard, hU5] at hsd; omega
    have hRRU : U = R \ (R \ U) := by
      ext i; simp only [Finset.mem_sdiff]
      constructor
      · intro hi; exact ⟨hUR hi, fun h => h.2 hi⟩
      · rintro ⟨hiR, hn⟩; by_contra hiU; exact hn ⟨hiR, hiU⟩
    have hm1023 : 1023 - (1023 - mU) = mU := by omega
    rcases hkill_pair (R \ U) U (1023 - mU) Finset.sdiff_subset hRRU hRU_card (by omega)
        hmRU (hm1023.symm ▸ hmU) hdeck4.symm with ⟨p, hp10, hp11, hpA, hpimg⟩
    -- Invert p!
    have hpinv10 : p⁻¹ 10 = 10 := by have := congr_arg (⇑(p⁻¹)) hp10; simpa using this.symm
    have hpinv11 : p⁻¹ 11 = 11 := by have := congr_arg (⇑(p⁻¹)) hp11; simpa using this.symm
    have hpinvR : ∀ i ∈ R, p⁻¹ i ∈ R := fun i hi => by
      simp only [R, Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
      exact ⟨fun h => hi.1 (by have := congr_arg p h; rwa [perm_apply_inv, hp11] at this),
             fun h => hi.2 (by have := congr_arg p h; rwa [perm_apply_inv, hp10] at this)⟩
    have hpinvA : ∀ i ∈ R, ∀ j ∈ R, A (p⁻¹ i) (p⁻¹ j) = A i j := fun i hi j hj => by
      have h := hpA (p⁻¹ i) (hpinvR i hi) (p⁻¹ j) (hpinvR j hj)
      rw [perm_apply_inv, perm_apply_inv] at h; exact h.symm
    have hpinv_img : U.image ⇑(p⁻¹) = R \ U := by
      conv_lhs => rw [← hpimg]
      ext x; simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, h⟩; rw [perm_inv_apply] at h; rwa [← h]
      · intro hx; exact ⟨p x, ⟨x, hx, rfl⟩, perm_inv_apply p x⟩
    exact hno_aut p⁻¹ hpinv10 hpinv11 hpinvA hpinv_img

/-! ### Master Solver for All 72 Canonical `(5, 5, 1, 1)` Reps -/

theorem solve_5511_rep {A : Mat} (hAsym : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    {rep : ℕ} (hrep : rep ∈ reps72List)
    (hrows : ∀ i j : V, (A i j = 1) ↔ (rows5511 rep i).get j = true)
    {x y : Vec}
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v))) :
    mkOrb A P x y := by
  have hcov := List.all_eq_true.mp checkAll72Covered_ok rep hrep
  simp only [Bool.or_eq_true] at hcov
  rcases hcov with (((hTwin | hTwoFix) | hCswap) | h2Twin) | hDeck
  · -- Category 1: 13 Twin ≥ 3 reps
    by_contra hne
    rcases List.any_eq_true.mp hTwin with ⟨⟨r', maskS⟩, hmem, hr'eq⟩
    have hr' : r' = rep := eq_of_beq hr'eq
    subst hr'
    have hchk := List.all_eq_true.mp checkCatTwin3_ok (r', maskS) hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hcard3, hs0_in⟩, hsw_all⟩, hsep_all⟩
    let S : Finset V := Finset.univ.filter fun i : V => (ofMask maskS).get i = true
    have hS3 : 3 ≤ S.card := by rw [← popB12_eq_card]; exact hcard3
    -- Pick the base vertex s0 in S from checkCatTwin3!
    let s0 : V := firstInMask maskS
    have hs0S : s0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0_in⟩
    have hsw0 : ∀ v ∈ S, Equiv.swap s0 v ∈ P := by
      intro v hv
      have h1 := List.all_eq_true.mp hsw_all v (List.mem_finRange v)
      rw [if_pos (Finset.mem_filter.mp hv).2] at h1
      exact checkTwinPair_mem_P hAsym hA0 hP hrows h1
    have hSsw : ∀ u ∈ S, ∀ v ∈ S, Equiv.swap u v ∈ P := by
      intro u hu v hv
      by_cases huv : u = v
      · rw [huv, Equiv.swap_self]; exact P.one_mem
      by_cases hu0 : u = s0
      · rw [hu0]; exact hsw0 v hv
      by_cases hv0 : v = s0
      · rw [hv0, Equiv.swap_comm]; exact hsw0 u hu
      rw [swap_conj_triple (Ne.symm hu0) (Ne.symm hv0) huv]
      exact P.mul_mem (P.mul_mem (hsw0 u hu) (hsw0 v hv)) (hsw0 u hu)
    have hSinv : ∀ p ∈ P, ∀ i ∈ S, p i ∈ S := by
      intro p hp i hi
      by_contra hpi
      have hiT : (ofMask maskS).get i = true := (Finset.mem_filter.mp hi).2
      have hpiF : (ofMask maskS).get (p i) = false := by
        cases hb : (ofMask maskS).get (p i)
        · rfl
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (p i), hb⟩ : p i ∈ S) hpi
      have h1 := List.all_eq_true.mp hsep_all i (List.mem_finRange i)
      have h2 := List.all_eq_true.mp h1 (p i) (List.mem_finRange (p i))
      rw [if_pos (by simp [hiT, hpiF])] at h2
      have hne_dh : degHashGv (rows5511 r') i ≠ degHashGv (rows5511 r') (p i) := by
        simp [bne_iff_ne] at h2; exact h2
      exact hne_dh (degHashGv_eq_of_mem_P hA0 hP hrows hp i).symm
    exact pinv_twin_ge3_false hAsym hA0 hP hne hdeck hS3 hSsw hSinv
  · -- Category 2: 17 Two-fix reps
    by_contra hne
    have hmem : rep ∈ catTwoFixList := List.contains_iff_mem.mp hTwoFix
    have hchk := List.all_eq_true.mp checkCatTwoFix_ok rep hmem
    have hf10 : ∀ p ∈ P, p 10 = 10 := by
      intro p hp
      have h1 := List.all_eq_true.mp hchk (p 10) (List.mem_finRange _)
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      have hd := degHashGv_eq_of_mem_P hA0 hP hrows hp 10
      have := h1.1.1
      rw [hd] at this; exact eq_of_beq (by simpa using this.symm)
    have hf11 : ∀ p ∈ P, p 11 = 11 := by
      intro p hp
      have h1 := List.all_eq_true.mp hchk (p 11) (List.mem_finRange _)
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      have hd := degHashGv_eq_of_mem_P hA0 hP hrows hp 11
      have := h1.1.2
      rw [hd] at this; exact eq_of_beq (by simpa using this.symm)
    let W : Finset V := Finset.univ.filter fun i : V => i.val < 5
    have hWinv : ∀ p ∈ P, ∀ i ∈ W, p i ∈ W := by
      intro p hp i hi
      have h1 := List.all_eq_true.mp hchk i (List.mem_finRange i)
      have h2 := List.all_eq_true.mp hchk (p i) (List.mem_finRange (p i))
      simp only [Bool.and_eq_true] at h1 h2
      have hi5 : i.val < 5 := (Finset.mem_filter.mp hi).2
      have hdi : degHashGv (rows5511 rep) i = degHashGv (rows5511 rep) 0 := by
        have := eq_of_beq h1.2
        rw [decide_eq_true hi5] at this; exact eq_of_beq this
      have hdpi : degHashGv (rows5511 rep) (p i) = degHashGv (rows5511 rep) 0 :=
        (degHashGv_eq_of_mem_P hA0 hP hrows hp i).trans hdi
      have hpi5 := eq_of_beq h2.2
      rw [hdpi, beq_self_eq_true] at hpi5
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, of_decide_eq_true hpi5.symm⟩
    exact two_fix_odd_orb_false hAsym hP hne hdeck (by decide : (10 : V) ≠ 11) hf10 hf11 hWinv
      (by simp [W]) (by simp [W]) (by rw [card_filter_lt_V 5 (by omega)]; exact ⟨2, rfl⟩)
  · -- Category 3: 18 Central-swap (2, 5, 5) reps
    by_contra hne
    have hmem : rep ∈ catCswapList := List.contains_iff_mem.mp hCswap
    have hchk := List.all_eq_true.mp checkCatCswap_ok rep hmem
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨htw1011, hall_i⟩
    have hsw : Equiv.swap (10 : V) 11 ∈ P := checkTwinPair_mem_P hAsym hA0 hP hrows htw1011
    have hSinv : ∀ p ∈ P, ∀ i ∈ ({(10 : V), 11} : Finset V), p i ∈ ({(10 : V), 11} : Finset V) := by
      intro p hp i hi
      have h1 := List.all_eq_true.mp hall_i i (List.mem_finRange i)
      have h2 := List.all_eq_true.mp hall_i (p i) (List.mem_finRange (p i))
      simp only [Bool.and_eq_true] at h1 h2
      have hi1011 : (i == 10 || i == 11) = true := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> decide
      have hdi : degHashGv (rows5511 rep) i = degHashGv (rows5511 rep) 10 := by
        have := eq_of_beq h1.1; rw [hi1011] at this; exact eq_of_beq this
      have hdpi : degHashGv (rows5511 rep) (p i) = degHashGv (rows5511 rep) 10 :=
        (degHashGv_eq_of_mem_P hA0 hP hrows hp i).trans hdi
      have hp1011 := eq_of_beq h2.1
      rw [hdpi, beq_self_eq_true] at hp1011
      have hp_or : (p i == 10 || p i == 11) = true := hp1011.symm
      simp only [Bool.or_eq_true, beq_iff_eq] at hp_or
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact hp_or
    let W : Finset V := Finset.univ.filter fun i : V => i.val < 5
    have hWinv : ∀ p ∈ P, ∀ i ∈ W, p i ∈ W := by
      intro p hp i hi
      have h1 := List.all_eq_true.mp hall_i i (List.mem_finRange i)
      have h2 := List.all_eq_true.mp hall_i (p i) (List.mem_finRange (p i))
      simp only [Bool.and_eq_true] at h1 h2
      have hi5 : i.val < 5 := (Finset.mem_filter.mp hi).2
      have hdi : degHashGv (rows5511 rep) i = degHashGv (rows5511 rep) 0 := by
        have := eq_of_beq h1.2; rw [decide_eq_true hi5] at this; exact eq_of_beq this
      have hdpi : degHashGv (rows5511 rep) (p i) = degHashGv (rows5511 rep) 0 :=
        (degHashGv_eq_of_mem_P hA0 hP hrows hp i).trans hdi
      have hpi5 := eq_of_beq h2.2; rw [hdpi, beq_self_eq_true] at hpi5
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, of_decide_eq_true hpi5.symm⟩
    exact central_swap_odd_orb_false hAsym hP hne hdeck (by decide : (10 : V) ≠ 11) hsw hSinv
      hWinv (by simp [W]) (by simp [W]) (by rw [card_filter_lt_V 5 (by omega)]; exact ⟨2, rfl⟩)
  · -- Category 4: 20 2-twin (2, 10) reps
    by_contra hne
    have hmem : rep ∈ cat2TwinAllList := List.contains_iff_mem.mp h2Twin
    have hchk := List.all_eq_true.mp checkCat2TwinHeader_ok rep hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hrep512, htw1011⟩, hall_i⟩
    have hsw : Equiv.swap (10 : V) 11 ∈ P := checkTwinPair_mem_P hAsym hA0 hP hrows htw1011
    have hSinv : ∀ p ∈ P, ∀ i ∈ ({(10 : V), 11} : Finset V), p i ∈ ({(10 : V), 11} : Finset V) := by
      intro p hp i hi
      have h1 := List.all_eq_true.mp hall_i i (List.mem_finRange i)
      have h2 := List.all_eq_true.mp hall_i (p i) (List.mem_finRange (p i))
      have hi1011 : (i == 10 || i == 11) = true := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> decide
      have hdi : degHashGv (rows5511 rep) i = degHashGv (rows5511 rep) 10 := by
        have := eq_of_beq h1; rw [hi1011] at this; exact eq_of_beq this
      have hdpi : degHashGv (rows5511 rep) (p i) = degHashGv (rows5511 rep) 10 :=
        (degHashGv_eq_of_mem_P hA0 hP hrows hp i).trans hdi
      have hp1011 := eq_of_beq h2; rw [hdpi, beq_self_eq_true] at hp1011
      have hp_or : (p i == 10 || p i == 11) = true := hp1011.symm
      simp only [Bool.or_eq_true, beq_iff_eq] at hp_or
      simp only [Finset.mem_insert, Finset.mem_singleton]; exact hp_or
    have hA10 : ∀ i : V, A 10 i = 0 := fun i => by
      rcases zmod2_eq_zero_or_one (A 10 i) with h0 | h1
      · exact h0
      · have := (hrows 10 i).mp h1
        rw [rows5511_get] at this
        simp [adj5511] at this
    have hA11 : ∀ w : V, w ≠ 10 → w ≠ 11 → A 11 w = 0 := fun w hw10 hw11 => by
      rcases zmod2_eq_zero_or_one (A 11 w) with h0 | h1
      · exact h0
      · have := (hrows 11 w).mp h1
        rw [rows5511_get] at this
        have hw10' : (w.val == 10) = false := by simp; exact fun h => hw10 (Fin.ext h)
        have h11w : ((11 : V) == w) = false := by simp [Ne.symm hw11]
        have h11_10 : ((11 : V).val == 10) = false := by decide
        have h11_11 : ((11 : V).val == 11) = true := by decide
        simp only [adj5511, h11_10, hw10', h11w, h11_11, Bool.false_or, Bool.false_eq_true, ite_false, ite_true] at this
        split_ifs at this
        · have hdiv0 : rep / 512 = 0 := Nat.div_eq_of_lt hrep512
          rw [hdiv0] at this; simp at this
        · have hdiv0 : rep / 1024 = 0 := Nat.div_eq_of_lt (by omega)
          rw [hdiv0] at this; simp at this
    rcases pinv_2twin_weight5_reduction hAsym hA0 hP hne hdeck (by decide : (10 : V) ≠ 11)
        hsw hSinv hA10 hA11 with ⟨U, hUR, hU5, hno_aut, hdeck4⟩
    -- Dispatch all 20 reps of cat2TwinAllList!
    simp only [cat2TwinAllList, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact solve_2twin_wit (fun i j => by rw [rows5511Lit_5_eq]; exact hrows i j) check2Twin_5_ok U hUR hU5 hno_aut hdeck4
    · exact solve_2twin_wit (fun i j => by rw [rows5511Lit_6_eq]; exact hrows i j) check2Twin_6_ok U hUR hU5 hno_aut hdeck4
    · rcases solve_2twin_15_496 (Or.inl rfl) hrows U hUR hU5 with ⟨p, h1, h2, h3, h4⟩; exact hno_aut p h1 h2 h3 h4
    · rcases solve_2twin_16 hrows U hUR hU5 with ⟨p, h1, h2, h3, h4⟩; exact hno_aut p h1 h2 h3 h4
    · exact solve_2twin_wit (fun i j => by rw [rows5511Lit_21_eq]; exact hrows i j) check2Twin_21_ok U hUR hU5 hno_aut hdeck4
    · exact solve_2twin_wit (fun i j => by rw [rows5511Lit_22_eq]; exact hrows i j) check2Twin_22_ok U hUR hU5 hno_aut hdeck4
    · exact solve_2twin_wit (fun i j => by rw [rows5511Lit_31_eq]; exact hrows i j) check2Twin_31_ok U hUR hU5 hno_aut hdeck4
    · exact solve_2twin_wit (fun i j => by rw [rows5511Lit_48_eq]; exact hrows i j) check2Twin_48_ok U hUR hU5 hno_aut hdeck4
    · exact solve_2twin_wit (fun i j => by rw [rows5511Lit_53_eq]; exact hrows i j) check2Twin_53_ok U hUR hU5 hno_aut hdeck4
    · exact solve_2twin_wit (fun i j => by rw [rows5511Lit_63_eq]; exact hrows i j) check2Twin_63_ok U hUR hU5 hno_aut hdeck4
    · exact solve_2twin_wit (fun i j => by rw [rows5511Lit_112_eq]; exact hrows i j) check2Twin_112_ok U hUR hU5 hno_aut hdeck4
    · exact solve_2twin_wit (fun i j => by rw [rows5511Lit_117_eq]; exact hrows i j) check2Twin_117_ok U hUR hU5 hno_aut hdeck4
    · exact solve_2twin_wit (fun i j => by rw [rows5511Lit_122_eq]; exact hrows i j) check2Twin_122_ok U hUR hU5 hno_aut hdeck4
    · exact solve_2twin_wit (fun i j => by rw [rows5511Lit_127_eq]; exact hrows i j) check2Twin_127_ok U hUR hU5 hno_aut hdeck4
    · exact solve_2twin_wit (fun i j => by rw [rows5511Lit_240_eq]; exact hrows i j) check2Twin_240_ok U hUR hU5 hno_aut hdeck4
    · exact solve_2twin_wit (fun i j => by rw [rows5511Lit_245_eq]; exact hrows i j) check2Twin_245_ok U hUR hU5 hno_aut hdeck4
    · exact solve_2twin_wit (fun i j => by rw [rows5511Lit_246_eq]; exact hrows i j) check2Twin_246_ok U hUR hU5 hno_aut hdeck4
    · rcases solve_2twin_15_496 (Or.inr rfl) hrows U hUR hU5 with ⟨p, h1, h2, h3, h4⟩; exact hno_aut p h1 h2 h3 h4
    · exact solve_2twin_wit (fun i j => by rw [rows5511Lit_501_eq]; exact hrows i j) check2Twin_501_ok U hUR hU5 hno_aut hdeck4
    · exact solve_2twin_wit (fun i j => by rw [rows5511Lit_502_eq]; exact hrows i j) check2Twin_502_ok U hUR hU5 hno_aut hdeck4
  · -- Category 5: 4 Deck-invariant reps (58, 255, 540, 569)
    have hmem : rep ∈ [58, 255, 540, 569] := List.contains_iff_mem.mp hDeck
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact deck_orbit_recon_degOnly hAsym hA0 hP (fun i j => by rw [rows5511Lit_58_eq]; exact hrows i j)
        gens_58_perm gens_58_T bfs_58_ok keys_58_ok hdeck
    · exact deck_orbit_recon_degOnly hAsym hA0 hP (fun i j => by rw [rows5511Lit_255_eq]; exact hrows i j)
        gens_255_perm gens_255_T bfs_255_ok keys_255_ok hdeck
    · exact deck_orbit_recon_degOnly hAsym hA0 hP (fun i j => by rw [rows5511Lit_540_eq]; exact hrows i j)
        gens_540_perm gens_540_T bfs_540_ok keys_540_ok hdeck
    · exact deck_orbit_recon_degOnly hAsym hA0 hP (fun i j => by rw [rows5511Lit_569_eq]; exact hrows i j)
        gens_569_perm gens_569_T bfs_569_ok keys_569_ok hdeck

/-! ### Complete Proof of `solve_cycle55` & `H1_core` -/

theorem solve_cycle55 {A : Mat} (hAsym : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0)
    {P : Subgroup (Equiv.Perm V)}
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    (hc55 : cycle55 ∈ P)
    {x y : Vec}
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v))) :
    mkOrb A P x y := by
  -- Step 1: switch row 10 to zero!
  let s0 : Vec := fun i => A 10 i
  rw [← mkOrb_switch A P s0 x y]
  let A0 : Mat := fun i j => A i j + s0 i + s0 j
  let x0 : Vec := fun i => x i + s0 i
  let y0 : Vec := fun i => y i + s0 i
  have hA0sym : ∀ i j, A0 i j = A0 j i := fun i j => by simp only [A0, hAsym i j]; ring
  have hA0diag : ∀ i, A0 i i = 0 := fun i => by simp only [A0, hA0 i, zero_add, zmod2_add_self]
  have hP0 : ∀ p, p ∈ P ↔ ∀ i j k, mkT A0 (p i) (p j) (p k) = mkT A0 i j k := fun p => by
    simp only [A0, mkT_switch, hP p]
  have hA0_10 : ∀ i, A0 10 i = 0 := fun i => by simp only [A0, s0, hA0 10, add_zero, zmod2_add_self]
  have hdeck0 : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A0 P (mkFlip x0 v) (mkFlip y0 (σ v)) := by
    rcases hdeck with ⟨σ, hσ⟩
    exact ⟨σ, fun v => by rw [mkFlip_add, mkFlip_add, mkOrb_switch]; exact hσ v⟩
  let bits := extractBits5511 A0
  have hA0_adj : ∀ i j : V, (A0 i j = 1) ↔ adj5511 bits.val i j = true :=
    mat_eq_adj5511 hA0sym hA0diag hP0 hc55 hA0_10
  -- Step 2: look up canonicalizing transform from canon5511BT!
  have hcan := allMask_true 11 0 checkCanon5511Step checkCanon5511_ok bits.val (by omega) (by have := bits.isLt; omega)
  dsimp only [checkCanon5511Step] at hcan
  set v := getPack16 canon5511BT bits.val
  set idx := v % 128
  set mult := ((v / 128) % 4) + 1
  set shift := ((v / 128) / 4) % 5
  set swb := (((v / 128) / 4) / 5) % 2 == 1
  set sw10 := ((((v / 128) / 4) / 5) / 2) % 2 == 1
  set comp := (((((v / 128) / 4) / 5) / 2) / 2) % 2 == 1
  have hcan_and := Bool.and_eq_true _ _ |>.mp hcan
  have hidx_lt : idx < 72 := of_decide_eq_true hcan_and.1
  have hext_eq := eq_of_beq hcan_and.2
  have hmult_mem : mult ∈ ([1, 2, 3, 4] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; dsimp only [mult]; omega
  have hshift_mem : shift ∈ ([0, 1, 2, 3, 4] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; dsimp only [shift]; omega
  have hswb_mem : swb ∈ ([false, true] : List Bool) := by cases swb <;> simp
  have hsw10_mem : sw10 ∈ ([false, true] : List Bool) := by cases sw10 <;> simp
  have hnorm := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp checkPerm5511Norm_ok mult hmult_mem) shift hshift_mem) swb hswb_mem) sw10 hsw10_mem
  simp only [Bool.and_eq_true] at hnorm
  rcases hnorm with ⟨hp_perm, hp_comm⟩
  let p12 := perm5511 mult shift swb sw10
  let π : Equiv.Perm V := toPerm12 p12 hp_perm
  -- Step 3: apply matComp (if comp), then matConj π, then switch row 10 to zero!
  let A1 : Mat := if comp then matComp A0 else A0
  have hA1sym : ∀ i j, A1 i j = A1 j i := fun i j => by
    dsimp only [A1]; split_ifs; exact matComp_symm hA0sym i j; exact hA0sym i j
  have hA1diag : ∀ i, A1 i i = 0 := fun i => by
    dsimp only [A1]; split_ifs; exact matComp_diag A0 i; exact hA0diag i
  have hP1 : ∀ p, p ∈ P ↔ ∀ i j k, mkT A1 (p i) (p j) (p k) = mkT A1 i j k := fun p => by
    dsimp only [A1]; split_ifs; rw [mkT_comp hA0diag]; exact hP0 p; exact hP0 p
  have horb1 : mkOrb A1 P x0 y0 ↔ mkOrb A0 P x0 y0 := by
    dsimp only [A1]; split_ifs; exact mkOrb_comp hA0diag P x0 y0; rfl
  have hdeck1 : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A1 P (mkFlip x0 v) (mkFlip y0 (σ v)) := by
    rcases hdeck0 with ⟨σ, hσ⟩
    refine ⟨σ, fun v => ?_⟩
    dsimp only [A1]; split_ifs
    · exact (mkOrb_comp hA0diag P _ _).mpr (hσ v)
    · exact hσ v
  let A2 := matConj A1 π
  let P2 := grpConj P π
  let x2 := vecConj x0 π
  let y2 := vecConj y0 π
  have hc55_P2 : cycle55 ∈ P2 := by
    rw [mem_grpConj]
    have hEq : π * cycle55 = cycle55 ^ mult * π := by
      apply Equiv.ext; intro i
      simp only [Equiv.Perm.mul_apply, cycle55_apply_eq, cycle55_pow_eq, π, toPerm12_apply, p12]
      exact eq_of_beq (List.all_eq_true.mp hp_comm i (List.mem_finRange i))
    have hconj : π * cycle55 * π⁻¹ = cycle55 ^ mult := by rw [hEq, mul_inv_cancel_right]
    rw [hconj]; exact P.pow_mem hc55 mult
  let s2 : Vec := fun i => A2 10 i
  let A3 : Mat := fun i j => A2 i j + s2 i + s2 j
  let x3 : Vec := fun i => x2 i + s2 i
  let y3 : Vec := fun i => y2 i + s2 i
  rw [← horb1, ← mkOrb_conj A1 P π x0 y0, ← mkOrb_switch A2 P2 s2 x2 y2]
  have hA3sym : ∀ i j, A3 i j = A3 j i := fun i j => by simp only [A3, A2, matConj, hA1sym]; ring
  have hA3diag : ∀ i, A3 i i = 0 := fun i => by simp only [A3, A2, matConj, hA1diag, zero_add, zmod2_add_self]
  have hP3 : ∀ p, p ∈ P2 ↔ ∀ i j k, mkT A3 (p i) (p j) (p k) = mkT A3 i j k := fun p => by
    simp only [A3, mkT_switch]; exact grpConj_aut hP1 π p
  have hA3_10 : ∀ i, A3 10 i = 0 := fun i => by
    simp only [A3, s2, A2, matConj, hA1diag, add_zero, zmod2_add_self]
  have hdeck3 : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A3 P2 (mkFlip x3 v) (mkFlip y3 (σ v)) := by
    rcases deck_conj hdeck1 π with ⟨σ, hσ⟩
    exact ⟨σ, fun v => by rw [mkFlip_add, mkFlip_add, mkOrb_switch]; exact hσ v⟩
  -- Compare A3 with the raw/sw booleans in checkCanon5511Step!
  have hA2_iff : ∀ i j : V, (A2 i j = 1) ↔
      (if comp && p12.app i != p12.app j then !adj5511 bits.val (p12.app i) (p12.app j)
       else adj5511 bits.val (p12.app i) (p12.app j)) = true := by
    intro i j
    simp only [A2, matConj, π, toPerm12_apply, A1]
    cases comp
    · simpa using hA0_adj (p12.app i) (p12.app j)
    · simp only [Bool.true_and, ite_true]
      by_cases hne : p12.app i = p12.app j
      · rw [hne, matComp_diag]; simp [adj5511, zero_ne_one]
      · have hneB : (p12.app i != p12.app j) = true := bne_iff_ne.mpr hne
        dsimp only [matComp]; rw [if_neg hne, if_pos hneB]
        rcases zmod2_eq_zero_or_one (A0 (p12.app i) (p12.app j)) with h0 | h1
        · have hf : adj5511 bits.val (p12.app i) (p12.app j) = false := by
            cases hb : adj5511 bits.val (p12.app i) (p12.app j)
            · rfl
            · exact absurd ((hA0_adj _ _).mpr hb) (by rw [h0]; decide)
          rw [h0, zero_add, hf]; simp
        · rw [h1, (hA0_adj _ _).mp h1, zmod2_add_self]; simp [zero_ne_one]
  have hA3_iff : ∀ i j : V, (A3 i j = 1) ↔
      (((if comp && p12.app i != p12.app j then !adj5511 bits.val (p12.app i) (p12.app j)
         else adj5511 bits.val (p12.app i) (p12.app j)) !=
        (if comp && p12.app 10 != p12.app i then !adj5511 bits.val (p12.app 10) (p12.app i)
         else adj5511 bits.val (p12.app 10) (p12.app i))) !=
       (if comp && p12.app 10 != p12.app j then !adj5511 bits.val (p12.app 10) (p12.app j)
        else adj5511 bits.val (p12.app 10) (p12.app j))) = true := by
    intro i j
    have hZ : ∀ u v : V, A2 u v = if (if comp && p12.app u != p12.app v then !adj5511 bits.val (p12.app u) (p12.app v)
        else adj5511 bits.val (p12.app u) (p12.app v)) then 1 else 0 := fun u v => by
      rcases zmod2_eq_zero_or_one (A2 u v) with h0 | h1
      · cases hb : (if comp && p12.app u != p12.app v then !adj5511 bits.val (p12.app u) (p12.app v)
            else adj5511 bits.val (p12.app u) (p12.app v))
        · exact h0
        · exact absurd ((hA2_iff u v).mpr hb) (by rw [h0]; decide)
      · rw [h1, (hA2_iff u v).mp h1]; rfl
    simp only [A3, s2]
    rw [hZ i j, hZ 10 i, hZ 10 j, ← bool_xor_zmod2, ← bool_xor_zmod2, zmod2_eq_one_iff_bool]
  have hbit_eq : ∀ u v : V, (if A3 u v = 1 then (1 : ℕ) else 0) =
      bi (((if comp && p12.app u != p12.app v then !adj5511 bits.val (p12.app u) (p12.app v)
         else adj5511 bits.val (p12.app u) (p12.app v)) !=
        (if comp && p12.app 10 != p12.app u then !adj5511 bits.val (p12.app 10) (p12.app u)
         else adj5511 bits.val (p12.app 10) (p12.app u))) !=
       (if comp && p12.app 10 != p12.app v then !adj5511 bits.val (p12.app 10) (p12.app v)
        else adj5511 bits.val (p12.app 10) (p12.app v))) := fun u v => by
    by_cases h : A3 u v = 1
    · rw [if_pos h, (hA3_iff u v).mp h]; rfl
    · rw [if_neg h, Bool.eq_false_iff.mpr fun hb => h ((hA3_iff u v).mpr hb)]; rfl
  let rep := reps72List.getD idx 9999
  have hrep_mem : rep ∈ reps72List := by
    have hlen : reps72List.length = 72 := by simp [reps72List]
    have hlt : idx < reps72List.length := hlen.symm ▸ hidx_lt
    dsimp only [rep]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact List.getElem_mem hlt
  have hA3_bits : (extractBits5511 A3).val = rep := by
    dsimp only [extractBits5511, rep]
    simp_rw [hbit_eq]
    exact hext_eq
  have hrows3 : ∀ i j : V, (A3 i j = 1) ↔ (rows5511 rep i).get j = true := by
    intro i j
    rw [rows5511_get, ← hA3_bits]
    exact mat_eq_adj5511 hA3sym hA3diag hP3 hc55_P2 hA3_10 i j
  exact solve_5511_rep hA3sym hA3diag hP3 hrep_mem hrows3 hdeck3

theorem H1_core (A : Mat) (hAsym : ∀ i j, A i j = A j i) (hA0 : ∀ i, A i i = 0)
    (P : Subgroup (Equiv.Perm V))
    (hP : ∀ p, p ∈ P ↔ ∀ i j k, mkT A (p i) (p j) (p k) = mkT A i j k)
    (hdiv : 5 ∣ Nat.card P ∨ 7 ∣ Nat.card P ∨ 11 ∣ Nat.card P)
    (x y : Vec)
    (hdeck : ∃ σ : Equiv.Perm V, ∀ v, mkOrb A P (mkFlip x v) (mkFlip y (σ v))) :
    mkOrb A P x y := by
  rcases hdiv with h5 | h7 | h11
  · rcases exists_conj_cycle5_or_55 h5 with ⟨π, hπ⟩ | ⟨π, hπ⟩
    · rw [← mkOrb_conj A P π x y]
      rcases reduce_5_to_55 (fun i j => hAsym (π i) (π j)) (fun i => hA0 (π i))
          (grpConj_aut hP π) hπ (deck_conj hdeck π) with ⟨π2, hπ2⟩ | horb
      · rw [← mkOrb_conj _ _ π2]
        exact solve_cycle55 (fun i j => hAsym (π (π2 i)) (π (π2 j))) (fun i => hA0 (π (π2 i)))
          (grpConj_aut (grpConj_aut hP π) π2) hπ2 (deck_conj (deck_conj hdeck π) π2)
      · exact horb
    · rw [← mkOrb_conj A P π x y]
      exact solve_cycle55 (fun i j => hAsym (π i) (π j)) (fun i => hA0 (π i))
        (grpConj_aut hP π) hπ (deck_conj hdeck π)
  · exact solve_q7 hAsym hA0 hP h7 hdeck
  · exact solve_q11 hAsym hA0 hP h11 hdeck


end SwitchH1

theorem OMA.solution : OMA.R_opg_switching_reconstruction_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro A hAsym hA0 _ _ _T P hP _ hdiv _ _ _B _flip _orbit x y hdeck _ _ _
  exact SwitchH1.H1_core A hAsym hA0 P hP hdiv x y hdeck
