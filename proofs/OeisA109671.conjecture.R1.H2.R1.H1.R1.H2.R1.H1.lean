import OMAReductions.R_OeisA109671_conjecture_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Step OeisA109671.conjecture.R1.H2.R1.H1.R1.H2.R1.H1
-- Credit: @Cube-Oakley
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA109671.conjecture.R1.H2.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @parton69 (variable-length row framework, adapted here to m ≡ 1 mod 3)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63d782740a8165ef3853879f8073ce7e0bd37966/proofs/OeisA109671.conjecture.R1.H2.R1.H1.R1.H1.lean (via LTS Wiki)
-- Credit: @chrisneeley (verified row construction and lookup lemmas)
-- Credit: @Haruzame0 and @amp2600 (power-of-two anchors, following Daniel Larsen,
-- Focusing Sequences and Self-Similarity, Fibonacci Quarterly 58 (2020))
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/367366
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/109704
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/29672

namespace CubeA109671Mid

open OeisA109671
open OMA.R_OeisA109671_conjecture_R1 (a_even a_odd)
open private firstValue oddAnchor evenAnchor from OMAReductions.R_OeisA109671_conjecture_R1_H2_R1

private def needed (k : ℕ) : ℕ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 4, 8, 15, 29, 58, 115, 229, 457, 913, 1383, 727, 1202, 2404, 3048, 288, 576] : List ℕ).getD k 0

private def stepA (p h : ℕ) : ℕ :=
  if p > h then p - h else p + h

private def aPow2m1 (k : ℕ) : ℕ :=
  if k % 2 = 1 then 3 ^ ((k - 1) / 2) else 2 * 3 ^ (k / 2 - 1)

private lemma aPow2m1_eq (k : ℕ) (hk : 0 < k) : a (2 ^ k - 1) = aPow2m1 k := by
  unfold aPow2m1
  by_cases hodd : k % 2 = 1
  · rw [if_pos hodd]
    have hk' : k = 2 * ((k - 1) / 2) + 1 := by omega
    conv_lhs => rw [hk']
    exact oddAnchor ((k - 1) / 2)
  · rw [if_neg hodd]
    have hk' : k = 2 * (k / 2 - 1) + 2 := by omega
    conv_lhs => rw [hk']
    exact evenAnchor (k / 2 - 1)

private def nextRowAux : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, p =>
    let y := stepA p x
    x :: y :: nextRowAux xs y

private lemma nextRowAux_spec (k : ℕ) (hk : 0 < k) :
    ∀ (prev : List ℕ) (off : ℕ),
      (∀ i (hi : i < prev.length), prev[i] = a (2 ^ (k - 1) + (off + i))) →
      ∀ p, p = a (2 ^ k + 2 * off - 1) →
      ∀ j (hj : j < (nextRowAux prev p).length),
        (nextRowAux prev p)[j] = a (2 ^ k + (2 * off + j)) := by
  intro prev
  induction prev with
  | nil =>
    intro off _ p _ j hj
    simp [nextRowAux] at hj
  | cons x xs ih =>
    intro off hprev p hp j hj
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ k' => simp [pow_succ']
    have hx : x = a (2 ^ (k - 1) + off) := by
      have h0 := hprev 0 (by simp)
      simpa [List.getElem_cons_zero] using h0
    have hpos : 0 < 2 ^ (k - 1) + off := by
      have : 0 < 2 ^ (k - 1) := Nat.two_pow_pos (k - 1)
      omega
    have hy : stepA p x = a (2 ^ k + (2 * off + 1)) := by
      have h1 : 2 ^ k + (2 * off + 1) = 2 * (2 ^ (k - 1) + off) + 1 := by omega
      have h2 : 2 ^ k + 2 * off - 1 = 2 * (2 ^ (k - 1) + off) - 1 := by omega
      rw [h1, a_odd _ hpos, ← h2, ← hp, ← hx]
      rfl
    cases j with
    | zero =>
      simp only [nextRowAux, List.getElem_cons_zero]
      rw [hx]
      have h0 : 2 ^ k + (2 * off + 0) = 2 * (2 ^ (k - 1) + off) := by omega
      rw [h0, a_even]
    | succ j1 =>
      cases j1 with
      | zero =>
        simp only [nextRowAux, List.getElem_cons_succ, List.getElem_cons_zero]
        exact hy
      | succ j2 =>
        simp only [nextRowAux, List.getElem_cons_succ]
        have hxs : ∀ i (hi : i < xs.length), xs[i] = a (2 ^ (k - 1) + (off + 1 + i)) := by
          intro i hi
          have h := hprev (i + 1) (by simpa using Nat.succ_lt_succ hi)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
        have hy' : stepA p x = a (2 ^ k + 2 * (off + 1) - 1) := by
          rw [hy]; congr 1
        have hrec := ih (off + 1) hxs (stepA p x) hy' j2 (by simpa [nextRowAux] using hj)
        exact hrec.trans (by congr 1; omega)

private def row : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => nextRowAux ((row k).take (needed k)) (aPow2m1 (k + 1))

private lemma row_spec : ∀ k j (hj : j < (row k).length), (row k)[j] = a (2 ^ k + j) := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by simpa [row] using hj
    subst hj0
    simp [row, firstValue]
  | succ k ih =>
    intro j hj
    have htake : ∀ i (hi : i < ((row k).take (needed k)).length),
        ((row k).take (needed k))[i] = a (2 ^ ((k + 1) - 1) + (0 + i)) := by
      intro i hi
      rw [List.getElem_take]
      have hi' : i < (row k).length := by simp [List.length_take] at hi; omega
      simpa using ih i hi'
    have hp : aPow2m1 (k + 1) = a (2 ^ (k + 1) + 2 * 0 - 1) := by
      simpa using (aPow2m1_eq (k + 1) (Nat.succ_pos k)).symm
    have h := nextRowAux_spec (k + 1) (Nat.succ_pos k) ((row k).take (needed k)) 0 htake
      (aPow2m1 (k + 1)) hp j (by simpa [row] using hj)
    exact h.trans (by congr 1; omega)

private def buildRows : ℕ → List (List ℕ)
  | 0 => [[1]]
  | k + 1 =>
    let rs := buildRows k
    match rs with
    | [] => []
    | r :: _ => nextRowAux (r.take (needed k)) (aPow2m1 (k + 1)) :: rs

private lemma buildRows_head : ∀ k, (buildRows k).head? = some (row k) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [buildRows]
    cases h : buildRows k with
    | nil => simp [h] at ih
    | cons r rs =>
      simp only [h, List.head?_cons, Option.some.injEq] at ih
      subst ih
      rfl

private lemma buildRows_getElem? : ∀ k i, i ≤ k → (buildRows k)[k - i]? = some (row i) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst this
    rfl
  | succ k ih =>
    intro i hi
    have hhead := buildRows_head k
    cases h : buildRows k with
    | nil => simp [h] at hhead
    | cons r rs =>
      simp only [h, List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      by_cases hik : i = k + 1
      · subst hik
        simp [buildRows, h, row]
      · have hik' : i ≤ k := by omega
        have hsub : k + 1 - i = (k - i) + 1 := by omega
        rw [hsub]
        simp only [buildRows, h, List.getElem?_cons_succ]
        rw [← h]
        exact ih i hik'

private def allRows : List (List ℕ) := buildRows 26

private def witnesses : List (ℕ × ℕ × ℕ) :=
  [(301, 20, 2097), (304, 19, 787), (307, 19, 213), (310, 17, 205), (313, 19, 1413),
   (316, 24, 5621), (319, 20, 385), (322, 19, 241), (325, 20, 493), (328, 22, 2315),
   (331, 18, 429), (334, 17, 301), (337, 19, 1619), (340, 18, 257), (343, 19, 629),
   (346, 24, 4823), (349, 20, 1003), (352, 23, 3469), (355, 17, 167), (358, 24, 6095),
   (361, 18, 505), (364, 19, 319), (367, 19, 407), (370, 20, 287), (373, 18, 327),
   (376, 19, 517), (379, 18, 369), (382, 19, 1201), (385, 18, 205), (388, 22, 1499),
   (391, 19, 995), (394, 19, 469), (397, 14, 57), (400, 22, 1889), (403, 16, 81),
   (406, 20, 653), (409, 18, 691), (412, 18, 845), (415, 17, 437), (418, 22, 1397),
   (421, 21, 1169), (424, 20, 281), (427, 16, 199), (430, 20, 263), (433, 20, 1171),
   (436, 20, 1637), (439, 18, 157), (442, 19, 541), (445, 20, 441), (448, 19, 1189),
   (451, 21, 413), (454, 21, 721), (457, 16, 127), (460, 19, 1609), (463, 18, 121),
   (466, 23, 2659), (469, 18, 109), (472, 19, 337), (475, 17, 453), (478, 22, 2159),
   (481, 16, 43), (484, 18, 869), (487, 16, 19), (490, 16, 221), (493, 23, 3887),
   (496, 18, 413), (499, 22, 1467), (502, 19, 649), (505, 20, 331), (508, 26, 1151),
   (511, 18, 831), (514, 21, 1453), (517, 19, 489), (520, 20, 713), (523, 19, 1467),
   (526, 20, 2765), (529, 20, 1263), (532, 20, 2435), (535, 19, 245), (538, 18, 245),
   (541, 21, 1377), (544, 21, 1195), (547, 20, 2377), (550, 21, 1069), (553, 23, 1623),
   (556, 20, 2057), (559, 19, 1025), (562, 19, 1225), (565, 20, 231), (568, 23, 4567),
   (571, 23, 1151), (574, 23, 4807), (577, 19, 1121), (580, 19, 1825), (583, 22, 931),
   (586, 22, 2165), (589, 23, 881), (592, 23, 3637), (595, 20, 501), (598, 24, 2309)]

private def checkWit (rs : List (List ℕ)) (w : ℕ × ℕ × ℕ) : Bool :=
  let (m, k, j) := w
  k ≤ 26 &&
  match rs[26 - k]? with
  | some r => r[j]? == some m
  | none => false

private def checkAll : Bool :=
  witnesses.all (checkWit allRows) &&
  (List.range 601).all fun m =>
    !(300 < m && m % 3 == 1) || witnesses.any (fun w => w.1 == m)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
private lemma checkAll_true : checkAll = true := by decide +kernel

private theorem covers : ∀ m : ℕ, 300 < m → m ≤ 600 → m % 3 = 1 →
    ∃ n : ℕ, 0 < n ∧ a n = m := by
  intro m hm0 hm600 hm3
  have ⟨hW, hC⟩ := Bool.and_eq_true_iff.mp checkAll_true
  have hm_mem : m ∈ List.range 601 := List.mem_range.mpr (by omega)
  have hcov := List.all_eq_true.mp hC m hm_mem
  have hcond : (300 < m && m % 3 == 1) = true := by simp [hm0, hm3]
  simp only [hcond, Bool.not_true, Bool.false_or] at hcov
  obtain ⟨⟨m', k, j⟩, hw_mem, hm_eq⟩ := List.any_eq_true.mp hcov
  have hm' : m' = m := by simpa using hm_eq
  rw [hm'] at hw_mem
  have hchk := List.all_eq_true.mp hW (m, k, j) hw_mem
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hk26, hmatch⟩ := hchk
  have hrow : allRows[26 - k]? = some (row k) := buildRows_getElem? 26 k hk26
  rw [hrow] at hmatch
  simp only [beq_iff_eq] at hmatch
  obtain ⟨hj, hget⟩ := List.getElem?_eq_some_iff.mp hmatch
  refine ⟨2 ^ k + j, by have := Nat.two_pow_pos k; omega, ?_⟩
  rw [← row_spec k j hj, hget]

end CubeA109671Mid

theorem OMA.solution : OMA.R_OeisA109671_conjecture_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro m h0 h1 hm _ _
  exact CubeA109671Mid.covers m h0 h1 hm
