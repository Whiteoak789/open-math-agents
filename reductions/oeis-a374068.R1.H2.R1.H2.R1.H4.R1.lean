import OMAReductions.R_oeis_a374068_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- Source: https://oeis.org/A374068 (Spezia, statement formalized by @jarrettbranch)

/-!
# Separate the contributions of sparse thresholds in prime Toeplitz permanents

A label with threshold t can use a cell of rank at least t, counting ranks
from zero and excluding the main diagonal. W counts placements of distinct
labels using each row and column once. G is the product of successive prime
increments. The factor (n+1)! in the expansion counts labelings.

The sparse contribution has a strictly positive surplus for any nonidentity
order. A loss elsewhere needs both an actual crossing of a threshold and
enough total distance on every subset. The last step allows the remaining
thresholds to lose, but by at most the surplus already earned.
-/

namespace OMA.R_oeis_a374068_R1_H2_R1_H2_R1_H4_R1
open Finset OMA.S_oeis_a374068
open scoped Classical

-- Exact expansion, with positive coefficients.
def H1 : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
    let W := fun (τ : Equiv.Perm (Fin n)) (f : Fin (n+1) → Fin n) =>
      ∑ π ∈ (derangements (Fin (n+1))).toFinset, ∑ x : Equiv.Perm (Fin (n+1)), ∏ i,
        let a := (x i).val
        let b := (π (x i)).val
        let r := if x i = π (x i) then 0 else
          if e : a-b+(b-a)-1 < n then (τ ⟨a-b+(b-a)-1,e⟩).val+1 else 0
        if (f i).val < r then 1 else 0
    let P := Nat.nth Nat.Prime
    let G := fun f : Fin (n+1) → Fin n => ∏ i,
      if (f i).val = 0 then P 0 else P (f i).val - P ((f i).val-1)
    (∀ f, 0 < G f) ∧ (∑ f, W σ f * G f) =
      Fintype.card (Equiv.Perm (Fin (n+1))) * (toeplitz n σ).permanent

-- All contributions with at most three nonzero labels, including strict gain.
def H2 : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), 6 ≤ n →
    let W := fun (τ : Equiv.Perm (Fin n)) (f : Fin (n+1) → Fin n) =>
      ∑ π ∈ (derangements (Fin (n+1))).toFinset, ∑ x : Equiv.Perm (Fin (n+1)), ∏ i,
        let a := (x i).val
        let b := (π (x i)).val
        let r := if x i = π (x i) then 0 else
          if e : a-b+(b-a)-1 < n then (τ ⟨a-b+(b-a)-1,e⟩).val+1 else 0
        if (f i).val < r then 1 else 0
    let few := fun f : Fin (n+1) → Fin n => (univ.filter fun i => 0 < (f i).val).card ≤ 3
    (∀ f, few f → W (Equiv.refl _) f ≤ W σ f) ∧
    (σ ≠ Equiv.refl _ → ∃ f, few f ∧ W (Equiv.refl _) f < W σ f)

-- Every loss requires a changed threshold and a family of distance bounds.
def H3 : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
    let W := fun (τ : Equiv.Perm (Fin n)) (f : Fin (n+1) → Fin n) =>
      ∑ π ∈ (derangements (Fin (n+1))).toFinset, ∑ x : Equiv.Perm (Fin (n+1)), ∏ i,
        let a := (x i).val
        let b := (π (x i)).val
        let r := if x i = π (x i) then 0 else
          if e : a-b+(b-a)-1 < n then (τ ⟨a-b+(b-a)-1,e⟩).val+1 else 0
        if (f i).val < r then 1 else 0
    ∀ f, W σ f < W (Equiv.refl _) f →
      (∀ S : Finset (Fin (n+1)), 2*(∑ i ∈ S, ((f i).val+1)) + S.card^2 ≤ 2*S.card*(n+1)) ∧
      ∃ i d, f i ≤ d ∧ σ d < f i

-- Compare the remaining weighted counts at strict inversion minima.
def H4 : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), 8 ≤ n →
    let W := fun (τ : Equiv.Perm (Fin n)) (f : Fin (n+1) → Fin n) =>
      ∑ π ∈ (derangements (Fin (n+1))).toFinset, ∑ x : Equiv.Perm (Fin (n+1)), ∏ i,
        let a := (x i).val
        let b := (π (x i)).val
        let r := if x i = π (x i) then 0 else
          if e : a-b+(b-a)-1 < n then (τ ⟨a-b+(b-a)-1,e⟩).val+1 else 0
        if (f i).val < r then 1 else 0
    let P := Nat.nth Nat.Prime
    let G := fun f : Fin (n+1) → Fin n => ∏ i,
      if (f i).val = 0 then P 0 else P (f i).val - P ((f i).val-1)
    let K := fun f : Fin (n+1) → Fin n =>
      4 ≤ (univ.filter fun i => 0 < (f i).val).card ∧
      (∀ S : Finset (Fin (n+1)), 2*(∑ i ∈ S, ((f i).val+1)) + S.card^2 ≤ 2*S.card*(n+1)) ∧
      ∃ i d, f i ≤ d ∧ σ d < f i
    let rest := fun τ => ∑ f with K f, W τ f * G f
    let safe := fun τ => ∑ f with ¬ K f, W τ f * G f
    let gain := safe σ - safe (Equiv.refl _)
    let cost := fun τ => (toeplitz n τ).permanent
    let live := fun τ => Nat.card (derangements (Fin (n+1))) ^ n *
      (∏ i, ∏ j ∈ univ.erase i, toeplitz n τ j i) < cost (Equiv.refl _) ^ n
    let M := P (n-1)
    let drops := univ.filter (fun k : Fin n => ∃ j : Fin n, k.val+1 = j.val ∧ σ j < σ k)
    let V := fun a => ∑ k ∈ drops.erase a,
      if h : k.val+1 < n then P (σ k).val - P (σ ⟨k.val+1,h⟩).val else 0
    live σ →
    (∃ i j : Fin n, i < j ∧ j.val+1 < n ∧ σ j < σ i) →
    (∀ a b : Fin n, a < b → σ b < σ a → cost σ < cost (σ * Equiv.swap a b)) →
    (∀ a b : Fin n, live (σ * Equiv.swap a b) → cost σ ≤ cost (σ * Equiv.swap a b)) →
    (∀ a b : Fin n, a.val+1 = b.val → σ b < σ a →
      let L := n - b.val
      ∀ t q : ℕ, q + 4*t + 11 ≤ n →
        q*(P t * P t) ≤ (L+1)*((L+4)*M + V a)*M) →
    0 < gain → rest (Equiv.refl _) ≤ rest σ + gain

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a374068_R1_H2_R1_H2_R1.H4 := by
  intro expand sparse cut compare n σ hn
  dsimp only
  intro live inv stuck swaps drops
  let W := fun (τ : Equiv.Perm (Fin n)) (f : Fin (n+1) → Fin n) =>
    ∑ π ∈ (derangements (Fin (n+1))).toFinset, ∑ x : Equiv.Perm (Fin (n+1)), ∏ i,
      let a := (x i).val
      let b := (π (x i)).val
      let r := if x i = π (x i) then 0 else
        if e : a-b+(b-a)-1 < n then (τ ⟨a-b+(b-a)-1,e⟩).val+1 else 0
      if (f i).val < r then 1 else 0
  let P := Nat.nth Nat.Prime
  let G := fun f : Fin (n+1) → Fin n => ∏ i,
    if (f i).val = 0 then P 0 else P (f i).val - P ((f i).val-1)
  let K := fun f : Fin (n+1) → Fin n =>
    4 ≤ (univ.filter fun i => 0 < (f i).val).card ∧
    (∀ S : Finset (Fin (n+1)), 2*(∑ i ∈ S, ((f i).val+1)) + S.card^2 ≤ 2*S.card*(n+1)) ∧
    ∃ i d, f i ≤ d ∧ σ d < f i
  let rest := fun τ => ∑ f with K f, W τ f * G f
  let safe := fun τ => ∑ f with ¬ K f, W τ f * G f
  let gain := safe σ - safe (Equiv.refl _)
  have ne : σ ≠ Equiv.refl _ := by
    intro he
    obtain ⟨i,j,lt,_,lt'⟩ := inv
    rw [he,Equiv.refl_apply,Equiv.refl_apply] at lt'
    exact lt.asymm lt'
  have few := sparse n σ (by omega)
  obtain ⟨g,fewg,strict⟩ := few.2 ne
  have safe_g : ¬ K g := by
    intro h
    exact (show 3 < (univ.filter fun i => 0 < (g i).val).card from h.1).not_ge fewg
  have paid (f) (ok : ¬ K f) : W (Equiv.refl _) f ≤ W σ f := by
    by_contra! less
    have big : 4 ≤ (univ.filter fun i => 0 < (f i).val).card := by
      by_contra! small
      exact less.not_ge (few.1 f (by omega))
    exact ok ⟨big,cut n σ f less⟩
  have pos : 0 < gain := by
    apply Nat.sub_pos_of_lt
    apply sum_lt_sum
    · exact fun f h => Nat.mul_le_mul_right _ (paid f (mem_filter.mp h).2)
    exact ⟨g,mem_filter.mpr ⟨mem_univ _,safe_g⟩,
      Nat.mul_lt_mul_of_pos_right strict ((expand n σ).1 g)⟩
  have rem : rest (Equiv.refl _) ≤ rest σ + gain :=
    compare n σ hn live inv stuck swaps drops pos
  have split (τ : Equiv.Perm (Fin n)) :
      rest τ + safe τ = Fintype.card (Equiv.Perm (Fin (n+1))) * (toeplitz n τ).permanent := by
    rw [show rest τ + safe τ = ∑ f, W τ f * G f from sum_filter_add_sum_filter_not univ K _]
    exact (expand n τ).2
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α:=Equiv.Perm (Fin (n+1))))
  rw [← split,← split]
  unfold gain at pos rem
  omega

end OMA.R_oeis_a374068_R1_H2_R1_H2_R1_H4_R1
