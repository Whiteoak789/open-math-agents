import OMAReductions.R_oeis_a374068_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- Source: https://oeis.org/A374068 (Spezia, statement formalized by @jarrettbranch)

/-!
# Isolate mixed thresholds in the weighted remainder for A374068

Here N = n+1 and r counts positive thresholds. A threshold t admits the
largest n-t ranks. There are three further contributions to the surplus.

* In a saturated block, 2k labels request the largest k ranks and at most
  three other thresholds are positive. H1 works if N is at least
  max(3k+1, 2k+18) and some positive threshold admits more than
  2k+3 ranks. When N is at least 8k+11, H3 covers the other case.
* A broad profile gives every positive threshold many permitted ranks.
* A top profile uses only the largest k ranks for positive thresholds,
  with enough room at the ends or at least 2k positive thresholds.

Only the part outside all three classes is left for the last inequality.
The classes can overlap. Their union is counted once, and its net surplus
is added to the earlier allowance. The last inequality remains open.
-/

namespace OMA.R_oeis_a374068_R1_H2_R1_H2_R1_H4_R1_H4_R1
open Finset OMA.S_oeis_a374068
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
    let W := fun (τ : Equiv.Perm (Fin n)) (f : Fin (n+1) → Fin n) =>
      ∑ π ∈ (derangements (Fin (n+1))).toFinset, ∑ x : Equiv.Perm (Fin (n+1)), ∏ i,
        let a := (x i).val
        let b := (π (x i)).val
        let r := if x i = π (x i) then 0 else
          if e : a-b+(b-a)-1 < n then (τ ⟨a-b+(b-a)-1,e⟩).val+1 else 0
        if (f i).val < r then 1 else 0
    ∀ f : Fin (n+1) → Fin n,
      let r := (univ.filter fun i => 0 < (f i).val).card
      ∀ k : ℕ, 0 < k → 3*k ≤ n → 2*k+18 ≤ n+1 → r ≤ 2*k+3 →
        2*k ≤ (univ.filter fun i => n ≤ (f i).val+k).card →
        (∃ i, 0 < (f i).val ∧ (f i).val + (2*k+3) < n) →
        W (Equiv.refl _) f ≤ W σ f

def H2 : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
    let W := fun (τ : Equiv.Perm (Fin n)) (f : Fin (n+1) → Fin n) =>
      ∑ π ∈ (derangements (Fin (n+1))).toFinset, ∑ x : Equiv.Perm (Fin (n+1)), ∏ i,
        let a := (x i).val
        let b := (π (x i)).val
        let r := if x i = π (x i) then 0 else
          if e : a-b+(b-a)-1 < n then (τ ⟨a-b+(b-a)-1,e⟩).val+1 else 0
        if (f i).val < r then 1 else 0
    ∀ f : Fin (n+1) → Fin n,
      let r := (univ.filter fun i => 0 < (f i).val).card
      4 ≤ r → (∀ i, 0 < (f i).val → 2*(r-1)*(r-1+6)-3 ≤ n-(f i).val) →
        W (Equiv.refl _) f ≤ W σ f

def H3 : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)),
    let W := fun (τ : Equiv.Perm (Fin n)) (f : Fin (n+1) → Fin n) =>
      ∑ π ∈ (derangements (Fin (n+1))).toFinset, ∑ x : Equiv.Perm (Fin (n+1)), ∏ i,
        let a := (x i).val
        let b := (π (x i)).val
        let r := if x i = π (x i) then 0 else
          if e : a-b+(b-a)-1 < n then (τ ⟨a-b+(b-a)-1,e⟩).val+1 else 0
        if (f i).val < r then 1 else 0
    ∀ f : Fin (n+1) → Fin n,
      let r := (univ.filter fun i => 0 < (f i).val).card
      ∀ k : ℕ, 0 < k → 2*k ≤ n+1 → (2*k + 2*r ≤ n+2 ∨ 2*k ≤ r) →
        (∀ i, (f i).val ≠ 0 → n ≤ (f i).val+k) →
        W (Equiv.refl _) f ≤ W σ f

def H4 : Prop :=
  ∀ (n:ℕ) (σ:Equiv.Perm (Fin n)), 8≤n →
  let A:=Fin n
  let B:=Fin (n+1)
  let I:=Equiv.refl A
  let W:=fun (τ:Equiv.Perm (A)) (f:B → A) =>
    ∑ π ∈ (derangements (B)).toFinset, ∑ x:Equiv.Perm (B), ∏ i,
      let a:=(x i).val
      let b:=(π (x i)).val
      let r:=if x i = π (x i) then 0 else
        if e:a-b+(b-a)-1<n then (τ ⟨a-b+(b-a)-1,e⟩).val+1 else 0
      if (f i).val<r then 1 else 0
  let P:=Nat.nth Nat.Prime
  let G:=fun f:B → A => ∏ i,
    if (f i).val = 0 then P 0 else P (f i).val - P ((f i).val-1)
  let K:=fun f:B → A =>
    4≤(univ.filter fun i => 0<(f i).val).card ∧
    (∀ S:Finset (B), 2*(∑ i ∈ S, ((f i).val+1))+S.card^2≤2*S.card*(n+1)) ∧
    ∃ i d, f i≤d ∧ σ d<f i
  let L₀:=fun τ => ∑ f with ¬ K f, W τ f*G f
  let g:=L₀ σ - L₀ I
  let hit:=fun f:B → A =>
    let r:=(univ.filter fun i => 0<(f i).val).card
    (∃ k:ℕ, 0<k ∧ 3*k≤n ∧ 2*k+18≤n+1 ∧ r≤2*k+3 ∧
      2*k≤(univ.filter fun i => n≤(f i).val+k).card ∧
      ∃ i, 0<(f i).val ∧ (f i).val+(2*k+3)<n) ∨
    (∀ i, 0<(f i).val → 2*(r-1)*(r-1+6)-3≤n-(f i).val) ∨
    (∃ k:ℕ, 0<k ∧ 2*k≤n+1 ∧ (2*k+2*r≤n+2 ∨ 2*k≤r) ∧
      ∀ i, (f i).val ≠ 0 → n≤(f i).val+k)
  let F:=univ.filter K
  let D:=fun τ => ∑ f ∈ F.filter hit, W τ f*G f
  let R:=fun τ => ∑ f ∈ F.filter (fun f => ¬hit f), W τ f*G f
  let C:=fun τ => (toeplitz n τ).permanent
  let ok:=fun τ => Nat.card (derangements (B)) ^ n *
    (∏ i, ∏ j ∈ univ.erase i, toeplitz n τ j i)<C I ^ n
  let M:=P (n-1)
  let U:=univ.filter (fun k:A => ∃ j:A, k.val+1 = j.val ∧ σ j<σ k)
  let V:=fun a => ∑ k ∈ U.erase a,
    if h:k.val+1<n then P (σ k).val - P (σ ⟨k.val+1,h⟩).val else 0
  ok σ →
  (∃ i j:A, i<j ∧ j.val+1<n ∧ σ j<σ i) →
  (∀ a b:A, a<b → σ b<σ a → C σ<C (σ*Equiv.swap a b)) →
  (∀ a b:A, ok (σ*Equiv.swap a b) → C σ≤C (σ*Equiv.swap a b)) →
  (∀ a b:A, a.val+1 = b.val → σ b<σ a →
    let L:=n - b.val
    ∀ t q:ℕ, q+4*t+11≤n →
      q*(P t*P t)≤(L+1)*((L+4)*M+V a)*M) →
  0<g →
  R I≤R σ+(g+(D σ - D I))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a374068_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro block broad top compare n σ hn
  dsimp only
  intro live inv stuck swaps drops pos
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
  let screened := fun f : Fin (n+1) → Fin n =>
    let r := (univ.filter fun i => 0 < (f i).val).card
    (∃ k : ℕ, 0 < k ∧ 3*k ≤ n ∧ 2*k+18 ≤ n+1 ∧ r ≤ 2*k+3 ∧
      2*k ≤ (univ.filter fun i => n ≤ (f i).val+k).card ∧
      ∃ i, 0 < (f i).val ∧ (f i).val + (2*k+3) < n) ∨
    (∀ i, 0 < (f i).val → 2*(r-1)*(r-1+6)-3 ≤ n-(f i).val) ∨
    (∃ k : ℕ, 0 < k ∧ 2*k ≤ n+1 ∧ (2*k + 2*r ≤ n+2 ∨ 2*k ≤ r) ∧
      ∀ i, (f i).val ≠ 0 → n ≤ (f i).val+k)
  let added := fun τ => ∑ f ∈ (univ.filter K).filter screened, W τ f * G f
  let mixed := fun τ => ∑ f ∈ (univ.filter K).filter (fun f => ¬screened f), W τ f * G f
  change 0 < gain at pos
  change rest (Equiv.refl _) ≤ rest σ + gain
  have cmp : added (Equiv.refl _) ≤ added σ := by
    apply sum_le_sum
    intro f hf
    obtain ⟨hk,ok⟩ := mem_filter.mp hf
    have r := (mem_filter.mp hk).2.1
    apply Nat.mul_le_mul_right
    rcases ok with ⟨k,hk,hgap,hN,hr,hc,low⟩|wide|⟨k,hk,hN,room,allow⟩
    · exact block n σ f k hk hgap hN hr hc low
    · exact broad n σ f r wide
    exact top n σ f k hk hN room allow
  have split (τ : Equiv.Perm (Fin n)) : added τ + mixed τ = rest τ :=
    sum_filter_add_sum_filter_not (univ.filter K) screened (fun f => W τ f * G f)
  have cost : mixed (Equiv.refl _) ≤ mixed σ + (gain + (added σ - added (Equiv.refl _))) :=
    compare n σ hn live inv stuck swaps drops pos
  rw [← split,← split]
  omega

end OMA.R_oeis_a374068_R1_H2_R1_H2_R1_H4_R1_H4_R1
