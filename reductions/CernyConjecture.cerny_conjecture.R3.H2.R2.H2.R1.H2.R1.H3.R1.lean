import OMAReductions.R_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @signal-y-observatory
-- Prior reduction: @bigdegenenergy PR #401516; pair carrier and paid return from Affinity.
open Finset BigOperators
namespace OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (g : Finset Q → ℕ),
    let A (f : Q → Q) := ∀ S, g S ≤ g (S.image f) + 1
    (∀ P : Finset Q, P.card = 2 → ∃ f, A f ∧ g (P.image f) < g P) →
    ∃ B : Finset (Q → Q), B.card ≤ (Fintype.card Q).choose 2 ∧
      (∀ f ∈ B, A f) ∧
      (∀ P : Finset Q, P.card = 2 → ∃ f ∈ B, g (P.image f) + 1 = g P)

theorem select_pair_maps : H1 := by
  classical
  intro Q instF instD g A down
  let P : Finset (Finset Q) := (Finset.univ : Finset Q).powersetCard 2
  have pickExists : ∀ S : ↥P, ∃ f, A f ∧ g (S.val.image f) < g S.val := by
    intro S
    exact down S.val (Finset.mem_powersetCard.mp S.property).2
  let pick : ↥P → (Q → Q) := fun S => Classical.choose (pickExists S)
  let B := P.attach.image pick
  refine ⟨B, ?_, ?_, ?_⟩
  · calc
      B.card ≤ P.attach.card := Finset.card_image_le
      _ = (Fintype.card Q).choose 2 := by simp [P]
  · intro f hf
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hf
    exact (Classical.choose_spec (pickExists S)).1
  · intro S hS
    let v : ↥P := ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩⟩
    refine ⟨pick v, Finset.mem_image.mpr ⟨v, Finset.mem_attach _ _, rfl⟩, ?_⟩
    have ht := Classical.choose_spec (pickExists v)
    have hd : g (S.image (pick v)) < g S := ht.2
    have hl : g S ≤ g (S.image (pick v)) + 1 := ht.1 S
    omega

def H2 : Prop :=
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q], 7 ≤ Fintype.card Q →
  ∀ g : Finset Q → ℕ, (∀ S, g S = 0 ↔ S.card ≤ 1) → Monotone g →
  let n := Fintype.card Q
  let A (f : Q → Q) := ∀ S, g S ≤ g (S.image f) + 1
  (∀ S, 1 < S.card → ∃ f, A f ∧ g (S.image f) < g S) →
  (∀ L : Finset Q, L.Nonempty → (∀ f, A f → ∀ x ∈ L, f x ∈ L) → L = univ) →
  (∀ S, g S < 2^n) →
  (∀ f, A f → let r := (univ.image f).card
              5 ≤ r ∧ (n-1)^2+n+1 < 2^(r-1)*(n-r+3)) →
  (¬ ∃ (L : Finset (Q → Q)) (w : (Q → Q) → ℕ),
    (∀ f ∈ L, A f ∧ 0 < w f) ∧
    (∃ u : List (Q → Q), (∀ f ∈ u, f ∈ L) ∧
      (univ.image (fun x => u.foldl (fun y f => f y) x)).card ≤ 1) ∧
    ∀ y : Q, ∑ f ∈ L, w f * (univ.filter (fun x => f x = y)).card = ∑ f ∈ L, w f) →
  (¬ ∃ σ : Equiv.Perm Q, σ.IsCycle ∧ σ.support = univ ∧ A σ) →
  let C (m : ℕ) := if m ≤ 6 then (m+1).choose 3 else (m-1)^2
  ∀ q : Q,
  let M : DFA {f // A f} Q := ⟨fun x a => a.val x,q,∅⟩
  let e := M.evalFrom
  ((∀ x y, x ≠ y → ∃ w, n < g {e x w,e y w}) ∧
  (∀ x y z, x ≠ y → ∀ f, A f → ∃ w, e x w = z ∧ f (e y w) ≠ f z) ∧
  (∀ E : Finset (Finset Q), E.Nonempty → (∀ P ∈ E, P.card = 2) →
    (∀ f, A f → ∀ P ∈ E, 1 < (P.image f).card → P.image f ∈ E) →
    3*(n-1) < 2*E.card) ∧
  (∃ x y : Q, x ≠ y ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (p : Q → I),
    Function.Surjective p → Fintype.card I < n →
    (∀ f, A f → ∀ a b, p a = p b → p (f a) = p (f b)) →
    let m := Fintype.card I
    let F := fun i => univ.filter (fun a => p a = i)
    let d := (univ.biUnion fun i => (F i).powersetCard 2).card
    p x = p y ∧ ∀ i, 7 ≤ (F i).card ∧ ∀ j, 1 ≤ j → j ≤ (F i).card →
      (n-1)^2+n+2 < 2^((F i).card-j)*(C m+(m-1)+(n-(F i).card)+2)+(j-1)*d+j)) →
  ∀ B : Finset (Q → Q), B.card ≤ n.choose 2 →
  (∀ f ∈ B, A f) →
  (∀ P : Finset Q, P.card = 2 → ∃ f ∈ B, g (P.image f) + 1 = g P) →
  ∃ u : List (Q → Q), (∀ f ∈ u, f ∈ B) ∧
    let T := univ.image (fun x => u.foldl (fun y f => f y) x)
    T.card ≤ 2 ∧ u.length + g T ≤ (n-1)^2

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1_H2_R1.H3 := by
  classical
  intro h1 h2 Q instF instD small g zero mono n A down strong finite rank noBal noCycle C q M e rest
  obtain ⟨B, cap, allowed, descent⟩ := h1 Q g (fun P hp => down P (by omega))
  obtain ⟨u, legal, tail⟩ := h2 Q small g zero mono down strong finite rank noBal noCycle q rest B cap allowed descent
  have cost : ∀ (w : List (Q → Q)) (S : Finset Q), (∀ f ∈ w, A f) →
      g S ≤ g (S.image (fun x => w.foldl (fun y f => f y) x)) + w.length := by
    intro w
    induction w with
    | nil => intro S hw; simp
    | cons f w ih =>
      intro S hw
      have af := hw f (by simp)
      have hw' : ∀ a ∈ w, A a := fun a ha => hw a (by simp [ha])
      have h₀ := af S
      have h₁ := ih (S.image f) hw'
      simp [Finset.image_image, Function.comp_def, List.foldl_cons] at h₁ ⊢
      omega
  have h := cost u (Finset.univ : Finset Q) (fun f hf => allowed f (legal f hf))
  exact le_trans h (by simpa [Nat.add_comm, n] using tail.2)

#print axioms select_pair_maps
#print axioms main
end OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1_H2_R1_H3_R1
