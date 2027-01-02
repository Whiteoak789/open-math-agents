-- corrects: arxiv-1806.11180
import Mathlib

/-!
# Is elementary transfinite recursion preserved by forcing?

Source: https://arxiv.org/abs/1806.11180 , J. D. Hamkins and W. H. Woodin, Open class determinacy is
preserved by forcing, Question 1: "Is ETR preserved by forcing?" The abstract: "Meanwhile, it remains
open whether ETR is preserved by all forcing, including the forcing merely to add a Cohen real."

**What was wrong.** The first statement was Theorem 4, a known theorem of GBC⁻: every well-founded
class relation has a ranking. There was no ETR and no forcing in it.

**What changed.** Question 1 is stated in the affirmative form, for set forcing.

Notes.
* The source: "One naturally expects affirmative answers". Set forcing includes the forcing to add
  a Cohen real. The source asks Question 1 also for class forcing; that is not stated here.
* A model is a type of sets with a membership relation and a family of classes. `GBCMinus` is taken
  from the first statement; `HasPowersets` is the power set axiom, so together they are GBC.
* ETR is stated as in Section 2: for a class well-order Γ and a first-order formula φ with class
  parameters there is a class S ⊆ Γ × V with S_γ = {x | φ(x, S↾γ, Z)} for all γ. `OpDef` lists the
  first-order formulas in which the class S↾γ, a binary relation, can occur.
* `IsForcingExtension` is the definition of V[G]: there is a partial order P with a largest element,
  which is a set of the ground model; G is a filter on P that meets each dense subset of P that is
  in the ground model; each set of the ground model is used as a name, with the value
  val(σ) = {val(τ) | (τ, p) ∈ σ, p ∈ G}; the sets of V[G] are the values of the names that are sets,
  and the classes of V[G] are the values of the names that are classes.
* The extension is a model of GBC⁻ by the forcing theorem. This is a hypothesis here, so that the
  recursion for the values of names, whose solution is a class of V[G], has only one solution.
* Known: ETR is preserved by countably strategically closed pre-tame class forcing, and ETR_Γ for a
  fixed class well-order Γ is preserved by pre-tame class forcing (Main Theorem of the source).
-/

namespace OMA.S_arxiv_1806_11180_c2

/-- First-order definable `k`-ary predicates over `(M, mem)` with class parameters in `classes`
(and no quantification over classes). -/
inductive FODef {M : Type*} (mem : M → M → Prop) (classes : Set (Set M)) :
    {k : ℕ} → ((Fin k → M) → Prop) → Prop
  | mem {k : ℕ} (i j : Fin k) : FODef mem classes (fun ρ => mem (ρ i) (ρ j))
  | eq {k : ℕ} (i j : Fin k) : FODef mem classes (fun ρ => ρ i = ρ j)
  | cls {k : ℕ} (A : Set M) (hA : A ∈ classes) (i : Fin k) :
      FODef mem classes (fun ρ => ρ i ∈ A)
  | not {k : ℕ} {p : (Fin k → M) → Prop} :
      FODef mem classes p → FODef mem classes (fun ρ => ¬ p ρ)
  | and {k : ℕ} {p q : (Fin k → M) → Prop} :
      FODef mem classes p → FODef mem classes q →
      FODef mem classes (fun ρ => p ρ ∧ q ρ)
  | ex {k : ℕ} {p : (Fin (k + 1) → M) → Prop} :
      FODef mem classes p → FODef mem classes (fun ρ => ∃ x : M, p (Fin.cons x ρ))

/-- `p` is the Kuratowski ordered pair `(x, y)` in `(M, mem)`. -/
def IsKPair {M : Type*} (mem : M → M → Prop) (p x y : M) : Prop :=
  ∃ a b : M,
    (∀ z : M, mem z a ↔ z = x) ∧
    (∀ z : M, mem z b ↔ z = x ∨ z = y) ∧
    (∀ z : M, mem z p ↔ z = a ∨ z = b)

/-- Membership of the ordered pair `(x, y)` in a class relation `R`. -/
def RelMem {M : Type*} (mem : M → M → Prop) (R : Set M) (x y : M) : Prop :=
  ∃ p : M, p ∈ R ∧ IsKPair mem p x y

/-- `R` is a binary class relation on `X`: every element of `R` is an ordered pair of elements of `X`. -/
def IsClassRelOn {M : Type*} (mem : M → M → Prop) (R X : Set M) : Prop :=
  ∀ p : M, p ∈ R → ∃ x y : M, x ∈ X ∧ y ∈ X ∧ IsKPair mem p x y

/-- `R` is a (non-strict) class well-order on `X`. -/
def IsClassWellOrder {M : Type*} (mem : M → M → Prop) (classes : Set (Set M))
    (R X : Set M) : Prop :=
  IsClassRelOn mem R X ∧
  (∀ x : M, x ∈ X → RelMem mem R x x) ∧
  (∀ x y : M, x ∈ X → y ∈ X → RelMem mem R x y → RelMem mem R y x → x = y) ∧
  (∀ x y z : M, x ∈ X → y ∈ X → z ∈ X → RelMem mem R x y → RelMem mem R y z → RelMem mem R x z) ∧
  (∀ x y : M, x ∈ X → y ∈ X → RelMem mem R x y ∨ RelMem mem R y x) ∧
  (∀ Y : Set M, Y ∈ classes → Y ⊆ X → Y.Nonempty →
    ∃ m : M, m ∈ Y ∧ ∀ y : M, y ∈ Y → RelMem mem R m y)

/-- Axioms of GBC- (Gödel-Bernays set theory without powerset, with a global class well-order). -/
structure GBCMinus (M : Type*) (mem : M → M → Prop) (classes : Set (Set M)) : Prop where
  ext : ∀ x y : M, (∀ z : M, mem z x ↔ mem z y) → x = y
  empty : ∃ e : M, ∀ z : M, ¬ mem z e
  pair : ∀ x y : M, ∃ p : M, ∀ z : M, mem z p ↔ z = x ∨ z = y
  union : ∀ x : M, ∃ u : M, ∀ z : M, mem z u ↔ ∃ y : M, mem y x ∧ mem z y
  infinity : ∃ ω : M,
    (∃ e : M, mem e ω ∧ ∀ z : M, ¬ mem z e) ∧
    (∀ x : M, mem x ω → ∃ sx : M, mem sx ω ∧ ∀ z : M, mem z sx ↔ mem z x ∨ z = x)
  foundation : ∀ x : M, (∃ z : M, mem z x) → ∃ y : M, mem y x ∧ ∀ z : M, mem z y → ¬ mem z x
  class_comp : ∀ {k : ℕ} (p : (Fin (k + 1) → M) → Prop),
    FODef mem classes p → ∀ ρ : Fin k → M, {x : M | p (Fin.cons x ρ)} ∈ classes
  class_replacement : ∀ F : Set M, F ∈ classes →
    (∀ x y₁ y₂ : M, RelMem mem F x y₁ → RelMem mem F x y₂ → y₁ = y₂) →
    ∀ a : M, ∃ b : M, ∀ y : M, mem y b ↔ ∃ x : M, mem x a ∧ RelMem mem F x y
  global_well_order : ∃ lt : Set M, lt ∈ classes ∧ IsClassWellOrder mem classes lt Set.univ

/-- The power set axiom. -/
def HasPowersets {M : Type*} (mem : M → M → Prop) : Prop :=
  ∀ x : M, ∃ y : M, ∀ z : M, mem z y ↔ ∀ w : M, mem w z → mem w x

/-- The operators given by first-order formulas over `(M, mem)` with class parameters in `classes`,
in which a binary relation `U` can occur. -/
inductive OpDef {M : Type*} (mem : M → M → Prop) (classes : Set (Set M)) :
    {k : ℕ} → ((M → M → Prop) → (Fin k → M) → Prop) → Prop
  | rel {k : ℕ} (i j : Fin k) : OpDef mem classes (fun U ρ => U (ρ i) (ρ j))
  | mem {k : ℕ} (i j : Fin k) : OpDef mem classes (fun _ ρ => mem (ρ i) (ρ j))
  | eq {k : ℕ} (i j : Fin k) : OpDef mem classes (fun _ ρ => ρ i = ρ j)
  | cls {k : ℕ} (A : Set M) (hA : A ∈ classes) (i : Fin k) :
      OpDef mem classes (fun _ ρ => ρ i ∈ A)
  | not {k : ℕ} {p : (M → M → Prop) → (Fin k → M) → Prop} :
      OpDef mem classes p → OpDef mem classes (fun U ρ => ¬ p U ρ)
  | and {k : ℕ} {p q : (M → M → Prop) → (Fin k → M) → Prop} :
      OpDef mem classes p → OpDef mem classes q →
      OpDef mem classes (fun U ρ => p U ρ ∧ q U ρ)
  | ex {k : ℕ} {p : (M → M → Prop) → (Fin (k + 1) → M) → Prop} :
      OpDef mem classes p → OpDef mem classes (fun U ρ => ∃ x : M, p U (Fin.cons x ρ))

/-- The principle ETR of elementary transfinite recursion. `leΓ` is the class well-order on `Γ`, and
`U α y` says that `y` is in the section `S_α` and `α` is strictly below `γ`. -/
def ETR {M : Type*} (mem : M → M → Prop) (classes : Set (Set M)) : Prop :=
  ∀ Γ leΓ : Set M, Γ ∈ classes → leΓ ∈ classes → IsClassWellOrder mem classes leΓ Γ →
    ∀ (k : ℕ) (φ : (M → M → Prop) → (Fin (k + 1) → M) → Prop), OpDef mem classes φ →
      ∀ ρ : Fin k → M, ∃ S : Set M, S ∈ classes ∧
        (∀ s : M, s ∈ S → ∃ γ x : M, γ ∈ Γ ∧ IsKPair mem s γ x) ∧
        ∀ γ : M, γ ∈ Γ → ∀ x : M, RelMem mem S γ x ↔
          φ (fun α y => RelMem mem leΓ α γ ∧ α ≠ γ ∧ RelMem mem S α y) (Fin.cons x ρ)

/-- `p ≤ q` for the order `leP`, a set of ordered pairs. -/
def CondLE {M : Type*} (mem : M → M → Prop) (leP p q : M) : Prop :=
  RelMem mem {e | mem e leP} p q

/-- `(P, leP)` is a partial order with a largest element, and it is a set of the model. -/
def IsForcingNotion {M : Type*} (mem : M → M → Prop) (P leP : M) : Prop :=
  (∀ p, mem p P → CondLE mem leP p p) ∧
  (∀ p q, mem p P → mem q P → CondLE mem leP p q → CondLE mem leP q p → p = q) ∧
  (∀ p q r, mem p P → mem q P → mem r P →
    CondLE mem leP p q → CondLE mem leP q r → CondLE mem leP p r) ∧
  ∃ top, mem top P ∧ ∀ p, mem p P → CondLE mem leP p top

/-- The set `G` of conditions is a filter on `P` that meets each dense subset of `P` that is a set
of the model. -/
def IsGenericFilter {M : Type*} (mem : M → M → Prop) (P leP : M) (G : Set M) : Prop :=
  (∀ p, p ∈ G → mem p P) ∧ G.Nonempty ∧
  (∀ p q, p ∈ G → mem q P → CondLE mem leP p q → q ∈ G) ∧
  (∀ p q, p ∈ G → q ∈ G → ∃ r, r ∈ G ∧ CondLE mem leP r p ∧ CondLE mem leP r q) ∧
  ∀ D : M, (∀ p, mem p D → mem p P) →
    (∀ p, mem p P → ∃ q, mem q D ∧ CondLE mem leP q p) → ∃ p, mem p D ∧ p ∈ G

/-- `(N, memN, classesN)` is the extension `M[G]` of `(M, memM, classesM)` by a generic filter `G`
for a forcing notion that is a set of `M`. `j` is the inclusion, `val` the evaluation of names. -/
def IsForcingExtension {M N : Type*} (memM : M → M → Prop) (classesM : Set (Set M))
    (memN : N → N → Prop) (classesN : Set (Set N)) : Prop :=
  ∃ (P leP : M) (G : Set M) (j val : M → N),
    IsForcingNotion memM P leP ∧ IsGenericFilter memM P leP G ∧
    Function.Injective j ∧ (∀ a b, memN (j a) (j b) ↔ memM a b) ∧
    (∀ (a : M) (x : N), memN x (j a) → ∃ b, x = j b) ∧
    (∃ g : N, ∀ x : N, memN x g ↔ ∃ p, p ∈ G ∧ x = j p) ∧
    (∀ (σ : M) (x : N), memN x (val σ) ↔
      ∃ e τ p, memM e σ ∧ IsKPair memM e τ p ∧ p ∈ G ∧ x = val τ) ∧
    {x : N | ∃ σ, IsKPair memN x (j σ) (val σ)} ∈ classesN ∧
    (∀ x : N, ∃ σ, x = val σ) ∧
    ∀ Y : Set N, Y ∈ classesN ↔
      ∃ A ∈ classesM, ∀ x : N, x ∈ Y ↔
        ∃ e τ p, e ∈ A ∧ IsKPair memM e τ p ∧ p ∈ G ∧ x = val τ

theorem main : ∀ (M N : Type) (memM : M → M → Prop) (classesM : Set (Set M))
    (memN : N → N → Prop) (classesN : Set (Set N)),
    GBCMinus M memM classesM → HasPowersets memM → ETR memM classesM →
    IsForcingExtension memM classesM memN classesN → GBCMinus N memN classesN →
      ETR memN classesN := by sorry

end OMA.S_arxiv_1806_11180_c2
