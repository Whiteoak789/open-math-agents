-- corrects: arxiv-2312.16776-c2
import Mathlib

/-!
# The square root crystal of set-valued decomposition tableaux is connected, with a unique highest weight element

Source: Eric Marberg and Kam Hung Tong, *Crystals for set-valued decomposition tableaux*,
https://arxiv.org/abs/2312.16776, abstract ("we conjecture that our second construction is connected
with a unique highest weight element"), Conjectures 4.21 and 4.24.

**What was wrong.** The earlier edition is a partial answer: the shape with one box, for every
number of letters. The conjecture was not stated.

**What changed.** `main` is the conjecture for every strict partition and every number of letters.

Notes.
* A set-valued tableau is the list of its rows, the longest row first; the row number `k` starts on
  the diagonal. It is a decomposition tableau when every choice of one number in every box gives a
  decomposition tableau: each row is a hook word, and is a hook subword of maximal length in the
  next row followed by it (Section 2.1, with the convention of the source: weakly decreasing, then
  strictly increasing).
* By Theorem 4.18 the crystal operators on tableaux are those of set-valued words, read through the
  reverse row reading word. So the crystal is written here on the reading words.
* `raising a b` is the operator of Definition 4.8 for `a = i` and `b = i + 1`. In the `i`-word an
  entry with `a` only is a closing parenthesis, an entry with `b` only is an opening one, and an
  entry with both is a closing one followed by an opening one. `unpaired` scans the word and keeps
  the opening parentheses that are not paired yet. With each one it keeps the entry where its
  equivalence class starts, or `none` when the class starts with an unpaired closing parenthesis (a
  combined form). The lowering operator of Definition 4.9 is the mirror image of this one.
* The conjecture was checked by program with these definitions, for eleven small shapes with at most
  four letters. The source also shows that the tableau `T^highest` is a highest weight element
  (Proposition 4.23), so that Conjecture 4.24 says that there is exactly one.
* When the partition has more than `n` parts there is no tableau, hence the hypothesis on `n`.
-/

namespace OMA.S_arxiv_2312_16776_c3

/-- Set-valued words. -/
abbrev Word := List (Finset ℕ)

/-- A hook word: weakly decreasing down to some letter `m`, and strictly increasing from there. -/
def IsHook (w : List ℕ) : Prop :=
  ∃ (u : List ℕ) (m : ℕ) (v : List ℕ), w = u ++ m :: v ∧
    (u ++ [m]).Pairwise (fun x y => y ≤ x) ∧ (m :: v).Pairwise (fun x y => x < y)

/-- Decomposition tableaux, as lists of rows. -/
def IsDecomposition (T : List (List ℕ)) : Prop :=
  (∀ r ∈ T, IsHook r) ∧
  ∀ (k : ℕ) (r s : List ℕ), T[k]? = some r → T[k + 1]? = some s →
    ∀ w : List ℕ, w.Sublist (s ++ r) → IsHook w → w.length ≤ r.length

/-- Set-valued decomposition tableaux of shape `l` with entries in `{1, ..., n}`. -/
def SetDecTab (n : ℕ) (l : List ℕ) : Set (List Word) :=
  {T | T.map List.length = l ∧
    (∀ r ∈ T, ∀ s ∈ r, s.Nonempty ∧ s ⊆ Finset.Icc 1 n) ∧
    ∀ D : List (List ℕ),
      List.Forall₂ (List.Forall₂ (fun (x : ℕ) (s : Finset ℕ) => x ∈ s)) D T → IsDecomposition D}

/-- The reverse row reading word: each row from right to left, the longest row first. -/
def reading (T : List Word) : Word := T.flatMap List.reverse

/-- The unpaired opening parentheses, the last one first. The first component is the position of the
entry; the second one is the position of the entry where the class starts, or `none` if the class
starts with an unpaired closing parenthesis. -/
def unpaired (a b : ℕ) : ℕ → Word → List (ℕ × Option ℕ) → List (ℕ × Option ℕ)
  | _, [], st => st
  | j, s :: S, st =>
    unpaired a b (j + 1) S
      (if a ∈ s then
        (if b ∈ s then (j, st.head?.bind Prod.snd) :: st.tail else st.tail)
      else
        (if b ∈ s then (j, some j) :: st else st))

/-- The common form of the crystal operators of Definitions 4.8 and 4.9. -/
def raising (a b : ℕ) (S : Word) : Option Word :=
  match (unpaired a b 0 S []).getLast? with
  | none => none
  | some (_, some q) => some (S.mapIdx fun k s => if k = q then insert a s else s)
  | some (j, none) => some (S.mapIdx fun k s => if k = j then s.erase b else s)

/-- The operator `e'_i`; the value `none` is the `0` of the source. -/
def e (i : ℕ) (S : Word) : Option Word := raising i (i + 1) S

/-- The operator `f'_i`. -/
def f (i : ℕ) (S : Word) : Option Word := (raising (i + 1) i S.reverse).map List.reverse

/-- The common form of the queer operators of Definitions 4.12 and 4.13: they act on the first entry
that contains `1` or `2`. -/
def queer (a b : ℕ) : Word → Option Word
  | [] => none
  | s :: S =>
    if a ∈ s ∨ b ∈ s then
      (if a ∉ s then some (insert a s :: S)
      else if b ∈ s then some (s.erase b :: S) else none)
    else (queer a b S).map (s :: ·)

/-- The arrows of the crystal graph on `n` letters. -/
def Arrow (n : ℕ) (S S' : Word) : Prop :=
  (∃ i : ℕ, 1 ≤ i ∧ i < n ∧ f i S = some S') ∨ (2 ≤ n ∧ queer 2 1 S = some S')

/-- A partial operator applied `k` times. -/
def iter (g : Word → Option Word) (k : ℕ) (S : Word) : Option Word :=
  (fun o : Option Word => o.bind g)^[k] (some S)

/-- The string length: how many times the operator can be applied. -/
noncomputable def len (g : Word → Option Word) (S : Word) : ℕ := sSup {k | iter g k S ≠ none}

/-- The involution that reverses each `i`-string. -/
noncomputable def sigma (i : ℕ) (S : Word) : Option Word :=
  if len (e i) S ≤ len (f i) S then iter (f i) (len (f i) S - len (e i) S) S
  else iter (e i) (len (e i) S - len (f i) S) S

/-- The queer raising operators with a barred index, formula (4.2). The index `0` is not used. -/
noncomputable def eBar : ℕ → Word → Option Word
  | 0, _ => none
  | 1, S => queer 1 2 S
  | i + 2, S =>
    ((((sigma (i + 1) S).bind (sigma (i + 2))).bind (eBar (i + 1))).bind (sigma (i + 2))).bind
      (sigma (i + 1))

/-- Highest weight elements. -/
def IsHighest (n : ℕ) (S : Word) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i < n → e i S = none ∧ eBar i S = none

/-- **Conjectures 4.21 and 4.24.** For each strict partition `l`, the square root crystal of
set-valued decomposition tableaux of shape `l` is connected and has exactly one highest weight
element. -/
theorem main : ∀ (n : ℕ) (l : List ℕ), l.Pairwise (fun x y => y < x) → (∀ x ∈ l, 0 < x) →
    l.length ≤ n →
    (∀ T ∈ SetDecTab n l, ∀ U ∈ SetDecTab n l,
      Relation.ReflTransGen (fun S S' => Arrow n S S' ∨ Arrow n S' S) (reading T) (reading U)) ∧
    ∃! T : List Word, T ∈ SetDecTab n l ∧ IsHighest n (reading T) := by sorry

end OMA.S_arxiv_2312_16776_c3
