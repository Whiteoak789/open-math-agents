-- corrects: arxiv-2212.10781
import Mathlib

/-!
# The bound of a bounded combinatorial representation of an affine Hecke algebra

Source: https://arxiv.org/abs/2212.10781 , J. Guilhot, E. Little and J. Parkinson, On J-folded
alcove paths and combinatorial representations of affine Hecke algebras, Conjecture 6.15: "If
(π_{J,v}, M_{J,v}, B_{J,v}) is bounded then the bound a_{J,v} is given by a_{J,v} = L(w_0) - (1/2)
deg ∏' (1 - q_{α/2}^{-1} v^{α^∨}) / (1 - q_{α/2}^{-1} q_α^{-2} v^{α^∨})", where the product is over
the roots α and the prime means that factors equal to 0 are omitted.

**What was wrong.** The first statement was one degree count with two Laurent polynomials, a step in
the proof of Lemma 7.7 of the source, which is elementary.

**What changed.** Conjecture 6.15 is stated, for every reduced irreducible root system. The source
also allows the root system BC_n, which is not stated here. The source proves the conjecture when J
is empty and in rank at most 2 (Theorem 6.20).

Notes.
* Notation of Sections 2 and 3: Φ is the root system, `simple` the simple roots, `high` the highest
  root, L the weight, constant on the orbits of the finite Weyl group (Convention 2.7), and
  q_i = q^L(s_i). The generator s_0 is the reflection in the hyperplane ⟨x, high⟩ = 1.
* Elements of the affine Weyl group are kept as maps from V to V. The set W_J consists of the w that
  send the fundamental alcove into the strip 0 ≤ ⟨x, α⟩ ≤ 1 for all positive α in Φ_J.
* A J-parameter system v is given by the set E of the roots α of Φ_J with v_α = q^L(α); the other
  roots of Φ_J have v_α = -q^(-L(α)). E is stable under W_J (Definition 4.6).
* `step` is the action of T_i of Theorem 5.1. The basis vector of x in W_J stands for
  ζ_J^wt(x) m_{θ^J(x)}; by Corollary 3.13 distinct x give distinct products, so the degree in q of a
  matrix entry is the largest degree of its coefficients here.
* The elements T_σ of the extended algebra permute the basis up to powers of ζ_J, so the affine Weyl
  group gives the same bound as the extended one.
* `IsBound a` says that the degrees of the matrix entries of all T_w are at most a, and that a is
  reached. Such an a exists exactly when the representation is bounded (Definition 6.2).
* For a reduced root system q_{α/2} = 1. Up to sign v^{α^∨} is q^k with k = `expo α`, so a factor
  1 - v^{α^∨} that is not 0 has degree max(k, 0), and a factor equal to 0 has k = 0 and adds
  nothing. In the same way the denominator has degree max(k - 2 L(α), 0). Finally 2 L(w_0) is the
  sum of L(α) over all roots. This gives the formula below, multiplied by 2.
-/

namespace OMA.S_arxiv_2212_10781_c2

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def coroot {n : ℕ} (α : V n) : V n := (2 / inner ℝ α α : ℝ) • α

noncomputable def refl {n : ℕ} (α x : V n) : V n := x - (inner ℝ x α : ℝ) • coroot α

/-- A reduced irreducible crystallographic root system that spans the space. -/
def IsRootSystem {n : ℕ} (Φ : Set (V n)) : Prop :=
  Φ.Finite ∧ Φ.Nonempty ∧ (0 : V n) ∉ Φ ∧ Submodule.span ℝ Φ = ⊤ ∧
  (∀ α ∈ Φ, ∀ β ∈ Φ, refl α β ∈ Φ) ∧
  (∀ α ∈ Φ, ∀ β ∈ Φ, ∃ m : ℤ, (inner ℝ β (coroot α) : ℝ) = m) ∧
  (∀ α ∈ Φ, ∀ c : ℝ, c • α ∈ Φ → c = 1 ∨ c = -1) ∧
  (∀ Ψ : Set (V n), Ψ ⊆ Φ → (∀ α ∈ Ψ, ∀ β ∈ Φ \ Ψ, (inner ℝ α β : ℝ) = 0) → Ψ = ∅ ∨ Ψ = Φ)

/-- `x` is a combination of the simple roots with natural coefficients. -/
def NonNeg {n : ℕ} (simple : Fin n → V n) (x : V n) : Prop :=
  ∃ c : Fin n → ℕ, x = ∑ i, (c i : ℝ) • simple i

/-- A root system with simple roots, highest root and weight. -/
structure Datum (n : ℕ) where
  Φ : Set (V n)
  simple : Fin n → V n
  high : V n
  L : V n → ℕ
  isRootSystem : IsRootSystem Φ
  simple_mem : ∀ i, simple i ∈ Φ
  simple_indep : LinearIndependent ℝ simple
  pos_or_neg : ∀ α ∈ Φ, NonNeg simple α ∨ NonNeg simple (-α)
  high_mem : high ∈ Φ
  high_max : ∀ α ∈ Φ, NonNeg simple (high - α)
  L_pos : ∀ α ∈ Φ, 0 < L α
  L_refl : ∀ α ∈ Φ, ∀ β ∈ Φ, L (refl α β) = L β

variable {n : ℕ}

def Datum.Pos (D : Datum n) : Set (V n) := {α | α ∈ D.Φ ∧ NonNeg D.simple α}

/-- The roots that are combinations of the simple roots in `J`. -/
def Datum.sub (D : Datum n) (J : Set (Fin n)) : Set (V n) :=
  {α | α ∈ D.Φ ∧ α ∈ Submodule.span ℝ (D.simple '' J)}

/-- The root of the generator `i`, where `none` stands for the index 0. -/
def Datum.root (D : Datum n) : Option (Fin n) → V n
  | none => D.high
  | some i => D.simple i

/-- The generators of the affine Weyl group. -/
noncomputable def Datum.gen (D : Datum n) : Option (Fin n) → V n → V n
  | none => fun x => refl D.high x + coroot D.high
  | some i => fun x => refl (D.simple i) x

/-- The element of the affine Weyl group given by a word. -/
noncomputable def Datum.elt (D : Datum n) (l : List (Option (Fin n))) : V n → V n :=
  l.foldr (fun i f => D.gen i ∘ f) id

def Datum.Reduced (D : Datum n) (l : List (Option (Fin n))) : Prop :=
  ∀ l' : List (Option (Fin n)), D.elt l' = D.elt l → l.length ≤ l'.length

/-- The closed fundamental alcove. -/
def Datum.alcove (D : Datum n) : Set (V n) :=
  {x | ∀ α ∈ D.Pos, 0 ≤ (inner ℝ x α : ℝ) ∧ (inner ℝ x α : ℝ) ≤ 1}

/-- The alcove of `x` lies in the fundamental J-alcove. -/
def Datum.InStrip (D : Datum n) (J : Set (Fin n)) (x : V n → V n) : Prop :=
  ∀ y ∈ D.alcove, ∀ α ∈ D.Pos ∩ D.sub J, 0 ≤ (inner ℝ (x y) α : ℝ) ∧ (inner ℝ (x y) α : ℝ) ≤ 1

/-- A hyperplane of the positive root `β` has the alcove of `x` on its negative side and the alcove
of `y` on its positive side. -/
def Datum.Below (D : Datum n) (β : V n) (x y : V n → V n) : Prop :=
  β ∈ D.Pos ∧ ∃ k : ℤ, ∀ z ∈ D.alcove,
    (inner ℝ (x z) β : ℝ) ≤ k ∧ (k : ℝ) ≤ (inner ℝ (y z) β : ℝ)

/-- A J-parameter system, given by the roots `α` with `v_α = q^L(α)`. -/
def Datum.IsParameter (D : Datum n) (J : Set (Fin n)) (E : Set (V n)) : Prop :=
  E ⊆ D.sub J ∧ ∀ α ∈ D.sub J, ∀ β ∈ E, refl α β ∈ E

open Classical in
/-- The basis vector of `x` times `T_i` (Theorem 5.1). -/
noncomputable def Datum.step (D : Datum n) (J : Set (Fin n)) (E : Set (V n))
    (x : V n → V n) (i : Option (Fin n)) : (V n → V n) →₀ LaurentPolynomial ℤ :=
  let y : V n → V n := x ∘ D.gen i
  let d : ℤ := (D.L (D.root i) : ℤ)
  if D.InStrip J y then
    if ∃ β, D.Below β x y then Finsupp.single y 1
    else Finsupp.single y 1 + Finsupp.single x (LaurentPolynomial.T d - LaurentPolynomial.T (-d))
  else if ∃ β ∈ E, D.Below β x y ∨ D.Below β y x then Finsupp.single x (LaurentPolynomial.T d)
  else Finsupp.single x (-LaurentPolynomial.T (-d))

/-- The basis vector of `u` times `T_w`, for a word of `w`. -/
noncomputable def Datum.act (D : Datum n) (J : Set (Fin n)) (E : Set (V n)) (u : V n → V n)
    (l : List (Option (Fin n))) : (V n → V n) →₀ LaurentPolynomial ℤ :=
  l.foldl (fun m i => m.sum fun x c => c • D.step J E x i) (Finsupp.single u 1)

/-- The elements of the finite Weyl group of minimal length in their coset of `W_J`. -/
def Datum.IsStart (D : Datum n) (J : Set (Fin n)) (u : V n → V n) : Prop :=
  (∃ l : List (Option (Fin n)), none ∉ l ∧ u = D.elt l) ∧ D.InStrip J u

/-- `a` is the bound of the representation. -/
def Datum.IsBound (D : Datum n) (J : Set (Fin n)) (E : Set (V n)) (a : ℤ) : Prop :=
  (∀ u, D.IsStart J u → ∀ l, D.Reduced l → ∀ y,
    LaurentPolynomial.degree (D.act J E u l y) ≤ (a : WithBot ℤ)) ∧
  ∃ u, D.IsStart J u ∧ ∃ l, D.Reduced l ∧ ∃ y,
    LaurentPolynomial.degree (D.act J E u l y) = (a : WithBot ℤ)

open Classical in
/-- The exponent of `q` in `v^{α^∨}`. -/
noncomputable def Datum.expo (D : Datum n) (J : Set (Fin n)) (E : Set (V n)) (α : V n) : ℝ :=
  ∑ᶠ β ∈ D.Pos ∩ D.sub J,
    (inner ℝ (coroot α) β : ℝ) * (if β ∈ E then (D.L β : ℝ) else -(D.L β : ℝ))

theorem main : ∀ (n : ℕ) (D : Datum n) (J : Set (Fin n)) (E : Set (V n)), D.IsParameter J E →
    ∀ a : ℤ, D.IsBound J E a →
      2 * (a : ℝ) = ∑ᶠ α ∈ D.Φ, ((D.L α : ℝ) -
        (max (D.expo J E α) 0 - max (D.expo J E α - 2 * (D.L α : ℝ)) 0)) := by sorry

end OMA.S_arxiv_2212_10781_c2
