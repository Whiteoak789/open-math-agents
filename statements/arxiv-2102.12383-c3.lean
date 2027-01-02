-- corrects: arxiv-2102.12383-c2
import Mathlib

/-!
# No c₂ invariant of a φ⁴ graph is a modular form of weight 2

Source: Oliver Schnetz and Karen Yeats, *c₂ Invariants of Hourglass Chains via Quadratic Denominator
Reduction*, https://arxiv.org/abs/2102.12383, abstract and introduction: "the conjecture that in φ⁴
theory (corresponding to 4-regular graphs) the c₂ is free of curves (which correspond to weight 2
modular forms), [10, Conjecture 26]". Here [10] is Brown and Schnetz, *Modular forms in quantum field
theory*, https://arxiv.org/abs/1304.5342, with its Definition 21 (modular graphs).

**What was wrong.** The earlier edition is a background result: the value of the Legendre sum of a
quadratic polynomial in one variable. The conjecture was not stated.

**What changed.** `main` is the conjecture, for all completed primitive graphs of φ⁴ theory.

Notes.
* A completed primitive graph is a 4-regular graph without loops, multiple edges being allowed, in
  which a cut with at least two vertices on each side has at least 6 edges. The φ⁴ graph is obtained
  by removing one vertex `v`. The source expects that its c₂ does not depend on `v` (completion
  conjecture). This is not assumed: the statement is made for every `v`.
* `Ψ` is the sum over the spanning trees `T` of the products of the variables of the edges outside `T`.
  If `[Ψ]_p` is the number of its zeros over the field with `p` elements, then c₂ at `p` is
  `[Ψ]_p / p²` modulo `p` (formula (2.5) of the source). The edges at `v` get the value 0 in `points`,
  so they do not count. The graph must have at least 3 edges, hence `n ≥ 5`: the only smaller
  completed primitive graph is the 3-cycle of double edges, which leaves 2 edges.
* The graph is modular for `f = ∑ a_k q^k` if c₂ at `p` is `-a_p` modulo `p` for every prime `p`
  (Definition 21).
* A modular form is given by its integral coefficients `a`. `IsWeightTwo` says that the series is a
  cusp form of weight 2 for `Γ₀(N)` (it transforms correctly, and `Im τ · |f(τ)|` is bounded) and a
  normalized eigenform of all Hecke operators (the relations between the coefficients). A form of
  weight 2 with integral coefficients has trivial character, so `Γ₀(N)` is enough.
* Definition 21 does not say that `f` is a cusp form. This is needed, and it is what "curves" means:
  the Eisenstein series of weight 2 have `a_p = p + 1 ≡ 1`, and the c₂ of the complete graph with 5
  vertices is `-1`.
* Conjecture 26 also excludes weight 1. This is not part of the question of this source.
-/

namespace OMA.S_arxiv_2102_12383_c3

/-- A graph with `n` vertices and `m` numbered edges. Multiple edges are allowed. -/
structure Graph (n m : ℕ) where
  src : Fin m → Fin n
  dst : Fin m → Fin n

/-- The number of edges between `S` and its complement. -/
def Graph.cut {n m : ℕ} (G : Graph n m) (S : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun e => ¬ (G.src e ∈ S ↔ G.dst e ∈ S)).card

/-- Completed primitive graphs: 4-regular, without loops, internally 6-edge-connected. -/
def Graph.CompletedPrimitive {n m : ℕ} (G : Graph n m) : Prop :=
  (∀ e, G.src e ≠ G.dst e) ∧ (∀ v, G.cut {v} = 4) ∧
    ∀ S : Finset (Fin n), 2 ≤ S.card → 2 ≤ Sᶜ.card → 6 ≤ G.cut S

/-- The edge `e` ends at the vertex `v`. -/
def Graph.Touches {n m : ℕ} (G : Graph n m) (v : Fin n) (e : Fin m) : Prop :=
  G.src e = v ∨ G.dst e = v

/-- `T` is the set of edges of a spanning tree of the graph without the vertex `v`. -/
def Graph.IsTree {n m : ℕ} (G : Graph n m) (v : Fin n) (T : Finset (Fin m)) : Prop :=
  (∀ e ∈ T, ¬ G.Touches v e) ∧ T.card + 2 = n ∧
    ∀ a b : Fin n, a ≠ v → b ≠ v → Relation.ReflTransGen
      (fun x y => ∃ e ∈ T, (G.src e = x ∧ G.dst e = y) ∨ (G.src e = y ∧ G.dst e = x)) a b

open Classical in
/-- The value at `x` of the graph polynomial of the graph without the vertex `v`. -/
noncomputable def Graph.psi {n m : ℕ} (G : Graph n m) (v : Fin n) (p : ℕ) (x : Fin m → ZMod p) :
    ZMod p :=
  ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => G.IsTree v T),
    ∏ e ∈ Finset.univ.filter (fun e : Fin m => ¬ G.Touches v e ∧ e ∉ T), x e

/-- The number of zeros of the graph polynomial over the field with `p` elements. -/
noncomputable def Graph.points {n m : ℕ} (G : Graph n m) (v : Fin n) (p : ℕ) : ℕ :=
  Nat.card {x : Fin m → ZMod p // (∀ e, G.Touches v e → x e = 0) ∧ G.psi v p x = 0}

/-- The series `∑ a_k exp(2πi k τ)`. -/
noncomputable def series (a : ℕ → ℤ) (τ : ℂ) : ℂ :=
  ∑' k : ℕ, (a k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * k * τ)

/-- The numbers `a k` are the coefficients of a normalized Hecke eigenform which is a cusp form of
weight 2 for `Γ₀(N)`. -/
def IsWeightTwo (N : ℕ) (a : ℕ → ℤ) : Prop :=
  (∀ τ : ℂ, 0 < τ.im → Summable fun k : ℕ =>
    (a k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * k * τ)) ∧
  (∀ (α β γ δ : ℤ) (τ : ℂ), α * δ - β * γ = 1 → (N : ℤ) ∣ γ → 0 < τ.im →
    series a ((α * τ + β) / (γ * τ + δ)) = (γ * τ + δ) ^ 2 * series a τ) ∧
  (∃ C : ℝ, ∀ τ : ℂ, 0 < τ.im → τ.im * ‖series a τ‖ ≤ C) ∧
  a 1 = 1 ∧ (∀ k l : ℕ, k.Coprime l → a (k * l) = a k * a l) ∧
  ∀ p r : ℕ, p.Prime →
    a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - (if p ∣ N then 0 else (p : ℤ)) * a (p ^ r)

/-- **No-curves conjecture.** The c₂ invariant of a φ⁴ graph is not given by the coefficients of a
modular form of weight 2. -/
theorem main : ∀ (n m : ℕ) (G : Graph n m) (v : Fin n), 5 ≤ n → G.CompletedPrimitive →
    ¬ ∃ (N : ℕ) (a : ℕ → ℤ), 0 < N ∧ IsWeightTwo N a ∧
      ∀ p : ℕ, p.Prime → ((G.points v p / p ^ 2 : ℕ) : ℤ) ≡ -a p [ZMOD p] := by sorry

end OMA.S_arxiv_2102_12383_c3
