-- corrects: arxiv-2607.06247
import Mathlib

/-!
# Involution h on Catalan structures (abstract framework, equidistribution, Donaghey factorization)

Source: Anders Claesson, Sergey Kitaev, Einar Steingrimsson, and Lintong Wang,
*Involution h on Catalan structures*, https://arxiv.org/abs/2607.06247

This corrected edition formalizes the core abstract Catalan framework of the paper
(Definitions 2.1, 2.2, 2.3; Propositions 2.2, 2.5; Theorems 2.4, 3.1, 4.2; and the
canonical statistics equidistribution theorem) rather than only the minor Lemma 3.3.

Elements of the free Catalan structure are encoded in first-return form:
`e` is the empty element, and `node u v` represents `lam(u) ⊕ v`.
-/

namespace OMA.S_arxiv_2607_06247_c2

inductive Cat : Type
  | e : Cat
  | node : Cat → Cat → Cat

def size : Cat → ℕ
  | .e => 0
  | .node u v => 1 + size u + size v

def lam (u : Cat) : Cat :=
  .node u .e

def plus : Cat → Cat → Cat
  | .e, v => v
  | .node a b, v => .node a (plus b v)

def gamma (t : Cat) : Cat :=
  plus t (lam .e)

def minus : Cat → Cat → Cat
  | .e, v => v
  | .node u .e, v => .node (minus u v) .e
  | .node u w, v => .node u (minus w v)

def h : Cat → Cat
  | .e => .e
  | .node u v => minus (h v) (gamma (h u))

def rev : Cat → Cat
  | .e => .e
  | .node u v => plus (rev v) (lam (rev u))

def corev : Cat → Cat
  | .e => .e
  | .node u v => .node (corev v) (corev u)

def donagheyM (t : Cat) : Cat :=
  h (rev t)

def leaves : Cat → ℕ
  | .e => 1
  | .node u .e => leaves u
  | .node u w => leaves u + leaves w

def internal : Cat → ℕ
  | .e => 0
  | .node u .e => 1 + internal u
  | .node u w => internal u + internal w

def subtrees : Cat → ℕ
  | .e => 0
  | .node _ v => 1 + subtrees v

def rpath : Cat → ℕ
  | .e => 0
  | .node u .e => 1 + rpath u
  | .node _ w => rpath w

theorem main :
    -- 1. Secondary structure properties (Proposition 2.2)
    ((∀ u v w : Cat, minus (minus u v) w = minus u (minus v w)) ∧
     (∀ u : Cat, minus u .e = u ∧ minus .e u = u) ∧
     (∀ u v : Cat, size (minus u v) = size u + size v)) ∧
    -- 2. Involution, size preservation, duality, and last-return law (Theorem 2.4, Lemma 2.3)
    ((∀ t : Cat, size (h t) = size t) ∧
     (∀ t : Cat, h (h t) = t) ∧
     (∀ u v : Cat, h (plus u v) = minus (h v) (h u) ∧ h (minus u v) = plus (h v) (h u)) ∧
     (∀ u v : Cat, h (plus u (lam v)) = plus (h v) (lam (h u)))) ∧
    -- 3. Fixed-point characterization (Proposition 2.5)
    ((∀ t : Cat, h t = t ↔ t = .e ∨ ∃ u : Cat, t = plus u (lam (h u))) ∧
     (∀ u v : Cat, plus u (lam (h u)) = plus v (lam (h v)) → u = v) ∧
     (∀ t : Cat, h t = t → t ≠ .e → Odd (size t))) ∧
    -- 4. Equidistribution of the four canonical statistics (Theorem 3.1)
    ((∀ t : Cat, rpath (h t) = subtrees t ∧ subtrees (h t) = rpath t) ∧
     (∀ t : Cat, t ≠ .e → leaves (h t) = internal t ∧ internal (h t) = leaves t)) ∧
    -- 5. Donaghey factorization (Theorem 4.2)
    ((∀ t : Cat, rev (rev t) = t ∧ corev (corev t) = t) ∧
     (∀ t : Cat, h t = rev (corev (rev t))) ∧
     (∀ t : Cat, donagheyM (rev (donagheyM (rev t))) = t)) := by
  sorry

end OMA.S_arxiv_2607_06247_c2
