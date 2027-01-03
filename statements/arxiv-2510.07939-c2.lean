-- corrects: arxiv-2510.07939
import Mathlib

/-!
# Modular representations of elementary abelian p-groups: tensor products of symmetric power duals

Source: Jonathan Elmer and Kazal Kadr, *Some Formulae Relating Modular Representations
of Elementary Abelian p-groups*, https://arxiv.org/abs/2510.07939

The original statement file was unrelated (`IsSumOfFourSquares`). This corrected edition
formalizes the paper's actual objects: for a prime `p`, a field `k` of characteristic `p`,
and an additive subgroup `G` of `k`, the module `V_m = S^{m-1}(W)^*` carries the action
`alpha . x_i = sum_{j=0}^{m-1-i} C(i+j, i) (-alpha)^j x_{i+j}`. We prove:
1. The group action laws for `V_m` (so `V_m` is a genuine `k[G]`-module).
2. Theorem 1(a): for every `m >= 2` with `¬ (p ∣ m)`, there is a `G`-equivariant
   `k`-linear isomorphism `V_2 ⊗ V_m ≃ V_{m-1} ⊕ V_{m+1}`.
3. Exact `p ∣ m` obstruction: when `m = p`, the canonical `G`-invariant submodules
   `X ≃ V_{p-1}` and `Y ≃ V_{p+1}` inside `V_2 ⊗ V_p` satisfy `X ⊆ Y` (instead of
   having trivial intersection as in Theorem 1(a)).
4. Iterated decomposition: for every `m >= 3` with `¬ (p ∣ m)`, `¬ (p ∣ m - 1)`, and
   `¬ (p ∣ m + 1)`, `V_2 ⊗ (V_2 ⊗ V_m) ≃ V_{m-2} ⊕ V_m ⊕ V_m ⊕ V_{m+2}`.
-/

namespace OMA.S_arxiv_2510_07939_c2

def actV {k : Type*} [CommRing k] (m : ℕ) (α : k) (c : Fin m → k) : Fin m → k :=
  fun r => ∑ i : Fin m,
    if i.val ≤ r.val then (Nat.choose r.val i.val : k) * (-α) ^ (r.val - i.val) * c i else 0

def actTensor {k : Type*} [CommRing k] (r m : ℕ) (α : k) (t : Fin r × Fin m → k) :
    Fin r × Fin m → k :=
  fun p => ∑ a : Fin r, ∑ b : Fin m,
    (if a.val ≤ p.1.val then (Nat.choose p.1.val a.val : k) * (-α) ^ (p.1.val - a.val) else 0) *
    (if b.val ≤ p.2.val then (Nat.choose p.2.val b.val : k) * (-α) ^ (p.2.val - b.val) else 0) *
    t (a, b)

def actProd {k : Type*} [CommRing k] (m₁ m₂ : ℕ) (α : k)
    (x : (Fin m₁ → k) × (Fin m₂ → k)) : (Fin m₁ → k) × (Fin m₂ → k) :=
  (actV m₁ α x.1, actV m₂ α x.2)

def actProd4 {k : Type*} [CommRing k] (m₁ m₂ m₃ m₄ : ℕ) (α : k)
    (x : (Fin m₁ → k) × (Fin m₂ → k) × (Fin m₃ → k) × (Fin m₄ → k)) :
    (Fin m₁ → k) × (Fin m₂ → k) × (Fin m₃ → k) × (Fin m₄ → k) :=
  (actV m₁ α x.1, actV m₂ α x.2.1, actV m₃ α x.2.2.1, actV m₄ α x.2.2.2)

def actTensor3 {k : Type*} [CommRing k] (r s m : ℕ) (α : k) (t : Fin r × Fin s × Fin m → k) :
    Fin r × Fin s × Fin m → k :=
  fun p => ∑ a : Fin r, ∑ b : Fin s, ∑ c : Fin m,
    (if a.val ≤ p.1.val then (Nat.choose p.1.val a.val : k) * (-α) ^ (p.1.val - a.val) else 0) *
    (if b.val ≤ p.2.1.val then (Nat.choose p.2.1.val b.val : k) * (-α) ^ (p.2.1.val - b.val) else 0) *
    (if c.val ≤ p.2.2.val then (Nat.choose p.2.2.val c.val : k) * (-α) ^ (p.2.2.val - c.val) else 0) *
    t (a, b, c)

def embedX {k : Type*} [CommRing k] (m : ℕ) (a : Fin (m - 1) → k) : Fin 2 × Fin m → k :=
  fun p =>
    if p.1.val = 0 then
      if h : 1 ≤ p.2.val then
        (p.2.val : k) * a ⟨p.2.val - 1, by have := p.2.isLt; omega⟩
      else 0
    else
      if h : p.2.val < m - 1 then
        (((p.2.val + 1 : ℕ) : k) - (m : k)) * a ⟨p.2.val, h⟩
      else 0

def embedY {k : Type*} [CommRing k] (m : ℕ) (b : Fin (m + 1) → k) : Fin 2 × Fin m → k :=
  fun p =>
    if p.1.val = 0 then b ⟨p.2.val, Nat.lt_succ_of_lt p.2.isLt⟩
    else b ⟨p.2.val + 1, Nat.succ_lt_succ p.2.isLt⟩

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (G : AddSubgroup k),
      -- 1. V_m is a genuine k[G]-module
      (∀ (m : ℕ) (c : Fin m → k), actV m 0 c = c) ∧
      (∀ (m : ℕ) (α β : k) (c : Fin m → k),
        actV m (α + β) c = actV m α (actV m β c)) ∧
      -- 2. Theorem 1(a) V_2 tensor V_m iso V_{m-1} + V_{m+1} when p does not divide m
      (∀ (m : ℕ), 2 ≤ m → ¬ (p ∣ m) →
        ∃ e : (Fin 2 × Fin m → k) ≃ₗ[k] (Fin (m - 1) → k) × (Fin (m + 1) → k),
          ∀ α ∈ G, ∀ t, e (actTensor 2 m α t) = actProd (m - 1) (m + 1) α (e t)) ∧
      -- 3. Obstruction at m = p where submodules X and Y satisfy X subset Y
      (∀ (a : Fin (p - 1) → k),
        ∃ b : Fin (p + 1) → k, embedX (k := k) p a = embedY (k := k) p b) ∧
      (∀ α ∈ G, ∀ a : Fin (p - 1) → k,
        actTensor 2 p α (embedX p a) = embedX p (actV (p - 1) α a)) ∧
      (∀ α ∈ G, ∀ b : Fin (p + 1) → k,
        actTensor 2 p α (embedY p b) = embedY p (actV (p + 1) α b)) ∧
      -- 4. Iterated decomposition of V_2 tensor V_2 tensor V_m
      (∀ (m : ℕ), 3 ≤ m → ¬ (p ∣ m) → ¬ (p ∣ m - 1) → ¬ (p ∣ m + 1) →
        ∃ e : (Fin 2 × Fin 2 × Fin m → k) ≃ₗ[k]
            (Fin (m - 2) → k) × (Fin m → k) × (Fin m → k) × (Fin (m + 2) → k),
          ∀ α ∈ G, ∀ t,
            e (actTensor3 2 2 m α t) = actProd4 (m - 2) m m (m + 2) α (e t)) := by
  sorry

end OMA.S_arxiv_2510_07939_c2
