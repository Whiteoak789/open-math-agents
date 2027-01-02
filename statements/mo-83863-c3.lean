-- corrects: mo-83863-c2
import Mathlib

/-!
The question at https://mathoverflow.net/questions/83863 asks for explicit maximal
orders of infinite representation type. We use the curve (u^4=v^4).
The quaternion presentation is the construction from mo-83863-c2. The new
claims compute the tame ramification along every component, and exhibit an
infinite family of pairwise nonisomorphic indecomposable modules free over
the central power series ring.

For a quaternion symbol ((a,b)), along a prime dividing just one entry
to order one, its tame residue is the square class of the other entry
(or its inverse, which gives the same square class). Outside the prime
factors of (ab), both entries are units and the tame residue is trivial.
The homomorphisms in the statement identify the component quotients with
(k[[u]]), so the nonsquare tests take place in their fraction fields. The statement
also gives the exact ramification criterion for every prime element of the
power series ring.
-/

namespace OMA.S_mo_83863_c3

open PowerSeries Quaternion

variable (k : Type) [Field k]

abbrev R := PowerSeries (PowerSeries k)
abbrev K := FractionRing (R k)

noncomputable def u : R k := C X
noncomputable def v : R k := X
noncomputable def line (t : k) : R k := v k - C (C t) * u k
noncomputable def a : R k := line k 1
noncomputable def b : R k := (v k + u k) * (v k ^ 2 + u k ^ 2)

abbrev Λ := ℍ[R k, a k, b k]
abbrev Q := ℍ[K k, algebraMap (R k) (K k) (a k), algebraMap (R k) (K k) (b k)]


noncomputable def inclusion : Λ k →ₐ[R k] Q k where
  toFun x := ⟨algebraMap (R k) (K k) x.re, algebraMap (R k) (K k) x.imI,
    algebraMap (R k) (K k) x.imJ, algebraMap (R k) (K k) x.imK⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp
  commutes' r := by rw [IsScalarTower.algebraMap_apply (R k) (K k) (Q k)]; ext <;> simp

noncomputable def i : Λ k := ⟨0, 1, 0, 0⟩
noncomputable def j : Λ k := ⟨0, 0, 1, 0⟩

noncomputable def residue (p x : R k) :
    FractionRing (R k ⧸ Ideal.span ({p} : Set (R k))) :=
  let P : Ideal (R k) := Ideal.span {p}
  algebraMap (R k ⧸ P) (FractionRing (R k ⧸ P)) (Ideal.Quotient.mk P x)

/-- The tame residue is nontrivial at the prime element `p`.
This formula is for a quaternion symbol whose two entries have squarefree product. -/
def RamifiedAt (p : R k) : Prop :=
  (p ∣ a k ∧ ¬ p ^ 2 ∣ a k ∧ ¬ p ∣ b k ∧ ¬ IsSquare (residue k p (b k))) ∨
  (p ∣ b k ∧ ¬ p ^ 2 ∣ b k ∧ ¬ p ∣ a k ∧ ¬ IsSquare (residue k p (a k)))

abbrev V := Fin 4 → R k
abbrev Rep := Λ k →ₐ[R k] Module.End (R k) (V k)

def Indecomposable (ρ : Rep k) : Prop :=
  ∀ f : Module.End (R k) (V k), (∀ x, f * ρ x = ρ x * f) →
    f * f = f → f = 0 ∨ f = 1

def Isomorphic (ρ τ : Rep k) : Prop :=
  ∃ e : V k ≃ₗ[R k] V k, ∀ x z, e (ρ x z) = τ x (e z)

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k],
    let R₀ := R k
    (Algebra.adjoin R₀ ({i k, j k} : Set (Λ k)) = ⊤ ∧
      i k * i k = algebraMap R₀ (Λ k) (a k) ∧
      j k * j k = algebraMap R₀ (Λ k) (b k) ∧
      j k * i k = -(i k * j k)) ∧
    (Function.Injective (inclusion k) ∧
      (∀ x : Q k, (∀ y : Q k, Commute x y) ↔
        ∃ z : K k, algebraMap (K k) (Q k) z = x) ∧
      (∀ x : Q k, x ≠ 0 → IsUnit x) ∧
      (∀ x : Λ k, IsIntegral R₀ (inclusion k x)) ∧
      (∀ Γ : Subalgebra R₀ (Q k), (inclusion k).range ≤ Γ →
        (∀ x ∈ Γ, IsIntegral R₀ x) → Γ = (inclusion k).range)) ∧
    (∃ ζ : k, ζ ^ 2 = -1 ∧
      let roots : Fin 4 → k := ![1, -1, ζ, -ζ]
      Function.Injective roots ∧
      a k * b k = v k ^ 4 - u k ^ 4 ∧
      a k * b k = ∏ n, line k (roots n) ∧
      ∀ n, ∃ ev : R₀ →+* PowerSeries k,
        Function.Surjective ev ∧
        (∀ x, ev x = 0 ↔ line k (roots n) ∣ x) ∧
        ev (u k) = X ∧ ev (v k) = C (roots n) * X ∧
        if n = 0 then
          ev (a k) = 0 ∧
          ¬ IsSquare (algebraMap (PowerSeries k) (FractionRing (PowerSeries k)) (ev (b k)))
        else
          ev (b k) = 0 ∧
          ¬ IsSquare (algebraMap (PowerSeries k) (FractionRing (PowerSeries k)) (ev (a k)))) ∧
    (Squarefree (a k * b k) ∧
      ∀ p : R₀, Prime p → (RamifiedAt k p ↔ p ∣ v k ^ 4 - u k ^ 4)) ∧
    ∃ family : {t : k // t ≠ 1} → Rep k,
      (∀ t, Indecomposable k (family t)) ∧
      (∀ s t, Isomorphic k (family s) (family t) → s = t) := by sorry

end OMA.S_mo_83863_c3
