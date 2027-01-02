-- corrects: mo-265687-c2
import Mathlib

/-!
# Explicit Tilts of Cyclotomic and Kummer Extensions of Perfectoid Fields

Source: https://mathoverflow.net/questions/265687 and the asker's comment 655687.

The question asks for explicit descriptions of the tilt `L♭ / K♭` for two ramified finite
extensions of mixed-characteristic perfectoid fields:

1. `K` is the completion of `ℚ_p(p^{1/p^∞})` and `L = K(ζ_p)` (the case formalized in
   `mo-265687-c2`, from which the definitions `reduceTower` and `tiltMap` and the first
   conjunct below are adapted). Taking the tilting degree preservation `[L♭ : K♭] = [L : K]`
   as a hypothesis as cited in the post, `L♭ = K♭(a)` has degree `p - 1` over `K♭` with
   minimal polynomial `X^(p - 1) + t`, where `t` is the tilt of the compatible `p`-power root
   tower of `p`.

2. `K` is the completion of `ℚ_p(ζ_{p^∞})` and `L = K(p^{1/p})`. This second question was
   omitted from `mo-265687-c2`. Here we include it in full for every prime `p`:
   - For `p = 2`, `ζ_8 - ζ_8^3 ∈ K` is a square root of `2`, so `L = K` and `[L♭ : K♭] = 1`.
   - For odd primes `p`, `[L : K] = [L♭ : K♭] = p`, and letting `ε = (1, ζ_p, ζ_{p^2}, …) mod p`
     and `u = ε - 1 ∈ K♭`, there is an integral element `b ∈ PreTilt B p` such that
     `α = b / u^(p^2)` generates `L♭` over `K♭` with explicit Artin-Schreier minimal polynomial
     `X^p - X + x₂(u) / u^(p^2)`, where `x₂(T) ∈ ℤ[T]` is the second Witt coordinate of
     `∑_{k=0}^{p-1} [1 + T]^k ∈ W(ℤ[T])`.
-/

namespace OMA.S_mo_265687_c3

open Polynomial

/-- Coordinatewise reduction modulo `p` of a compatible `p`-power root tower. -/
def reduceTower {R : Type} [CommRing R] (p : ℕ) (r : ℕ → R)
    (h : ∀ n, r (n + 1) ^ p = r n) : PreTilt R p :=
  ⟨fun n => Ideal.Quotient.mk (Ideal.span {(p : R)}) (r n),
    fun n => by rw [← map_pow, h]⟩

/-- The ring homomorphism on pre-tilts induced coordinatewise by an embedding of integer rings. -/
def tiltMap {A B : Type} [CommRing A] [CommRing B] (p : ℕ) [Fact p.Prime]
    [Fact (¬ IsUnit (p : A))] [Fact (¬ IsUnit (p : B))] (i : A →+* B) :
    PreTilt A p →+* PreTilt B p :=
  Perfection.map p (Ideal.quotientMap (Ideal.span {(p : B)}) i
    (I := Ideal.span {(p : A)}) (by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
      exact Ideal.subset_span (Set.mem_singleton _)))

/-- The second Witt coordinate `x₂(T) ∈ ℤ[T]` of `∑_{k=0}^{p-1} [1 + T]^k ∈ W(ℤ[T])`. -/
noncomputable def wittX2 (p : ℕ) [Fact p.Prime] : Polynomial ℤ :=
  (∑ k ∈ Finset.range p, WittVector.teichmuller p ((1 + X : Polynomial ℤ) ^ k)).coeff 2

theorem main :
    (∀ (p : ℕ) [Fact p.Prime]
      (K : Type) [NormedField K] [CharZero K] [NormedAlgebra ℚ_[p] K]
      [IsUltrametricDist K] [CompleteSpace K]
      (L : Type) [NormedField L] [NormedAlgebra K L] [CompleteSpace L]
      (A B : Type) [CommRing A] [IsDomain A] [ValuationRing A] [CharZero A]
      [CommRing B] [IsDomain B] [ValuationRing B] [CharZero B]
      (_hensel : HenselianLocalRing B) [CharP (IsLocalRing.ResidueField B) p]
      [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
      (_integersK : ∀ x : K, x ∈ Set.range (algebraMap A K) ↔ ‖x‖ ≤ 1)
      (_integersL : ∀ x : L, x ∈ Set.range (algebraMap B L) ↔ ‖x‖ ≤ 1)
      [Fact (¬ IsUnit (p : A))] [Fact (¬ IsUnit (p : B))]
      [IsAdicComplete (Ideal.span {(p : A)}) A]
      (i : A →+* B) (_incl : ∀ x, algebraMap B L (i x) = algebraMap K L (algebraMap A K x))
      (ζ : B) (_primitive : IsPrimitiveRoot ζ p)
      (_cyclotomic : IntermediateField.adjoin K ({algebraMap B L ζ} : Set L) = ⊤)
      (r : ℕ → A) (_start : r 0 = p) (hr : ∀ n, r (n + 1) ^ p = r n)
      (_dense : ∀ (x : K) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (c : ℕ → ℚ_[p]),
        ‖x - ∑ j ∈ Finset.range (p ^ n),
          algebraMap ℚ_[p] K (c j) * algebraMap A K (r n) ^ j‖ < ε)
      (F E : Type) [Field F] [Field E] [Algebra F E]
      [Algebra (PreTilt A p) F] [IsFractionRing (PreTilt A p) F]
      [Algebra (PreTilt B p) E] [IsFractionRing (PreTilt B p) E]
      (_tiltIncl : ∀ x, algebraMap F E (algebraMap (PreTilt A p) F x) =
        algebraMap (PreTilt B p) E (tiltMap p i x))
      (_tiltDegree : Module.finrank F E = Module.finrank K L),
      let t := algebraMap (PreTilt A p) F (reduceTower p r hr)
      ∃ b : PreTilt B p, b ^ (p - 1) = -tiltMap p i (reduceTower p r hr) ∧
        let a := algebraMap (PreTilt B p) E b
        Module.finrank F E = p - 1 ∧
          IntermediateField.adjoin F ({a} : Set E) = ⊤ ∧
          minpoly F a = X ^ (p - 1) + C t) ∧
    (∀ (p : ℕ) [Fact p.Prime]
      (K : Type) [NormedField K] [CharZero K] [NormedAlgebra ℚ_[p] K]
      [IsUltrametricDist K] [CompleteSpace K]
      (L : Type) [NormedField L] [NormedAlgebra K L] [CompleteSpace L]
      (A B : Type) [CommRing A] [IsDomain A] [ValuationRing A] [CharZero A]
      [CommRing B] [IsDomain B] [ValuationRing B] [CharZero B]
      [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
      (_integersK : ∀ x : K, x ∈ Set.range (algebraMap A K) ↔ ‖x‖ ≤ 1)
      (_integersL : ∀ x : L, x ∈ Set.range (algebraMap B L) ↔ ‖x‖ ≤ 1)
      [Fact (¬ IsUnit (p : A))] [Fact (¬ IsUnit (p : B))]
      (i : A →+* B) (_incl : ∀ x, algebraMap B L (i x) = algebraMap K L (algebraMap A K x))
      (ζ : ℕ → A) (_zeta0 : ζ 0 = 1) (_zeta1 : IsPrimitiveRoot (ζ 1) p)
      (hζ : ∀ n, ζ (n + 1) ^ p = ζ n)
      (_dense : ∀ (x : K) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (c : ℕ → ℚ_[p]),
        ‖x - ∑ j ∈ Finset.range (p ^ n),
          algebraMap ℚ_[p] K (c j) * algebraMap A K (ζ n) ^ j‖ < ε)
      (ϖ : B) (_rootP : ϖ ^ p = p)
      (_kummer : IntermediateField.adjoin K ({algebraMap B L ϖ} : Set L) = ⊤)
      (F E : Type) [Field F] [Field E] [Algebra F E]
      [Algebra (PreTilt A p) F] [IsFractionRing (PreTilt A p) F]
      [Algebra (PreTilt B p) E] [IsFractionRing (PreTilt B p) E]
      (_tiltIncl : ∀ x, algebraMap F E (algebraMap (PreTilt A p) F x) =
        algebraMap (PreTilt B p) E (tiltMap p i x))
      (_tiltDegree : Module.finrank F E = Module.finrank K L),
      let u0 : PreTilt A p := reduceTower p ζ hζ - 1
      let u : F := algebraMap (PreTilt A p) F u0
      (p = 2 → Module.finrank F E = 1 ∧ IntermediateField.adjoin F ({(0 : E)} : Set E) = ⊤) ∧
      (p ≠ 2 →
        ∃ b : PreTilt B p,
          b ^ p - tiltMap p i u0 ^ (p ^ 2 * (p - 1)) * b =
            -(tiltMap p i u0 ^ (p ^ 2 * (p - 1)) *
              Polynomial.aeval (tiltMap p i u0) (wittX2 p)) ∧
          let α : E := algebraMap (PreTilt B p) E b / algebraMap F E u ^ (p ^ 2)
          Module.finrank F E = p ∧
            IntermediateField.adjoin F ({α} : Set E) = ⊤ ∧
            minpoly F α = X ^ p - X + C (Polynomial.aeval u (wittX2 p) / u ^ (p ^ 2)))) := by
  sorry

end OMA.S_mo_265687_c3
