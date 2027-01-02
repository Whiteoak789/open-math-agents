-- corrects: arxiv-2511.16403
import Mathlib

/-!
# Realizing prime graph complements of T-solvable groups by groups with a small structure

Source: https://arxiv.org/abs/2511.16403, Introduction, Conjecture 0.3: "Let G be a T-solvable
group." Then either the prime graph complement of G "is triangle free and 3-colorable or there exist
solvable groups A and K and a T-solvable almost quasi simple group H such that A is a direct product
of elementary abelian groups, π(K) is disjoint from both π(T) and its neighbors", and H and K act on
A such that G and the semidirect product of A by H × K have the same prime graph complement.

**What was wrong.** The statement was Lemma 1.1.5 of the source, the existence of a Frobenius group
with an elementary abelian kernel and a complement of prime order.

**What changed.** Conjecture 0.3 is stated.

Notes.
* All groups are finite and T is a non-abelian simple group. G is T-solvable if each composition
  factor is abelian or isomorphic to T. Equivalently, G has a subnormal series in which each factor
  is abelian or isomorphic to T. This is the inductive definition below.
* π(G) is the set of primes that divide |G|. In the prime graph complement of G, with vertex set
  π(G), two different primes p and q are adjacent if G has no element of order pq. Here this is a
  graph on all natural numbers in which the numbers outside π(G) are isolated. So two such
  complements are equal if the sets π and the graphs are equal.
* A finite commutative group is a product of elementary abelian groups if and only if its exponent
  is squarefree.
* The source calls H almost quasi simple if it has a normal series 1 ≤ Z ≤ E ≤ H such that E is
  quasi-simple and H/Z is almost simple. We ask that Z is the centre of E, which is what the source
  means. Without this, Z = E would be allowed, and then T × T would be almost quasi simple.
* The source proves the conclusion under conditions on the Schur multiplier, on the outer
  automorphisms of T and on the Fermat primes that divide |T|. For solvable G the first alternative
  is known to hold.
-/

namespace OMA.S_arxiv_2511_16403_c2

/-- The finite group G is T-solvable: it has a subnormal series in which each factor is abelian or
isomorphic to T. -/
inductive TSolvable (T : Type) [Group T] : (G : Type) → [Group G] → Prop
  | one (G : Type) [Group G] : Subsingleton G → TSolvable T G
  | ext (G : Type) [Group G] (N : Subgroup G) [N.Normal] : TSolvable T N →
      ((∀ x y : G ⧸ N, x * y = y * x) ∨ Nonempty ((G ⧸ N) ≃* T)) → TSolvable T G

/-- The set of primes that divide the order of G. -/
def primesOf (G : Type) : Set ℕ := {p | p.Prime ∧ p ∣ Nat.card G}

/-- The prime graph complement of G, as a graph on the natural numbers: different primes p and q in
π(G) are adjacent if no element of G has order p * q. -/
def pgc (G : Type) [Group G] : SimpleGraph ℕ :=
  SimpleGraph.fromRel fun p q =>
    p ∈ primesOf G ∧ q ∈ primesOf G ∧ ∀ g : G, orderOf g ≠ p * q

/-- E is perfect and its quotient by its centre is simple. -/
def IsQuasiSimple (E : Type) [Group E] : Prop :=
  commutator E = ⊤ ∧ IsSimpleGroup (E ⧸ Subgroup.center E)

/-- X has a simple normal subgroup with trivial centralizer. Such a subgroup is not abelian. -/
def IsAlmostSimple (X : Type) [Group X] : Prop :=
  ∃ S : Subgroup X, S.Normal ∧ IsSimpleGroup S ∧ Subgroup.centralizer (S : Set X) = ⊥

/-- H has a quasi-simple normal subgroup E with centre Z such that H/Z is almost simple. -/
def IsAlmostQuasiSimple (H : Type) [Group H] : Prop :=
  ∃ (E Z : Subgroup H) (_ : Z.Normal), E.Normal ∧ IsQuasiSimple E ∧
    Z = (Subgroup.center E).map E.subtype ∧ IsAlmostSimple (H ⧸ Z)

/-- Conjecture 0.3. -/
theorem main : ∀ (T : Type) [Group T] [Finite T], IsSimpleGroup T → (∃ x y : T, x * y ≠ y * x) →
    ∀ (G : Type) [Group G] [Finite G], TSolvable T G →
      ((pgc G).CliqueFree 3 ∧ (pgc G).Colorable 3) ∨
      ∃ (A K H : Type) (_ : CommGroup A) (_ : Group K) (_ : Group H) (φ : H × K →* MulAut A),
        Finite A ∧ Finite K ∧ Finite H ∧
        Squarefree (Monoid.exponent A) ∧ IsSolvable K ∧ TSolvable T H ∧ IsAlmostQuasiSimple H ∧
        (∀ p ∈ primesOf K, p ∉ primesOf T ∧ ∀ q ∈ primesOf T, ¬ (pgc G).Adj q p) ∧
        primesOf (A ⋊[φ] (H × K)) = primesOf G ∧ pgc (A ⋊[φ] (H × K)) = pgc G := by
  sorry

end OMA.S_arxiv_2511_16403_c2
