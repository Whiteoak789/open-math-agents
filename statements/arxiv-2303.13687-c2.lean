-- corrects: arxiv-2303.13687
import Mathlib

/-!
# Every class H(p, q) within the known bounds is realized by a grade 3 perfect ideal

Source: https://arxiv.org/abs/2303.13687 , L. W. Christensen, O. Gotchey and A. Hardesty, Sampling
algebra structures on minimal free resolutions of length 3, Section 3.1: "It was conjectured in
[6, Conjecture 7.4] that for ideals of class H with m ≥ 5 and n ≥ 3, the bounds established in
[6, Theorem 1.1] are optimal"; the experiment "provides strong evidence" for it. [6] is
https://arxiv.org/abs/1812.11552 (Christensen, Veliche and Weyman).

**What was wrong.** The first statement only computed the ranks p, q and r of the five
multiplication tables. The source asks which tables occur for an ideal (Avramov's realizability
question), and no ideal appeared in the statement.

**What changed.** The conjecture on the class H is stated: for m ≥ 5 and n ≥ 3, every H(p, q) allowed
by Theorem 1.1 of [6] is the class of an ideal with m generators and type n. The boundary cases
p = n - 1 and q = m - 4 were proved later by Hardesty (https://arxiv.org/abs/2403.01016); the other
cases are open.

Notes.
* As in the source, the ideals are taken in the ring Q of power series in three variables over a
  field k. An ideal I has grade 3 exactly when it is proper and Q/I has finite dimension over k, and
  it is then perfect. I is contained in the square of the maximal ideal. The field may be chosen.
* The algebra A = Tor^Q(Q/I, k) is the homology of the Koszul complex on the variables x over
  R = Q/I. Its terms are R, R^3, R^3 and R, its differentials are, up to sign, the dot product with x,
  the cross product with x and the product with x, and its products are the cross product and the dot
  product of vectors. So `H1`, `H2` and `H3` below say that lists of cycles are bases of A_1, A_2 and
  A_3, which have dimensions m, m + n - 1 and n.
* Table (2.1.1) of [6] for H(p, q): e_{p+1} e_i = f_i for i ≤ p and e_{p+1} f_{p+j} = g_j for j ≤ q,
  all other products of basis vectors being 0 or given by anticommutativity. Here indices start
  from 0, so that e_{p+1} is the vector of index p.
* Theorem 1.1 of [6]: p ≤ m - 1 and q ≤ n; either p = m - 1, q = n and m = n + 2, or p ≤ n - 1 and
  q ≤ m - 4, where p = n - 1 needs q ≡ m - 4 mod 2 and q = m - 4 needs p ≡ n - 1 mod 2.
-/

namespace OMA.S_arxiv_2303_13687_c2

/-- The bounds of Theorem 1.1 of [6]. -/
def Allowed (m n p q : ℕ) : Prop :=
  p + 1 ≤ m ∧ q ≤ n ∧
  ((p + 1 = m ∧ q = n ∧ m = n + 2) ∨
    (p + 1 ≤ n ∧ q + 4 ≤ m ∧ (p + 1 = n → q % 2 = m % 2) ∧ (q + 4 = m → (p + 1) % 2 = n % 2)))

section Koszul

variable {R : Type} [CommRing R]

def dot (a b : Fin 3 → R) : R := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

def cross (a b : Fin 3 → R) : Fin 3 → R :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- The classes of `e` form a basis of the cycles in `R^3` of degree 1 modulo the boundaries. -/
def H1 (k : Type) {R : Type} [Field k] [CommRing R] [Algebra k R] (x : Fin 3 → R) {m : ℕ}
    (e : Fin m → Fin 3 → R) : Prop :=
  (∀ i, dot x (e i) = 0) ∧
  ∀ z : Fin 3 → R, dot x z = 0 → ∃! c : Fin m → k, ∃ b : Fin 3 → R, z - ∑ i, c i • e i = cross x b

/-- The vector is a boundary of degree 2. -/
def Bound2 (x b : Fin 3 → R) : Prop := ∃ c : R, b = fun i => c * x i

/-- The classes of `f` form a basis of the cycles in `R^3` of degree 2 modulo the boundaries. -/
def H2 (k : Type) {R : Type} [Field k] [CommRing R] [Algebra k R] (x : Fin 3 → R) {m : ℕ}
    (f : Fin m → Fin 3 → R) : Prop :=
  (∀ i, cross x (f i) = 0) ∧
  ∀ z : Fin 3 → R, cross x z = 0 → ∃! c : Fin m → k, Bound2 x (z - ∑ i, c i • f i)

/-- `g` is a basis of the cycles of degree 3. -/
def H3 (k : Type) {R : Type} [Field k] [CommRing R] [Algebra k R] (x : Fin 3 → R) {n : ℕ}
    (g : Fin n → R) : Prop :=
  (∀ i j, g i * x j = 0) ∧
  ∀ z : R, (∀ j, z * x j = 0) → ∃! c : Fin n → k, z = ∑ i, c i • g i

end Koszul

/-- The products of the basis vectors are those of the class H(p, q). -/
def TableH {R : Type} [CommRing R] (x : Fin 3 → R) {m n : ℕ} (p q : ℕ)
    (e : Fin m → Fin 3 → R) (f : Fin (m + n - 1) → Fin 3 → R) (g : Fin n → R) : Prop :=
  (∀ (i j : Fin m) (l : Fin (m + n - 1)), i.val = p → j.val < p → l.val = j.val →
    Bound2 x (cross (e i) (e j) - f l)) ∧
  (∀ i j : Fin m, i.val = p → p ≤ j.val → Bound2 x (cross (e i) (e j))) ∧
  (∀ i j : Fin m, i.val ≠ p → j.val ≠ p → Bound2 x (cross (e i) (e j))) ∧
  (∀ (i : Fin m) (l : Fin (m + n - 1)) (j : Fin n), i.val = p → j.val < q → l.val = p + j.val →
    dot (e i) (f l) = g j) ∧
  (∀ (i : Fin m) (l : Fin (m + n - 1)), i.val ≠ p ∨ l.val < p ∨ p + q ≤ l.val →
    dot (e i) (f l) = 0)

/-- There is a grade 3 perfect ideal with `m` generators, type `n` and class H(p, q). -/
def Realized (m n p q : ℕ) : Prop :=
  ∃ (k : Type) (_ : Field k) (I : Ideal (MvPowerSeries (Fin 3) k)),
    I ≤ (Ideal.span (Set.range (fun i : Fin 3 => (MvPowerSeries.X i : MvPowerSeries (Fin 3) k)))) ^ 2 ∧
    FiniteDimensional k (MvPowerSeries (Fin 3) k ⧸ I) ∧
    ∃ x : Fin 3 → MvPowerSeries (Fin 3) k ⧸ I,
      (∀ i, x i = Ideal.Quotient.mk I (MvPowerSeries.X i)) ∧
      ∃ (e : Fin m → Fin 3 → MvPowerSeries (Fin 3) k ⧸ I)
        (f : Fin (m + n - 1) → Fin 3 → MvPowerSeries (Fin 3) k ⧸ I)
        (g : Fin n → MvPowerSeries (Fin 3) k ⧸ I),
        H1 k x e ∧ H2 k x f ∧ H3 k x g ∧ TableH x p q e f g

theorem main : ∀ m n p q : ℕ, 5 ≤ m → 3 ≤ n → Allowed m n p q → Realized m n p q := by sorry

end OMA.S_arxiv_2303_13687_c2
