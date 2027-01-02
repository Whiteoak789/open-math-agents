-- corrects: arxiv-1906.07856
import Mathlib

/-!
# The K-theoretic DT/PT correspondence for the vertex of a toric Calabi-Yau 4-fold

Source: Y. Cao, M. Kool, S. Monavari, K-theoretic DT/PT correspondence for toric Calabi-Yau
4-folds, https://arxiv.org/abs/1906.07856 (v4, 47 pages; Comm. Math. Phys. 396 (2022)).
Conjecture 0.6: `For any finite plane partitions λ, μ, ν, ρ, at most two of which are non-empty,
there are choices of signs such that V^DT_{λμνρ}(t,y,q) = V^PT_{λμνρ}(t,y,q) V^DT_{∅∅∅∅}(t,y,q).`
Theorem 0.7 of the source deduces from it the correspondence for toric Calabi-Yau 4-folds.

**What was wrong.** The previous statement was an auxiliary fact that the paper proves. It did not
contain the conjectured correspondence.

**What changed.** `main` is the displayed identity of Conjecture 0.6, coefficient by coefficient
in `q`, with the vertices of Definition 1.16 written out.

How the source is encoded (Sections 1.1 to 1.5).
* A box `(i, j, k, l)` with `i, j, k, l ≥ 1` is the weight `(i-1, j-1, k-1, l-1)` in `ℤ⁴`, as in
  (12). A finite plane partition in direction `i` is its finite set of boxes, a finite down-closed
  set of weights `w ≥ 0` with `w i = 0`. `InLeg L i` is the region `Leg_i`.
* `CM L` is the solid partition `π_CM(λ,μ,ν,ρ)` of (9), the union of the non-negative legs. A solid
  partition with these asymptotics is `CM L` and a finite set `D` of further boxes, and its
  renormalized volume (Definition 1.2) is `|π_CM| + #D`.
* With at most two non-empty legs a box configuration is a finite set `B` of weights lying in two
  legs, or in one leg with a negative coordinate, closed as in Section 1.1, and `|B| = #B`.
  So the factor `q^|π_CM|` is common to both sides and is left out.
* On the Calabi-Yau torus `t₁t₂t₃t₄ = 1`, so `t^w` depends only on `w i - w 3` for `i = 0, 1, 2`.
  A character is a finitely supported function on `ℤ³`. Values are in the field of
  fractions of `ℚ[s₁, s₂, s₃, x]` with `s_i = t_i^{1/2}`, `x = y^{1/2}` and `s₁s₂s₃s₄ = 1`.
* Write `Z = ∑_i Z_i / (1 - t_i) + W` with `W` a Laurent polynomial. Here `W` is the sum of
  `(1 - #legs containing w) t^w` over the boxes of `CM L`, plus the sum of `t^w` over `D`
  (or `B`). Put this in (18) and (19). All the poles cancel, and with `P̄_i = 1 - t_i⁻¹` and
  `{i, j, k} = {1, 2, 3}` the classes become `ṽ = v - y W̄` and
  `v = W - P̄₁P̄₂P̄₃ W (W̄ + Z̄₄) - ∑_i P̄_j P̄_k (W Z̄_i - t_i⁻¹ W̄ Z_i - t_i⁻¹ Z_i Z̄₄)`
  `+ ∑_{i ≠ j} t_i⁻¹ P̄_k Z_i Z̄_j`. This is `vertexClass`.
* `genus` is `[-ṽ]` in the sense of (20): `[τ] = τ^{1/2} - τ^{-1/2}`, and
  `[∑ τ^a - ∑ τ^b] = ∏ [τ^a] / ∏ [τ^b]`. By Lemma 1.7 the trivial weight is never in the
  denominator. If it is in the numerator the value is `0`, as in the source.

Notes. The signs are one choice for each solid partition and each box configuration, as in
Definition 1.16, and may depend on `λ, μ, ν, ρ`, as in the quoted sentence. The second sentence of
Conjecture 0.6, on uniqueness of the signs, depends on another conjecture (0.5) and is not
part of `main`. The source checks low orders only (Proposition 1.17). The 3-fold correspondence
is a theorem (Kuhn, Liu, Thimm, arXiv:2311.15697), and that paper calls the 4-fold one
conjectural.
-/

namespace OMA.S_arxiv_1906_07856_c2

open Classical

noncomputable section

/-- Weights of the torus `(ℂ*)⁴`. -/
abbrev Wt : Type := Fin 4 → ℤ

/-- Four sets of boxes, the cross-sections of the legs in the four directions. -/
abbrev Legs : Type := Fin 4 → Finset Wt

/-- `A` is the set of boxes of a finite plane partition, placed in the plane `w i = 0`. -/
def IsPlanePartition (i : Fin 4) (A : Finset Wt) : Prop :=
  (∀ w ∈ A, w i = 0 ∧ ∀ j, 0 ≤ w j) ∧
    ∀ w ∈ A, ∀ u : Wt, (∀ j, 0 ≤ u j ∧ u j ≤ w j) → u ∈ A

/-- The weight `w` lies in `Leg_i`, which is infinite in both directions of the axis `i`. -/
def InLeg (L : Legs) (i : Fin 4) (w : Wt) : Prop :=
  Function.update w i 0 ∈ L i

/-- The number of legs containing `w`. -/
def legCount (L : Legs) (w : Wt) : ℕ :=
  (Finset.univ.filter fun i : Fin 4 => InLeg L i w).card

/-- The boxes of the solid partition `π_CM` with the given asymptotics, equation (9). -/
def CM (L : Legs) : Set Wt :=
  {w | (∀ j, 0 ≤ w j) ∧ 1 ≤ legCount L w}

/-- `CM L ∪ D` is a solid partition with the given asymptotics, and `D` is disjoint from
`CM L`. -/
def IsDT (L : Legs) (D : Finset Wt) : Prop :=
  (∀ w ∈ D, (∀ j, 0 ≤ w j) ∧ w ∉ CM L) ∧
    ∀ w ∈ D, ∀ u : Wt, (∀ j, 0 ≤ u j ∧ u j ≤ w j) → u ∈ CM L ∨ u ∈ D

/-- The weights where a box may be placed: those in at least two legs, and those in a leg with a
negative coordinate. -/
def InRegion (L : Legs) (w : Wt) : Prop :=
  2 ≤ legCount L w ∨ (1 ≤ legCount L w ∧ ∃ j, w j < 0)

/-- Box configurations of stable pairs (Section 1.1), for at most two non-empty legs. -/
def IsPT (L : Legs) (B : Finset Wt) : Prop :=
  (∀ w ∈ B, InRegion L w) ∧
    ∀ w : Wt, InRegion L w → (∃ j : Fin 4, w - (Pi.single j 1 : Wt) ∈ B) → w ∈ B

/-- Characters of the torus `t₁t₂t₃t₄ = 1`: Laurent polynomials with integer coefficients, given
by their coefficients. -/
abbrev Chr : Type := (Fin 3 → ℤ) →₀ ℤ

/-- The monomial `t^u`. -/
def mono (u : Fin 3 → ℤ) : Chr := Finsupp.single u 1

/-- Product of characters. -/
def mul (f g : Chr) : Chr :=
  f.sum fun u a => g.sum fun v b => Finsupp.single (u + v) (a * b)

/-- The involution `t ↦ t⁻¹`. -/
def bar (f : Chr) : Chr := Finsupp.mapDomain (fun u => -u) f

/-- The weight `w` restricted to the torus `t₁t₂t₃t₄ = 1`. -/
def res (w : Wt) : Fin 3 → ℤ := fun i => w i.castSucc - w (Fin.last 3)

/-- The character `Z_i` of the cross-section of the leg `i`, equation (14). -/
def legChr (L : Legs) (i : Fin 4) : Chr := ∑ w ∈ L i, mono (res w)

/-- The Laurent polynomial `W = Z - ∑_i Z_i / (1 - t_i)`, where `E` is the set of boxes added to
`π_CM`. The first sum has finitely many non-zero terms. -/
def polyPart (L : Legs) (E : Finset Wt) : Chr :=
  (∑ᶠ w ∈ CM L, (1 - (legCount L w : ℤ)) • mono (res w)) + ∑ w ∈ E, mono (res w)

/-- The character `t_i⁻¹`, for `i = 1, 2, 3`. -/
def tInv (i : Fin 3) : Chr := mono (-(Pi.single i 1 : Fin 3 → ℤ))

/-- The character `P̄_i = 1 - t_i⁻¹`, for `i = 1, 2, 3`. -/
def pBar (i : Fin 3) : Chr := mono 0 - tInv i

/-- The part with leg indices `i, j, k`, a permutation of `1, 2, 3`, in the class `v`. Summed over
the three cyclic permutations it gives all terms other than `W - P̄₁P̄₂P̄₃ W (W̄ + Z̄₄)`. -/
def legTerm (L : Legs) (W : Chr) (i j k : Fin 3) : Chr :=
  let Z : Fin 3 → Chr := fun a => legChr L a.castSucc
  let Z₄ : Chr := legChr L (Fin.last 3)
  mul (mul (tInv i) (mul (pBar j) (pBar k))) (mul (Z i) (bar W + bar Z₄))
    - mul (mul (pBar j) (pBar k)) (mul W (bar (Z i)))
    + mul (mul (tInv i) (pBar k)) (mul (Z i) (bar (Z j)))
    + mul (mul (tInv i) (pBar j)) (mul (Z i) (bar (Z k)))

/-- The class `v` of equation (18) on the torus `t₁t₂t₃t₄ = 1`, after the poles cancel. -/
def vertexClass (L : Legs) (E : Finset Wt) : Chr :=
  let W : Chr := polyPart L E
  W - mul (mul (pBar 0) (mul (pBar 1) (pBar 2))) (mul W (bar W + bar (legChr L (Fin.last 3))))
    + legTerm L W 0 1 2 + legTerm L W 1 2 0 + legTerm L W 2 0 1

/-- The field of fractions of `ℚ[s₁, s₂, s₃, x]`, where `s_i² = t_i` and `x² = y`. -/
abbrev K : Type := FractionRing (MvPolynomial (Fin 4) ℚ)

/-- The elements `s₁, s₂, s₃, x` of `K`. -/
def gen (i : Fin 4) : K := algebraMap (MvPolynomial (Fin 4) ℚ) K (MvPolynomial.X i)

/-- The element `t^{u/2}`. -/
def half (u : Fin 3 → ℤ) : K := ∏ i : Fin 3, gen i.castSucc ^ u i

/-- The bracket `[a²] = a - a⁻¹`. -/
def bracket (a : K) : K := a - a⁻¹

/-- The value `[-ṽ] = [-v + y W̄]`, equations (19) and (20). -/
def genus (L : Legs) (E : Finset Wt) : K :=
  ((vertexClass L E).prod fun u a => bracket (half u) ^ (-a)) *
    (bar (polyPart L E)).prod fun u a => bracket (gen (Fin.last 3) * half u) ^ a

/-- The coefficient of `q^(|π_CM| + n)` in the DT vertex with signs `σ`, Definition 1.16. -/
def dtCoeff (L : Legs) (σ : Finset Wt → ℤˣ) (n : ℕ) : K :=
  ∑ᶠ D ∈ {D : Finset Wt | IsDT L D ∧ D.card = n}, (((σ D : ℤˣ) : ℤ) : K) * genus L D

/-- The coefficient of `q^(|π_CM| + n)` in the PT vertex with signs `σ`, Definition 1.16. -/
def ptCoeff (L : Legs) (σ : Finset Wt → ℤˣ) (n : ℕ) : K :=
  ∑ᶠ B ∈ {B : Finset Wt | IsPT L B ∧ B.card = n}, (((σ B : ℤˣ) : ℤ) : K) * genus L B

/-- The four empty plane partitions. -/
def noLegs : Legs := fun _ => ∅

end

/-- Conjecture 0.6 of the source: the DT vertex is the product of the PT vertex and the DT vertex
without legs, for suitable signs. -/
theorem main :
    ∀ L : Legs, (∀ i, IsPlanePartition i (L i)) →
      (Finset.univ.filter fun i : Fin 4 => (L i).Nonempty).card ≤ 2 →
      ∃ σ τ σ₀ : Finset Wt → ℤˣ, ∀ n : ℕ,
        dtCoeff L σ n =
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ptCoeff L τ p.1 * dtCoeff noLegs σ₀ p.2 := by
  sorry

end OMA.S_arxiv_1906_07856_c2
