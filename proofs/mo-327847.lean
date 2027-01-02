import OMAStatements.S_mo_327847
import Mathlib

-- Assembled from the closed R2 tree of mo-327847.
-- Pieces on main d77f5e8e: reductions/mo-327847.R2.lean and proofs R2.H1, R2.H2, R2.H3.
-- The reduction is inlined because a proof may import only its statement module and Mathlib.
-- H1 and H3 both declare a root-level `inner`, so each leaf sits in its own namespace.
-- The only renamed declarations are the three leaf `theorem OMA.solution` lines.

section OMAWrap_R2
-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
/-!
# The number-field poset via its finite regular actions

MO 327847, first question. This is a different split from the interval
compactness approach in PR 258848. The matching condition in H1 is explained
in the three Left to Solve board notes 3412372, 3412376 and 3412390.

For a finite list of fields, take the Galois closure of their compositum.
Over that quotient use two regular copies of the simple factors of the
base of a wreath product. Equivariant matchings are encoded by products
of diagonals. Identify the two copies by one matching. The other matchings
are then permutations commuting with the first action. H1 asks that the
transported action respect them and preserve the indicated orbit tests.
It does not assume a homomorphism between the finite quotients.

H2 is the group-theoretic double centralizer argument. H3 is the
absolute rigidity theorem of Neukirch and Uchida over the rationals.
We glue finite tests directly in the compact space of pairs of functions.
No coherence of choices of the finite actions is required.
-/
namespace OMA.R_mo_327847_R2
open OMA.S_mo_327847 InfiniteGalois
open scoped Pointwise

/-- The finite matching and orbit tests. The actions factor through
finite permutation groups, with possibly different kernels. -/
def H1 : Prop :=
  letI : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ
  ∀ (φ : NumberFields ≃o NumberFields) (s : Finset NumberFields),
    ∃ (X : Type) (_ : Finite X) (x : X)
      (a b : (Qbar ≃ₐ[ℚ] Qbar) →* Equiv.Perm X),
      (∀ y, ∃ g, a g x = y) ∧
      (∀ g h, a g x = a h x → a g = a h) ∧
      (∀ y, ∃ g, b g x = y) ∧
      (∀ e : Equiv.Perm X, (∀ g y, e (a g y) = a g (e y)) →
        ∀ h y, e (b h y) = b h (e y)) ∧
      ∀ K ∈ s, ∀ g h, a g x = b h x →
        (g ∈ K.val.fixingSubgroup ↔ h ∈ (φ K).val.fixingSubgroup)

/-- A regular permutation group is the centralizer of its centralizer. -/
def H2 : Prop :=
  ∀ (P X : Type) [Group P] [Finite X] (x : X) (a : P →* Equiv.Perm X),
    (∀ y, ∃ g, a g x = y) →
    (∀ g h, a g x = a h x → a g = a h) →
    ∀ v : Equiv.Perm X,
      (∀ e : Equiv.Perm X, (∀ g y, e (a g y) = a g (e y)) →
        ∀ y, e (v y) = v (e y)) →
      ∀ g, a g x = v x → a g = v

/-- Neukirch–Uchida for the automorphisms of the absolute Galois group
of the rationals (compact Hausdorff, so a continuous bijection is a homeomorphism).
K. Uchida, Isomorphisms of Galois groups, J. Math. Soc. Japan 28 (1976). -/
def H3 : Prop :=
  letI : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ
  ∀ e : (Qbar ≃ₐ[ℚ] Qbar) ≃* (Qbar ≃ₐ[ℚ] Qbar), Continuous e →
    ∃ σ : (Qbar ≃ₐ[ℚ] Qbar), ∀ g, e g = σ * g * σ⁻¹

/-- Two clopen tests can be compared by a closed condition. -/
lemma closed_tests {Z : Type} [TopologicalSpace Z] (K L : NumberFields)
    (a b : Z → (@AlgEquiv ℚ Qbar Qbar _ _ _
      (AlgebraicClosure.instAlgebra ℚ) (AlgebraicClosure.instAlgebra ℚ))) (ha : Continuous a) (hb : Continuous b) :
    IsClosed {z | a z ∈ K.val.fixingSubgroup ↔ b z ∈ L.val.fixingSubgroup} := by
  let : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ
  let : IsGalois ℚ Qbar := { to_isSeparable := inferInstance, to_normal := inferInstance }
  have cl (M : NumberFields) (f : Z → (Qbar ≃ₐ[ℚ] Qbar)) (hf : Continuous f) :
      IsClopen {z | f z ∈ M.val.fixingSubgroup} :=
    (show IsClopen (M.val.fixingSubgroup : Set (Qbar ≃ₐ[ℚ] Qbar)) from
      ⟨fixingSubgroup_isClosed M.val, (isOpen_iff_finite M.val).2 M.property⟩).preimage hf
  have A := cl K a ha
  have B := cl L b hb
  convert (A.1.inter B.1).union (A.2.isClosed_compl.inter B.2.isClosed_compl) using 1
  ext
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
  tauto

lemma separate (x : (@AlgEquiv ℚ Qbar Qbar _ _ _
      (AlgebraicClosure.instAlgebra ℚ) (AlgebraicClosure.instAlgebra ℚ))) (hx : ∀ K : NumberFields, x ∈ K.val.fixingSubgroup) :
    x = 1 := by
  let : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ
  let : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  ext u
  let K : NumberFields := ⟨IntermediateField.adjoin ℚ {u},
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral u)⟩
  exact (IntermediateField.mem_fixingSubgroup_iff K.val x).1 (hx K) u
    (IntermediateField.mem_adjoin_simple_self ℚ u)

/-- From all finite matching data obtain simultaneous finite tests for
multiplication and inverse choices. No lifts need to be homomorphisms. -/
lemma finite_lift (h₁ : H1) (h₂ : H2) (φ : NumberFields ≃o NumberFields)
    (s : Finset NumberFields) :
    letI : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ
    ∃ f t : (Qbar ≃ₐ[ℚ] Qbar) → (Qbar ≃ₐ[ℚ] Qbar), ∀ K ∈ s,
      (∀ g h k : (Qbar ≃ₐ[ℚ] Qbar), g * h * k⁻¹ ∈ K.val.fixingSubgroup ↔
        f g * f h * (f k)⁻¹ ∈ (φ K).val.fixingSubgroup) ∧
      (∀ g h, g * (t h)⁻¹ ∈ K.val.fixingSubgroup ↔
        f g * h⁻¹ ∈ (φ K).val.fixingSubgroup) := by
  let : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ
  obtain ⟨X, hX, x, a, b, ha, hreg, hb, hc, htest⟩ := h₁ φ s
  let : Finite X := hX
  have eq (g h) (he : a g x = b h x) : a g = b h :=
    h₂ _ _ x a ha hreg (b h) (fun e he y => hc e he h y) g he
  choose f hf using fun g => hb (a g x)
  choose t ht using fun h => ha (b h x)
  have ef (g) : a g = b (f g) := eq g _ (hf g).symm
  have et (h) : a (t h) = b h := eq _ h (ht h)
  refine ⟨f, t, fun K hK => ⟨fun g h k => htest K hK _ _ ?_, fun g h => htest K hK _ _ ?_⟩⟩
  · rw [map_mul a, map_mul a, map_inv a, ef g, ef h, ef k, map_mul b, map_mul b, map_inv b]
  · rw [map_mul, map_inv, et, ef, map_mul, map_inv]

lemma closed_all {Z I : Type} [TopologicalSpace Z] {p : I → Z → Prop}
    (h : ∀ i, IsClosed {z | p i z}) : IsClosed {z | ∀ i, p i z} := by
  rw [Set.ofPred_forall p]
  exact isClosed_iInter h

set_option maxHeartbeats 650000 in
/-- Compactness using triples for multiplication and mixed pairs for the
inverse. Every function evaluation in a test is at a fixed argument. -/
lemma coherent (h₁ : H1) (h₂ : H2) (φ : NumberFields ≃o NumberFields) :
    letI : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ
    ∃ f t : (Qbar ≃ₐ[ℚ] Qbar) → (Qbar ≃ₐ[ℚ] Qbar), ∀ K : NumberFields,
      (∀ g h k : (Qbar ≃ₐ[ℚ] Qbar), g * h * k⁻¹ ∈ K.val.fixingSubgroup ↔
        f g * f h * (f k)⁻¹ ∈ (φ K).val.fixingSubgroup) ∧
      (∀ g h, g * (t h)⁻¹ ∈ K.val.fixingSubgroup ↔
        f g * h⁻¹ ∈ (φ K).val.fixingSubgroup) := by
  classical
  let : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ
  let : IsGalois ℚ Qbar := { to_isSeparable := inferInstance, to_normal := inferInstance }
  let D (K : NumberFields) : Set (((Qbar ≃ₐ[ℚ] Qbar) → (Qbar ≃ₐ[ℚ] Qbar)) × ((Qbar ≃ₐ[ℚ] Qbar) → (Qbar ≃ₐ[ℚ] Qbar))) :=
    {p | (∀ g h k : (Qbar ≃ₐ[ℚ] Qbar), g * h * k⁻¹ ∈ K.val.fixingSubgroup ↔
        p.1 g * p.1 h * (p.1 k)⁻¹ ∈ (φ K).val.fixingSubgroup) ∧
      (∀ g h, g * (p.2 h)⁻¹ ∈ K.val.fixingSubgroup ↔
        p.1 g * h⁻¹ ∈ (φ K).val.fixingSubgroup)}
  have hD (K) : IsClosed (D K) := by
    unfold D
    apply IsClosed.inter
    · apply closed_all
      intro g
      apply closed_all
      intro h
      apply closed_all
      intro k
      refine closed_tests (Z := (((Qbar ≃ₐ[ℚ] Qbar) → (Qbar ≃ₐ[ℚ] Qbar)) × ((Qbar ≃ₐ[ℚ] Qbar) → (Qbar ≃ₐ[ℚ] Qbar)))) K (φ K) (fun _ => g * h * k⁻¹)
          (fun p => p.1 g * p.1 h * (p.1 k)⁻¹) continuous_const ?_
      exact (((continuous_apply g).comp continuous_fst).mul
        ((continuous_apply h).comp continuous_fst)).mul
          ((continuous_apply k).comp continuous_fst).inv
    · apply closed_all
      intro g
      apply closed_all
      intro h
      refine closed_tests (Z := (((Qbar ≃ₐ[ℚ] Qbar) → (Qbar ≃ₐ[ℚ] Qbar)) × ((Qbar ≃ₐ[ℚ] Qbar) → (Qbar ≃ₐ[ℚ] Qbar)))) K (φ K) (fun p => g * (p.2 h)⁻¹)
          (fun p => p.1 g * h⁻¹) ?_ ?_
      · exact continuous_const.mul ((continuous_apply h).comp continuous_snd).inv
      · exact ((continuous_apply g).comp continuous_fst).mul continuous_const
  let U (s : Finset NumberFields) := ⋂ K ∈ s, D K
  have hU (s) : IsClosed (U s) := isClosed_iInter fun K => isClosed_iInter fun _ => hD K
  have dir : Directed (· ⊇ ·) U := by
    refine fun s t => ⟨s ∪ t, ?_, ?_⟩
    · exact fun p hp => Set.mem_iInter₂.mpr fun K hk =>
        Set.mem_iInter₂.mp hp K (Finset.mem_union_left _ hk)
    · exact fun p hp => Set.mem_iInter₂.mpr fun K hk =>
        Set.mem_iInter₂.mp hp K (Finset.mem_union_right _ hk)
  have ne (s) : (U s).Nonempty := by
    obtain ⟨f, t, ht⟩ := finite_lift h₁ h₂ φ s
    exact ⟨(f, t), Set.mem_iInter₂.mpr ht⟩
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    U dir ne (fun s => (hU s).isCompact) hU
  exact ⟨p.1, p.2, fun K => Set.mem_iInter₂.mp (Set.mem_iInter.mp hp {K}) K
    (Finset.mem_singleton_self _)⟩

/-- The mixed tests describe a closed graph. The second factor is compact,
so preimages of closed sets under the forward map are closed. -/
lemma lift_continuous (φ : NumberFields ≃o NumberFields)
    (f t : (@AlgEquiv ℚ Qbar Qbar _ _ _
      (AlgebraicClosure.instAlgebra ℚ) (AlgebraicClosure.instAlgebra ℚ)) → (@AlgEquiv ℚ Qbar Qbar _ _ _
      (AlgebraicClosure.instAlgebra ℚ) (AlgebraicClosure.instAlgebra ℚ)))
    (h : ∀ (K : NumberFields) (g v : (@AlgEquiv ℚ Qbar Qbar _ _ _
      (AlgebraicClosure.instAlgebra ℚ) (AlgebraicClosure.instAlgebra ℚ))),
      g * (t v)⁻¹ ∈ K.val.fixingSubgroup ↔
        f g * v⁻¹ ∈ (φ K).val.fixingSubgroup) :
    Continuous f := by
  let : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ
  let : IsGalois ℚ Qbar := { to_isSeparable := inferInstance, to_normal := inferInstance }
  have hgraph : IsClosed {p : (Qbar ≃ₐ[ℚ] Qbar) × (Qbar ≃ₐ[ℚ] Qbar) | f p.1 = p.2} := by
    have eq : {p : (Qbar ≃ₐ[ℚ] Qbar) × (Qbar ≃ₐ[ℚ] Qbar) | f p.1 = p.2} =
        ⋂ (K : NumberFields) (v : (Qbar ≃ₐ[ℚ] Qbar)),
          {p | p.1 * (t v)⁻¹ ∈ K.val.fixingSubgroup ↔
            p.2 * v⁻¹ ∈ (φ K).val.fixingSubgroup} := by
      ext p
      constructor
      · intro hp
        change f p.1 = p.2 at hp
        exact Set.mem_iInter₂.mpr fun K v => (h K p.1 v).trans (by rw [hp])
      · intro hp
        apply mul_inv_eq_one.mp
        apply separate
        intro L
        obtain ⟨K, rfl⟩ := φ.surjective L
        apply (h K p.1 p.2).mp
        apply (Set.mem_iInter₂.mp hp K p.2).mpr
        rw [mul_inv_cancel]
        exact Subgroup.one_mem _
    rw [eq]
    exact isClosed_iInter fun K => isClosed_iInter fun v =>
      closed_tests (Z := (Qbar ≃ₐ[ℚ] Qbar) × (Qbar ≃ₐ[ℚ] Qbar)) K (φ K) (fun p => p.1 * (t v)⁻¹)
        (fun p => p.2 * v⁻¹) (continuous_fst.mul continuous_const)
          (continuous_snd.mul continuous_const)
  apply continuous_iff_isClosed.mpr
  intro S hS
  have eq : f ⁻¹' S = Prod.fst '' ({p : (Qbar ≃ₐ[ℚ] Qbar) × (Qbar ≃ₐ[ℚ] Qbar) | f p.1 = p.2} ∩ Prod.snd ⁻¹' S) := by
    ext g
    constructor
    · intro hg
      exact ⟨(g, f g), ⟨rfl, hg⟩, rfl⟩
    · rintro ⟨⟨x,y⟩, ⟨he, hy⟩, rfl⟩
      change f x = y at he
      change f x ∈ S
      exact he.symm ▸ (show y ∈ S from hy)
  rw [eq]
  exact ((hgraph.inter (hS.preimage continuous_snd)).isCompact.image continuous_fst).isClosed

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_327847.main := by
  intro h₁ h₂ h₃ φ
  let : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ
  let : IsGalois ℚ Qbar := { to_isSeparable := inferInstance, to_normal := inferInstance }
  obtain ⟨f, t, ht⟩ := coherent h₁ h₂ φ
  have left : Function.LeftInverse t f := by
    intro g
    apply Eq.symm
    apply mul_inv_eq_one.mp
    exact separate _ fun K => ((ht K).2 g (f g)).mpr (by rw [mul_inv_cancel]; exact Subgroup.one_mem _)
  have right : Function.RightInverse t f := by
    intro g
    apply mul_inv_eq_one.mp
    apply separate
    intro L
    obtain ⟨K, rfl⟩ := φ.surjective L
    exact ((ht K).2 (t g) g).mp (by rw [mul_inv_cancel]; exact Subgroup.one_mem _)
  have mul (g h : (Qbar ≃ₐ[ℚ] Qbar)) : f (g * h) = f g * f h := by
    apply Eq.symm
    apply mul_inv_eq_one.mp
    apply separate
    intro L
    obtain ⟨K, rfl⟩ := φ.surjective L
    exact ((ht K).1 g h (g * h)).mp (by rw [mul_inv_cancel]; exact Subgroup.one_mem _)
  let e : (Qbar ≃ₐ[ℚ] Qbar) ≃* (Qbar ≃ₐ[ℚ] Qbar) := ⟨⟨f, t, left, right⟩, mul⟩
  obtain ⟨σ, hσ⟩ := h₃ e (lift_continuous φ f t fun K => (ht K).2)
  refine ⟨σ, fun K => ?_⟩
  have hm (g : (Qbar ≃ₐ[ℚ] Qbar)) : g ∈ K.val.fixingSubgroup ↔ e g ∈ (φ K).val.fixingSubgroup := by
    have h0 : f 1 = 1 := map_one e
    have hh := (ht K).1 g 1 1
    rw [h0, inv_one, mul_one, mul_one, mul_one, mul_one] at hh
    exact hh
  have he : (φ K).val.fixingSubgroup = (K.val.map σ.toAlgHom).fixingSubgroup := by
    rw [IsGalois.map_fixingSubgroup]
    ext g
    rw [Subgroup.mem_smul_pointwise_iff_exists]
    constructor
    · intro hg
      obtain ⟨u, rfl⟩ := e.surjective g
      exact ⟨u, (hm u).mpr hg, (hσ u).symm⟩
    · rintro ⟨u, hu, rfl⟩
      rw [← show e u = (MulAut.conj σ) • u from hσ u]
      exact (hm u).mp hu
  exact (fixedField_fixingSubgroup _).symm.trans
    ((congrArg IntermediateField.fixedField he).trans (fixedField_fixingSubgroup _))

end OMA.R_mo_327847_R2
end OMAWrap_R2

section OMAWrap_H1
namespace OMAMerge_H1
/-!
# Finite regular actions for the number-field poset

A collaboration by @deetilya and @mjkang-estrella. The reduction and the idea
of using two regular families and matching diagonals are due to @mjkang-estrella.

We work on the dual poset of open subgroups of the absolute Galois group.
The modular identities and a chain condition detect relative normality
after passage to a suitable finite quotient. We construct those quotients
by two elementary abelian lifts, first in characteristic three and then two.

In the resulting wreath product, each copy of the translation subgroup
labels a coordinate. Transported conjugation permutes the labels. Orbits
recover field membership, and diagonals between the two rows force the
new permutations to commute with every right translation.
-/

noncomputable section

namespace Matching327847

open Function Subgroup

section Lattice
variable {P Q R : Type} [Lattice P] [Lattice Q] [Lattice R]

/-- An order embedding with convex image. -/
structure Seg (P Q : Type) [Lattice P] [Lattice Q] where
  f : P → Q
  le : ∀ {a b}, f a ≤ f b ↔ a ≤ b
  fill : ∀ {a b y}, f a ≤ y → y ≤ f b → ∃ c, f c = y

instance : CoeFun (Seg P Q) (fun _ => P → Q) := ⟨Seg.f⟩

namespace Seg
variable (e : Seg P Q)

theorem mono : Monotone e := fun _ _ h => e.le.mpr h

theorem inj : Injective e := fun _ _ h =>
  le_antisymm (e.le.mp h.le) (e.le.mp h.ge)

theorem sup (a b) : e (a ⊔ b) = e a ⊔ e b := by
  obtain ⟨c,hc⟩ := e.fill (le_sup_left : e a ≤ e a ⊔ e b)
    (sup_le (e.mono le_sup_left) (e.mono le_sup_right) : _ ≤ e (a ⊔ b))
  refine le_antisymm ?_ (sup_le (e.mono le_sup_left) (e.mono le_sup_right))
  rw [← hc, e.le]
  exact sup_le (e.le.mp (hc.symm ▸ le_sup_left)) (e.le.mp (hc.symm ▸ le_sup_right))

theorem inf (a b) : e (a ⊓ b) = e a ⊓ e b := by
  obtain ⟨c,hc⟩ := e.fill
    (le_inf (e.mono inf_le_left) (e.mono inf_le_right) : e (a ⊓ b) ≤ e a ⊓ e b)
    inf_le_left
  refine le_antisymm (le_inf (e.mono inf_le_left) (e.mono inf_le_right)) ?_
  rw [← hc, e.le]
  exact le_inf (e.le.mp (hc.symm ▸ inf_le_left)) (e.le.mp (hc.symm ▸ inf_le_right))

def post (u : Q ≃o R) : Seg P R where
  f a := u (e a)
  le := by simp [e.le]
  fill := by
    intro a b y ha hb
    obtain ⟨c, hc⟩ := e.fill (u.le_symm_apply.mpr ha) (u.symm_apply_le.mpr hb)
    exact ⟨c, by simp [hc]⟩

def ofIso (u : P ≃o Q) : Seg P Q where
  f := u
  le := u.le_iff_le
  fill := fun {_ _ y} _ _ => u.surjective y

variable [BoundedOrder P] [BoundedOrder R]

/-- Compare two presentations of intervals in a common poset. -/
theorem factor (d : Seg R Q) (lo : e ⊥ ≤ d ⊥) (hi : d ⊤ ≤ e ⊤) :
    ∃ k : Seg R P, ∀ x, e (k x) = d x := by
  choose k hk using fun x : R =>
    e.fill (lo.trans (d.mono (bot_le : ⊥ ≤ x))) ((d.mono le_top).trans hi)
  have le {x y} : k x ≤ k y ↔ x ≤ y := by rw [← e.le, hk, hk, d.le]
  refine ⟨⟨k, le, ?_⟩, hk⟩
  intro x y z hx hy
  obtain ⟨w, hw⟩ := d.fill (y := e z) (by rw [← hk x]; exact e.mono hx)
    (by rw [← hk y]; exact e.mono hy)
  exact ⟨w, e.inj ((hk w).trans hw)⟩

end Seg

def Modular (l d : P) : Prop :=
  (∀ x z, l ≤ x → x ≤ z → (x ⊔ d) ⊓ z = x ⊔ (d ⊓ z)) ∧
  (∀ y z, l ≤ y → d ≤ z → (y ⊔ d) ⊓ z = (y ⊓ z) ⊔ d)

def Thin (l d : P) : Prop :=
  ∀ x y, l ≤ x → x ≤ d → l ≤ y → y ≤ d → x ≤ y ∨ y ≤ x

theorem Modular.pull {l d : P} (e : Seg P Q) (h : Modular (e l) (e d)) :
    Modular l d := by
  constructor
  · intro x z hx hz
    apply e.inj
    simp only [e.sup, e.inf]
    exact h.1 _ _ (e.mono hx) (e.mono hz)
  · intro y z hy hz
    apply e.inj
    simp only [e.sup, e.inf]
    exact h.2 _ _ (e.mono hy) (e.mono hz)

theorem Thin.pull {l d : P} (e : Seg P Q) (h : Thin (e l) (e d)) : Thin l d := by
  intro x y hl hd hl' hd'
  exact (h _ _ (e.mono hl) (e.mono hd) (e.mono hl') (e.mono hd')).imp e.le.mp e.le.mp

variable [OrderBot P]

theorem Modular.up {d : P} (h : Modular ⊥ d) (l : P) : Modular l (l ⊔ d) := by
  constructor
  · intro x z hx hz
    rw [← sup_assoc, sup_eq_left.mpr hx, h.1 x z bot_le hz, h.1 l z bot_le (hx.trans hz),
      ← sup_assoc, sup_eq_left.mpr hx]
  · intro y z hy hz
    rw [← sup_assoc, sup_eq_left.mpr hy, h.2 y z bot_le (le_sup_right.trans hz),
      ← sup_assoc, sup_eq_left.mpr (le_inf hy (le_sup_left.trans hz))]

theorem Modular.cut {d : P} (h : Modular ⊥ d) (s : P) :
    (∀ x z, x ≤ z → z ≤ s → (x ⊔ (d ⊓ s)) ⊓ z = x ⊔ (d ⊓ s ⊓ z)) ∧
    (∀ y z, y ≤ s → z ≤ s → d ⊓ s ≤ z →
      (y ⊔ (d ⊓ s)) ⊓ z = (y ⊓ z) ⊔ (d ⊓ s)) := by
  constructor
  · intro x z hx hz
    rw [← h.1 x s bot_le (hx.trans hz), inf_assoc, inf_eq_right.mpr hz,
      h.1 x z bot_le hx, inf_assoc, inf_eq_right.mpr hz]
  · intro y z hy hz hd
    have hs : (z ⊔ d) ⊓ s = z := by
      rw [h.1 z s bot_le hz, sup_eq_left.mpr hd]
    have he : y ⊓ (z ⊔ d) = y ⊓ z := by
      calc
        _ = y ⊓ ((z ⊔ d) ⊓ s) := by rw [inf_left_comm, inf_eq_left.mpr hy, inf_comm]
        _ = _ := by rw [hs]
    calc
      _ = ((y ⊔ d) ⊓ (z ⊔ d)) ⊓ s := by
        rw [← h.1 y s bot_le hy, inf_assoc, inf_eq_right.mpr hz, inf_assoc, hs]
      _ = _ := by rw [h.2 _ _ bot_le le_sup_right, he, h.1 _ _ bot_le (inf_le_left.trans hy)]

end Lattice

section Chain

variable {G : Type} [Group G]

def inner (g : G) : Subgroup G ≃o Subgroup G where
  toFun H := H.map (MulAut.conj g)
  invFun H := H.comap (MulAut.conj g)
  left_inv H := H.comap_map_eq_self_of_injective (MulAut.conj g).injective
  right_inv H := H.map_comap_eq_self_of_surjective (MulAut.conj g).surjective
  map_rel_iff' := map_le_map_iff_of_injective (MulAut.conj g).injective

theorem inner_mod {M : Subgroup G} (hm : Modular ⊥ M) (x : G) :
    Modular ⊥ (inner x M) := by
  apply Modular.pull (Seg.ofIso (inner x).symm)
  change Modular ((inner x).symm ⊥) ((inner x).symm (inner x M))
  simpa using hm

theorem cyclic_le [Finite G] [IsCyclic G] (A B : Subgroup G)
    (h : Nat.card A ∣ Nat.card B) : A ≤ B := by
  let := IsCyclic.commGroup (α := G)
  let K := (powMonoidHom (Nat.card B) : G →* G).ker
  have sub (X : Subgroup G) (hx : Nat.card X ∣ Nat.card B) : X ≤ K := by
    intro x hxx
    exact orderOf_dvd_iff_pow_eq_one.mp ((X.orderOf_dvd_natCard hxx).trans hx)
  have hb : B = K := Subgroup.eq_of_le_of_card_ge (sub B dvd_rfl)
    (by rw [show Nat.card K = _ from IsCyclic.card_powMonoidHom_ker (G := G) _]
        exact Nat.le_of_dvd Nat.card_pos (Nat.gcd_dvd_right _ _))
  exact (sub A h).trans hb.ge

theorem cyclic_chain [Finite G] (C : Subgroup G) [IsCyclic C] {p n : ℕ} (hp : p.Prime)
    (hc : Nat.card C ∣ p ^ n) (A B : Subgroup G) (ha : A ≤ C) (hb : B ≤ C) :
    A ≤ B ∨ B ≤ A := by
  have cmp (X Y : Subgroup C) : Nat.card X ∣ Nat.card Y ∨ Nat.card Y ∣ Nat.card X := by
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp (X.card_subgroup_dvd_card.trans hc)
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (Y.card_subgroup_dvd_card.trans hc)
    rw [hi,hj]
    exact (le_total i j).imp (pow_dvd_pow p) (pow_dvd_pow p)
  rcases cmp (A.subgroupOf C) (B.subgroupOf C) with h|h
  · exact .inl fun x hx => cyclic_le _ _ h (show (⟨x,ha hx⟩ : C) ∈ A.subgroupOf C from hx)
  · exact .inr fun x hx => cyclic_le _ _ h (show (⟨x,hb hx⟩ : C) ∈ B.subgroupOf C from hx)

def Rigid (G : Type) [Group G] : Prop :=
  ∀ D : Subgroup G, Modular ⊥ D → Thin ⊥ D → D = ⊥

/-- A failed normality test gives a conjugate whose join cuts out a nontrivial
modular chain in the interval. A cyclic group of prime power order supplies the chain. -/
theorem normal_segment [Finite G] {W : Type} [Group W] (hw : Rigid W)
    (e : Seg (Subgroup W) (Subgroup G)) (ht : e ⊤ = ⊤)
    (hm : Modular ⊥ (e ⊥)) : (e ⊥).Normal := by
  let M := e ⊥
  by_contra bad
  have hne : (normalizer (M : Set G)).index ≠ 1 := by
    rw [Ne, index_eq_one, normalizer_eq_top_iff]
    exact bad
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hne
  let := Fact.mk hp
  let S := Classical.arbitrary (Sylow p G)
  apply S.not_dvd_index
  refine hd.trans (index_dvd_of_le ?_)
  apply le_normalizer_iff.mpr
  intro x hx y hy
  obtain ⟨n,hn⟩ := S.isPGroup' ⟨x,hx⟩
  have hpow : x ^ p ^ n = 1 := congrArg Subtype.val hn
  let C := zpowers x
  have hc : Nat.card C ∣ p ^ n := by
    rw [show Nat.card C = orderOf x from Nat.card_zpowers x]
    exact orderOf_dvd_of_pow_eq_one hpow
  let D := M ⊔ inner x M
  have hdle : D ≤ M ⊔ C := by
    refine sup_le le_sup_left ?_
    rintro _ ⟨z,hz,rfl⟩
    have tx : x ∈ M ⊔ C := (le_sup_right : C ≤ M ⊔ C) (mem_zpowers x)
    exact mul_mem (mul_mem tx ((le_sup_left : M ≤ M ⊔ C) hz)) (inv_mem tx)
  have thin : Thin M D := by
    intro A B a₁ a₂ b₁ b₂
    have aux (X : Subgroup G) (hl : M ≤ X) (hu : X ≤ D) : X = (X ⊓ C) ⊔ M := by
      have hh : X ≤ C ⊔ M := (hu.trans hdle).trans_eq (sup_comm _ _)
      have h := hm.2 C X bot_le hl
      rw [inf_eq_right.mpr hh, inf_comm C X] at h
      exact h
    rw [aux A a₁ a₂, aux B b₁ b₂]
    exact (cyclic_chain C hp hc _ _ inf_le_right inf_le_right).imp
      (fun h => sup_le_sup h le_rfl) (fun h => sup_le_sup h le_rfl)
  obtain ⟨d, ed⟩ := e.fill (show e ⊥ ≤ D from le_sup_left) (by rw [ht]; exact le_top)
  have hdb : d = ⊥ := by
    apply hw
    · apply Modular.pull e
      rw [ed]
      exact (inner_mod hm x).up M
    · apply Thin.pull e
      rw [ed]
      exact thin
  have hde : D = M := ed.symm.trans (congrArg e.f hdb)
  exact (show inner x M ≤ M from le_sup_right.trans hde.le)
    (show x * y * x⁻¹ ∈ M.map (MulAut.conj x) from ⟨y,hy,rfl⟩)

end Chain

/-! The affine group on four points. -/

abbrev Three := Multiplicative (Fin 3)
abbrev Plane := Fin 2 × Fin 2

structure Aff where
  v : Plane
  r : Three
  deriving DecidableEq, Fintype

namespace Aff

def turn (c : Three) (v : Plane) : Plane :=
  if c.toAdd = 0 then v else if c.toAdd = 1 then (v.2, v.1 + v.2) else (v.1 + v.2, v.1)

instance : One Aff := ⟨⟨0,1⟩⟩
instance : Mul Aff := ⟨fun a b => ⟨a.v + turn a.r b.v, a.r * b.r⟩⟩
instance : Inv Aff := ⟨fun a => ⟨turn a.r⁻¹ a.v, a.r⁻¹⟩⟩

theorem turn_mul (i j : Three) (a b : Plane) :
    turn i (a + turn j b) = turn i a + turn (i*j) b := by
  revert i j a b
  decide +kernel

instance : Group Aff where
  mul_assoc a b c := by
    change Aff.mk ((a.v + turn a.r b.v) + turn (a.r*b.r) c.v) ((a.r*b.r)*c.r) =
      Aff.mk (a.v + turn a.r (b.v + turn b.r c.v)) (a.r*(b.r*c.r))
    rw [turn_mul, add_assoc, mul_assoc]
  one_mul := by decide +kernel
  mul_one := by decide +kernel
  inv_mul_cancel := by decide +kernel

def pr : Aff →* Three where
  toFun x := x.r
  map_one' := rfl
  map_mul' _ _ := rfl

def sec : Three →* Aff where
  toFun i := ⟨0,i⟩
  map_one' := rfl
  map_mul' := by decide +kernel

abbrev V := pr.ker

def t := sec (Multiplicative.ofAdd (1 : Fin 3))
def a : Aff := ⟨(1,0),1⟩

theorem v_comm : ∀ x y : Aff, x.r = 1 → y.r = 1 → x*y = y*x := by decide +kernel
theorem v_sq : ∀ x : Aff, x.r = 1 → x^2 = 1 := by decide +kernel
theorem three_cube : ∀ x : Three, x^3 = 1 := by decide +kernel

theorem move : ∀ x y : Aff, x.r ≠ 1 → y.r = 1 → y ≠ 1 →
    (x*y*x⁻¹).r = 1 ∧ x*y*x⁻¹ ≠ 1 ∧ x*y*x⁻¹ ≠ y := by decide +kernel

theorem span : ∀ x y : Aff, x.r = 1 → x ≠ 1 → y.r = 1 →
    y = 1 ∨ y = x ∨ y = t*x*t⁻¹ ∨ y = t⁻¹*x*t := by decide +kernel

theorem twist : ∀ x : Aff, x.r = 1 → x ≠ 1 →
    (x*t*x⁻¹).v ≠ 0 := by decide +kernel

theorem notCentral : ∀ x : Aff, x ≠ 1 →
    x*a ≠ a*x ∨ x*t ≠ t*x := by decide +kernel

theorem ta : t.r ≠ 1 ∧ a.r = 1 ∧ a ≠ 1 := by decide +kernel


def line (x : Aff) (hx : x ∈ V) : Subgroup Aff where
  carrier := {y | y = 1 ∨ y = x}
  one_mem' := .inl rfl
  mul_mem' := by
    rintro y z (rfl|rfl) (rfl|rfl) <;> simp [← sq, v_sq _ hx]
  inv_mem' := by
    rintro y (rfl|rfl)
    · exact .inl inv_one
    · exact .inr (inv_eq_of_mul_eq_one_right (by rw [← sq]; exact v_sq _ hx))

theorem line_le {x : Aff} (hx : x ∈ V) {D : Subgroup Aff} (hd : x ∈ D) : line x hx ≤ D := by
  rintro y (rfl|rfl)
  · exact one_mem D
  · exact hd

theorem uniq {D : Subgroup Aff} (hd : Thin ⊥ D)
    {x y : Aff} (hx : x ∈ D) (hy : y ∈ D)
    (vx : x ∈ V) (vy : y ∈ V) (nx : x ≠ 1) (ny : y ≠ 1) : y = x := by
  rcases hd _ _ bot_le (line_le vx hx) bot_le (line_le vy hy) with h|h
  · exact (Or.resolve_left (h (show x ∈ line x vx from .inr rfl)) nx).symm
  · exact Or.resolve_left (h (show y ∈ line y vy from .inr rfl)) ny

theorem fixed_all (x : Aff) (h : ∀ D : Subgroup Aff, ∀ y ∈ D, x*y*x⁻¹ ∈ D) : x = 1 := by
  have xr : x.r = 1 := by
    by_contra hn
    have hm := move x a hn ta.2.1 ta.2.2
    exact (h (line a ta.2.1) a (.inr rfl) : x*a*x⁻¹ = 1 ∨ x*a*x⁻¹ = a).elim hm.2.1 hm.2.2
  by_contra hn
  obtain ⟨c,hc⟩ := h sec.range t ⟨_,rfl⟩
  exact twist x xr hn ((congrArg Aff.v hc).symm)

theorem sec_inf : sec.range ⊓ V = ⊥ := by
  refine eq_bot_iff.mpr ?_
  rintro _ ⟨⟨c,rfl⟩,hc⟩
  exact mem_bot.mpr (congrArg sec (show c = 1 from hc))

theorem rigid : Rigid Aff := by
  intro D hm hd
  have hv : D ≤ V := by
    intro x hx
    change x.r = 1
    by_contra hn
    have hi : D ⊓ V = ⊥ := by
      refine eq_bot_iff.mpr ?_
      rintro y ⟨hy,vy⟩
      apply mem_bot.mpr
      by_contra ny
      rcases hd _ _ bot_le (zpowers_le_of_mem hx) bot_le (line_le vy hy) with h|h
      · exact hn (show x ∈ V from line_le vy vy (h (mem_zpowers x)))
      obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp (h (show y ∈ line y vy from .inr rfl))
      exact (move x _ hn vy ny).2.2 (by rw [(Commute.refl x).zpow_right k |>.eq, mul_inv_cancel_right])
    have ha : a ∈ V := ta.2.1
    have h := hm.1 (line a ha) V bot_le (line_le ha ha)
    rw [hi, sup_bot_eq] at h
    have hh := move x a hn ha ta.2.2
    have hz : x*a*x⁻¹ ∈ (line a ha ⊔ D) ⊓ V :=
      ⟨mul_mem (mul_mem (mem_sup_right hx) (mem_sup_left (.inr rfl)))
        (mem_sup_right (inv_mem hx)), hh.1⟩
    rw [h] at hz
    exact (show x*a*x⁻¹ = 1 ∨ x*a*x⁻¹ = a from hz).elim hh.2.1 hh.2.2
  refine eq_bot_iff.mpr ?_
  intro x hx
  apply mem_bot.mpr
  by_contra hn
  have h := hm.2 sec.range V bot_le hv
  rw [sec_inf, bot_sup_eq] at h
  have ht : t ∈ sec.range := ⟨_,rfl⟩
  have hh := move t x ta.1 (hv hx) hn
  have hz : t*x*t⁻¹ ∈ (sec.range ⊔ D) ⊓ V :=
    ⟨mul_mem (mul_mem (mem_sup_left ht) (mem_sup_right hx)) (mem_sup_left (inv_mem ht)), hh.1⟩
  rw [h] at hz
  exact hh.2.2 (uniq hd hx hz (hv hx) hh.1 hn hh.2.1)

theorem min_normal {D : Subgroup Aff} (hd : D.Normal) {x : Aff} (hx : x ∈ D) (hn : x ≠ 1) :
    V ≤ D := by
  have nc : ∃ y : Aff, x*y ≠ y*x :=
    (notCentral x hn).elim (fun h => ⟨a,h⟩) (fun h => ⟨t,h⟩)
  obtain ⟨y,hy⟩ := nc
  let z := x * (y*x⁻¹*y⁻¹)
  have hz : z ∈ D := mul_mem hx (hd.conj_mem _ (inv_mem hx) _)
  have hv : z ∈ V := by
    rw [MonoidHom.mem_ker]
    simp only [z, map_mul, map_inv]
    rw [mul_assoc (pr y), mul_left_comm (pr y), mul_inv_cancel, mul_one, mul_inv_cancel]
  have hne : z ≠ 1 := by
    intro h
    apply hy
    have : x*y*x⁻¹*y⁻¹ = 1 := by simpa [z, mul_assoc] using h
    exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp this)
  intro w hw
  rcases span z w hv hne hw with rfl|rfl|rfl|rfl
  · exact one_mem D
  · exact hz
  · exact hd.conj_mem _ hz t
  · simpa using hd.conj_mem _ hz t⁻¹

end Aff

section Embedded

variable {G H : Type} [Group G] [Group H] {u : G →* H} (hu : Injective u)

include hu in
theorem mod_comap {D : Subgroup H} (h : Modular ⊥ D) : Modular ⊥ (D.comap u) := by
  have hi : (D.comap u).map u = D ⊓ u.range := (map_comap_eq u D).trans (inf_comm _ _)
  have c := h.cut u.range
  constructor
  · intro x z _ hx
    apply (map_injective hu)
    rw [map_inf _ _ _ hu, Subgroup.map_sup, Subgroup.map_sup, map_inf _ _ _ hu, hi]
    exact c.1 _ _ (map_mono hx) (map_le_range _ _)
  · intro y z _ hz
    apply (map_injective hu)
    rw [map_inf _ _ _ hu, Subgroup.map_sup, Subgroup.map_sup, map_inf _ _ _ hu, hi]
    exact c.2 _ _ (map_le_range _ _) (map_le_range _ _) (hi.symm.le.trans (map_mono hz))

include hu in
theorem thin_comap {D : Subgroup H} (h : Thin ⊥ D) : Thin ⊥ (D.comap u) := by
  intro x y _ hx _ hy
  exact (h _ _ bot_le (map_le_iff_le_comap.mpr hx) bot_le (map_le_iff_le_comap.mpr hy)).imp
    (map_le_map_iff_of_injective hu).mp (map_le_map_iff_of_injective hu).mp

theorem fixed_mod {D S : Subgroup H} (h : Modular ⊥ D) (hd : D ⊓ S = ⊥)
    {X : Subgroup H} (hx : X ≤ S) {g y : H} (hg : g ∈ D) (hy : y ∈ X)
    (hs : g*y*g⁻¹ ∈ S) : g*y*g⁻¹ ∈ X := by
  have hh := h.1 X S bot_le hx
  rw [hd, sup_bot_eq] at hh
  rw [← hh]
  exact ⟨mul_mem (mul_mem (mem_sup_right hg) (mem_sup_left hy)) (mem_sup_right (inv_mem hg)), hs⟩

end Embedded

namespace Wr

abbrev W (I H : Type) [Group H] := (I → Aff) ≀ᵣ H

variable {I H : Type} [Group H]

abbrev topMap : W I H →* H := RegularWreathProduct.rightHom
abbrev B : Subgroup (W I H) := topMap.ker

def base : (H → I → Aff) →* W I H where
  toFun f := ⟨f,1⟩
  map_one' := rfl
  map_mul' _ _ := by
    apply RegularWreathProduct.ext
    · funext i j
      simp [RegularWreathProduct.mul_left]
    · simp

open scoped Classical in
def atPos (j : I) (i : H) : Aff →* W I H :=
  base.comp ((MonoidHom.mulSingle (fun _ : H => I → Aff) i).comp
    (MonoidHom.mulSingle (fun _ : I => Aff) j))

@[simp] theorem at_right (j : I) (i : H) (x : Aff) : (atPos j i x).right = 1 := rfl

theorem at_left (j k : I) (i h : H) (x : Aff) [Decidable (h = i)] [Decidable (k = j)] :
    (atPos j i x).left h k = if h = i then (if k = j then x else 1) else 1 := by
  classical
  change (Pi.mulSingle i (Pi.mulSingle j x : I → Aff) : H → I → Aff) h k = _
  by_cases hh : h = i
  · subst h
    by_cases hk : k = j
    · subst k; simp
    · simp [hk]
  · simp [hh]

@[simp] theorem at_same (j : I) (i : H) (x : Aff) : (atPos j i x).left i j = x := by
  classical
  simp [at_left]

theorem at_inj (j : I) (i : H) : Injective (atPos j i) := by
  intro x y h
  simpa using congrArg (fun w : W I H => w.left i j) h

theorem at_base (j : I) (i : H) (x : Aff) : atPos j i x ∈ B := rfl

theorem conj_at (g : W I H) (j : I) (i : H) (x : Aff) :
    g * atPos j i x * g⁻¹ = atPos j (g.right*i) (g.left (g.right*i) j * x *
      (g.left (g.right*i) j)⁻¹) := by
  classical
  apply RegularWreathProduct.ext
  · funext h k
    simp only [RegularWreathProduct.mul_left, RegularWreathProduct.inv_left, Pi.mul_apply,
      Pi.inv_apply, RegularWreathProduct.mul_right, at_right, mul_one, mul_inv_cancel_left]
    by_cases hh : h = g.right*i
    · subst h
      by_cases hk : k = j <;> simp [at_left, hk]
    · have hh' : g.right⁻¹ * h ≠ i := fun he => hh (inv_mul_eq_iff_eq_mul.mp he)
      simp [at_left, hh, hh']
  · simp

theorem conj_base_at {g : W I H} (hg : g ∈ B) (j : I) (i : H) (x : Aff) :
    g * atPos j i x * g⁻¹ = atPos j i (g.left i j * x * (g.left i j)⁻¹) := by
  rw [conj_at, show g.right = 1 from hg, one_mul]

theorem eq_one {g : W I H} (hg : g ∈ B) (h : ∀ i j, g.left i j = 1) : g = 1 :=
  RegularWreathProduct.ext (funext fun i => funext (h i)) hg

theorem rigid [Nonempty I] : Rigid (W I H) := by
  intro D hm ht
  have hd (j : I) (i : H) : D.comap (atPos j i) = ⊥ :=
    Aff.rigid _ (mod_comap (at_inj j i) hm) (thin_comap (at_inj j i) ht)
  have he : D ⊓ B = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro g ⟨hg,hb⟩
    apply mem_bot.mpr
    apply eq_one hb
    intro i j
    apply Aff.fixed_all
    intro X x hx
    have hi : D ⊓ (atPos j i).range = ⊥ := by
      rw [inf_comm, ← map_comap_eq, hd, Subgroup.map_bot]
    have h := fixed_mod hm hi (map_le_range (atPos j i) X) hg
      (mem_map_of_mem (atPos j i) hx) (by rw [conj_base_at hb]; exact ⟨_,rfl⟩)
    rw [conj_base_at hb] at h
    exact (mem_map_iff_mem (at_inj j i)).mp h
  refine eq_bot_iff.mpr ?_
  intro g hg
  have hb : g ∈ B := by
    let j : I := Classical.arbitrary I
    have hsub : (atPos j (1 : H)).range ≤ B := by
      rintro _ ⟨x,rfl⟩
      exact at_base _ _ _
    let a := g.left (g.right*1) j
    have h := fixed_mod hm he hsub hg
      (show atPos j 1 Aff.a ∈ (atPos j 1).range from ⟨_,rfl⟩)
      (by rw [conj_at]; exact at_base _ _ _)
    rw [conj_at] at h
    obtain ⟨x,hx⟩ := h
    change g.right = 1
    by_contra hn
    have heq := congrArg (fun w : W I H => w.left (g.right*1) j) hx
    have hz : a*Aff.a*a⁻¹ = 1 := by
      classical
      simpa [a, at_left, hn] using heq.symm
    exact Aff.ta.2.2 (mul_left_cancel (mul_inv_eq_one.mp hz |>.trans (mul_one a).symm))
  exact he.le (show g ∈ D ⊓ B from ⟨hg,hb⟩)

def label (j : I) (i : H) : Subgroup (W I H) := Aff.V.map (atPos j i)

theorem label_le (j : I) (i : H) : label j i ≤ B := by
  rintro _ ⟨x,_,rfl⟩
  exact at_base _ _ _

theorem at_a_mem (j : I) (i : H) : atPos j i Aff.a ∈ label j i :=
  mem_map_of_mem _ Aff.ta.2.1

theorem at_a_ne (j : I) (i : H) : atPos j i Aff.a ≠ 1 :=
  fun h => Aff.ta.2.2 (at_inj j i (h.trans (map_one _).symm))

theorem label_ne (j : I) (i : H) : label j i ≠ ⊥ :=
  fun h => at_a_ne j i (mem_bot.mp (h.le (at_a_mem j i)))

theorem act_label (g : W I H) (j : I) (i : H) :
    inner g (label j i) = label j (g.right*i) := by
  have aux (u : W I H) (k : H) : inner u (label j k) ≤ label j (u.right*k) := by
    rintro _ ⟨_, ⟨x,hx,rfl⟩, rfl⟩
    change u * atPos j k x * u⁻¹ ∈ _
    rw [conj_at]
    exact mem_map_of_mem _ ((show Aff.V.Normal by infer_instance).conj_mem _ hx _)
  apply le_antisymm (aux g i)
  intro x hx
  have h := aux g⁻¹ (g.right*i) (show g⁻¹*x*g⁻¹⁻¹ ∈ inner g⁻¹ (label j (g.right*i))
    from ⟨x,hx,rfl⟩)
  rw [RegularWreathProduct.inv_right, inv_mul_cancel_left, inv_inv] at h
  exact ⟨_,h,by simp [MulAut.conj_apply, mul_assoc]⟩

def missing (j : I) (i : H) : Subgroup (W I H) where
  carrier := {w | w.right = 1 ∧ w.left i j = 1}
  one_mem' := ⟨rfl,rfl⟩
  mul_mem' := by
    rintro g h ⟨a,b⟩ ⟨c,d⟩
    simp [a,b,c,d]
  inv_mem' := by
    rintro g ⟨a,b⟩
    simp [a,b]

theorem label_omit {j k : I} {i h : H} (hjk : j = k → i = h → False) :
    label j i ≤ missing k h := by
  classical
  rintro _ ⟨x,_,rfl⟩
  refine ⟨rfl,?_⟩
  rw [at_left]
  split
  · split
    · exact (hjk (by symm; assumption) (by symm; assumption)).elim
    · rfl
  · rfl

theorem label_nle (j : I) (i : H) : ¬ label j i ≤ missing j i := by
  intro h
  exact Aff.ta.2.2 ((at_same j i Aff.a).symm.trans (h (at_a_mem j i)).2)

theorem label_cmp {j k : I} {i h : H} (hsub : label j i ≤ label k h) : j = k ∧ i = h := by
  by_contra hn
  exact label_nle j i (hsub.trans (label_omit fun h₁ h₂ => hn ⟨h₁.symm,h₂.symm⟩))

theorem label_norm (j : I) (i : H) : normalizer (label j i : Set (W I H)) = B := by
  ext g
  rw [mem_normalizer_iff_map_conj_eq]
  change inner g (label j i) = label j i ↔ g.right = 1
  rw [act_label]
  exact ⟨fun h => mul_right_cancel ((label_cmp h.le).2.trans (one_mul i).symm),
    fun h => by rw [h,one_mul]⟩

theorem find_label {D : Subgroup (W I H)} (hd : D ≤ B)
    (hn : B ≤ normalizer (D : Set (W I H))) (hne : D ≠ ⊥) :
    ∃ j i, label j i ≤ D := by
  rw [Ne, eq_bot_iff_forall] at hne
  push Not at hne
  obtain ⟨g,hg,ng⟩ := hne
  have bad : ¬∀ i j, g.left i j = 1 := fun h => ng (eq_one (hd hg) h)
  push Not at bad
  obtain ⟨i,j,ij⟩ := bad
  let f := atPos j i
  have hnorm : (D.comap f).Normal := by
    constructor
    intro z hz x
    rw [mem_comap, map_mul, map_mul, map_inv]
    exact le_normalizer_iff.mp hn _ (at_base j i x) _ hz
  obtain ⟨x,hx⟩ : ∃ x, g.left i j*x ≠ x*g.left i j :=
    (Aff.notCentral _ ij).elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  let z := g.left i j*x*(g.left i j)⁻¹*x⁻¹
  have nz : z ≠ 1 := fun h => hx (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h))
  have hz : z ∈ D.comap f := by
    rw [mem_comap]
    change atPos j i (g.left i j*x*(g.left i j)⁻¹*x⁻¹) ∈ D
    rw [map_mul, ← conj_base_at (hd hg), map_inv, mul_assoc, mul_assoc, ← mul_assoc (atPos j i x)]
    exact D.mul_mem hg (le_normalizer_iff.mp hn _ (at_base j i x) _ (D.inv_mem hg))
  exact ⟨j,i,map_le_iff_le_comap.mpr (Aff.min_normal hnorm hz nz)⟩

def family (j : I) (s : Set H) : Subgroup (W I H) := ⨆ i ∈ s, label j i

theorem family_le (j : I) (s : Set H) : family j s ≤ B :=
  iSup_le fun i => iSup_le fun _ => label_le j i

theorem in_family {j k : I} {i : H} {s : Set H} :
    label j i ≤ family k s ↔ j = k ∧ i ∈ s := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hn
    apply label_nle j i
    refine h.trans (show family k s ≤ missing j i from iSup_le fun h => iSup_le fun hh =>
      label_omit (k := j) (h := i) fun e t => ?_)
    exact hn ⟨e.symm, t ▸ hh⟩
  · rintro ⟨rfl,hi⟩
    exact le_iSup₂_of_le i hi le_rfl

theorem family_norm {j : I} {s : Set H} {D : Subgroup (W I H)} :
    D ≤ normalizer (family j s : Set (W I H)) ↔
      ∀ g ∈ D, ∀ i ∈ s, g.right*i ∈ s := by
  constructor
  · intro h g hg i hi
    have e : inner g (family j s) = family j s := mem_normalizer_iff_map_conj_eq.mp (h hg)
    have hh := (inner g).monotone (in_family.mpr (show j = j ∧ i ∈ s from ⟨rfl,hi⟩))
    rw [act_label, e] at hh
    exact (in_family.mp hh).2
  · intro h
    apply le_normalizer_iff.mpr
    intro g hg x hx
    have he : inner g (family j s) ≤ family j s := by
      unfold family
      rw [OrderIso.map_iSup]
      refine iSup_le fun i => ?_
      rw [OrderIso.map_iSup]
      refine iSup_le fun hi => ?_
      rw [act_label]
      exact in_family.mpr ⟨rfl,h g hg i hi⟩
    exact he (show g*x*g⁻¹ ∈ inner g (family j s) from ⟨x,hx,rfl⟩)

end Wr

/-- The subgroup interval carried to a quotient by an isomorphism of posets. -/
structure Model (A G : Type) [Group A] [Group G] where
  e : Seg (Subgroup A) (Subgroup G)
  top : e ⊤ = ⊤
  norm : ∀ X : Subgroup A, e (normalizer (X : Set A)) = normalizer (e X : Set G)

namespace Model
variable {A G : Type} [Group A] [Group G] (m : Model A G)

theorem fixed {X : Subgroup A} {g : G} :
    inner g (m.e X) = m.e X ↔ g ∈ m.e (normalizer (X : Set A)) := by
  rw [m.norm]
  exact mem_normalizer_iff_map_conj_eq.symm

theorem bot_normal : (m.e ⊥).Normal := by
  rw [← normalizer_eq_top_iff, ← m.norm, normalizer_eq_top, m.top]

theorem exists_act (g : G) (X : Subgroup A) :
    ∃ Y, m.e Y = inner g (m.e X) := by
  have h : inner g (m.e ⊥) = m.e ⊥ := m.fixed.mpr (by
    rw [normalizer_eq_top, m.top]; exact mem_top _)
  exact m.e.fill (a := ⊥) (b := ⊤) (h.ge.trans ((inner g).monotone (m.e.mono bot_le)))
    (by rw [m.top]; exact le_top)

def tr (g : G) (X : Subgroup A) : Subgroup A := (m.exists_act g X).choose

theorem tr_spec (g : G) (X : Subgroup A) : m.e (m.tr g X) = inner g (m.e X) :=
  (m.exists_act g X).choose_spec

theorem tr_one (X : Subgroup A) : m.tr 1 X = X := by
  apply m.e.inj
  rw [tr_spec, m.fixed]
  exact one_mem _

theorem tr_mul (g h : G) (X : Subgroup A) : m.tr (g*h) X = m.tr g (m.tr h X) := by
  apply m.e.inj
  rw [tr_spec, tr_spec, tr_spec]
  change (m.e X).map (MulAut.conj (g*h)).toMonoidHom = ((m.e X).map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom
  rw [map_map]
  congr 1
  ext x
  simp [mul_assoc]

def act (g : G) : Subgroup A ≃o Subgroup A where
  toFun := m.tr g
  invFun := m.tr g⁻¹
  left_inv X := by rw [← tr_mul, inv_mul_cancel, tr_one]
  right_inv X := by rw [← tr_mul, mul_inv_cancel, tr_one]
  map_rel_iff' := by
    intro X Y
    change m.tr g X ≤ m.tr g Y ↔ X ≤ Y
    rw [← m.e.le, tr_spec, tr_spec, OrderIso.le_iff_le, m.e.le]

theorem act_one (X : Subgroup A) : m.act 1 X = X := m.tr_one X

theorem act_mul (g h : G) (X : Subgroup A) : m.act (g*h) X = m.act g (m.act h X) :=
  m.tr_mul g h X

theorem act_fixed {g : G} {X : Subgroup A} :
    m.act g X = X ↔ g ∈ m.e (normalizer (X : Set A)) := by
  change m.tr g X = X ↔ _
  rw [← m.e.inj.eq_iff, m.tr_spec, m.fixed]

theorem act_norm (g : G) (X : Subgroup A) :
    m.act g (normalizer (X : Set A)) = normalizer (m.act g X : Set A) := by
  apply m.e.inj
  change m.e (m.tr g _) = _
  rw [tr_spec, m.norm, m.norm]
  exact (map_equiv_normalizer_eq (m.e X) (MulAut.conj g)).trans
    (by rw [show m.e (m.act g X) = _ from m.tr_spec g X]; rfl)

theorem act_of_norm {X : Subgroup A} (hx : normalizer (X : Set A) = ⊤) (g : G) :
    m.act g X = X := m.act_fixed.mpr (by rw [hx, m.top]; exact mem_top _)

theorem act_sub {D X : Subgroup A} :
    D ≤ normalizer (X : Set A) ↔ ∀ g ∈ m.e D, m.act g X = X := by
  rw [← m.e.le]
  exact forall_congr' fun _ => forall_congr' fun _ => m.act_fixed.symm

end Model

namespace Wr
variable {G H I : Type} [Group G] [Group H] (m : Model (W I H) G)

theorem act_B (g : G) : m.act g B = B :=
  m.act_of_norm (normalizer_eq_top _) g

theorem act_family (g : G) (j : I) :
    m.act g (family j Set.univ) = family j Set.univ :=
  m.act_of_norm (top_unique (family_norm.mpr fun _ _ _ _ => Set.mem_univ _)) g

theorem find_moved (g : G) (j : I) (i : H) :
    ∃ h, label j h ≤ m.act g (label j i) := by
  have hle : m.act g (label j i) ≤ B :=
    ((m.act g).monotone (label_le j i)).trans_eq (act_B m g)
  have hn : B ≤ normalizer (m.act g (label j i) : Set (W I H)) := by
    rw [← m.act_norm, label_norm, act_B]
  obtain ⟨k,h,ht⟩ := find_label hle hn (by
    rw [← (m.act g).map_bot, (m.act g).injective.ne_iff]; exact label_ne j i)
  have hh := ht.trans (((m.act g).monotone
    (in_family.mpr (show j = j ∧ i ∈ Set.univ from ⟨rfl,Set.mem_univ _⟩))).trans_eq
      (act_family m g j))
  obtain rfl := (in_family.mp hh).1
  exact ⟨h,ht⟩

theorem moved (g : G) (j : I) (i : H) :
    ∃ h, m.act g (label j i) = label j h := by
  obtain ⟨h,hh⟩ := find_moved m g j i
  obtain ⟨k,hk⟩ := find_moved m g⁻¹ j h
  have hki := hk.trans ((m.act g).symm_apply_le.mpr hh)
  obtain rfl := (label_cmp hki).2
  exact ⟨h,le_antisymm ((m.act g).le_symm_apply.mp hk) hh⟩

def idx (j : I) (g : G) (i : H) : H := (moved m g j i).choose

theorem act_idx (g : G) (j : I) (i : H) :
    m.act g (label j i) = label j (idx m j g i) := (moved m g j i).choose_spec

theorem idx_one (j : I) (i : H) : idx m j 1 i = i :=
  (label_cmp (((act_idx m 1 j i).symm.trans (m.act_one _)).le)).2

theorem idx_mul (j : I) (g h : G) (i : H) :
    idx m j (g*h) i = idx m j g (idx m j h i) := by
  have e := m.act_mul g h (label j i)
  rw [act_idx, act_idx, act_idx] at e
  exact (label_cmp e.le).2

def b (j : I) : G →* Equiv.Perm H where
  toFun g :=
    { toFun := idx m j g
      invFun := idx m j g⁻¹
      left_inv := fun i => by rw [← idx_mul, inv_mul_cancel, idx_one]
      right_inv := fun i => by rw [← idx_mul, mul_inv_cancel, idx_one] }
  map_one' := Equiv.ext (idx_one m j)
  map_mul' g h := Equiv.ext (idx_mul m j g h)

theorem act_b (g : G) (j : I) (i : H) :
    m.act g (label j i) = label j (b m j g i) := act_idx m g j i

theorem b_fixed (j : I) (g : G) (i : H) :
    b m j g i = i ↔ g ∈ m.e B := by
  rw [← label_norm j i, ← m.act_fixed, act_b]
  exact ⟨fun h => by rw [h],fun h => (label_cmp h.le).2⟩

theorem b_norm {j : I} {s : Set H} {D : Subgroup (W I H)} :
    D ≤ normalizer (family j s : Set (W I H)) ↔
      ∀ g ∈ m.e D, ∀ i ∈ s, b m j g i ∈ s := by
  rw [m.act_sub]
  constructor
  · intro h g hg i hi
    have hh := (m.act g).monotone (in_family.mpr (show j = j ∧ i ∈ s from ⟨rfl,hi⟩))
    rw [act_b, h g hg] at hh
    exact (in_family.mp hh).2
  · intro h
    have aux (g : G) (hg : g ∈ m.e D) : m.act g (family j s) ≤ family j s := by
      unfold family
      rw [OrderIso.map_iSup]
      refine iSup_le fun i => ?_
      rw [OrderIso.map_iSup]
      refine iSup_le fun hi => ?_
      rw [act_b]
      exact in_family.mpr ⟨rfl,h g hg i hi⟩
    intro g hg
    exact le_antisymm (aux g hg) ((m.act g).symm_apply_le.mp (aux _ ((m.e D).inv_mem hg)))

theorem orbit (j : I) (D : Subgroup (W I H)) (i : H) :
    (∃ w ∈ D, w.right = i) ↔ ∃ g ∈ m.e D, b m j g 1 = i := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    let s := {y | ∃ g ∈ m.e D, b m j g 1 = y}
    have hn : D ≤ normalizer (family j s : Set (W I H)) := by
      apply (b_norm m).mpr
      rintro g hg _ ⟨h,hh,rfl⟩
      exact ⟨g*h,(m.e D).mul_mem hg hh, by rw [map_mul]; rfl⟩
    have ho : (1 : H) ∈ s := ⟨1,one_mem _,by rw [map_one (b m j)]; rfl⟩
    change w.right ∈ s
    simpa only [mul_one] using family_norm.mp hn w hw 1 ho
  · rintro ⟨g,hg,rfl⟩
    let s := {y | ∃ w ∈ D, w.right = y}
    have hn : D ≤ normalizer (family j s : Set (W I H)) := by
      apply family_norm.mpr
      rintro w hw _ ⟨v,hv,rfl⟩
      exact ⟨w*v,D.mul_mem hw hv,rfl⟩
    exact (b_norm m).mp hn g hg 1 ⟨1,one_mem _,rfl⟩

theorem b_trans (j : I) (y : H) : ∃ g, b m j g 1 = y := by
  obtain ⟨g,_,h⟩ := (orbit m j ⊤ y).mp ⟨⟨1,y⟩,mem_top _,rfl⟩
  exact ⟨g,h⟩

theorem test (j : I) {D : Subgroup (W I H)} (hd : B ≤ D) {w : W I H} {g : G}
    (he : w.right = b m j g 1) : w ∈ D ↔ g ∈ m.e D := by
  constructor
  · intro hw
    obtain ⟨h,hh,hhg⟩ := (orbit m j D _).mp ⟨w,hw,he⟩
    have hk : h⁻¹*g ∈ m.e B := (b_fixed m j _ 1).mp (by
      rw [map_mul,Equiv.Perm.mul_apply,← hhg,← Equiv.Perm.mul_apply,← map_mul,
        inv_mul_cancel,map_one (b m j)]; rfl)
    simpa using (m.e D).mul_mem hh (m.e.mono hd hk)
  · intro hg
    obtain ⟨v,hv,hvw⟩ := (orbit m j D _).mpr ⟨g,hg,he.symm⟩
    have hk : v⁻¹*w ∈ B := by
      change (v⁻¹*w).right = 1
      simp [hvw]
    simpa using D.mul_mem hv (hd hk)

/-- The subgroup where the two rows are matched by right translation by r. -/
def diag (r : H) : Subgroup (W Bool H) where
  carrier := {w | ∀ i, w.left i false = w.left (i*r) true}
  one_mem' _ := rfl
  mul_mem' := by
    intro x y hx hy i
    change x.left i false * y.left (x.right⁻¹*i) false =
      x.left (i*r) true * y.left (x.right⁻¹*(i*r)) true
    rw [hx i,hy _,mul_assoc]
  inv_mem' := by
    intro x hx i
    change (x.left (x.right*i) false)⁻¹ = (x.left (x.right*(i*r)) true)⁻¹
    rw [hx _,mul_assoc]

theorem diag_sup (r : H) : diag r ⊔ B = ⊤ := by
  apply top_unique
  intro x _
  let w : W Bool H := ⟨1,x.right⟩
  have hw : w ∈ diag r := fun _ => rfl
  have hb : w⁻¹*x ∈ B := by
    change x.right⁻¹*x.right = 1
    exact inv_mul_cancel _
  simpa using mul_mem_sup hw hb

theorem pair (r i j : H) : diag r ⊓ (label false i ⊔ label true j) ≠ ⊥ ↔ j = i*r := by
  classical
  constructor
  · intro h
    by_contra ne
    apply h
    rw [eq_bot_iff_forall]
    rintro w ⟨hw,hw'⟩
    have off (k : Bool) (l : H) (a : false = k → i = l → False)
        (b : true = k → j = l → False) : w.left l k = 1 :=
      (show w ∈ missing k l from sup_le (label_omit a) (label_omit b) hw').2
    apply eq_one (sup_le (label_le false i) (label_le true j) hw')
    have zero (l : H) : w.left l false = 1 := by
      by_cases e : i = l
      · subst l
        rw [hw i]
        exact off _ _ (by simp) (fun _ => ne)
      · exact off _ _ (fun _ => e) (by simp)
    intro l k
    cases k
    · exact zero l
    · have hh := hw (l*r⁻¹)
      rw [inv_mul_cancel_right] at hh
      exact hh.symm.trans (zero _)
  · rintro rfl
    let w := atPos false i Aff.a * atPos true (i*r) Aff.a
    have hm : w ∈ diag r := by
      intro l
      simp [w,at_left]
    have hn : w ≠ 1 := by
      intro h
      have he := congrArg (fun v : W Bool H => v.left i false) h
      apply Aff.ta.2.2
      simpa [w,at_left] using he
    exact fun h => hn (mem_bot.mp (h.le (show w ∈ _ ⊓ (_ ⊔ _) from
      ⟨hm,mul_mem_sup (at_a_mem false i) (at_a_mem true (i*r))⟩)))

variable (n : Model (W Bool H) G)

theorem paired (r i : H) {g : G} (hg : g ∈ n.e (diag r)) :
    b n true g (i*r) = b n false g i * r := by
  have ed : n.act g (diag r) = diag r := n.act_fixed.mpr (n.e.mono le_normalizer hg)
  have h := (n.act g).injective.ne ((pair r i _).mpr rfl)
  rw [(n.act g).map_inf,(n.act g).map_sup,ed,act_b,act_b,OrderIso.map_bot] at h
  exact (pair _ _ _).mp h

theorem all_paired (r i : H) (g : G) : b n true g (i*r) = b n false g i * r := by
  have hn : (n.e B).Normal := normalizer_eq_top_iff.mp (by
    rw [← n.norm, normalizer_eq_top, n.top])
  have h : g ∈ n.e (diag r) ⊔ n.e B := by rw [← n.e.sup, diag_sup, n.top]; exact mem_top _
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup_of_normal_right.mp h
  rw [map_mul (b n true),map_mul (b n false),Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
    (b_fixed n true y _).mpr hy,(b_fixed n false y _).mpr hy]
  exact paired n r i hx

theorem match_right (g : G) (i r : H) : b n false g (i*r) = b n false g i * r := by
  have h := all_paired n 1 (i*r) g
  rw [mul_one,mul_one] at h
  exact h.symm.trans (all_paired n r i g)

end Wr

/-! ## Free prime orbits and independent radicals

Choose a primitive integral element θ. The product D includes its conjugate
differences and all primes to be avoided. The norm polynomial of 1 + nDθ
gives a nonunit for a suitable n. A prime dividing it has trivial stabilizer.
We then use simultaneous congruences modulo squares of the chosen primes. -/

section Primes

open NumberField

variable {E : Type} [Field E] [NumberField E]

private abbrev rEquiv (σ : E ≃ₐ[ℚ] E) : 𝓞 E ≃+* 𝓞 E :=
  RingOfIntegers.mapRingEquiv σ.toRingEquiv

private theorem rEquiv_one (x : 𝓞 E) : rEquiv (1 : E ≃ₐ[ℚ] E) x = x :=
  Subtype.ext rfl

private theorem rEquiv_mul (σ τ : E ≃ₐ[ℚ] E) (x : 𝓞 E) :
    rEquiv (σ * τ) x = rEquiv σ (rEquiv τ x) :=
  Subtype.ext rfl

private theorem rEquiv_coe (σ : E ≃ₐ[ℚ] E) (x : 𝓞 E) :
    (rEquiv σ x : E) = σ (x : E) := rfl

private theorem map_rEquiv_one (I : Ideal (𝓞 E)) :
    Ideal.map (rEquiv (1 : E ≃ₐ[ℚ] E) : 𝓞 E →+* 𝓞 E) I = I := by
  have h : (rEquiv (1 : E ≃ₐ[ℚ] E) : 𝓞 E →+* 𝓞 E) = RingHom.id (𝓞 E) :=
    RingHom.ext rEquiv_one
  rw [h, Ideal.map_id]

private theorem map_rEquiv_mul (σ τ : E ≃ₐ[ℚ] E) (I : Ideal (𝓞 E)) :
    Ideal.map (rEquiv (σ * τ) : 𝓞 E →+* 𝓞 E) I =
      Ideal.map (rEquiv σ : 𝓞 E →+* 𝓞 E) (Ideal.map (rEquiv τ : 𝓞 E →+* 𝓞 E) I) := by
  rw [Ideal.map_map]
  rfl

private theorem mem_map_rEquiv {σ : E ≃ₐ[ℚ] E} {I : Ideal (𝓞 E)} {x : 𝓞 E} :
    x ∈ Ideal.map (rEquiv σ : 𝓞 E →+* 𝓞 E) I ↔ rEquiv σ⁻¹ x ∈ I := by
  constructor
  · intro hx
    rw [show x = rEquiv σ (rEquiv σ⁻¹ x) by rw [← rEquiv_mul, mul_inv_cancel, rEquiv_one]] at hx
    obtain ⟨y, hy, heq⟩ := (Ideal.mem_map_iff_of_surjective _ (rEquiv σ).surjective).mp hx
    exact (rEquiv σ).injective heq ▸ hy
  · intro hx
    rw [show x = rEquiv σ (rEquiv σ⁻¹ x) by rw [← rEquiv_mul, mul_inv_cancel, rEquiv_one]]
    exact Ideal.mem_map_of_mem _ hx

private theorem exists_prim_int :
    ∃ θ : 𝓞 E, θ ≠ 0 ∧ ∀ σ τ : E ≃ₐ[ℚ] E, σ (θ : E) = τ (θ : E) → σ = τ := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ E
  let α' : E := if α = 0 then 1 else α
  have hα'_ne : α' ≠ 0 := by
    dsimp [α']
    split_ifs with h
    · exact one_ne_zero
    · exact h
  have hα'_sep : ∀ σ τ : E ≃ₐ[ℚ] E, σ α' = τ α' → σ = τ := by
    intro σ τ hst
    ext x
    have hx : x ∈ IntermediateField.adjoin ℚ {α} := hα.symm ▸ IntermediateField.mem_top
    refine IntermediateField.adjoin_induction ℚ (p := fun y _ => σ y = τ y) ?_ ?_ ?_ ?_ ?_ hx
    · intro y hy
      rw [show y = α from hy]
      by_cases h0 : α = 0
      · simp [h0]
      · simpa [α', h0] using hst
    · intro q; simp
    · intro a b _ _ ha hb; simp [ha, hb]
    · intro a _ ha; simp [ha]
    · intro a b _ _ ha hb; simp [ha, hb]
  obtain ⟨⟨θ, d, hd⟩, hmul⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid (𝓞 E) (nonZeroDivisors ℤ)) α'
  obtain ⟨m, hm, hmd⟩ := hd
  have hm0 : (m : E) ≠ 0 := by
    exact_mod_cast nonZeroDivisors.ne_zero hm
  have hEq : α' * (m : E) = (θ : E) := by
    change α' * (d : E) = (θ : E) at hmul
    have hd' : d = (m : 𝓞 E) := by simpa using hmd.symm
    simpa [hd'] using hmul
  refine ⟨θ, ?_, ?_⟩
  · intro h0
    have : α' * (m : E) = 0 := by simpa [h0] using hEq
    exact (mul_ne_zero hα'_ne hm0) this
  · intro σ τ hst
    apply hα'_sep
    apply mul_right_cancel₀ hm0
    have h1 : σ (α' * (m : E)) = τ (α' * (m : E)) := by rw [hEq]; exact hst
    simpa [map_mul, map_intCast] using h1

variable [IsGalois ℚ E]

private theorem prod_unit_eq_one_or_neg_one (x : 𝓞 E) (hx : IsUnit x) :
    (∏ σ : E ≃ₐ[ℚ] E, (rEquiv σ x : E)) = 1 ∨
      (∏ σ : E ≃ₐ[ℚ] E, (rEquiv σ x : E)) = -1 := by
  have h : IsUnit (Algebra.norm ℤ x) := hx.map (Algebra.norm ℤ)
  simp only [rEquiv_coe, ← Algebra.norm_eq_prod_automorphisms, ← Algebra.coe_norm_int]
  rcases Int.isUnit_iff.mp h with h1 | h1 <;> simp [h1]

set_option maxHeartbeats 800000 in
private theorem exists_free_prime (S : Finset (Ideal (𝓞 E))) (hS : ∀ Q ∈ S, Q ≠ ⊥) :
    ∃ P : Ideal (𝓞 E), P.IsMaximal ∧ P ≠ ⊥ ∧
      (∀ Q ∈ S, ∀ σ : E ≃ₐ[ℚ] E, Ideal.map (rEquiv σ : 𝓞 E →+* 𝓞 E) P ≠ Q) ∧
      (∀ σ : E ≃ₐ[ℚ] E, Ideal.map (rEquiv σ : 𝓞 E →+* 𝓞 E) P = P → σ = 1) := by
  classical
  obtain ⟨θ, hθ0, hθsep⟩ := exists_prim_int (E := E)
  choose bQ hbQ_mem hbQ_ne using fun Q : {Q // Q ∈ S} =>
    Submodule.exists_mem_ne_zero_of_ne_bot (hS Q.1 Q.2)
  let b : 𝓞 E := ∏ Q : {Q // Q ∈ S}, bQ Q
  have hb0 : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun Q _ => hbQ_ne Q
  have hb_mem : ∀ Q ∈ S, b ∈ Q := by
    intro Q hQ
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun x : {Q // Q ∈ S} => bQ x)
      (Finset.mem_univ ⟨Q, hQ⟩)
    change b = bQ ⟨Q, hQ⟩ * c at hc
    rw [hc]
    exact Q.mul_mem_right c (hbQ_mem ⟨Q, hQ⟩)
  let d₁ : 𝓞 E := b * ∏ τ ∈ Finset.univ.erase (1 : E ≃ₐ[ℚ] E), (θ - rEquiv τ θ)
  have hd₁0 : d₁ ≠ 0 := by
    apply mul_ne_zero hb0
    apply Finset.prod_ne_zero_iff.mpr
    intro τ hτ
    rw [sub_ne_zero]
    intro heq
    have := congrArg (algebraMap (𝓞 E) E) heq
    exact (Finset.mem_erase.mp hτ).1 (hθsep 1 τ (by simpa [rEquiv_coe] using this)).symm
  let D : 𝓞 E := ∏ σ : E ≃ₐ[ℚ] E, rEquiv σ d₁
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun σ _ => fun hz => hd₁0 ((rEquiv σ).injective (hz.trans (map_zero _).symm))
  have hD_inv : ∀ σ : E ≃ₐ[ℚ] E, rEquiv σ D = D := by
    intro σ
    simp only [D, map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft σ) _ _ fun τ => (rEquiv_mul σ τ d₁).symm
  have hDb : ∀ σ : E ≃ₐ[ℚ] E, rEquiv σ b ∣ D := by
    intro σ
    have h1 : rEquiv σ b ∣ rEquiv σ d₁ := ⟨rEquiv σ (∏ τ ∈ Finset.univ.erase 1, (θ - rEquiv τ θ)),
      by simp [d₁, map_mul]⟩
    exact h1.trans (Finset.dvd_prod_of_mem (fun τ => rEquiv τ d₁) (Finset.mem_univ σ))
  have hDdiff : ∀ τ : E ≃ₐ[ℚ] E, τ ≠ 1 → (θ - rEquiv τ θ) ∣ D := by
    intro τ hτ
    have h1 : θ - rEquiv τ θ ∣ d₁ :=
      (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hτ, Finset.mem_univ τ⟩)).mul_left b
    have h2 : d₁ ∣ D := by
      simpa [rEquiv_one] using Finset.dvd_prod_of_mem (fun σ => rEquiv σ d₁) (Finset.mem_univ 1)
    exact h1.trans h2
  let cCoeff (σ : E ≃ₐ[ℚ] E) : E := σ ((D * θ : 𝓞 E) : E)
  let Ppoly : Polynomial E :=
    ∏ σ : E ≃ₐ[ℚ] E, (1 + Polynomial.C (cCoeff σ) * Polynomial.X)
  have hfac_deg (σ : E ≃ₐ[ℚ] E) :
      (1 + Polynomial.C (cCoeff σ) * Polynomial.X).natDegree = 1 := by
    have hc : cCoeff σ ≠ 0 := by
      apply (map_ne_zero σ).mpr
      exact mt RingOfIntegers.coe_eq_zero_iff.mp (mul_ne_zero hD0 hθ0)
    have hcx : (Polynomial.C (cCoeff σ) * Polynomial.X).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X _ hc
    rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hcx
    · rw [hcx]; simp
  have hfac_ne (σ : E ≃ₐ[ℚ] E) :
      (1 + Polynomial.C (cCoeff σ) * Polynomial.X) ≠ 0 := by
    intro h0
    have h1 := hfac_deg σ
    rw [h0, Polynomial.natDegree_zero] at h1
    exact zero_ne_one h1
  have hP_deg : Ppoly.natDegree = Fintype.card (E ≃ₐ[ℚ] E) := by
    rw [Polynomial.natDegree_prod _ _ fun σ _ => hfac_ne σ]
    simp [hfac_deg]
  have hP_pos : 0 < Ppoly.natDegree := by
    rw [hP_deg]
    exact Fintype.card_pos
  have hP_ne_C (c : E) : Ppoly - Polynomial.C c ≠ 0 := by
    intro h0
    have : Ppoly = Polynomial.C c := sub_eq_zero.mp h0
    rw [this, Polynomial.natDegree_C] at hP_pos
    exact lt_irrefl 0 hP_pos
  let bad : Finset E :=
    (Ppoly - Polynomial.C 0).roots.toFinset ∪
    (Ppoly - Polynomial.C 1).roots.toFinset ∪
    (Ppoly - Polynomial.C (-1)).roots.toFinset
  have hinf : (Set.range (Nat.cast : ℕ → E)).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  obtain ⟨_, ⟨n, rfl⟩, hn_bad⟩ := hinf.exists_notMem_finset bad
  let x : 𝓞 E := 1 + (n : 𝓞 E) * D * θ
  have heval : Ppoly.eval (n : E) = ∏ σ : E ≃ₐ[ℚ] E, (rEquiv σ x : E) := by
    simp only [Ppoly, cCoeff, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, x, rEquiv_coe]
    refine Finset.prod_congr rfl fun σ _ => ?_
    simp
    ring
  have hval_ne : ∀ c ∈ ({(0 : E), 1, -1} : Set E), Ppoly.eval (n : E) ≠ c := by
    rintro c (rfl | rfl | rfl) heq <;> apply hn_bad
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hP_ne_C 0)).mpr (by simp [heq]))))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hP_ne_C 1)).mpr (by simp [heq]))))
    · exact Finset.mem_union_right _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hP_ne_C (-1))).mpr (by simp [heq])))
  have hx0 : x ≠ 0 := by
    intro h0
    apply hval_ne 0 (by simp)
    rw [heval]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp [h0, rEquiv_one])
  have hx_nu : ¬ IsUnit x := by
    intro hu
    rcases prod_unit_eq_one_or_neg_one x hu with h1 | h2
    · exact hval_ne 1 (by simp) (heval.trans h1)
    · exact hval_ne (-1) (by simp) (heval.trans h2)
  have hspan_ne : Ideal.span {x} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact hx_nu
  obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal _ hspan_ne
  have hxP : x ∈ P := hle (Ideal.subset_span (Set.mem_singleton x))
  have hP0 : P ≠ ⊥ := fun hb => hx0 (by simpa [hb] using hxP)
  have hD_nP : D ∉ P := by
    intro hDP
    have h1 : (1 : 𝓞 E) ∈ P := by
      have : (1 : 𝓞 E) = x - (n : 𝓞 E) * D * θ := by simp [x]
      rw [this]
      exact P.sub_mem hxP (P.mul_mem_right _ (P.mul_mem_left _ hDP))
    exact hPmax.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
  have hn_nP : (n : 𝓞 E) ∉ P := by
    intro hnP
    have h1 : (1 : 𝓞 E) ∈ P := by
      have : (1 : 𝓞 E) = x - (n : 𝓞 E) * D * θ := by simp [x]
      rw [this]
      exact P.sub_mem hxP (P.mul_mem_right _ (P.mul_mem_right _ hnP))
    exact hPmax.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
  refine ⟨P, hPmax, hP0, ?_, ?_⟩
  · intro Q hQ σ heq
    have hbP : rEquiv σ⁻¹ b ∈ P := mem_map_rEquiv.mp (heq.symm ▸ hb_mem Q hQ)
    obtain ⟨c, hc⟩ := hDb σ⁻¹
    exact hD_nP (hc ▸ P.mul_mem_right c hbP)
  · intro σ heq
    by_contra hne
    have hσx : rEquiv σ x ∈ P := by
      rw [← heq]
      exact Ideal.mem_map_of_mem _ hxP
    have hdiff : (n : 𝓞 E) * D * (θ - rEquiv σ θ) ∈ P := by
      have : (n : 𝓞 E) * D * (θ - rEquiv σ θ) = x - rEquiv σ x := by
        simp only [x, map_add, map_one, map_mul, map_natCast, hD_inv]
        ring
      rw [this]
      exact P.sub_mem hxP hσx
    rcases hPmax.isPrime.mem_or_mem hdiff with h1 | h2
    · rcases hPmax.isPrime.mem_or_mem h1 with h1a | h1b
      · exact hn_nP h1a
      · exact hD_nP h1b
    · obtain ⟨c, hc⟩ := hDdiff σ hne
      exact hD_nP (hc ▸ P.mul_mem_right c h2)

private theorem exists_free_prime_fin (n : ℕ) :
    ∃ P₀ : Fin n → Ideal (𝓞 E),
      (∀ i, (P₀ i).IsMaximal ∧ P₀ i ≠ ⊥) ∧
      ∀ (i j : Fin n) (g h : E ≃ₐ[ℚ] E), Ideal.map (rEquiv g : 𝓞 E →+* 𝓞 E) (P₀ i) =
        Ideal.map (rEquiv h : 𝓞 E →+* 𝓞 E) (P₀ j) → i = j ∧ g = h := by
  classical
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨P₀, hmax, hfree⟩ := ih
    let S : Finset (Ideal (𝓞 E)) := Finset.univ.image P₀
    have hS : ∀ Q ∈ S, Q ≠ ⊥ := by
      intro Q hQ
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ
      exact (hmax i).2
    obtain ⟨P, hPmax, hP0, hPdisj, hPfree⟩ := exists_free_prime (E := E) S hS
    refine ⟨Fin.cons P P₀, ?_, ?_⟩
    · intro i
      refine Fin.cases ⟨hPmax, hP0⟩ hmax i
    · intro i j g h heq
      let A : Fin (k + 1) → Ideal (𝓞 E) := Fin.cons P P₀
      have shift {x y : Ideal (𝓞 E)} {s t : E ≃ₐ[ℚ] E}
          (he : Ideal.map (rEquiv s : 𝓞 E →+* 𝓞 E) x =
            Ideal.map (rEquiv t : 𝓞 E →+* 𝓞 E) y) :
          Ideal.map (rEquiv (t⁻¹ * s) : 𝓞 E →+* 𝓞 E) x = y := by
        rw [map_rEquiv_mul, he, ← map_rEquiv_mul, inv_mul_cancel, map_rEquiv_one]
      change Ideal.map (rEquiv g : 𝓞 E →+* 𝓞 E) (A i) =
        Ideal.map (rEquiv h : 𝓞 E →+* 𝓞 E) (A j) at heq
      revert heq
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro he
          exact ⟨rfl, (inv_mul_eq_one.mp (hPfree _ (shift he))).symm⟩
        · intro he
          exact (hPdisj (P₀ j') (Finset.mem_image_of_mem P₀ (Finset.mem_univ j')) _ (shift he)).elim
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro he
          exact (hPdisj (P₀ i') (Finset.mem_image_of_mem P₀ (Finset.mem_univ i')) _ (shift he.symm)).elim
        · intro he
          obtain ⟨hij, hgh⟩ := hfree i' j' g h he
          exact ⟨congrArg Fin.succ hij, hgh⟩

set_option maxHeartbeats 1000000 in
theorem exists_indep_elements {I : Type} [Fintype I] :
    ∃ a : I → (E ≃ₐ[ℚ] E) → 𝓞 E,
      (∀ i h g, rEquiv g (a i h) = a i (g * h)) ∧
      (∀ i h, a i h ≠ 0) ∧
      ∀ {p : ℕ}, 2 ≤ p → ∀ (m : I × (E ≃ₐ[ℚ] E) → ℕ) (x₀ : I × (E ≃ₐ[ℚ] E)),
        m x₀ = 1 → ∀ y : E, y ^ p ≠ ∏ x : I × (E ≃ₐ[ℚ] E), ((a x.1 x.2 : 𝓞 E) : E) ^ m x := by
  classical
  let eI := Fintype.equivFin I
  obtain ⟨Pfin, hPfin_max, hPfin_free⟩ := exists_free_prime_fin (E := E) (Fintype.card I)
  let P₀ : I → Ideal (𝓞 E) := fun i => Pfin (eI i)
  let Q : I × (E ≃ₐ[ℚ] E) → Ideal (𝓞 E) :=
    fun x => Ideal.map (rEquiv x.2 : 𝓞 E →+* 𝓞 E) (P₀ x.1)
  have hQ_max : ∀ x, (Q x).IsMaximal := fun x =>
    (Ideal.isMaximal_map_iff_of_bijective (rEquiv x.2 : 𝓞 E →+* 𝓞 E) (rEquiv x.2).bijective).mpr (hPfin_max (eI x.1)).1
  have hQ_ne_bot : ∀ x, Q x ≠ ⊥ := fun x hbot => by
    have := congrArg (Ideal.map (rEquiv x.2⁻¹ : 𝓞 E →+* 𝓞 E)) hbot
    unfold Q at this
    rw [← map_rEquiv_mul, inv_mul_cancel, map_rEquiv_one, Ideal.map_bot] at this
    exact (hPfin_max (eI x.1)).2 this
  have hQ_inj : Injective Q := by
    rintro ⟨i, g⟩ ⟨j, h⟩ heq
    obtain ⟨hij, rfl⟩ := hPfin_free (eI i) (eI j) g h heq
    exact Prod.ext (eI.injective hij) rfl
  have hQ_coprime : Pairwise (IsCoprime on fun x => (Q x) ^ 2) := by
    intro x y hne
    have hc : IsCoprime (Q x) (Q y) :=
      Ideal.isCoprime_iff_sup_eq.mpr ((hQ_max x).coprime_of_ne (hQ_max y) (hQ_inj.ne hne))
    exact (hc.pow_left).pow_right
  have hlt (i : I) : P₀ i ^ 2 < P₀ i :=
    Ideal.pow_lt_self _ (hPfin_max (eI i)).2 (hPfin_max (eI i)).1.ne_top 2 le_rfl
  choose b hb_mem hb_nmem using fun i => SetLike.exists_of_lt (hlt i)
  choose α hα using fun i : I =>
    Ideal.exists_forall_sub_mem_ideal hQ_coprime (fun x => if x = (i, 1) then b i else 1)
  let a : I → (E ≃ₐ[ℚ] E) → 𝓞 E := fun i h => rEquiv h (α i)
  have hα_in : ∀ i, α i ∈ P₀ i := by
    intro i
    have h1 : α i - b i ∈ P₀ i ^ 2 := by simpa [Q, map_rEquiv_one] using hα i (i, 1)
    have h2 : α i - b i ∈ P₀ i := (Ideal.pow_le_self (by norm_num : 2 ≠ 0)) h1
    simpa using (P₀ i).add_mem h2 (hb_mem i)
  have hα_nin2 : ∀ i, α i ∉ P₀ i ^ 2 := by
    intro i hmem
    have h1 : α i - b i ∈ P₀ i ^ 2 := by simpa [Q, map_rEquiv_one] using hα i (i, 1)
    have : b i ∈ P₀ i ^ 2 := by simpa using (P₀ i ^ 2).sub_mem hmem h1
    exact hb_nmem i this
  have hα_other : ∀ i x, x ≠ (i, 1) → α i ∉ Q x := by
    intro i x hx hmem
    have h1 : α i - 1 ∈ Q x ^ 2 := by simpa [hx] using hα i x
    have h2 : α i - 1 ∈ Q x := (Ideal.pow_le_self (by norm_num : 2 ≠ 0)) h1
    have hunit : (1 : 𝓞 E) ∈ Q x := by simpa using (Q x).sub_mem hmem h2
    exact (hQ_max x).ne_top (Ideal.eq_top_of_isUnit_mem _ hunit isUnit_one)
  have ha_in : ∀ x : I × (E ≃ₐ[ℚ] E), a x.1 x.2 ∈ Q x := fun x =>
    Ideal.mem_map_of_mem _ (hα_in x.1)
  have ha_nin2 : ∀ x : I × (E ≃ₐ[ℚ] E), a x.1 x.2 ∉ Q x ^ 2 := by
    intro x hmem
    unfold Q at hmem
    rw [← Ideal.map_pow] at hmem
    exact hα_nin2 x.1 (by simpa [a, ← rEquiv_mul, rEquiv_one] using mem_map_rEquiv.mp hmem)
  have ha_other : ∀ x y : I × (E ≃ₐ[ℚ] E), x ≠ y → a x.1 x.2 ∉ Q y := by
    intro x y hne hmem
    have h1 : α x.1 ∈ Q (y.1, x.2⁻¹ * y.2) := by
      have : rEquiv x.2⁻¹ (a x.1 x.2) ∈ Ideal.map (rEquiv x.2⁻¹ : 𝓞 E →+* 𝓞 E) (Q y) :=
        Ideal.mem_map_of_mem _ hmem
      simpa [a, Q, ← rEquiv_mul, rEquiv_one, ← map_rEquiv_mul] using this
    apply hα_other x.1 (y.1, x.2⁻¹ * y.2) _ h1
    intro heq
    apply hne
    rcases Prod.ext_iff.mp heq with ⟨hy1, hy2⟩
    exact Prod.ext hy1.symm (inv_mul_eq_one.mp hy2)
  refine ⟨a, fun i h g => (rEquiv_mul g h (α i)).symm, fun i h h0 =>
    ha_nin2 (i, h) (h0.symm ▸ (Q (i, h) ^ 2).zero_mem), ?_⟩
  intro p hp m x₀ hx₀ y hy
  let A : 𝓞 E := ∏ x : I × (E ≃ₐ[ℚ] E), a x.1 x.2 ^ m x
  have hAE : (A : E) = ∏ x : I × (E ≃ₐ[ℚ] E), ((a x.1 x.2 : 𝓞 E) : E) ^ m x := by
    simp [A, map_prod, map_pow]
  have hy_int : IsIntegral ℤ y := by
    have hpow : IsIntegral ℤ (y ^ p) := by
      rw [hy, ← hAE]
      exact A.2
    exact IsIntegral.of_pow (by omega : 0 < p) hpow
  let y₀ : 𝓞 E := ⟨y, hy_int⟩
  have hy₀_pow : y₀ ^ p = A := by
    rw [RingOfIntegers.ext_iff]
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow, hAE]
    exact hy
  have hA_in : A ∈ Q x₀ := by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun x : I × (E ≃ₐ[ℚ] E) => a x.1 x.2 ^ m x)
      (Finset.mem_univ x₀)
    unfold A
    rw [hc, hx₀, pow_one]
    exact (Q x₀).mul_mem_right c (ha_in x₀)
  have hy₀_in : y₀ ∈ Q x₀ := (hQ_max x₀).isPrime.mem_of_pow_mem p (hy₀_pow.symm ▸ hA_in)
  have hA_in2 : A ∈ Q x₀ ^ 2 := by
    rw [← hy₀_pow, show p = 2 + (p - 2) by omega, pow_add]
    exact (Q x₀ ^ 2).mul_mem_right _ (Ideal.pow_mem_pow hy₀_in 2)
  -- The distinguished factor occurs once. Every other factor is a unit modulo Q².
  let R : 𝓞 E := ∏ x ∈ Finset.univ.erase x₀, a x.1 x.2 ^ m x
  have hA_eq : A = a x₀.1 x₀.2 * R := by
    have := Finset.mul_prod_erase Finset.univ (fun x : I × (E ≃ₐ[ℚ] E) => a x.1 x.2 ^ m x)
      (Finset.mem_univ x₀)
    simpa [A, R, hx₀] using this.symm
  have hR_nin : R ∉ Q x₀ := by
    intro hR
    have : (Q x₀).IsPrime := (hQ_max x₀).isPrime
    unfold R at hR
    obtain ⟨x, hx_er, hxm⟩ := Ideal.IsPrime.prod_mem_iff.mp hR
    exact ha_other x x₀ (Finset.mem_erase.mp hx_er).1 ((hQ_max x₀).isPrime.mem_of_pow_mem _ hxm)
  have hcop : IsCoprime (Ideal.span {R}) (Q x₀ ^ 2) := by
    have h1 : Ideal.span {R} ⊔ Q x₀ = ⊤ :=
      by
        by_contra hne
        have heq := (hQ_max x₀).eq_of_le hne le_sup_right
        apply hR_nin
        rw [heq]
        exact (show Ideal.span {R} ≤ Ideal.span {R} ⊔ Q x₀ from le_sup_left)
          (Ideal.subset_span (Set.mem_singleton R))
    exact (Ideal.isCoprime_iff_sup_eq.mpr h1).pow_right
  have htop2 : Ideal.span {R} ⊔ Q x₀ ^ 2 = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hcop
  have h1mem : (1 : 𝓞 E) ∈ Ideal.span {R} ⊔ Q x₀ ^ 2 := by rw [htop2]; trivial
  rcases Submodule.mem_sup.mp h1mem with ⟨u, hu, v, hv, huv⟩
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hu
  have ha_in2 : a x₀.1 x₀.2 ∈ Q x₀ ^ 2 := by
    have : a x₀.1 x₀.2 = t * A + a x₀.1 x₀.2 * v := by
      rw [hA_eq]
      calc a x₀.1 x₀.2 = a x₀.1 x₀.2 * 1 := (mul_one _).symm
        _ = a x₀.1 x₀.2 * (R * t + v) := by rw [← huv]
        _ = t * (a x₀.1 x₀.2 * R) + a x₀.1 x₀.2 * v := by ring
    rw [this]
    exact (Q x₀ ^ 2).add_mem ((Q x₀ ^ 2).mul_mem_left t hA_in2) ((Q x₀ ^ 2).mul_mem_left _ hv)
  exact ha_nin2 x₀ ha_in2

end Primes

/-! ## Solving the split embedding problems

Index the radicals by the kernel and the whole finite Galois group. At each
target coordinate use the corresponding conjugate of ζ as the generator
of the roots of unity. This makes the cocycle law a permutation of indices. -/

section Lift

open OMA.S_mo_327847 InfiniteGalois

local instance : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ
local instance : IsGalois ℚ Qbar :=
  { to_isSeparable := inferInstance, to_normal := inferInstance }

private theorem open_normal_sub {W : Subgroup (Qbar ≃ₐ[ℚ] Qbar)}
    (hW : IsOpen (W : Set (Qbar ≃ₐ[ℚ] Qbar))) :
    ∃ R : OpenNormalSubgroup (Qbar ≃ₐ[ℚ] Qbar), (R : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) ≤ W := by
  let U : OpenSubgroup (Qbar ≃ₐ[ℚ] Qbar) := ⟨W, hW⟩
  obtain ⟨R, hR⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    U.isClopen (one_mem U)
  exact ⟨R, hR⟩

private theorem isPrimitiveRoot_of_prime {R : Type} [CommRing R] [IsDomain R]
    {p : ℕ} (hp : p.Prime) {ζ : R} (hpow : ζ ^ p = 1) (hne : ζ ≠ 1) :
    IsPrimitiveRoot ζ p := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨hpow, fun l hl => ?_⟩
  have hord : orderOf ζ = p := by
    rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with h1 | h2
    · exact absurd (orderOf_eq_one_iff.mp h1) hne
    · exact h2
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one hl

private theorem exists_prim_root {p : ℕ} (hp : p.Prime) :
    ∃ ζ : Qbar, IsPrimitiveRoot ζ p := by
  let f : Polynomial Qbar := ∑ i ∈ Finset.range p, Polynomial.X ^ i
  have hf1 : f.eval 1 = (p : Qbar) := by
    simp [f]
  have hf0 : f.eval 0 = 1 := by
    simp only [f, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [zero_pow hi]
    · intro h0; exact absurd (Finset.mem_range.mpr hp.pos) h0
  have hdeg : f.degree ≠ 0 := by
    intro h0
    have hC := Polynomial.eq_C_of_degree_eq_zero h0
    have heq : f.eval 1 = f.eval 0 := by rw [hC]; simp
    rw [hf1, hf0] at heq
    have : p = 1 := by exact_mod_cast heq
    exact hp.ne_one this
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root f hdeg
  have hζne : ζ ≠ 1 := by
    intro h1
    rw [Polynomial.IsRoot.def, h1, hf1] at hζ
    have : p = 0 := by exact_mod_cast hζ
    exact hp.ne_zero this
  have hζpow : ζ ^ p = 1 := by
    apply sub_eq_zero.mp
    have hgeom := geom_sum_mul ζ p
    have hfev : ∑ i ∈ Finset.range p, ζ ^ i = f.eval ζ := by
      simp [f]
    rw [← hgeom, hfev, Polynomial.IsRoot.def.mp hζ, zero_mul]
  exact ⟨ζ, isPrimitiveRoot_of_prime hp hζpow hζne⟩

private theorem pow_val_add {M : Type} [Monoid M] {p : ℕ} [NeZero p]
    {w : M} (hw : w ^ p = 1) (a b : ZMod p) :
    w ^ (a + b).val = w ^ a.val * w ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  have hdiv := Nat.div_add_mod (a.val + b.val) p
  conv_rhs => rw [← hdiv, pow_add, pow_mul, hw, one_pow, one_mul]

private theorem pow_val_mul {M : Type} [Monoid M] {p : ℕ} [NeZero p]
    {w : M} (hw : w ^ p = 1) (a b : ZMod p) :
    (w ^ a.val) ^ b.val = w ^ (a * b).val := by
  rw [← pow_mul, ZMod.val_mul]
  have hdiv := Nat.div_add_mod (a.val * b.val) p
  conv_lhs => rw [← hdiv, pow_add, pow_mul, hw, one_pow, one_mul]

private theorem pow_val_sum {ι M : Type} [CommMonoid M] {p : ℕ} [NeZero p]
    {w : M} (hw : w ^ p = 1) (s : Finset ι) (g : ι → ZMod p) :
    (∏ i ∈ s, w ^ (g i).val) = w ^ (∑ i ∈ s, g i).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, pow_val_add hw]

private theorem exists_unique_zmod {p : ℕ} [NeZero p]
    {w : Qbar} (hw : IsPrimitiveRoot w p) {x : Qbar} (hx : x ^ p = 1) :
    ∃! c : ZMod p, w ^ c.val = x := by
  obtain ⟨i, hi, rfl⟩ := hw.eq_pow_of_pow_eq_one hx
  refine ⟨(i : ZMod p), ?_, ?_⟩
  · exact congrArg (fun n : ℕ => w ^ n) (ZMod.val_natCast_of_lt hi)
  · intro c hc
    apply ZMod.val_injective p
    rw [ZMod.val_natCast_of_lt hi]
    exact hw.pow_inj c.val_lt hi hc

set_option maxHeartbeats 3000000 in
theorem split_lift (U : OpenSubgroup (Qbar ≃ₐ[ℚ] Qbar))
    {H T : Type} [Group H] [Finite H] [Group T] [Finite T]
    (f : U →* H) (hf : Surjective f)
    (hker : IsOpen ((f.ker.map U.subtype : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) : Set (Qbar ≃ₐ[ℚ] Qbar)))
    (q : T →* H) (s : H →* T) (hqs : ∀ h, q (s h) = h)
    {p : ℕ} (hp : p.Prime)
    (hcomm : ∀ x y : q.ker, x * y = y * x)
    (hpow : ∀ x : q.ker, x ^ p = 1) :
    ∃ ψ : U →* T, Surjective ψ ∧
      IsOpen ((ψ.ker.map U.subtype : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) : Set (Qbar ≃ₐ[ℚ] Qbar)) ∧
      ∀ u, q (ψ u) = f u := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  obtain ⟨ζ, hζ⟩ := exists_prim_root hp
  let Kζ : IntermediateField ℚ Qbar := IntermediateField.adjoin ℚ {ζ}
  have hKζ_fin : FiniteDimensional ℚ Kζ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  have hKζ_open : IsOpen (Kζ.fixingSubgroup : Set (Qbar ≃ₐ[ℚ] Qbar)) :=
    (InfiniteGalois.isOpen_iff_finite Kζ).mpr hKζ_fin
  have hinter_open : IsOpen (((f.ker.map U.subtype) ⊓ Kζ.fixingSubgroup :
      Subgroup (Qbar ≃ₐ[ℚ] Qbar)) : Set (Qbar ≃ₐ[ℚ] Qbar)) := hker.inter hKζ_open
  obtain ⟨R, hR⟩ := open_normal_sub hinter_open
  have hR_ker : (R : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) ≤ f.ker.map U.subtype := hR.trans inf_le_left
  have hR_ζ : (R : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) ≤ Kζ.fixingSubgroup := hR.trans inf_le_right
  have hR_U : (R : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) ≤ (U : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) :=
    hR_ker.trans (Subgroup.map_subtype_le _)
  let E : IntermediateField ℚ Qbar := IntermediateField.fixedField (R : Subgroup (Qbar ≃ₐ[ℚ] Qbar))
  have hR_fix : E.fixingSubgroup = (R : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨R.toSubgroup, R.toOpenSubgroup.isClosed⟩
  have hE_fin : FiniteDimensional ℚ E :=
    (InfiniteGalois.isOpen_iff_finite E).mp (hR_fix.symm ▸ R.isOpen)
  have hE_gal : IsGalois ℚ E :=
    (InfiniteGalois.normal_iff_isGalois E).mp (hR_fix.symm ▸ R.isNormal')
  have : NumberField E := { to_charZero := inferInstance, to_finiteDimensional := hE_fin }
  let res : (Qbar ≃ₐ[ℚ] Qbar) →* (E ≃ₐ[ℚ] E) := AlgEquiv.restrictNormalHom E
  have hres_ker : res.ker = (R : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) :=
    E.restrictNormalHom_ker.trans hR_fix
  have res_one {r : Qbar ≃ₐ[ℚ] Qbar} (hr : r ∈ (R : Subgroup (Qbar ≃ₐ[ℚ] Qbar))) : res r = 1 :=
    MonoidHom.mem_ker.mp (hres_ker.symm ▸ hr)
  have hres_apply : ∀ (g : Qbar ≃ₐ[ℚ] Qbar) (x : E), ((res g x : E) : Qbar) = g (x : Qbar) :=
    fun g x => AlgEquiv.restrictNormalHom_apply E g x
  have hζE_mem : ζ ∈ E := by
    rw [IntermediateField.mem_fixedField_iff]
    intro r hr
    exact (IntermediateField.mem_fixingSubgroup_iff Kζ r).mp (hR_ζ hr) ζ
      (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  let ζE : E := ⟨ζ, hζE_mem⟩
  let : Fintype q.ker := Fintype.ofFinite _
  let Δ : Subgroup (E ≃ₐ[ℚ] E) := (U : Subgroup (Qbar ≃ₐ[ℚ] Qbar)).map res
  have hf_eq_of_res {u₁ u₂ : U} (heq : res u₁.1 = res u₂.1) : f u₁ = f u₂ := by
    have hmem : u₁.1⁻¹ * u₂.1 ∈ (R : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) := by
      rw [← hres_ker, MonoidHom.mem_ker, map_mul, map_inv, heq, inv_mul_cancel]
    obtain ⟨w, hw, hweq⟩ := hR_ker hmem
    have hwu : w = u₁⁻¹ * u₂ := Subtype.ext hweq
    have hker' : u₁⁻¹ * u₂ ∈ f.ker := hwu ▸ hw
    rw [MonoidHom.mem_ker, map_mul, map_inv] at hker'
    exact inv_mul_eq_one.mp hker'
  have hex_lift (h : Δ) : ∃ u : U, res u.1 = h.1 := by
    obtain ⟨g, hg, heq⟩ := h.2
    exact ⟨⟨g, hg⟩, heq⟩
  let fbarFun (h : Δ) : H := f (hex_lift h).choose
  have hfbar_res (u : U) : fbarFun ⟨res u.1, Subgroup.mem_map_of_mem res u.2⟩ = f u :=
    hf_eq_of_res (hex_lift ⟨res u.1, Subgroup.mem_map_of_mem res u.2⟩).choose_spec
  let fbar : Δ →* H :=
    { toFun := fbarFun
      map_one' := by
        have h := hfbar_res 1
        simpa using h.trans (map_one f)
      map_mul' := fun h₁ h₂ => by
        obtain ⟨u₁, hu₁⟩ := hex_lift h₁
        obtain ⟨u₂, hu₂⟩ := hex_lift h₂
        have h1 : h₁ = ⟨res u₁.1, Subgroup.mem_map_of_mem res u₁.2⟩ := Subtype.ext hu₁.symm
        have h2 : h₂ = ⟨res u₂.1, Subgroup.mem_map_of_mem res u₂.2⟩ := Subtype.ext hu₂.symm
        have h12 : h₁ * h₂ = ⟨res (u₁ * u₂).1, Subgroup.mem_map_of_mem res (u₁ * u₂).2⟩ := by
          apply Subtype.ext
          simp [hu₁, hu₂, map_mul]
        rw [h12, h1, h2, hfbar_res, hfbar_res, hfbar_res, map_mul] }
  obtain ⟨a, ha_eq, ha_ne, ha_npow⟩ := exists_indep_elements (E := E) (I := q.ker)
  let aQ (i : q.ker) (h : E ≃ₐ[ℚ] E) : Qbar := ((a i h : NumberField.RingOfIntegers E) : E)
  have haQ_ne (i : q.ker) (h : E ≃ₐ[ℚ] E) : aQ i h ≠ 0 := by
    intro h0
    have hE0 : ((a i h : NumberField.RingOfIntegers E) : E) = 0 := by
      exact Subtype.ext h0
    exact ha_ne i h (Subtype.ext hE0)
  have haQ_act (g : Qbar ≃ₐ[ℚ] Qbar) (i : q.ker) (h : E ≃ₐ[ℚ] E) :
      g (aQ i h) = aQ i (res g * h) := by
    change g (((a i h : NumberField.RingOfIntegers E) : E) : Qbar) = _
    rw [← hres_apply g ((a i h : NumberField.RingOfIntegers E) : E)]
    congr 1
    exact congrArg (fun z : NumberField.RingOfIntegers E => (z : E)) (ha_eq i h (res g))
  choose β hβ using fun (i : q.ker) (h : E ≃ₐ[ℚ] E) =>
    IsAlgClosed.exists_pow_nat_eq (aQ i h) hp.pos
  have hβ_ne (i : q.ker) (h : E ≃ₐ[ℚ] E) : β i h ≠ 0 := by
    intro h0
    have := hβ i h
    rw [h0, zero_pow hp.ne_zero] at this
    exact haQ_ne i h this.symm
  let ζh (h : E ≃ₐ[ℚ] E) : Qbar := (h ζE : Qbar)
  have hζh_act (g : Qbar ≃ₐ[ℚ] Qbar) (h : E ≃ₐ[ℚ] E) : g (ζh h) = ζh (res g * h) := by
    change g ((h ζE : E) : Qbar) = _
    rw [← hres_apply g (h ζE)]
    rfl
  have hζh_prim (h : E ≃ₐ[ℚ] E) : IsPrimitiveRoot (ζh h) p := by
    apply isPrimitiveRoot_of_prime hp
    · change ((h ζE : E) : Qbar) ^ p = 1
      rw [← IntermediateField.coe_pow, ← map_pow]
      have h1 : ζE ^ p = 1 := Subtype.ext hζ.pow_eq_one
      rw [h1, map_one]; rfl
    · intro h1
      have h2 : h ζE = 1 := Subtype.ext h1
      have h3 : ζE = 1 := h.injective (h2.trans (map_one h).symm)
      exact hζ.ne_one hp.one_lt (congrArg Subtype.val h3)
  have hratio_pow (g : Qbar ≃ₐ[ℚ] Qbar) (x : q.ker × (E ≃ₐ[ℚ] E)) :
      (g (β x.1 ((res g)⁻¹ * x.2)) / β x.1 x.2) ^ p = 1 := by
    rw [div_pow, ← map_pow, hβ, hβ, haQ_act, mul_inv_cancel_left, div_self (haQ_ne x.1 x.2)]
  choose c hc_spec hc_uniq using fun (g : Qbar ≃ₐ[ℚ] Qbar) (x : q.ker × (E ≃ₐ[ℚ] E)) =>
    exists_unique_zmod (hζh_prim x.2) (hratio_pow g x)
  have hc_eq (g : Qbar ≃ₐ[ℚ] Qbar) (x : q.ker × (E ≃ₐ[ℚ] E)) :
      g (β x.1 ((res g)⁻¹ * x.2)) = ζh x.2 ^ (c g x).val * β x.1 x.2 :=
    ((eq_div_iff (hβ_ne x.1 x.2)).mp (hc_spec g x)).symm
  have hc_one (x : q.ker × (E ≃ₐ[ℚ] E)) : c 1 x = 0 := by
    apply (hc_uniq 1 x 0 _).symm
    simp [div_self (hβ_ne x.1 x.2)]
  have hc_mul (g₁ g₂ : Qbar ≃ₐ[ℚ] Qbar) (x : q.ker × (E ≃ₐ[ℚ] E)) :
      c (g₁ * g₂) x = c g₁ x + c g₂ (x.1, (res g₁)⁻¹ * x.2) := by
    apply (hc_uniq (g₁ * g₂) x (c g₁ x + c g₂ (x.1, (res g₁)⁻¹ * x.2)) _).symm
    rw [eq_div_iff (hβ_ne x.1 x.2)]
    have hstep : (g₁ * g₂) (β x.1 ((res (g₁ * g₂))⁻¹ * x.2)) =
        g₁ (g₂ (β x.1 ((res g₂)⁻¹ * ((res g₁)⁻¹ * x.2)))) := by
      simp [map_mul, mul_assoc]
    rw [hstep, hc_eq g₂ (x.1, (res g₁)⁻¹ * x.2), map_mul, map_pow, hζh_act,
      mul_inv_cancel_left, hc_eq g₁ x, pow_val_add (hζh_prim x.2).pow_eq_one]
    ring
  have hc_R_mul {r₁ r₂ : Qbar ≃ₐ[ℚ] Qbar} (hr₁ : r₁ ∈ (R : Subgroup _))
      (hr₂ : r₂ ∈ (R : Subgroup _)) : c (r₁ * r₂) = c r₁ + c r₂ := by
    funext x
    have hres1 : res r₁ = 1 := res_one hr₁
    simpa [hres1] using hc_mul r₁ r₂ x
  have hc_R_pow {r : Qbar ≃ₐ[ℚ] Qbar} (hr : r ∈ (R : Subgroup _)) (n : ℕ) :
      c (r ^ n) = (n : ZMod p) • c r := by
    induction n with
    | zero =>
      funext x
      simp [hc_one]
    | succ k ih =>
      rw [pow_succ, hc_R_mul (R.pow_mem hr k) hr, ih]
      funext x
      simp [add_mul]
  let M : Submodule (ZMod p) (q.ker × (E ≃ₐ[ℚ] E) → ZMod p) :=
    { carrier := {v | ∃ r ∈ (R : Subgroup (Qbar ≃ₐ[ℚ] Qbar)), c r = v}
      zero_mem' := ⟨1, one_mem _, funext hc_one⟩
      add_mem' := by
        rintro _ _ ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, rfl⟩
        exact ⟨r₁ * r₂, R.mul_mem hr₁ hr₂, hc_R_mul hr₁ hr₂⟩
      smul_mem' := by
        rintro k _ ⟨r, hr, rfl⟩
        refine ⟨r ^ k.val, R.pow_mem hr k.val, ?_⟩
        rw [hc_R_pow hr k.val]
        simp }
  -- A functional annihilating the image would give a forbidden p-th power in E.
  have hM_top : M = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφne, hMle⟩ := Submodule.exists_le_ker_of_lt_top M (lt_top_iff_ne_top.mpr hne)
    let bCoeff : q.ker × (E ≃ₐ[ℚ] E) → ZMod p := fun x => φ (Pi.single x 1)
    have hφ_eq (v : q.ker × (E ≃ₐ[ℚ] E) → ZMod p) :
        φ v = ∑ x : q.ker × (E ≃ₐ[ℚ] E), bCoeff x * v x := by
      have hv : v = ∑ x : q.ker × (E ≃ₐ[ℚ] E), v x • Pi.single x (1 : ZMod p) := by
        funext y
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hex_nz : ∃ x₀, bCoeff x₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hφne
      ext v
      simp [hφ_eq, hall]
    obtain ⟨x₀, hx₀⟩ := hex_nz
    choose d hd_spec _ using fun h : E ≃ₐ[ℚ] E =>
      exists_unique_zmod hζ (hζh_prim h).pow_eq_one
    have hd_ne (h : E ≃ₐ[ℚ] E) : d h ≠ 0 := by
      intro h0
      have := hd_spec h
      rw [h0, ZMod.val_zero, pow_zero] at this
      exact (hζh_prim h).ne_one hp.one_lt this.symm
    -- Divide by the change of generator before normalizing one exponent to 1.
    let m' : q.ker × (E ≃ₐ[ℚ] E) → ZMod p := fun x => bCoeff x / d x.2
    have hm'_ne : m' x₀ ≠ 0 := div_ne_zero hx₀ (hd_ne x₀.2)
    let m : q.ker × (E ≃ₐ[ℚ] E) → ZMod p := fun x => (m' x₀)⁻¹ * m' x
    have hm_one : m x₀ = 1 := inv_mul_cancel₀ hm'_ne
    have hm_orth (r : Qbar ≃ₐ[ℚ] Qbar) (hr : r ∈ (R : Subgroup _)) :
        ∑ x : q.ker × (E ≃ₐ[ℚ] E), m x * d x.2 * c r x = 0 := by
      have h0 : φ (c r) = 0 := hMle ⟨r, hr, rfl⟩
      rw [hφ_eq] at h0
      have hterm (x : q.ker × (E ≃ₐ[ℚ] E)) :
          m x * d x.2 * c r x = (m' x₀)⁻¹ * (bCoeff x * c r x) := by
        dsimp [m, m']
        rw [mul_assoc _ _ (d x.2), div_mul_cancel₀ _ (hd_ne x.2), mul_assoc]
      simp_rw [hterm, ← Finset.mul_sum, h0, mul_zero]
    let y : Qbar := ∏ x : q.ker × (E ≃ₐ[ℚ] E), (β x.1 x.2) ^ (m x).val
    have hy_in_E : y ∈ E := by
      rw [IntermediateField.mem_fixedField_iff]
      intro r hr
      have hresr : res r = 1 := res_one hr
      have hrβ (x : q.ker × (E ≃ₐ[ℚ] E)) :
          r (β x.1 x.2) = ζ ^ (d x.2 * c r x).val * β x.1 x.2 := by
        have h1 := hc_eq r x
        rw [hresr, inv_one, one_mul] at h1
        rw [h1, ← hd_spec x.2, pow_val_mul hζ.pow_eq_one]
      have hcalc : r y = (∏ x : q.ker × (E ≃ₐ[ℚ] E), ζ ^ (m x * d x.2 * c r x).val) * y := by
        dsimp [y]
        rw [map_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun x _ => ?_
        rw [map_pow, hrβ x, mul_pow, pow_val_mul hζ.pow_eq_one]
        rw [mul_comm _ (m x), ← mul_assoc]
      rw [hcalc, pow_val_sum hζ.pow_eq_one, hm_orth r hr, ZMod.val_zero, pow_zero, one_mul]
    let yE : E := ⟨y, hy_in_E⟩
    have hyE_pow : yE ^ p = ∏ x : q.ker × (E ≃ₐ[ℚ] E),
        ((a x.1 x.2 : NumberField.RingOfIntegers E) : E) ^ (m x).val := by
      apply Subtype.ext
      simp only [IntermediateField.coe_pow, IntermediateField.coe_prod]
      change y ^ p = ∏ x : q.ker × (E ≃ₐ[ℚ] E), aQ x.1 x.2 ^ (m x).val
      dsimp [y]
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [← pow_mul, mul_comm, pow_mul, hβ]
    exact ha_npow hp.two_le (fun x => (m x).val) x₀ (by rw [hm_one, ZMod.val_one]) yE hyE_pow
  have hc_surj : ∀ v : q.ker × (E ≃ₐ[ℚ] E) → ZMod p,
      ∃ r ∈ (R : Subgroup (Qbar ≃ₐ[ℚ] Qbar)), c r = v := fun v => by
    have hv : v ∈ M := hM_top.symm ▸ Submodule.mem_top
    exact hv
  let : CommGroup q.ker := { toGroup := inferInstance, mul_comm := hcomm }
  -- Project the regular family onto the kernel using conjugation by the section.
  let conjGen (x : q.ker × (E ≃ₐ[ℚ] E)) : q.ker :=
    if hh : x.2 ∈ Δ then
      ⟨s (fbar ⟨x.2, hh⟩) * (x.1 : T) * (s (fbar ⟨x.2, hh⟩))⁻¹,
        (MonoidHom.normal_ker q).conj_mem _ x.1.2 _⟩
    else 1
  let lam (v : q.ker × (E ≃ₐ[ℚ] E) → ZMod p) : q.ker :=
    ∏ x : q.ker × (E ≃ₐ[ℚ] E), conjGen x ^ (v x).val
  have hlam_add (v w : q.ker × (E ≃ₐ[ℚ] E) → ZMod p) :
      lam (v + w) = lam v * lam w := by
    dsimp [lam]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    exact pow_val_add (hpow (conjGen x)) (v x) (w x)
  have hlam_zero : lam 0 = 1 := by
    simp [lam]
  have hlam_equivar (u : U) (v : q.ker × (E ≃ₐ[ℚ] E) → ZMod p) :
      (lam (fun x => v (x.1, (res u.1)⁻¹ * x.2)) : T) =
        s (f u) * (lam v : T) * (s (f u))⁻¹ := by
    let eShift : q.ker × (E ≃ₐ[ℚ] E) ≃ q.ker × (E ≃ₐ[ℚ] E) :=
      Equiv.prodCongr (Equiv.refl q.ker) (Equiv.mulLeft (res u.1))
    have hreindex : lam (fun x => v (x.1, (res u.1)⁻¹ * x.2)) =
        ∏ x : q.ker × (E ≃ₐ[ℚ] E), conjGen (x.1, res u.1 * x.2) ^ (v x).val := by
      dsimp [lam]
      symm
      exact Fintype.prod_equiv eShift _ _ fun ⟨i,h⟩ => by simp [eShift]
    have hconj_eq (x : q.ker × (E ≃ₐ[ℚ] E)) :
        (conjGen (x.1, res u.1 * x.2) : T) = s (f u) * (conjGen x : T) * (s (f u))⁻¹ := by
      have huΔ : res u.1 ∈ Δ := Subgroup.mem_map_of_mem res u.2
      have hiff : res u.1 * x.2 ∈ Δ ↔ x.2 ∈ Δ := Δ.mul_mem_cancel_left huΔ
      by_cases hx : x.2 ∈ Δ
      · have hux : res u.1 * x.2 ∈ Δ := hiff.mpr hx
        simp only [conjGen, hux, hx, ↓reduceDIte]
        have hfprod : fbar ⟨res u.1 * x.2, hux⟩ = f u * fbar ⟨x.2, hx⟩ := by
          have : (⟨res u.1 * x.2, hux⟩ : Δ) = ⟨res u.1, huΔ⟩ * ⟨x.2, hx⟩ := rfl
          rw [this, map_mul, show fbar ⟨res u.1, huΔ⟩ = f u from hfbar_res u]
        rw [hfprod, map_mul]
        group
      · have hux : res u.1 * x.2 ∉ Δ := mt hiff.mp hx
        simp [conjGen, hux, hx]
    rw [hreindex]
    rw [← MulAut.conjNormal_apply (s (f u)) (lam v)]
    apply congrArg (fun z : q.ker => (z : T))
    unfold lam
    rw [map_prod]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_pow]
    exact congrArg (fun z : q.ker => z ^ (v x).val) (Subtype.ext (hconj_eq x))
  have hlam_surj (z : q.ker) : ∃ v, lam v = z := by
    refine ⟨Pi.single (z, (1 : E ≃ₐ[ℚ] E)) (1 : ZMod p), ?_⟩
    dsimp [lam]
    rw [Finset.prod_eq_single (z, (1 : E ≃ₐ[ℚ] E))]
    · rw [Pi.single_eq_same, ZMod.val_one, pow_one]
      apply Subtype.ext
      have h1 : fbar ⟨1, one_mem Δ⟩ = 1 := map_one fbar
      simp [conjGen, one_mem Δ, h1]
    · intro x _ hx
      rw [Pi.single_eq_of_ne hx, ZMod.val_zero, pow_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  let ψ : U →* T :=
    { toFun := fun u => (lam (c u.1) : T) * s (f u)
      map_one' := by
        have h1 : c (1 : Qbar ≃ₐ[ℚ] Qbar) = 0 := funext hc_one
        simp [h1, hlam_zero]
      map_mul' := fun u₁ u₂ => by
        have hcm : c (u₁.1 * u₂.1) = c u₁.1 + fun x => c u₂.1 (x.1, (res u₁.1)⁻¹ * x.2) :=
          funext (hc_mul u₁.1 u₂.1)
        change (lam (c (u₁.1 * u₂.1)) : T) * s (f (u₁ * u₂)) = _
        rw [hcm, hlam_add, Subgroup.coe_mul, hlam_equivar u₁ (c u₂.1), map_mul, map_mul]
        group }
  have hproj (u : U) : q (ψ u) = f u := by
    change q ((lam (c u.1) : T) * s (f u)) = f u
    rw [map_mul, MonoidHom.mem_ker.mp (lam (c u.1)).2, hqs, one_mul]
  refine ⟨ψ, ?_, ?_, hproj⟩
  · intro t
    obtain ⟨u, hu⟩ := hf (q t)
    have hz : t * (ψ u)⁻¹ ∈ q.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv]
      have : q (ψ u) = q t := (hproj u).trans hu
      rw [this, mul_inv_cancel]
    obtain ⟨v, hv⟩ := hlam_surj ⟨t * (ψ u)⁻¹, hz⟩
    obtain ⟨r, hr, hcr⟩ := hc_surj v
    let rU : U := ⟨r, hR_U hr⟩
    have hfrU : f rU = 1 := by
      obtain ⟨w, hw, hweq⟩ := hR_ker hr
      have : w = rU := Subtype.ext hweq
      exact this ▸ hw
    refine ⟨rU * u, ?_⟩
    rw [map_mul]
    have hψr : ψ rU = t * (ψ u)⁻¹ := by
      change (lam (c r) : T) * s (f rU) = _
      rw [hcr, hv, hfrU, map_one, mul_one]
    rw [hψr, inv_mul_cancel_right]
  · let Kopen : Subgroup (Qbar ≃ₐ[ℚ] Qbar) :=
      (R : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) ⊓
        ⨅ x : q.ker × (E ≃ₐ[ℚ] E), (IntermediateField.adjoin ℚ {β x.1 x.2}).fixingSubgroup
    have hKopen_open : IsOpen (Kopen : Set (Qbar ≃ₐ[ℚ] Qbar)) := by
      have hfin : IsOpen (⋂ x : q.ker × (E ≃ₐ[ℚ] E),
          ((IntermediateField.adjoin ℚ {β x.1 x.2}).fixingSubgroup : Set (Qbar ≃ₐ[ℚ] Qbar))) :=
        isOpen_iInter_of_finite fun x =>
          (InfiniteGalois.isOpen_iff_finite _).mpr
            (IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (β x.1 x.2)))
      have hcoe : (Kopen : Set (Qbar ≃ₐ[ℚ] Qbar)) =
          (R : Set (Qbar ≃ₐ[ℚ] Qbar)) ∩ ⋂ x : q.ker × (E ≃ₐ[ℚ] E),
            ((IntermediateField.adjoin ℚ {β x.1 x.2}).fixingSubgroup : Set (Qbar ≃ₐ[ℚ] Qbar)) := by
        ext g
        simp only [Kopen, SetLike.mem_coe, Subgroup.mem_inf, Subgroup.mem_iInf,
          Set.mem_inter_iff, Set.mem_iInter]
        rfl
      rw [hcoe]
      exact R.isOpen.inter hfin
    refine Subgroup.isOpen_mono ?_ hKopen_open
    intro g hg
    have hgR : g ∈ (R : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) := hg.1
    have hgU : g ∈ U := hR_U hgR
    refine ⟨⟨g, hgU⟩, ?_, rfl⟩
    change ψ ⟨g, hgU⟩ = 1
    have hfg : f ⟨g, hgU⟩ = 1 := by
      obtain ⟨w, hw, hweq⟩ := hR_ker hgR
      have : w = ⟨g, hgU⟩ := Subtype.ext hweq
      exact this ▸ hw
    have hcg : c g = 0 := by
      funext x
      apply (hc_uniq g x 0 _).symm
      have hresg : res g = 1 := res_one hgR
      have hfix : g (β x.1 x.2) = β x.1 x.2 :=
        (IntermediateField.mem_fixingSubgroup_iff _ g).mp (Subgroup.mem_iInf.mp hg.2 x)
          (β x.1 x.2) (IntermediateField.mem_adjoin_simple_self ℚ (β x.1 x.2))
      simp [hresg, hfix, div_self (hβ_ne x.1 x.2)]
    change (lam (c g) : T) * s (f ⟨g, hgU⟩) = 1
    rw [hcg, hlam_zero, hfg, map_one, Subgroup.coe_one, mul_one]

private abbrev W3 (H : Type) [Group H] := (Bool → Three) ≀ᵣ H

private instance finite_wreath {D H : Type} [Group D] [Group H] [Finite D] [Finite H] :
    Finite (D ≀ᵣ H) :=
  (RegularWreathProduct.equivProd D H).symm.finite_iff.mp inferInstance

theorem realize_double_wreath (U : OpenSubgroup (Qbar ≃ₐ[ℚ] Qbar))
    {H : Type} [Group H] [Finite H]
    (f : U →* H) (hf : Surjective f)
    (hker : IsOpen ((f.ker.map U.subtype : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) : Set (Qbar ≃ₐ[ℚ] Qbar))) :
    ∃ π : U →* Wr.W Bool H, Surjective π ∧
      IsOpen ((π.ker.map U.subtype : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) : Set (Qbar ≃ₐ[ℚ] Qbar)) ∧
      ∀ u, Wr.topMap (π u) = f u := by
  let q₁ : W3 H →* H := RegularWreathProduct.rightHom
  let s₁ : H →* W3 H := RegularWreathProduct.inl
  have hq₁s₁ : ∀ h : H, q₁ (s₁ h) = h := fun _ => rfl
  have hcomm₁ : ∀ x y : q₁.ker, x * y = y * x := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    apply Subtype.ext
    apply RegularWreathProduct.ext
    · funext i k
      change x.left i k * y.left (x.right⁻¹ * i) k = y.left i k * x.left (y.right⁻¹ * i) k
      rw [show x.right = 1 from hx, show y.right = 1 from hy, inv_one, one_mul, mul_comm]
    · change x.right * y.right = y.right * x.right
      rw [show x.right = 1 from hx, show y.right = 1 from hy]
  have hpow₁ : ∀ x : q₁.ker, x ^ 3 = 1 := by
    rintro ⟨x, hx⟩
    apply Subtype.ext
    have hr : x.right = 1 := hx
    have hmul (n : ℕ) : (x ^ n).right = 1 ∧ ∀ i k, (x ^ n).left i k = (x.left i k) ^ n := by
      induction n with
      | zero => exact ⟨rfl, fun _ _ => rfl⟩
      | succ n ih =>
        refine ⟨by simp [pow_succ, ih.1, hr], fun i k => ?_⟩
        change (x ^ n).left i k * x.left ((x ^ n).right⁻¹ * i) k = _
        rw [ih.1, inv_one, one_mul, ih.2, pow_succ]
    apply RegularWreathProduct.ext
    · funext i k
      change (x ^ 3).left i k = 1
      rw [(hmul 3).2 i k]
      exact Aff.three_cube (x.left i k)
    · exact (hmul 3).1
  obtain ⟨ψ₁, hψ₁_surj, hψ₁_open, hψ₁_proj⟩ :=
    split_lift U f hf hker q₁ s₁ hq₁s₁ Nat.prime_three hcomm₁ hpow₁
  let q₂ : Wr.W Bool H →* W3 H :=
    { toFun := fun w => ⟨fun i k => Aff.pr (w.left i k), w.right⟩
      map_one' := rfl
      map_mul' := fun x y => by
        apply RegularWreathProduct.ext
        · funext i k
          simp [RegularWreathProduct.mul_left, map_mul]
        · rfl }
  let s₂ : W3 H →* Wr.W Bool H :=
    { toFun := fun w => ⟨fun i k => Aff.sec (w.left i k), w.right⟩
      map_one' := by
        apply RegularWreathProduct.ext
        · funext i k; rfl
        · rfl
      map_mul' := fun x y => by
        apply RegularWreathProduct.ext
        · funext i k
          simp [RegularWreathProduct.mul_left, map_mul]
        · rfl }
  have hq₂s₂ : ∀ w : W3 H, q₂ (s₂ w) = w := fun w => by
    apply RegularWreathProduct.ext
    · funext i k; rfl
    · rfl
  have hcomm₂ : ∀ x y : q₂.ker, x * y = y * x := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    have hxr : x.right = 1 := congrArg RegularWreathProduct.right hx
    have hyr : y.right = 1 := congrArg RegularWreathProduct.right hy
    have hxl (i : H) (k : Bool) : (x.left i k).r = 1 :=
      congrFun (congrFun (congrArg RegularWreathProduct.left hx) i) k
    have hyl (i : H) (k : Bool) : (y.left i k).r = 1 :=
      congrFun (congrFun (congrArg RegularWreathProduct.left hy) i) k
    apply Subtype.ext
    apply RegularWreathProduct.ext
    · funext i k
      change x.left i k * y.left (x.right⁻¹ * i) k = y.left i k * x.left (y.right⁻¹ * i) k
      rw [hxr, hyr, inv_one, one_mul]
      exact Aff.v_comm _ _ (hxl i k) (hyl i k)
    · change x.right * y.right = y.right * x.right
      rw [hxr, hyr]
  have hpow₂ : ∀ x : q₂.ker, x ^ 2 = 1 := by
    rintro ⟨x, hx⟩
    have hxr : x.right = 1 := congrArg RegularWreathProduct.right hx
    have hxl (i : H) (k : Bool) : (x.left i k).r = 1 :=
      congrFun (congrFun (congrArg RegularWreathProduct.left hx) i) k
    apply Subtype.ext
    apply RegularWreathProduct.ext
    · funext i k
      change (x ^ 2).left i k = 1
      rw [sq]
      change x.left i k * x.left (x.right⁻¹ * i) k = 1
      rw [hxr, inv_one, one_mul, ← sq]
      exact Aff.v_sq _ (hxl i k)
    · change (x ^ 2).right = 1
      simp [sq, hxr]
  obtain ⟨π, hπ_surj, hπ_open, hπ_proj⟩ :=
    split_lift U ψ₁ hψ₁_surj hψ₁_open q₂ s₂ hq₂s₂ Nat.prime_two hcomm₂ hpow₂
  refine ⟨π, hπ_surj, hπ_open, fun u => ?_⟩
  change q₁ (q₂ (π u)) = f u
  rw [hπ_proj u, hψ₁_proj u]

end Lift

/-! ## From the finite tests to the poset of fields -/

section Main

open OMA.S_mo_327847 InfiniteGalois

local instance : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ
local instance : IsGalois ℚ Qbar :=
  { to_isSeparable := inferInstance, to_normal := inferInstance }

private def nfEquivOpen : NumberFields ≃o (OpenSubgroup (Qbar ≃ₐ[ℚ] Qbar))ᵒᵈ where
  toFun K := OrderDual.toDual ⟨K.val.fixingSubgroup, (isOpen_iff_finite K.val).mpr K.property⟩
  invFun U :=
    ⟨IntermediateField.fixedField ((OrderDual.ofDual U : OpenSubgroup _) : Subgroup _),
      (isOpen_iff_finite _).mp (by
        rw [fixingSubgroup_fixedField ⟨(OrderDual.ofDual U).toSubgroup, (OrderDual.ofDual U).isClosed⟩]
        exact (OrderDual.ofDual U).isOpen)⟩
  left_inv K := Subtype.ext (fixedField_fixingSubgroup K.val)
  right_inv U := by
    apply OrderDual.ofDual_inj.mp
    apply OpenSubgroup.toSubgroup_injective
    exact fixingSubgroup_fixedField ⟨(OrderDual.ofDual U).toSubgroup, (OrderDual.ofDual U).isClosed⟩
  map_rel_iff' {K L} := by
    change ((L.val.fixingSubgroup : Subgroup _) ≤ K.val.fixingSubgroup) ↔ K.val ≤ L.val
    exact (IntermediateFieldEquivClosedSubgroup (k := ℚ) (K := Qbar)).map_rel_iff'

private def openIso (φ : NumberFields ≃o NumberFields) :
    OpenSubgroup (Qbar ≃ₐ[ℚ] Qbar) ≃o OpenSubgroup (Qbar ≃ₐ[ℚ] Qbar) :=
  OrderIso.dual (nfEquivOpen.symm.trans (φ.trans nfEquivOpen))

private theorem openIso_fixing (φ : NumberFields ≃o NumberFields) (K : NumberFields) :
    ((openIso φ ⟨K.val.fixingSubgroup, (isOpen_iff_finite K.val).mpr K.property⟩ :
      OpenSubgroup _) : Subgroup _) = (φ K).val.fixingSubgroup := by
  change (OrderDual.ofDual (nfEquivOpen (φ (nfEquivOpen.symm (nfEquivOpen K))))).toSubgroup = _
  rw [nfEquivOpen.symm_apply_apply]
  rfl

private theorem openIso_symm (φ : NumberFields ≃o NumberFields) :
    (openIso φ).symm = openIso φ.symm := by
  ext U g
  rfl

private theorem openIso_top (φ : NumberFields ≃o NumberFields) :
    openIso φ ⊤ = ⊤ :=
  le_antisymm le_top ((openIso φ).symm_apply_le.mp le_top)

private theorem mem_sup_of_le_normalizer {G : Type} [Group G] {X K : Subgroup G}
    (h : X ≤ normalizer (K : Set G)) {g : G} (hg : g ∈ X ⊔ K) :
    ∃ x ∈ X, ∃ k ∈ K, x * k = g := by
  let S : Subgroup G :=
    { carrier := {g | ∃ x ∈ X, ∃ k ∈ K, x * k = g}
      one_mem' := ⟨1, one_mem X, 1, one_mem K, one_mul 1⟩
      mul_mem' := by
        rintro _ _ ⟨x₁, hx₁, k₁, hk₁, rfl⟩ ⟨x₂, hx₂, k₂, hk₂, rfl⟩
        have hconj : x₂⁻¹ * k₁ * x₂ ∈ K := by
          have := (le_normalizer_iff.mp h) x₂⁻¹ (inv_mem hx₂) k₁ hk₁
          simpa [inv_inv] using this
        refine ⟨x₁ * x₂, mul_mem hx₁ hx₂, (x₂⁻¹ * k₁ * x₂) * k₂, mul_mem hconj hk₂, ?_⟩
        group
      inv_mem' := by
        rintro _ ⟨x, hx, k, hk, rfl⟩
        have hconj : x * k⁻¹ * x⁻¹ ∈ K := (le_normalizer_iff.mp h) x hx k⁻¹ (inv_mem hk)
        refine ⟨x⁻¹, inv_mem hx, x * k⁻¹ * x⁻¹, hconj, ?_⟩
        group }
  have hle : X ⊔ K ≤ S := sup_le (fun x hx => ⟨x, hx, 1, one_mem K, mul_one x⟩)
    (fun k hk => ⟨1, one_mem X, k, hk, one_mul k⟩)
  exact hle hg

private theorem modular_of_le_normalizer {G : Type} [Group G] {U K : Subgroup G}
    (hnorm : U ≤ normalizer (K : Set G)) :
    (∀ X Z : Subgroup G, X ≤ Z → Z ≤ U → (X ⊔ K) ⊓ Z = X ⊔ (K ⊓ Z)) ∧
    (∀ Y Z : Subgroup G, Y ≤ U → Z ≤ U → K ≤ Z → (Y ⊔ K) ⊓ Z = (Y ⊓ Z) ⊔ K) := by
  constructor
  · intro X Z hXZ hZU
    apply le_antisymm
    · intro g ⟨hg1, hg2⟩
      obtain ⟨x, hx, k, hk, rfl⟩ := mem_sup_of_le_normalizer (hXZ.trans (hZU.trans hnorm)) hg1
      have hkZ : k ∈ Z := by
        have := Z.mul_mem (Z.inv_mem (hXZ hx)) hg2
        simpa using this
      exact mul_mem_sup hx ⟨hk, hkZ⟩
    · exact le_inf (sup_le le_sup_left (inf_le_left.trans le_sup_right)) (sup_le hXZ inf_le_right)
  · intro Y Z hYU hZU hKZ
    apply le_antisymm
    · intro g ⟨hg1, hg2⟩
      obtain ⟨y, hy, k, hk, rfl⟩ := mem_sup_of_le_normalizer (hYU.trans hnorm) hg1
      have hyZ : y ∈ Z := by
        have := Z.mul_mem hg2 (Z.inv_mem (hKZ hk))
        simpa using this
      exact mul_mem_sup ⟨hy, hyZ⟩ hk
    · exact le_inf (sup_le (inf_le_left.trans le_sup_left) le_sup_right) (sup_le inf_le_right hKZ)

private abbrev AbsGal := Qbar ≃ₐ[ℚ] Qbar

private theorem finite_quotient_of_open (U N : OpenSubgroup AbsGal) :
    Finite (U ⧸ N.toSubgroup.subgroupOf U.toSubgroup) := by
  have : N.toSubgroup.FiniteIndex := N.finiteIndex_of_finite_quotient
  exact Subgroup.finiteIndex_iff_finite_quotient.mp
    (Subgroup.instFiniteIndex_subgroupOf N.toSubgroup U.toSubgroup)

/-- The whole interval from the kernel to U, viewed inside the open subgroups. -/
private theorem quotient_segment {U K : OpenSubgroup AbsGal} (hKU : K ≤ U)
    {W : Type} [Group W] (π : U →* W) (hπ : Surjective π)
    (hk : π.ker = K.toSubgroup.subgroupOf U.toSubgroup) :
    ∃ d : Seg (Subgroup W) (OpenSubgroup AbsGal),
      d ⊥ = K ∧ d ⊤ = U ∧ ∀ A, (d A).toSubgroup = (A.comap π).map U.subtype := by
  have hker : π.ker.map U.subtype = K.toSubgroup := by
    rw [hk, Subgroup.map_subgroupOf_eq_of_le (show K.toSubgroup ≤ U.toSubgroup from hKU)]
  have hlow (A : Subgroup W) : K.toSubgroup ≤ (A.comap π).map U.subtype :=
    hker ▸ Subgroup.map_mono (f := U.subtype) (MonoidHom.ker_le_comap π A)
  let pull (A : Subgroup W) : OpenSubgroup AbsGal :=
    ⟨(A.comap π).map U.subtype, Subgroup.isOpen_mono (hlow A) K.isOpen⟩
  refine ⟨⟨pull, ?_, ?_⟩, OpenSubgroup.toSubgroup_injective hker, ?_, fun _ => rfl⟩
  · intro A B
    change (A.comap π).map U.subtype ≤ (B.comap π).map U.subtype ↔ A ≤ B
    rw [Subgroup.map_le_map_iff_of_injective U.subtype_injective,
      Subgroup.comap_le_comap_of_surjective hπ]
  · intro A B Z hAZ hZB
    have hKZ : K.toSubgroup ≤ Z.toSubgroup := (hlow A).trans hAZ
    have hZU : Z.toSubgroup ≤ U.toSubgroup :=
      le_trans hZB (Subgroup.map_subtype_le (B.comap π))
    have h : π.ker ≤ Z.toSubgroup.subgroupOf U.toSubgroup := by
      rw [hk]
      exact fun _ hx => hKZ hx
    refine ⟨(Z.toSubgroup.subgroupOf U.toSubgroup).map π, OpenSubgroup.toSubgroup_injective ?_⟩
    change (((Z.toSubgroup.subgroupOf U.toSubgroup).map π).comap π).map U.subtype = Z.toSubgroup
    rw [Subgroup.comap_map_eq_self h, Subgroup.map_subgroupOf_eq_of_le hZU]
  · apply OpenSubgroup.toSubgroup_injective
    change ((⊤ : Subgroup W).comap π).map U.subtype = U.toSubgroup
    rw [Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

/- Normality can be detected in a larger finite interval by the modular chain test. -/
set_option maxHeartbeats 800000 in
private theorem normal_of_rigid_quotient (φ : NumberFields ≃o NumberFields)
    {U K : OpenSubgroup AbsGal} (hKU : K ≤ U)
    {W : Type} [Group W] (hw : Rigid W)
    (π : U →* W) (hπ_surj : Surjective π)
    (hπ_ker : π.ker = K.toSubgroup.subgroupOf U.toSubgroup) :
    (openIso φ U).toSubgroup ≤ normalizer ((openIso φ K).toSubgroup : Set AbsGal) := by
  let F := openIso φ
  let V := F U
  let M := F K
  have hMV : M ≤ V := F.monotone hKU
  obtain ⟨C, hCM⟩ := open_normal_sub M.isOpen
  have hCV : C.toOpenSubgroup ≤ V := hCM.trans hMV
  let CV := C.toSubgroup.subgroupOf V.toSubgroup
  have : CV.Normal := Subgroup.normal_subgroupOf_of_le_normalizer
    (by rw [normalizer_eq_top_iff.mpr C.isNormal']; exact le_top)
  let P := V ⧸ CV
  have : Finite P := finite_quotient_of_open V C.toOpenSubgroup
  let q : V →* P := QuotientGroup.mk' CV
  obtain ⟨d, db, dt, _⟩ := quotient_segment hKU π hπ_surj hπ_ker
  obtain ⟨l, lb, lt, lmap⟩ := quotient_segment hCV q (QuotientGroup.mk'_surjective CV)
    (QuotientGroup.ker_mk' CV)
  obtain ⟨e, he⟩ := l.factor (d.post F)
    (by change l ⊥ ≤ F (d ⊥); rw [lb, db]; exact hCM)
    (by change F (d ⊤) ≤ l ⊤; rw [dt, lt])
  have ht : e ⊤ = ⊤ := by
    apply l.inj
    rw [he, lt]
    change F (d ⊤) = V
    rw [dt]
  have hb : l (e ⊥) = M := by
    rw [he]
    change F (d ⊥) = M
    rw [db]
  have hnorm : U.toSubgroup ≤ normalizer (K.toSubgroup : Set AbsGal) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer (show K.toSubgroup ≤ U.toSubgroup from hKU)).mp
      (hπ_ker ▸ MonoidHom.normal_ker π)
  let j := l.post F.symm
  have hj : j (e ⊥) = K := by
    change F.symm (l (e ⊥)) = K
    rw [hb]
    exact F.symm_apply_apply K
  have hjU (Y : Subgroup P) : j Y ≤ U := by
    change F.symm (l Y) ≤ U
    exact F.symm_apply_le.mpr ((l.mono le_top).trans_eq lt)
  have hmod : Modular ⊥ (e ⊥) := by
    have h := modular_of_le_normalizer hnorm
    constructor
    · intro X Z _ hXZ
      apply j.inj
      simp only [j.inf, j.sup, hj]
      exact OpenSubgroup.toSubgroup_injective
        (h.1 (j X).toSubgroup (j Z).toSubgroup (j.mono hXZ) (hjU Z))
    · intro Y Z _ hKZ
      apply j.inj
      simp only [j.inf, j.sup, hj]
      have hz : K ≤ j Z := hj ▸ j.mono hKZ
      exact OpenSubgroup.toSubgroup_injective
        (h.2 (j Y).toSubgroup (j Z).toSubgroup (hjU Y) (hjU Z) hz)
  have hn := normal_segment hw e ht hmod
  have heq : (e ⊥).comap q = M.toSubgroup.subgroupOf V.toSubgroup := by
    rw [← Subgroup.comap_map_eq_self_of_injective V.subtype_injective ((e ⊥).comap q),
      ← lmap, hb]
    rfl
  apply (Subgroup.normal_subgroupOf_iff_le_normalizer
    (show M.toSubgroup ≤ V.toSubgroup from hMV)).mp
  rw [← heq]
  exact Subgroup.Normal.comap hn q

private def projSingle {H : Type} [Group H] (k : Bool) : Wr.W Bool H →* Wr.W Unit H where
  toFun w := ⟨fun i _ => w.left i k, w.right⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem projSingle_surj {H : Type} [Group H] (k : Bool) :
    Surjective (projSingle (H := H) k) := by
  intro w
  refine ⟨⟨fun i _ => w.left i (), w.right⟩, ?_⟩
  apply RegularWreathProduct.ext
  · funext i u; cases u; rfl
  · rfl

private theorem projSingle_ker_sup {H : Type} [Group H] :
    (projSingle (H := H) false).ker ⊔ (projSingle (H := H) true).ker = Wr.B := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · intro w hw; exact congrArg RegularWreathProduct.right hw
    · intro w hw; exact congrArg RegularWreathProduct.right hw
  · intro w hw
    let w₁ : Wr.W Bool H := ⟨fun i k => if k then w.left i true else 1, 1⟩
    let w₂ : Wr.W Bool H := ⟨fun i k => if k then 1 else w.left i false, 1⟩
    have hw₁ : w₁ ∈ (projSingle (H := H) false).ker := by
      rw [MonoidHom.mem_ker]
      apply RegularWreathProduct.ext
      · funext i _; rfl
      · rfl
    have hw₂ : w₂ ∈ (projSingle (H := H) true).ker := by
      rw [MonoidHom.mem_ker]
      apply RegularWreathProduct.ext
      · funext i _; rfl
      · rfl
    have heq : w₁ * w₂ = w := by
      apply RegularWreathProduct.ext
      · funext i k
        cases k <;> simp [w₁, w₂, RegularWreathProduct.mul_left]
      · simpa [w₁, w₂] using hw.symm
    rw [← heq]
    exact mul_mem_sup hw₁ hw₂

/-- The kernels of the two projections generate the original kernel.
Both smaller kernels pass the modular chain test. -/
private theorem openIso_normal (φ : NumberFields ≃o NumberFields)
    {U N : OpenSubgroup AbsGal} (hNU : N ≤ U)
    (hnorm : U.toSubgroup ≤ normalizer (N.toSubgroup : Set AbsGal)) :
    (openIso φ U).toSubgroup ≤ normalizer ((openIso φ N).toSubgroup : Set AbsGal) := by
  let NU := N.toSubgroup.subgroupOf U.toSubgroup
  have : NU.Normal := Subgroup.normal_subgroupOf_of_le_normalizer hnorm
  let H := U ⧸ NU
  have : Finite H := finite_quotient_of_open U N
  let f : U →* H := QuotientGroup.mk' NU
  have hf_ker : f.ker.map U.subtype = N.toSubgroup := by
    rw [show f.ker = NU from QuotientGroup.ker_mk' NU]
    exact Subgroup.map_subgroupOf_eq_of_le (show N.toSubgroup ≤ U.toSubgroup from hNU)
  obtain ⟨π, hπ_surj, hπ_open, hπ_proj⟩ :=
    realize_double_wreath U f (QuotientGroup.mk'_surjective NU) (hf_ker.symm ▸ N.isOpen)
  let D (k : Bool) := (projSingle (H := H) k).ker
  let K (k : Bool) : OpenSubgroup AbsGal :=
    ⟨((D k).comap π).map U.subtype,
      Subgroup.isOpen_mono (Subgroup.map_mono (MonoidHom.ker_le_comap π (D k))) hπ_open⟩
  have hnorm_k (k : Bool) :
      (openIso φ U).toSubgroup ≤ normalizer ((openIso φ (K k)).toSubgroup : Set AbsGal) := by
    have hk : K k ≤ U := Subgroup.map_subtype_le ((D k).comap π)
    apply normal_of_rigid_quotient φ hk Wr.rigid ((projSingle k).comp π)
      ((projSingle_surj k).comp hπ_surj)
    exact (Subgroup.comap_map_eq_self_of_injective U.subtype_injective ((D k).comap π)).symm
  have hsup : K false ⊔ K true = N := by
    apply OpenSubgroup.toSubgroup_injective
    change ((D false).comap π).map U.subtype ⊔ ((D true).comap π).map U.subtype = N.toSubgroup
    rw [← Subgroup.map_sup, Subgroup.comap_sup_eq π _ _ hπ_surj,
      show D false ⊔ D true = Wr.B from projSingle_ker_sup, ← hf_ker]
    have heq : Wr.B.comap π = f.ker := by
      ext u
      change Wr.topMap (π u) = 1 ↔ f u = 1
      rw [hπ_proj]
    rw [heq]
  rw [← hsup, (openIso φ).map_sup, OpenSubgroup.toSubgroup_sup]
  exact (le_inf (hnorm_k false) (hnorm_k true)).trans
    (Subgroup.normalizer_inf_normalizer_le_normalizer_sup _ _)

private def opNorm (N : OpenSubgroup AbsGal) : OpenSubgroup AbsGal :=
  ⟨normalizer (N.toSubgroup : Set AbsGal), Subgroup.isOpen_mono le_normalizer N.isOpen⟩

private theorem openIso_normalizer (φ : NumberFields ≃o NumberFields)
    (N : OpenSubgroup AbsGal) :
    (openIso φ (opNorm N)).toSubgroup = normalizer ((openIso φ N).toSubgroup : Set AbsGal) := by
  have h (ψ : NumberFields ≃o NumberFields) (A : OpenSubgroup AbsGal) :
      openIso ψ (opNorm A) ≤ opNorm (openIso ψ A) :=
    openIso_normal ψ (U := opNorm A) (N := A) le_normalizer le_rfl
  change (openIso φ (opNorm N)).toSubgroup = (opNorm (openIso φ N)).toSubgroup
  apply congrArg OpenSubgroup.toSubgroup
  refine le_antisymm (h φ N) ((openIso φ).symm_apply_le.mp ?_)
  have back := h φ.symm (openIso φ N)
  rwa [← openIso_symm, OrderIso.symm_apply_apply] at back

end Main

end Matching327847

set_option maxHeartbeats 900000 in
theorem mo327847_sol_h1 : OMA.R_mo_327847_R2.H1 := by
  let : Algebra ℚ OMA.S_mo_327847.Qbar := AlgebraicClosure.instAlgebra ℚ
  let : IsGalois ℚ OMA.S_mo_327847.Qbar :=
    { to_isSeparable := inferInstance, to_normal := inferInstance }
  intro φ s
  let G := OMA.S_mo_327847.Qbar ≃ₐ[ℚ] OMA.S_mo_327847.Qbar
  let F := Matching327847.openIso φ
  let W : Subgroup G := ⨅ K ∈ s, K.val.fixingSubgroup
  have hW_open : IsOpen (W : Set G) := by
    have hcoe : (W : Set G) = ⋂ K ∈ s, (K.val.fixingSubgroup : Set G) := by
      ext g; simp [W]
    rw [hcoe]
    exact s.finite_toSet.isOpen_biInter fun K _ =>
      (InfiniteGalois.isOpen_iff_finite K.val).mpr K.property
  obtain ⟨N, hNW⟩ := Matching327847.open_normal_sub hW_open
  let H := G ⧸ (N : Subgroup G)
  have : (N : Subgroup G).FiniteIndex := N.toOpenSubgroup.finiteIndex_of_finite_quotient
  have : Finite H := (Subgroup.finiteIndex_iff_finite_quotient).mp inferInstance
  let q : G →* H := QuotientGroup.mk' (N : Subgroup G)
  have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective (N : Subgroup G)
  let topU : OpenSubgroup G := ⊤
  let fTop : topU →* H := q.comp topU.subtype
  have hfTop_surj : Function.Surjective fTop := fun h => by
    obtain ⟨g, rfl⟩ := hq_surj h
    exact ⟨⟨g, trivial⟩, rfl⟩
  have hfTop_ker : fTop.ker.map topU.subtype = (N : Subgroup G) := by
    ext g
    simp [fTop, topU, q]
    exact QuotientGroup.eq_one_iff (N := N.toSubgroup) g
  obtain ⟨πTop, hπTop_surj, hπTop_open, hπTop_proj⟩ :=
    Matching327847.realize_double_wreath topU fTop hfTop_surj (hfTop_ker.symm ▸ N.isOpen)
  let π : G →* Matching327847.Wr.W Bool H :=
    { toFun := fun g => πTop ⟨g, trivial⟩
      map_one' := map_one πTop
      map_mul' := fun g h => map_mul πTop ⟨g, trivial⟩ ⟨h, trivial⟩ }
  have hπ_surj : Function.Surjective π := fun w => by
    obtain ⟨⟨g, _⟩, hg⟩ := hπTop_surj w
    exact ⟨g, hg⟩
  have hπ_proj (g : G) : Matching327847.Wr.topMap (π g) = q g := hπTop_proj ⟨g, trivial⟩
  have hπ_ker_open : IsOpen (π.ker : Set G) := by
    have heq : π.ker = πTop.ker.map topU.subtype := by
      ext g
      simp [π, topU]
    rw [heq]
    exact hπTop_open
  let pull (D : Subgroup (Matching327847.Wr.W Bool H)) : OpenSubgroup G :=
    ⟨D.comap π, Subgroup.isOpen_mono (MonoidHom.ker_le_comap π D) hπ_ker_open⟩
  let e : Matching327847.Seg (Subgroup (Matching327847.Wr.W Bool H)) (Subgroup G) :=
    { f := fun D => (F (pull D) : Subgroup G)
      le := fun {A B} => by
        change (F (pull A) : Subgroup G) ≤ (F (pull B) : Subgroup G) ↔ A ≤ B
        rw [OpenSubgroup.toSubgroup_le, F.le_iff_le]
        exact Subgroup.comap_le_comap_of_surjective hπ_surj
      fill := fun {A _ Z} hAZ _ => by
        have hZopen : IsOpen (Z : Set G) := Subgroup.isOpen_mono hAZ (F (pull A)).isOpen
        let Zo : OpenSubgroup G := ⟨Z, hZopen⟩
        let Z' : OpenSubgroup G := F.symm Zo
        have hkerZ' : π.ker ≤ (Z' : Subgroup G) := by
          have h1 : pull A ≤ Z' := F.le_symm_apply.mpr hAZ
          exact (show π.ker ≤ (pull A : Subgroup G) from fun g hg => by
            change π g ∈ A; rw [MonoidHom.mem_ker.mp hg]; exact one_mem A).trans h1
        let D : Subgroup (Matching327847.Wr.W Bool H) := (Z' : Subgroup G).map π
        refine ⟨D, ?_⟩
        have hpullD : pull D = Z' := OpenSubgroup.toSubgroup_injective
          (Subgroup.comap_map_eq_self hkerZ')
        change (F (pull D) : Subgroup G) = Z
        rw [hpullD]
        exact congrArg OpenSubgroup.toSubgroup (F.apply_symm_apply Zo) }
  let n : Matching327847.Model (Matching327847.Wr.W Bool H) G :=
    { e := e
      top := by
        change (F (pull ⊤) : Subgroup G) = ⊤
        have htop : pull ⊤ = ⊤ := OpenSubgroup.toSubgroup_injective (Subgroup.comap_top π)
        rw [htop, Matching327847.openIso_top]
        rfl
      norm := fun D => by
        change (F (pull (Subgroup.normalizer (D : Set _))) : Subgroup G) =
          Subgroup.normalizer ((F (pull D) : Subgroup G) : Set G)
        have hcomap : pull (Subgroup.normalizer (D : Set _)) =
            ⟨Subgroup.normalizer ((pull D : Subgroup G) : Set G),
              Subgroup.isOpen_mono Subgroup.le_normalizer (pull D).isOpen⟩ :=
          OpenSubgroup.toSubgroup_injective (Subgroup.comap_normalizer_eq_of_surjective D hπ_surj)
        rw [hcomap]
        exact Matching327847.openIso_normalizer φ (pull D) }
  let a : G →* Equiv.Perm H :=
    { toFun := fun g => Equiv.mulLeft (q g)
      map_one' := by ext y; simp
      map_mul' := fun g₁ g₂ => by ext y; simp }
  let b : G →* Equiv.Perm H := Matching327847.Wr.b n false
  refine ⟨H, inferInstance, (1 : H), a, b, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨g, rfl⟩ := hq_surj y
    exact ⟨g, mul_one (q g)⟩
  · intro g h hgh
    have hqeq : q g = q h := by simpa [a] using hgh
    ext y
    simp [a, hqeq]
  · intro y
    exact Matching327847.Wr.b_trans n false y
  · intro u hu h y
    have hu_mul (z : H) : u z = z * u 1 := by
      obtain ⟨g, rfl⟩ := hq_surj z
      have := hu g 1
      simpa [a] using this
    rw [hu_mul (b h y), hu_mul y]
    exact (Matching327847.Wr.match_right n h y (u 1)).symm
  · intro K hK g h hgh
    have hNK : (N : Subgroup G) ≤ K.val.fixingSubgroup :=
      hNW.trans (iInf₂_le K hK)
    have hkerK : π.ker ≤ K.val.fixingSubgroup := by
      intro x hx
      apply hNK
      apply (QuotientGroup.eq_one_iff x).mp
      change q x = 1
      rw [← hπ_proj x, MonoidHom.mem_ker.mp hx, map_one]
    let D : Subgroup (Matching327847.Wr.W Bool H) := K.val.fixingSubgroup.map π
    have hD_comap : D.comap π = K.val.fixingSubgroup := Subgroup.comap_map_eq_self hkerK
    have hBD : Matching327847.Wr.B ≤ D := by
      rw [← Subgroup.comap_le_comap_of_surjective hπ_surj, hD_comap]
      intro x hx
      apply hNK
      apply (QuotientGroup.eq_one_iff x).mp
      change q x = 1
      rw [← hπ_proj x]
      exact hx
    have hright : (π g).right = Matching327847.Wr.b n false h 1 := by
      change Matching327847.Wr.topMap (π g) = b h 1
      rw [hπ_proj g]
      simpa [a] using hgh
    have htest := Matching327847.Wr.test n false hBD hright
    have hleft : π g ∈ D ↔ g ∈ K.val.fixingSubgroup := by
      rw [← hD_comap]; exact Iff.rfl
    have hneD : n.e D = (φ K).val.fixingSubgroup := by
      change (F (pull D) : Subgroup G) = (φ K).val.fixingSubgroup
      have hpullK : pull D = ⟨K.val.fixingSubgroup,
          (InfiniteGalois.isOpen_iff_finite K.val).mpr K.property⟩ :=
        OpenSubgroup.toSubgroup_injective hD_comap
      rw [hpullK]
      exact Matching327847.openIso_fixing φ K
    rw [← hleft, htest, hneD]
end
end OMAMerge_H1
end OMAWrap_H1

section OMAWrap_H2
namespace OMAMerge_H2
-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
/-!
A permutation commuting with all the right translations is uniquely
determined by the image of one point. For a transitive permutation
action regular modulo its kernel, construct those right translations
directly on the orbit, without choosing a model of the quotient.
-/

theorem mo327847_sol_h2 : OMA.R_mo_327847_R2.H2 := by
  classical
  intro P X _ _ x a ha hreg v hv g hg
  choose s hs using (show ∀ y, ∃ g, a g x = y from ha)
  apply Equiv.ext
  intro y
  obtain ⟨t, ht⟩ := ha y
  -- Right multiplication by t on the orbit commutes with every left action.
  let r : X → X := fun z => a (s z) y
  have hr (u : P) : r (a u x) = a u y := by
    dsimp [r]
    rw [hreg _ u (hs _)]
  have surj : Function.Surjective r := by
    intro z
    obtain ⟨k, hk⟩ := ha z
    refine ⟨a (k * t⁻¹) x, ?_⟩
    rw [hr, ← ht, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right, hk]
  let e := Equiv.ofBijective r (Finite.surjective_iff_bijective.mp surj)
  have comm (k : P) (z : X) : e (a k z) = a k (e z) := by
    change r (a k z) = a k (r z)
    obtain ⟨u, rfl⟩ := ha z
    rw [← Equiv.Perm.mul_apply, ← map_mul, hr, hr, map_mul, Equiv.Perm.mul_apply]
  have hx : e x = y := by simpa [e] using hr 1
  calc
    a g y = e (a g x) := by rw [comm, hx]
    _ = e (v x) := by rw [hg]
    _ = v y := by rw [hv e comm, hx]
end OMAMerge_H2
end OMAWrap_H2

section OMAWrap_H3
namespace OMAMerge_H3
/-!
# Rigidity of the absolute Galois group of the rationals

By @deetilya and @mjkang-estrella. The reduction is due to @mjkang-estrella.

We prove the automorphism case over ℚ of the Neukirch–Uchida theorem.

* `inD` recovers a place from cubic Kummer tests, rigid elements and weak
  approximation. The normalizer argument there promotes a subgroup
  preserving the place to the full pro-3 subgroup under consideration.
* `transport` applies this criterion to local pro-3 Sylow subgroups.
  The finite tame action has a two-generator bound, while `wild` excludes
  the corresponding bound at the residue prime. This recovers the
  rational prime at every place of residue characteristic at least 5.
* `bauer` compares finite Euler products using the simple pole of the
  Dedekind zeta function. The resulting splitting criterion shows that
  every continuous automorphism preserves every open normal subgroup.
* `identify` recovers an open subgroup as a normalizer using a quadratic
  extension chosen by approximation. Applying it twice gives innerness
  on each finite quotient. Compactness gives a single conjugating element.
-/
noncomputable section
namespace Rigidity
open Function Subgroup OMA.S_mo_327847 InfiniteGalois
open scoped Pointwise
local instance : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ
local instance : IsGalois ℚ Qbar :=
  { to_isSeparable := inferInstance, to_normal := inferInstance }
abbrev G := Qbar ≃ₐ[ℚ] Qbar
abbrev IF := IntermediateField ℚ Qbar

/-- The rigid elements construction. The character is extended by zero,
so the small set A already contains zero. -/
theorem rigid {K F : Type} [Field K] [Field F] (c : K →*₀ F)
    (cube : ∀ x ≠ 0, c x ^ 3 = 1) (neg : c (-1) = 1)
    (r : ∀ x, c x ≠ 1 → c (1+x) = 1 ∨ c (1+x) = c x) :
    ∃ O : ValuationSubring K, ∀ x : K, x ∈ O → x⁻¹ ∈ O → x ≠ 0 → c x = 1 := by
  let A := fun x => c x ≠ 1 ∧ c (1+x) = 1
  let B := fun x => c x = 1 ∧ ∀ y, A y → A (x*y)
  have cn (x : K) : c (-x) = c x := by rw [← neg_one_mul x, map_mul, neg, one_mul]
  have sq {x} (hx : c x ≠ 1) : c x * c x ≠ 1 := by
    intro h
    have h0 : x ≠ 0 := by rintro rfl; simp at h
    apply hx
    simpa [pow_succ, h] using cube x h0
  have alt {x} (hx : c x ≠ 1) (h : ¬A x) : A x⁻¹ := by
    have h0 : x ≠ 0 := by rintro rfl; exact h ⟨hx, by simp⟩
    refine ⟨by simpa, ?_⟩
    rw [show 1+x⁻¹ = (1+x)/x by field_simp; ring, map_div₀,
      (r x hx).resolve_left (fun e => h ⟨hx,e⟩), div_self ((map_ne_zero c).2 h0)]
  have disj {x} (hx : A x) (h0 : x ≠ 0) : ¬ A x⁻¹ := by
    intro h
    have he := h.2
    rw [show 1+x⁻¹ = (1+x)/x by field_simp; ring, map_div₀, hx.2, one_div, inv_eq_one] at he
    exact hx.1 he
  have an {x} (hx : A x) : A (-x) := by
    refine ⟨by rw [cn]; exact hx.1, ?_⟩
    rcases r (-x) (by rw [cn]; exact hx.1) with h|h
    · exact h
    rw [cn] at h
    have e : c (1 + -(x*x)) = c x := by
      rw [show 1 + -(x*x) = (1+x)*(1 + -x) by ring, map_mul, hx.2, h, one_mul]
    rcases r (-(x*x)) (by rw [cn,map_mul]; exact sq hx.1) with h'|h'
    · exact (hx.1 (e.symm.trans h')).elim
    rw [e,cn,map_mul] at h'
    by_cases h0 : x = 0
    · simp [h0]
    exact (hx.1 (mul_left_cancel₀ ((map_ne_zero c).2 h0)
      (h'.symm.trans (mul_one _).symm))).elim
  have sum {u v} (hu : c u = 1) (hv : c v ≠ 1) :
      c (u+v) = 1 ∨ c (u+v) = c v := by
    have un : u ≠ 0 := by rintro rfl; simp at hu
    have t := r (v/u) (by simpa [map_div₀,hu])
    rw [show u+v = u*(1+v/u) by field_simp, map_mul,hu,one_mul]
    simpa [map_div₀,hu] using t
  have am {x y} (hx : A x) (hy : A y) (h : c (x*y) ≠ 1) : A (x*y) := by
    refine ⟨h, ?_⟩
    by_cases h0 : x = 0
    · simp [h0]
    have he : c (-(x*(1 + -y))) = c x := by rw [cn,map_mul,(an hy).2,mul_one]
    have t := sum hx.2 (show c (-(x*(1 + -y))) ≠ 1 by rw [he]; exact hx.1)
    rw [show 1+x + -(x*(1 + -y)) = 1+x*y by ring, he] at t
    exact t.resolve_right fun e => hy.1 (mul_left_cancel₀ ((map_ne_zero c).2 h0)
      (show c x * c y = c x * 1 by rw [← map_mul,← (r _ h).resolve_left
        (fun a => hx.1 (e.symm.trans a)), e, mul_one]))
  have incompatible {x y z} (hz : A z) (h : c (x*y) = 1) (h' : c (x*z) = 1) :
      c (y*z) ≠ 1 := by
    intro e
    apply sq hz.1
    rw [← map_mul, ← one_mul (c _), ← h, ← map_mul,
      show x*y*(z*z) = x*z*(y*z) by ring, map_mul,h',e,one_mul,h]
  have mm {x y} (hx : A x) (hy : A y) : A (x*y) ∨ B (x*y) := by
    by_cases h : c (x*y) = 1
    · refine .inr ⟨h, fun z hz => ?_⟩
      have k : c (x*y*z) ≠ 1 := by rw [map_mul,h,one_mul]; exact hz.1
      by_cases l : c (x*z) = 1
      · rw [mul_assoc] at k ⊢
        exact am hx (am hy hz (incompatible hz h l)) k
      · rw [mul_right_comm] at k ⊢
        exact am (am hx hz l) hy k
    exact .inl (am hx hy h)

  have no {a b} (ha : A a) (hb : A b) (e : a*b = 1) : False := by
    have h0 : a ≠ 0 := left_ne_zero_of_mul_eq_one e
    exact disj ha h0 (by rwa [← inv_eq_of_mul_eq_one_right e] at hb)
  have invBad {x} (hx : c x = 1) (h : ¬B x) : ∃ y, y ≠ 0 ∧ A y ∧ A (x*y)⁻¹ := by
    have f : ¬∀ y, A y → A (x*y) := fun t => h ⟨hx,t⟩
    push Not at f
    obtain ⟨y,hy,t⟩ := f
    have yn : y ≠ 0 := by rintro rfl; rw [mul_zero] at t; exact t hy
    exact ⟨y,yn,hy,alt (by rw [map_mul,hx,one_mul]; exact hy.1) t⟩
  have invB {x} (hx : c x = 1) (h : ¬B x) : B x⁻¹ := by
    by_contra hh
    obtain ⟨y,yn,hy,hu⟩ := invBad hx h
    obtain ⟨z,zn,hz,hw⟩ := invBad (show c x⁻¹ = 1 by simp [hx]) hh
    have xn : x ≠ 0 := by rintro rfl; simp at hx
    by_cases e : c (y*z) = 1
    · have t : c ((x⁻¹*z)⁻¹*y) ≠ 1 := by
        rw [map_mul, map_inv₀, map_mul, map_inv₀,hx,inv_one,one_mul]
        intro f
        rw [mul_comm, ← div_eq_mul_inv,div_eq_one_iff_eq ((map_ne_zero c).2 zn)] at f
        apply sq hz.1
        rwa [map_mul, f] at e
      apply no (am hw hy t) (am hu hz ?_) (by field_simp)
      intro k
      apply t
      rw [← mul_one (c _),← k,← map_mul,show (x⁻¹*z)⁻¹*y*((x*y)⁻¹*z) = 1 by field_simp,
        map_one,k]
    · apply no (am hy hz e) (am hu hw ?_) (by field_simp)
      rw [← mul_inv,show x*y*(x⁻¹*z) = y*z by field_simp,map_inv₀]
      exact mt inv_eq_one.mp e
  have small {x y} (hx : A x) (hy : A y) (h : c (x*y) ≠ 1) : A ((1+x)*y) := by
    have e : c ((1+x)*y) = c y := by rw [map_mul,hx.2,one_mul]
    refine ⟨e ▸ hy.1, ?_⟩
    by_cases hn : y = 0
    · simp [hn]
    rcases r ((1+x)*y) (e ▸ hy.1) with k|k
    · exact k
    rw [e] at k
    have t := sum hy.2 h
    rw [show 1+y+x*y = 1+(1+x)*y by ring] at t
    exact t.resolve_right fun f => hx.1 (mul_right_cancel₀ ((map_ne_zero c).2 hn)
      (show c x * c y = 1 * c y by rw [← map_mul,← f,k,one_mul]))
  have oneA {x} (hx : A x) : B (1+x) := by
    refine ⟨hx.2, fun y hy => ?_⟩
    by_cases e : c (x*y) = 1
    · by_contra h
      have hn : (1+x)*y ≠ 0 := by intro e'; rw [e'] at h; exact h ⟨by simp, by simp⟩
      have hz := alt (by rw [map_mul,hx.2,one_mul]; exact hy.1) h
      have nh : c (x*((1+x)*y)⁻¹) ≠ 1 := by
        rw [map_mul,map_inv₀,map_mul,hx.2,one_mul]
        intro t
        rw [← div_eq_mul_inv,div_eq_one_iff_eq ((map_ne_zero c).2 (right_ne_zero_of_mul hn))] at t
        rw [map_mul, t] at e
        exact sq hy.1 e
      have k := small hx hz nh
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (left_ne_zero_of_mul hn), one_mul] at k
      exact disj hy (right_ne_zero_of_mul hn) k
    exact small hx hy e
  have invOneA {x} (hx : A x) : B (1+x)⁻¹ := by
    have hn : 1+x ≠ 0 := by have := hx.2; rintro h; simp [h] at this
    have e : 1 + -(x/(1+x)) = (1+x)⁻¹ := by field_simp; ring
    rw [← e]
    apply oneA
    refine ⟨?_, by rw [e,map_inv₀,hx.2,inv_one]⟩
    rw [cn,map_div₀,hx.2,div_one]
    exact hx.1

  let O := fun x => A x ∨ B x
  have oi (x : K) : O x ∨ O x⁻¹ := by
    by_cases h : O x
    · exact .inl h
    right
    by_cases e : c x = 1
    · exact .inr (invB e (fun t => h (.inr t)))
    exact .inl (alt e (fun t => h (.inl t)))
  have om {x y} (hx : O x) (hy : O y) : O (x*y) := by
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact mm hx hy
    · rw [mul_comm]; exact .inl (hy.2 _ hx)
    · exact .inl (hx.2 _ hy)
    · exact .inr ⟨by rw [map_mul,hx.1,hy.1,one_mul],fun z hz => by
        rw [mul_assoc]; exact hx.2 _ (hy.2 _ hz)⟩
  have oa {x} (hx : O x) : O (1+x) := by
    rcases hx with hx|hx
    · exact .inr (oneA hx)
    by_cases h : c (1+x) = 1
    · right
      refine ⟨h, fun y hy => ⟨by rw [map_mul,h,one_mul]; exact hy.1, ?_⟩⟩
      have hn : 1+y ≠ 0 := by intro e; have := hy.2; simp [e] at this
      have t := ((invOneA hy).2 _ (hx.2 _ hy)).2
      rw [show 1+(1+x)*y = (1+y)*(1+(1+y)⁻¹*(x*y)) by field_simp; ring,
        map_mul,hy.2,t,one_mul]
    left
    by_contra hh
    have k := hx.2 _ (alt h hh)
    have hn : 1+x ≠ 0 := by intro e; rw [e] at hh; exact hh ⟨by simp,by simp⟩
    apply k.1
    rw [show x*(1+x)⁻¹ = 1 + -(1+x)⁻¹ by field_simp; ring]
    exact (an (alt h hh)).2
  have oz : O 0 := .inl ⟨by simp,by simp⟩
  have os {x y} (hx : O x) (hy : O y) : O (x+y) := by
    by_cases e : x = 0
    · simpa [e]
    by_cases f : y = 0
    · simpa [f]
    rcases oi (x⁻¹*y) with t|t
    · simpa [mul_add, ← mul_assoc, e] using om hx (oa t)
    · rw [mul_inv,inv_inv,mul_comm] at t
      simpa [mul_add, ← mul_assoc, f,add_comm] using om hy (oa t)
  let V : ValuationSubring K :=
    { carrier := {x | O x}
      zero_mem' := oz
      one_mem' := Or.inr ⟨map_one c,fun y hy => by rwa [one_mul]⟩
      add_mem' := os
      neg_mem' := fun {x} hx => by
        rw [← neg_one_mul]
        exact om (Or.inr ⟨neg,fun y hy => by rw [neg_one_mul]; exact an hy⟩) hx
      mul_mem' := om
      mem_or_inv_mem' := oi }
  refine ⟨V,fun x hx hy hn => ?_⟩
  rcases (show O x from hx) with a|b
  · rcases (show O x⁻¹ from hy) with a'|b'
    · exact (disj a hn a').elim
    · simpa using b'.1
  exact b.1

section Kummer

abbrev fix (S : Subgroup G) := IntermediateField.fixedField S
variable {S : Subgroup G} {x y z : Qbar}

theorem fixed : x ∈ fix S ↔ ∀ g ∈ S, g x = x :=
  IntermediateField.mem_fixedField_iff _ _

def ch (g : G) : Qbar →*₀ Qbar where
  toFun x := g x / x
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by rw [map_mul, div_mul_div_comm]

theorem ch_apply (g : G) (x : Qbar) : g x = ch g x * x := by
  by_cases h : x = 0
  · simp [h]
  exact (div_mul_cancel₀ (g x) h).symm

theorem ch_fix {g : G} (hx : x ≠ 0) : ch g x = 1 ↔ g x = x :=
  div_eq_one_iff_eq hx

theorem ch_cube {g : G} (hg : g ∈ S) (hx : x^3 ∈ fix S) (hn : x ≠ 0) :
    ch g x ^ 3 = 1 := by
  rw [← map_pow]
  exact (ch_fix (pow_ne_zero _ hn)).2 (fixed.mp hx _ hg)

theorem tri {a b : Qbar} (ha : a^3 = 1) (hna : a ≠ 1) (hb : b^3 = 1) :
    b = 1 ∨ b = a ∨ b = a⁻¹ := by
  have an : a ≠ 0 := by intro h; simp [h] at ha
  have e : a^2 + a + 1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hna)
    linear_combination ha
  have t : (b-1)*(b-a)*(b-a^2) = 0 := by
    linear_combination hb + (b-1) * ha - b*(b-1)*e
  have f : a^2 = a⁻¹ := by
    apply mul_left_cancel₀ an
    rw [mul_inv_cancel₀ an,← pow_succ',ha]
  simpa [f,mul_eq_zero,sub_eq_zero, or_assoc] using t

/-- Cubes fix a point only if commutators do. -/
def cubeTest (S : Subgroup G) :=
  ∀ x : Qbar, (∀ g ∈ S, g (g (g x)) = x) →
    ∀ s ∈ S, ∀ t ∈ S, s (t x) = t (s x)

def mu (S : Subgroup G) := ∀ a : Qbar, a^3 = 1 → a ∈ fix S

theorem ch_mul {g h : G} (m : mu S) (hg : g ∈ S) (hh : h ∈ S)
    (hx : x^3 ∈ fix S) (hn : x ≠ 0) :
    ch (g*h) x = ch g x * ch h x := by
  change g (h x) / x = _
  rw [ch_apply h x,map_mul,fixed.mp (m _ (ch_cube hh hx hn)) g hg, ch_apply g x,
    ← mul_assoc,mul_div_cancel_right₀ _ hn,mul_comm]

theorem ch_inv {g : G} (m : mu S) (hg : g ∈ S) (hx : x^3 ∈ fix S) (hn : x ≠ 0) :
    ch g⁻¹ x = (ch g x)⁻¹ := by
  apply mul_right_cancel₀ ((map_ne_zero _).2 hn : ch g x ≠ 0)
  rw [← ch_mul m (S.inv_mem hg) hg hx hn,inv_mul_cancel,
    inv_mul_cancel₀ ((map_ne_zero _).2 hn)]
  exact (ch_fix hn).2 rfl

theorem ch_same {g : G} (m : mu S) (hg : g ∈ S) (hn : x ≠ 0)
    (h : y^3 = x^3) : ch g y = ch g x := by
  have e : (y/x)^3 = 1 := by rw [div_pow,h,div_self (pow_ne_zero _ hn)]
  have f := (ch_fix (show y/x ≠ 0 by intro t; simp [t] at e)).2 (fixed.mp (m _ e) g hg)
  rwa [map_div₀, div_eq_one_iff_eq ((map_ne_zero _).2 hn)] at f

theorem ch_triple {g : G} (m : mu S) (hg : g ∈ S) (hx : g (x^3) = x^3) :
    g (g (g x)) = x := by
  by_cases hn : x = 0
  · simp [hn]
  have e : ch g x ^ 3 = 1 := by rw [← map_pow]; exact (ch_fix (pow_ne_zero _ hn)).2 hx
  have f := fixed.mp (m _ e) g hg
  rw [ch_apply g x, map_mul,f, map_mul,f,ch_apply g x,map_mul,f,ch_apply g x]
  linear_combination x * e

/-- An arbitrary lift acts on the third radical up to a cube root of unity. -/
theorem normLift (m : mu S) (u : Qbar) (hu : u^3 = 1) (hn : u ≠ 1)
    (hx : x^3 ∈ fix S) (hy : y^3 = 1+x^3) (yn : y ≠ 0)
    (hz : z^3 = (1+u*x)*(1+u^2*x)^2) {g : G} (hg : g ∈ S) (e : ch g x = u) :
    ∃ d : Qbar, d^3 = 1 ∧ g z = d*z*(1+x)/y ∧ g (g (g z)) = z := by
  have f := fixed.mp (m _ hu) g hg
  have gx : g x = u*x := (ch_apply g x).trans (by rw [e])
  have g2 : g (g x) = u^2*x := by rw [gx,map_mul,f,gx,pow_two,mul_assoc]
  have h : u^2 + u + 1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    linear_combination hu
  have n : (1+x)*(1+u*x)*(1+u^2*x) = y^3 := by
    linear_combination (1+x)*x^2*hu + (1+x)*x*h - hy
  have zn : z ≠ 0 := by
    intro a
    rw [a,zero_pow (by decide),eq_comm,mul_eq_zero,sq_eq_zero_iff] at hz
    apply pow_ne_zero 3 yn
    rw [← n]
    rcases hz with h'|h' <;> simp [h']
  have eq : (g z * y)^3 = (z*(1+x))^3 := by
    rw [mul_pow,← map_pow,hz,map_mul,map_add,map_one,map_mul,f,gx,map_pow,map_add,
      map_one,map_mul,map_pow,f,gx,show u^2*(u*x) = x by rw [← mul_assoc,← pow_succ,hu,one_mul],
      mul_pow,hz,← n]
    ring
  have t : z*(1+x) ≠ 0 := by
    intro a
    rw [a,zero_pow (by decide)] at eq
    exact pow_ne_zero _ (mul_ne_zero ((map_ne_zero g).2 zn) yn) eq
  let d := g z * y / (z*(1+x))
  have d3 : d^3 = 1 := by unfold d; rw [div_pow,eq,div_self (pow_ne_zero _ t)]
  have gd := fixed.mp (m _ d3) g hg
  have ez : g z = d*z*(1+x)/y := by
    rw [eq_div_iff yn,mul_assoc]
    exact (div_mul_cancel₀ _ t).symm
  refine ⟨d,d3,ez,?_⟩
  have cy := ch_cube hg (show y^3 ∈ fix S by rw [hy]; exact add_mem (one_mem _) hx) yn
  have gc := fixed.mp (m _ cy) g hg
  have ny : g (g y) * g y * y = y^3 := by
    rw [ch_apply g y,map_mul,gc,ch_apply g y]
    linear_combination y^3*cy
  rw [ez,map_div₀,map_mul,map_mul,gd,map_add,map_one,map_div₀,map_mul,map_mul,gd,
    map_add,map_one,ez,map_div₀,map_mul,map_mul,gd,map_add,map_one,ez,g2,gx]
  calc
    _ = z*d^3*((1+x)*(1+u*x)*(1+u^2*x))/(g (g y)*g y*y) := by ring
    _ = _ := by rw [d3,n,ny,mul_one,mul_div_cancel_right₀ _ (pow_ne_zero _ yn)]

theorem dependence (m : mu S) (test : cubeTest S) (hx : x^3 ∈ fix S)
    (hy : y^3 = 1+x^3) {s : G} (hs : s ∈ S) (sx : s x ≠ x)
    {t : G} (ht : t ∈ S) (tx : t x = x) : t y = y := by
  have xn : x ≠ 0 := by intro h; simp [h] at sx
  by_cases yn : y = 0
  · simp [yn]
  let u := ch s x
  have hu : u^3 = 1 := ch_cube hs hx xn
  have un : u ≠ 1 := mt (ch_fix xn).mp sx
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((1+u*x)*(1+u^2*x)^2) (show 0 < 3 by decide)
  have hz3 (g : G) (hg : g ∈ S) : g (g (g z)) = z := by
    rcases tri hu un (ch_cube hg hx xn) with e|e|e
    · apply ch_triple m hg
      simp only [hz,map_mul,map_pow,map_add,map_one,fixed.mp (m _ hu) g hg,(ch_fix xn).mp e]
    · exact (normLift m u hu un hx hy yn hz hg e).choose_spec.2.2
    · have e' : ch g⁻¹ x = u := by rw [ch_inv m hg hx xn,e,inv_inv]
      have k := (normLift m u hu un hx hy yn hz (S.inv_mem hg) e').choose_spec.2.2
      have q := congrArg (fun a => g (g (g a))) k
      simpa using q.symm
  obtain ⟨d,hd,ez,_⟩ := normLift m u hu un hx hy yn hz hs rfl
  have tg : t (z^3) = z^3 := by simp only [hz,map_mul,map_pow,map_add,map_one,
    fixed.mp (m _ hu) t ht,tx]
  have zn : z ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide),eq_comm,mul_eq_zero,sq_eq_zero_iff] at hz
    have p : ∀ a : Qbar, a^3 = 1 → 1+a*x = 0 → False := by
      intro a ha he
      apply pow_ne_zero 3 yn
      rw [hy,show x^3 = (a*x)^3 by rw [mul_pow,ha,one_mul],show a*x = -1 by linear_combination he]
      norm_num
    exact hz.elim (p u hu) (p (u^2) (by rw [← pow_mul,mul_comm,pow_mul,hu,one_pow]))
  have ct : (ch t z)^3 = 1 := by rw [← map_pow]; exact (ch_fix (pow_ne_zero _ zn)).2 tg
  have k := test z hz3 s hs t ht
  rw [ch_apply t z,map_mul,fixed.mp (m _ ct) s hs,ez,map_div₀,map_mul,map_mul,
    fixed.mp (m _ hd) t ht,ch_apply t z,map_add,map_one,tx] at k
  have h1 : 1+x ≠ 0 := by
    intro e
    rw [e,mul_zero,zero_div] at ez
    exact (map_ne_zero s).2 zn ez
  have dn : d ≠ 0 := by intro e; simp [e] at hd
  have cn : ch t z ≠ 0 := (map_ne_zero _).2 zn
  have ty := (map_ne_zero t).2 yn
  field_simp at k
  exact k


def Bad (S : Subgroup G) (x : Qbar) :=
  x^3 ∈ fix S ∧ x ∉ fix S ∧ ∃ y : Qbar, y^3 = 1+x^3 ∧ x*y ∈ fix S

theorem badOf (m : mu S) (test : cubeTest S) (hx : x^3 ∈ fix S)
    (hy : y^3 = 1+x^3) (xn : x ≠ 0) (yn : y ≠ 0)
    {s : G} (hs : s ∈ S) (sx : ch s x ≠ 1) (sy : ch s y ≠ 1)
    (sxy : ch s y ≠ ch s x) : Bad S x := by
  have h := mt (ch_fix xn).mpr sx
  have hy' : y^3 ∈ fix S := by rw [hy]; exact add_mem (one_mem _) hx
  have ht : ch s y = (ch s x)⁻¹ :=
    ((tri (ch_cube hs hx xn) sx (ch_cube hs hy' yn)).resolve_left sy).resolve_left sxy
  have t : s (x*y) = x*y := by
    apply (ch_fix (mul_ne_zero xn yn)).mp
    rw [map_mul,ht,mul_inv_cancel₀ ((map_ne_zero _).2 xn)]
  refine ⟨hx,fun k => h (fixed.mp k s hs),y,hy,fixed.mpr fun g hg => ?_⟩
  have aux (u : G) (hu : u ∈ S) (e : ch u x = 1) : u (x*y) = x*y := by
    have a := (ch_fix xn).mp e
    rw [map_mul,a,dependence m test hx hy hs h hu a]
  rcases tri (ch_cube hs hx xn) sx (ch_cube hg hx xn) with e|e|e
  · exact aux g hg e
  · have k := aux (g*s⁻¹) (S.mul_mem hg (S.inv_mem hs)) (by
      rw [ch_mul m hg (S.inv_mem hs) hx xn,ch_inv m hs hx xn,e,
        mul_inv_cancel₀ ((map_ne_zero _).2 xn)])
    have a : s⁻¹ (x*y) = x*y := by apply s.injective; simpa using t.symm
    change g (s⁻¹ (x*y)) = _ at k
    rwa [a] at k
  · have k := aux (g*s) (S.mul_mem hg hs) (by
      rw [ch_mul m hg hs hx xn,e,inv_mul_cancel₀ ((map_ne_zero _).2 xn)])
    change g (s (x*y)) = _ at k
    rwa [t] at k

theorem badLine (m : mu S) (test : cubeTest S) (a : Bad S x) (b : Bad S y)
    {s : G} (hs : s ∈ S) (sx : s x = x) : s y = y := by
  by_contra sy
  obtain ⟨hx,nx,u,hu,xu⟩ := a
  obtain ⟨hy,ny,v,hv,yv⟩ := b
  have xn : x ≠ 0 := fun e => nx (e ▸ zero_mem _)
  have yn : y ≠ 0 := fun e => ny (e ▸ zero_mem _)
  have un : u ≠ 0 := by
    intro e
    apply nx
    have k : x^3 = (-1:Qbar)^3 := by rw [e] at hu; linear_combination -hu
    have l := m (-x) (by rw [neg_pow,k]; norm_num)
    simpa using neg_mem l
  have vn : v ≠ 0 := by
    intro e
    apply ny
    have k : y^3 = (-1:Qbar)^3 := by rw [e] at hv; linear_combination -hv
    have l := m (-y) (by rw [neg_pow,k]; norm_num)
    simpa using neg_mem l
  have huv : u^3 ∈ fix S := by rw [hu]; exact add_mem (one_mem _) hx
  have hvv : v^3 ∈ fix S := by rw [hv]; exact add_mem (one_mem _) hy
  rw [fixed] at nx
  push Not at nx
  obtain ⟨t,ht,tx⟩ := nx
  have ex : ch s x = 1 := (ch_fix xn).mpr sx
  have ey : ch s y ≠ 1 := mt (ch_fix yn).mp sy
  have et : ch t x ≠ 1 := mt (ch_fix xn).mp tx
  have matchC : ∃ g ∈ S, ch g x = ch g y ∧ ch g x ≠ 1 := by
    have a := ch_cube ht hy yn
    have d := ch_cube ht hx xn
    have n := (map_ne_zero (ch t)).2 yn
    rcases tri (ch_cube hs hy yn) ey
      (show (ch t x / ch t y)^3 = 1 by rw [div_pow,d,a,div_one]) with f|f|f
    · exact ⟨t,ht,(div_eq_one_iff_eq n).mp f,et⟩
    · refine ⟨s*t,S.mul_mem hs ht,?_⟩
      rw [ch_mul m hs ht hx xn,ch_mul m hs ht hy yn,ex,one_mul]
      exact ⟨(div_eq_iff n).mp f,et⟩
    · refine ⟨s⁻¹*t,S.mul_mem (S.inv_mem hs) ht,?_⟩
      rw [ch_mul m (S.inv_mem hs) ht hx xn,ch_mul m (S.inv_mem hs) ht hy yn,
        ch_inv m hs hx xn,ch_inv m hs hy yn,ex,inv_one,one_mul]
      exact ⟨(div_eq_iff n).mp f,et⟩
  obtain ⟨g,hg,e,ne⟩ := matchC
  have chpair {w z} (hw : w ≠ 0) (hz : z ≠ 0) (h : w*z ∈ fix S) (r : G) (hr : r ∈ S) :
      ch r z = (ch r w)⁻¹ := by
    have f := (ch_fix (mul_ne_zero hw hz)).2 (fixed.mp h r hr)
    rw [map_mul] at f
    exact (inv_eq_of_mul_eq_one_right f).symm
  have su := chpair xn un xu s hs
  have sv := chpair yn vn yv s hs
  have gu := chpair xn un xu g hg
  have gv := chpair yn vn yv g hg
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (1+(x*v)^3) (show 0 < 3 by decide)
  have gz : g z = z := by
    refine dependence m test (by rw [mul_pow]; exact mul_mem hx hvv) hz hs ?_ hg ?_
    · rw [ne_eq,← ch_fix (mul_ne_zero xn vn),map_mul,ex,sv,one_mul]
      exact mt inv_eq_one.mp ey
    rw [← ch_fix (mul_ne_zero xn vn),map_mul,e,gv,mul_inv_cancel₀ ((map_ne_zero _).2 yn)]
  have e' : (z/u)^3 = 1+(x*y/u)^3 := by
    rw [div_pow,div_pow,hz,mul_pow,mul_pow,hv,hu]
    have nu : 1+x^3 ≠ 0 := hu ▸ pow_ne_zero _ un
    field_simp
    ring
  have gz' : g (z/u) = z/u := by
    have n := div_ne_zero (mul_ne_zero xn yn) un
    refine dependence m test (by rw [div_pow,mul_pow]; exact div_mem (mul_mem hx hy) huv)
      e' hs ?_ hg ?_
    · rw [ne_eq,← ch_fix n,map_div₀,map_mul,su,ex,inv_one,one_mul,div_one]
      exact ey
    rw [← ch_fix n,map_div₀,map_mul,gu,← e,div_eq_one_iff_eq (inv_ne_zero ((map_ne_zero _).2 xn))]
    apply mul_right_cancel₀ ((map_ne_zero _).2 xn : ch g x ≠ 0)
    rw [inv_mul_cancel₀ ((map_ne_zero _).2 xn), ← pow_two, ← pow_succ]
    exact ch_cube hg hx xn
  have zn : z ≠ 0 := by
    intro l
    have j : (x*v)^3 = (-1:Qbar)^3 := by rw [l] at hz; linear_combination -hz
    have h := m (-(x*v)) (by rw [neg_pow,j]; norm_num)
    have h' : x*v ∈ fix S := by simpa using neg_mem h
    have t' := (ch_fix (mul_ne_zero xn vn)).2 (fixed.mp h' s hs)
    rw [map_mul,ex,one_mul,sv,inv_eq_one] at t'
    exact ey t'
  rw [← ch_fix (div_ne_zero zn un),map_div₀,gu,(ch_fix zn).mpr gz,one_div,inv_inv] at gz'
  exact ne gz'


def two (S : Subgroup G) :=
  ∀ x : Qbar, x^3 ∈ fix S → ∃ s ∈ S, s x = x ∧ ∃ y : Qbar, y^3 ∈ fix S ∧ s y ≠ y

def rad (x : Qbar) : Qbar := (IsAlgClosed.exists_pow_nat_eq x (show 0 < 3 by decide)).choose
theorem rad_pow (x : Qbar) : rad x ^ 3 = x :=
  (IsAlgClosed.exists_pow_nat_eq x (show 0 < 3 by decide)).choose_spec

theorem valuationOf (m : mu S) (test : cubeTest S) (h : two S) :
    ∃ V : ValuationSubring (fix S), ∃ a : fix S, a ≠ 0 ∧
      ∀ b : fix S, a/b^3 ∈ V → (a/b^3)⁻¹ ∈ V → b = 0 := by
  obtain ⟨x,hx,h'⟩ : ∃ x, x^3 ∈ fix S ∧ (∀ y, Bad S y → Bad S x) := by
    by_cases e : ∃ x, Bad S x
    · exact ⟨e.choose,e.choose_spec.1,fun _ _ => e.choose_spec⟩
    exact ⟨1,by simp,fun y hy => (e ⟨y,hy⟩).elim⟩
  obtain ⟨s,hs,sx,y,hy,sy⟩ := h x hx
  have yn : y ≠ 0 := by intro a; simp [a] at sy
  let c : fix S →*₀ Qbar :=
    { toFun a := ch s (rad a)
      map_zero' := by
        have e : rad 0 = 0 := by simpa using rad_pow 0
        change ch s (rad 0) = 0
        rw [e,map_zero]
      map_one' := by
        change ch s (rad 1) = 1
        rw [ch_same m hs one_ne_zero (by rw [rad_pow,one_pow]),map_one]
      map_mul' a b := by
        change ch s (rad ((a:Qbar)*b)) = ch s (rad a) * ch s (rad b)
        rw [← map_mul]
        have e : rad ((a:Qbar)*b)^3 = (rad a*rad b)^3 := by rw [mul_pow,rad_pow,rad_pow,rad_pow]
        by_cases k : rad a*rad b = 0
        · rw [k] at e ⊢
          simpa using congrArg (ch s) (show rad ((a:Qbar)*b) = 0 by simpa using e)
        exact ch_same m hs k e }
  have cn (u : fix S) (un : u ≠ 0) : rad (u : Qbar) ≠ 0 := by
    intro e
    apply un
    apply Subtype.ext
    change (u:Qbar) = 0
    rw [← rad_pow u,e,zero_pow (by decide)]
  have cube (u : fix S) (un : u ≠ 0) : c u^3 = 1 :=
    ch_cube hs (by rw [rad_pow]; exact u.property) (cn _ un)
  have neg : c (-1) = 1 := by
    change ch s (rad (-1)) = 1
    rw [ch_same m hs (neg_ne_zero.mpr one_ne_zero) (by rw [rad_pow]; norm_num)]
    exact (ch_fix (neg_ne_zero.mpr one_ne_zero)).mpr (by simp)
  have r (u : fix S) (e : c u ≠ 1) : c (1+u) = 1 ∨ c (1+u) = c u := by
    by_cases un : u = 0
    · simp [un]
    have k : 1+u ≠ 0 := by intro l; apply e; rw [show u = -1 by linear_combination l,neg]
    by_contra! f
    have bad := badOf m test (show rad (u:Qbar)^3 ∈ fix S by rw [rad_pow]; exact u.property)
      (show rad ((1+u:fix S):Qbar)^3 = 1 + rad (u:Qbar)^3 by rw [rad_pow,rad_pow]; rfl)
      (cn _ un) (cn _ k) hs e f.1 f.2
    exact e ((ch_fix (cn _ un)).mpr (badLine m test (h' _ bad) bad hs sx))
  obtain ⟨V,hV⟩ := rigid c cube neg r
  let a : fix S := ⟨_,hy⟩
  have an : a ≠ 0 := fun e => pow_ne_zero 3 yn (congrArg Subtype.val e)
  refine ⟨V,a,an,fun b hb ht => ?_⟩
  by_contra bn
  have k := hV _ hb ht (div_ne_zero an (pow_ne_zero 3 bn))
  rw [map_div₀,map_pow,cube b bn,div_one] at k
  change ch s (rad (y^3)) = 1 at k
  rw [ch_same m hs yn (rad_pow _),ch_fix yn] at k
  exact sy k

end Kummer

/-! ## Rank one over the rational numbers -/

open scoped NNReal
section Rank
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation Qbar Γ)
  {p : ℕ}

theorem vn (k : ℕ) : v k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (v.map_add ..).trans (max_le ih (map_one v).le)

theorem vz (k : ℤ) : v k = v k.natAbs := by
  cases k <;> simp
  rw [← neg_add,add_comm,v.map_neg]

theorem vunit (hp : p.Prime) (vp : v p < 1) {n : ℕ} (h : ¬p ∣ n) : v n = 1 := by
  refine (vn v n).eq_or_lt.resolve_right fun t => ?_
  obtain ⟨a,b,e⟩ := (hp.coprime_iff_not_dvd.mpr h).isCoprime
  have k := congrArg (Int.cast : ℤ → Qbar) e
  push_cast at k
  have f := v.map_add (a*p) (b*n)
  rw [k,map_one,map_mul,map_mul,vz v a,vz v b] at f
  exact (not_lt_of_ge f) (max_lt ((mul_le_of_le_one_left' (vn v _)).trans_lt vp)
    ((mul_le_of_le_one_left' (vn v _)).trans_lt t))

theorem vr (hp : p.Prime) (vp : v p < 1) (r : ℚ) (hr : r ≠ 0) :
    ∃ z : ℤ, v (r : Qbar) = v p ^ z := by
  have aux (k : ℕ) (hk : k ≠ 0) : ∃ n : ℕ, v k = v p ^ n := by
    obtain ⟨n,a,ha,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk p hp.ne_one
    exact ⟨n,by rw [Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,vunit v hp vp ha,mul_one]⟩
  obtain ⟨a,ha⟩ := aux r.num.natAbs (by simp [hr])
  obtain ⟨b,hb⟩ := aux r.den r.den_ne_zero
  have h : v p ≠ 0 := (map_ne_zero v).mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  exact ⟨(a:ℤ)-b,by rw [Rat.cast_def,map_div₀,vz,ha,hb,zpow_sub₀ h,zpow_natCast,zpow_natCast]⟩

theorem vrel {x : Qbar} (hx : x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ r : ℚ, r ≠ 0 ∧ v x ^ n = v (r : Qbar) := by
  let P := minpoly ℚ x
  let f := fun i => (P.coeff i : Qbar) * x ^ i
  let s := Finset.range (P.natDegree + 1)
  have e : ∑ i ∈ s, f i = 0 := by
    simpa [Polynomial.aeval_eq_sum_range,Algebra.smul_def, f, s, P] using minpoly.aeval ℚ x
  have h : P.natDegree ∈ s := Finset.mem_range.mpr (by omega)
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image s (fun i => v (f i)) ⟨_,h⟩
  have nz : v (f j) ≠ 0 := by
    have l := hmax _ h
    have hP : P.coeff P.natDegree = 1 := (minpoly.monic (Algebra.IsIntegral.isIntegral x)).leadingCoeff
    have n : f P.natDegree ≠ 0 := by simp [f,hP,hx]
    exact ((show 0 < v (f _) from lt_of_le_of_ne zero_le ((map_ne_zero v).mpr n).symm).trans_le l).ne'
  have k : ∃ i, i ≠ j ∧ v (f i) = v (f j) := by
    by_contra! l
    apply nz
    rw [← v.map_sum_eq_of_lt (f := f) hj, e,map_zero]
    intro i hi
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hi
    exact lt_of_le_of_ne (hmax i a) (l i (by simpa using b))
  obtain ⟨i,ij,eq⟩ := k
  obtain ⟨i,j,ij,eq,nz⟩ : ∃ i j, i < j ∧ v (f i) = v (f j) ∧ v (f j) ≠ 0 :=
    ij.lt_or_gt.elim (fun a => ⟨_,_,a,eq,nz⟩) (fun a => ⟨_,_,a,eq.symm,eq.symm ▸ nz⟩)
  have fc (l : ℕ) (hl : v (f l) ≠ 0) : P.coeff l ≠ 0 := by
    intro e'; simp [f,e'] at hl
  have cj := fc j nz
  have ci := fc i (eq.symm ▸ nz)
  refine ⟨j-i,by omega,P.coeff i / P.coeff j,div_ne_zero ci cj,?_⟩
  simp only [f,map_mul,map_pow] at eq
  rw [Rat.cast_div,map_div₀,eq_div_iff ((map_ne_zero v).2 (Rat.cast_ne_zero.mpr cj))]
  apply mul_right_cancel₀ (pow_ne_zero i ((map_ne_zero v).2 hx))
  rw [eq,mul_comm _ (v (P.coeff j)),mul_assoc,← pow_add,Nat.sub_add_cancel ij.le]

theorem vpower (hp : p.Prime) (vp : v p < 1) {x : Qbar} (hx : x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ z : ℤ, v x ^ n = v p ^ z := by
  obtain ⟨n,hn,r,hr,e⟩ := vrel v hx
  obtain ⟨z,f⟩ := vr v hp vp r hr
  exact ⟨n,hn,z,e.trans f⟩


theorem residuePrime (h : v.IsNontrivial) : ∃ p : ℕ, p.Prime ∧ v p < 1 := by
  by_contra! t
  have hn (n : ℕ) : n ≠ 0 → v n = 1 := by
    induction n using Nat.recOnMul with
    | zero => simp
    | one => simp
    | prime p hp => exact fun _ => le_antisymm (vn v p) (t p hp)
    | mul a b ha hb =>
      intro e
      rw [Nat.cast_mul,map_mul,ha (left_ne_zero_of_mul e),hb (right_ne_zero_of_mul e),one_mul]
  obtain ⟨x,xn,hx⟩ := h.exists_val_nontrivial
  obtain ⟨n,pos,r,hr,e⟩ := vrel v ((map_ne_zero v).mp xn)
  rw [Rat.cast_def,map_div₀,vz,hn _ (by simp [hr]),hn _ r.den_ne_zero,div_one] at e
  exact hx ((pow_left_inj₀ zero_le zero_le pos.ne').mp (e.trans (one_pow n).symm))

theorem vArch (hp : p.Prime) (vp : v p < 1) (x y : Qbar) (hy : 1 < v y) :
    ∃ n : ℕ, v x ≤ v y ^ n := by
  by_cases hx : v x ≤ 1
  · exact ⟨0,by simpa⟩
  replace hx := lt_of_not_ge hx
  have h : 0 < v p := lt_of_le_of_ne zero_le ((map_ne_zero v).2 (Nat.cast_ne_zero.mpr hp.ne_zero)).symm
  have aux (a : Qbar) (ha : 1 < v a) :
      ∃ n : ℕ, 0 < n ∧ ∃ z : ℤ, z < 0 ∧ v a ^ n = v p ^ z := by
    obtain ⟨n,k,z,e⟩ := vpower v hp vp (show a ≠ 0 by intro e; simp [e] at ha)
    refine ⟨n,k,z,?_,e⟩
    by_contra! bad
    have f := (zpow_right_strictAnti₀ h vp).antitone bad
    rw [zpow_zero,← e] at f
    exact (one_lt_pow₀ ha k.ne').not_ge f
  obtain ⟨a,ha,i,hi,ex⟩ := aux x hx
  obtain ⟨b,_,j,hj,ey⟩ := aux y hy
  refine ⟨b*i.natAbs, (le_self_pow₀ hx.le ha.ne').trans ?_⟩
  rw [ex,pow_mul,ey,← zpow_natCast,← zpow_mul]
  apply (zpow_right_strictAnti₀ h vp).antitone
  calc
    _ ≤ -1 * (i.natAbs : ℤ) := mul_le_mul_of_nonneg_right (by omega) (by omega)
    _ ≤ _ := by omega

abbrev Val := Valuation Qbar ℝ≥0

theorem toRealVal (hp : p.Prime) (vp : v p < 1) :
    ∃ w : Val, w p < 1 ∧ ∀ x y, w x ≤ w y ↔ v x ≤ v y := by
  have : v.IsNontrivial :=
    ⟨p,(map_ne_zero v).mpr (Nat.cast_ne_zero.mpr hp.ne_zero),vp.ne⟩
  let : v.RankOne := Nonempty.some (Valuation.nonempty_rankOne_iff_mulArchimedean.mpr (by
    constructor
    intro x y hy
    by_cases xn : x = 0
    · exact ⟨0,by simp [xn]⟩
    have yn : y ≠ 0 := (zero_lt_one.trans hy).ne'
    obtain ⟨a,b,_,_,hx⟩ := v.exists_div_eq_of_unit (Units.mk0 x xn)
    obtain ⟨c,d,_,_,hk⟩ := v.exists_div_eq_of_unit (Units.mk0 y yn)
    change _ = x at hx
    change _ = y at hk
    rw [← map_div₀] at hx hk
    rw [← hk,← map_one v.restrict,v.restrict_lt_iff,map_one] at hy
    obtain ⟨n,e⟩ := vArch v hp vp (a/b) _ hy
    exact ⟨n,by rw [← hx,← hk,← map_pow,v.restrict_le_iff,map_pow]; exact e⟩))
  let w := v.restrict.map (Valuation.RankOne.hom v) (Valuation.RankOne.strictMono v).monotone
  have e (x y) : w x ≤ w y ↔ v x ≤ v y :=
    (Valuation.RankOne.strictMono v).le_iff_le.trans (v.restrict_le_iff)
  exact ⟨w,by rw [← map_one w,lt_iff_not_ge,e,map_one]; exact vp.not_ge,e⟩

end Rank


theorem dominate {R : Type} [CommRing R] (f : R →+* Qbar) (hf : Injective f)
    (I : Ideal R) [I.IsPrime] :
    ∃ B : ValuationSubring Qbar, (∀ r : R, B.valuation (f r) ≤ 1) ∧
      ∀ r ∈ I, B.valuation (f r) < 1 := by
  let e := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h),f.rangeRestrict_surjective⟩
  have k := Ideal.map_isPrime_of_equiv (I := I) e
  obtain ⟨B,hB,h⟩ := Ideal.image_subset_nonunits_valuationSubring (I.map e) k.ne_top
  exact ⟨B,fun r => (B.valuation_le_one_iff _).mpr (hB ⟨r,rfl⟩),
    fun r hr => (B.mem_nonunits_iff).mp (h ⟨e r,Ideal.mem_map_of_mem e hr,rfl⟩)⟩

theorem valAt {p : ℕ} (hp : p.Prime) : ∃ v : Val, v p < 1 := by
  let I := Ideal.span ({(p : ℤ)} : Set ℤ)
  have : I.IsPrime := (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
    (Int.prime_iff_natAbs_prime.mpr (by simpa))
  obtain ⟨B,_,h⟩ := dominate (Int.castRingHom Qbar) Int.cast_injective I
  have vp : B.valuation p < 1 := by
    simpa using h p (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨v,hv,_⟩ := toRealVal _ hp vp
  exact ⟨v,hv⟩

theorem valExtend (K : IF) (O : ValuationSubring K) (a : K) (an : a ≠ 0)
    (t : ∀ b : K, a/b^3 ∈ O → (a/b^3)⁻¹ ∈ O → b = 0) :
    ∃ p : ℕ, p.Prime ∧ ∃ v : Val, v p < 1 ∧ ∀ b ∈ K, v (a : Qbar) ≠ v b ^ 3 := by
  let f := K.val.toRingHom.comp O.toSubring.subtype
  obtain ⟨B,h,h'⟩ := dominate f (fun _ _ e => Subtype.ext (Subtype.ext e))
    (IsLocalRing.maximalIdeal O)
  have aux (x : K) (e : B.valuation (x : Qbar) = 1) : x ∈ O := by
    by_contra k
    have m := (O.mem_or_inv_mem x).resolve_left k
    have l := h' ⟨x⁻¹,m⟩ ((O.valuation_lt_one_iff _).mpr
      (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (lt_of_not_ge (mt (O.valuation_le_one_iff x).mp k))))
    change B.valuation ((x⁻¹ : K):Qbar) < 1 at l
    rw [IntermediateField.coe_inv,map_inv₀,e,inv_one] at l
    exact l.false
  have ne (x : K) (xn : x ≠ 0) (e : B.valuation (x : Qbar) = 1) : x ∈ O ∧ x⁻¹ ∈ O :=
    ⟨aux x e,aux _ (by rw [IntermediateField.coe_inv,map_inv₀,e,inv_one])⟩
  have a0 : (a : Qbar) ≠ 0 := by exact fun e => an (Subtype.ext e)
  have a1 : B.valuation (a : Qbar) ≠ 1 := by
    intro e
    have q := ne a an e
    exact one_ne_zero (t 1 (by simpa using q.1) (by simpa using q.2))
  obtain ⟨p,hp,vp⟩ := residuePrime B.valuation ⟨_,(map_ne_zero _).2 a0,a1⟩
  obtain ⟨v,hv,e⟩ := toRealVal _ hp vp
  refine ⟨p,hp,v,hv,fun b hb l => ?_⟩
  have bn : b ≠ 0 := by intro h; simp [h,a0] at l
  rw [← map_pow,le_antisymm_iff,e,e,← le_antisymm_iff] at l
  let c : K := ⟨b,hb⟩
  have cn : c ≠ 0 := fun k => bn (congrArg Subtype.val k)
  have q := ne (a/c^3) (div_ne_zero an (pow_ne_zero _ cn)) (by
    change B.valuation ((a:Qbar)/b^3) = 1
    rw [map_div₀,l,div_self ((map_ne_zero _).2 (pow_ne_zero _ bn))])
  exact cn (t c q.1 q.2)

section Approximation

variable {v w : Val} {p : ℕ}

def above (v : Val) (p : ℕ) := p.Prime ∧ v p < 1

theorem above.pos (h : above v p) : 0 < v p := by
  exact lt_of_le_of_ne zero_le ((map_ne_zero _).2 (Nat.cast_ne_zero.mpr h.1.ne_zero)).symm

def pull (v : Val) (g : G) : Val := v.comap g.toRingEquiv.toRingHom

@[simp] theorem pull_apply (v : Val) (g : G) (x : Qbar) : pull v g x = v (g x) := rfl

theorem above.pull (h : above v p) (g : G) : above (pull v g) p :=
  ⟨h.1,by rw [pull_apply,map_natCast]; exact h.2⟩

def absK (v : Val) (K : IF) : AbsoluteValue K ℝ where
  toFun x := v x
  map_mul' x y := by simp
  nonneg' _ := NNReal.coe_nonneg _
  eq_zero' x := by simp
  add_le' x y := by
    change (v ((x:Qbar)+y) : ℝ) ≤ (v x : ℝ) + v y
    exact_mod_cast (v.map_add (x:Qbar) y).trans (max_le_add_of_nonneg zero_le zero_le)

theorem absK_ne (h : above v p) (K : IF) : (absK v K).IsNontrivial := by
  refine ⟨p,Nat.cast_ne_zero.mpr h.1.ne_zero,?_⟩
  change (v ((p:K):Qbar):ℝ) ≠ 1
  simpa using h.2.ne

theorem absK_sep {K : IF} (hv : above v p) (e : v p = w p)
    (h : (absK v K).IsEquiv (absK w K)) : ∀ x ∈ K, v x = w x := by
  obtain ⟨c,_,f⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp h
  have g : (v p : ℝ)^c = (w p : ℝ) := by
    have t := congrFun f (p : K)
    change (v ((p:K):Qbar):ℝ)^c = (w ((p:K):Qbar):ℝ) at t
    simpa using t
  rw [← e] at g
  have hc : c = 1 := by
    have l : StrictAnti (fun t : ℝ => (v p : ℝ)^t) :=
      fun _ _ t => Real.rpow_lt_rpow_of_exponent_gt (by exact_mod_cast hv.pos)
        (by exact_mod_cast hv.2) t
    exact l.injective (g.trans (Real.rpow_one _).symm)
  intro x hx
  have t := congrFun f (⟨x,hx⟩ : K)
  change (v x:ℝ)^c = (w x:ℝ) at t
  simpa [hc] using t

theorem approxPlaces (K : IF) {ι : Type} [Finite ι] (V : ι → Val)
    (h : ∀ i, above (V i) p) (e : ∀ i j, V i p = V j p)
    (sep : ∀ i j, (∀ x ∈ K, V i x = V j x) → i = j)
    (a : ι → Qbar) (ha : ∀ i, a i ∈ K) (r : ι → ℝ≥0) (hr : ∀ i, 0 < r i) :
    ∃ x ∈ K, ∀ i, V i (x-a i) < r i := by
  let A := fun i => absK (V i) K
  have d := AbsoluteValue.denseRange_algebraMap_pi (v := A)
    (fun i => absK_ne (h i) K) (fun i j hij f => hij (sep i j (absK_sep (h i) (e i j) f)))
  let b := fun i => (WithAbs.equiv (A i)).symm ⟨a i,ha i⟩
  let U := fun i => (fun x : ∀ i, WithAbs (A i) => x i) ⁻¹' Metric.ball (b i) (r i)
  obtain ⟨x,hx⟩ := d.exists_mem_open
    (isOpen_iInter_of_finite (s := U) fun i => Metric.isOpen_ball.preimage (continuous_apply i))
    ⟨b,Set.mem_iInter.mpr fun i => Metric.mem_ball_self (by exact_mod_cast hr i)⟩
  refine ⟨x,x.2,fun i => ?_⟩
  have t := Metric.mem_ball.mp (Set.mem_iInter.mp hx i)
  rw [dist_eq_norm] at t
  exact NNReal.coe_lt_coe.mp t


theorem approxMany (K : IF) {ι : Type} (V : ι → Val)
    (h : ∀ i, above (V i) p) (e : ∀ i j, V i p = V j p)
    (fin : (Set.range fun i => absK (V i) K).Finite)
    (a : ι → Qbar) (ha : ∀ i, a i ∈ K)
    (sep : ∀ i j, (∀ x ∈ K, V i x = V j x) → a i = a j)
    (r : ℝ≥0) (hr : 0 < r) : ∃ x ∈ K, ∀ i, V i (x-a i) < r := by
  let R := Set.range fun i => absK (V i) K
  let : Finite R := fin
  let f := fun i : R => i.property.choose
  have eq (i : R) : absK (V (f i)) K = i := i.property.choose_spec
  obtain ⟨x,hx,t⟩ := approxPlaces K (V ∘ f) (fun i => h _) (fun i j => e _ _)
    (fun i j l => Subtype.ext (by
      rw [← eq i,← eq j]
      ext y
      exact congrArg NNReal.toReal (l y y.property)))
    (a ∘ f) (fun _ => ha _) (fun _ => r) (fun _ => hr)
  refine ⟨x,hx,fun i => ?_⟩
  let j : R := ⟨_,Set.mem_range_self i⟩
  have g : ∀ u ∈ K, V (f j) u = V i u := by
    intro u hu
    have k := DFunLike.congr_fun (eq j) ⟨u,hu⟩
    exact NNReal.eq k
  have u := t j
  change V (f j) (x-a (f j)) < r at u
  rwa [sep _ _ g,g _ (sub_mem hx (ha i))] at u

theorem lc (x : Qbar) : IsLocallyConstant (fun g : G => g x) := by
  let K := IntermediateField.adjoin ℚ ({x} : Set Qbar)
  have o := (isOpen_iff_finite K).mpr
    (IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _))
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
  refine Filter.mem_of_superset ((o.preimage (continuous_const.mul continuous_id :
    Continuous (fun h : G => g⁻¹*h))).mem_nhds (x := g) (by simp)) fun h hh => ?_
  have e := (IntermediateField.mem_fixingSubgroup_iff K (g⁻¹*h)).mp hh x
    (IntermediateField.mem_adjoin_simple_self ℚ x)
  change g⁻¹ (h x) = x at e
  simpa using congrArg g e

theorem finiteRes (K : IF) [FiniteDimensional ℚ K] (S : Subgroup G) (v : Val) :
    (Set.range fun s : S => absK (pull v s.val) K).Finite := by
  let F := fun s : S => s.val.toAlgHom.comp K.val
  apply (Set.finite_range fun f : K →ₐ[ℚ] Qbar =>
    (absK v ⊤).comp (f := (IntermediateField.topEquiv (F := ℚ) (E := Qbar)).symm.toRingHom.comp
      f.toRingHom) (by exact (IntermediateField.topEquiv.symm.injective.comp f.injective))).subset
  rintro _ ⟨s,rfl⟩
  exact ⟨F s,rfl⟩

abbrev orb (S : Subgroup G) (x : Qbar) := Set.range fun s : S => s.val x

instance orbFinite (S : Subgroup G) (x : Qbar) : Finite (orb S x) :=
  ((lc x).range_finite.subset (show orb S x ⊆ _ by rintro _ ⟨s,rfl⟩; exact ⟨_,rfl⟩)).to_subtype

theorem orbNorm (S : Subgroup G) (x : Qbar) [Fintype (orb S x)] :
    (∏ y : orb S x, (y : Qbar)) ∈ fix S := by
  apply fixed.mpr
  intro s hs
  have h (g : G) (hg : g ∈ S) (y : orb S x) : g y ∈ orb S x := by
    obtain ⟨t,ht⟩ := y.property
    exact ⟨⟨g*t,S.mul_mem hg t.property⟩,congrArg g ht⟩
  rw [map_prod]
  let e : Equiv.Perm (orb S x) :=
    ⟨fun y => ⟨_,h s hs y⟩,fun y => ⟨_,h _ (S.inv_mem hs) y⟩,
      fun y => Subtype.ext (show s⁻¹ (s y) = _ by simp),
      fun y => Subtype.ext (show s (s⁻¹ y) = _ by simp)⟩
  exact Equiv.prod_comp e Subtype.val


theorem conjugate {S : Subgroup G} (cl : IsClosed (S : Set G))
    (hv : above v p) (hw : above w p) (ep : v p = w p)
    (he : ∀ x ∈ fix S, v x = w x) : ∃ s ∈ S, ∀ x, v x = w (s x) := by
  classical
  by_contra! f
  let U := fun x : Qbar => {s : G | w (s x) ≠ v x}
  have ho (x) : IsOpen (U x) := ((lc x).comp w).isClosed_fiber (v x) |>.isOpen_compl
  obtain ⟨t,ht⟩ := cl.isCompact.elim_finite_subcover U ho (by
    intro s hs
    obtain ⟨x,hx⟩ := f s hs
    exact Set.mem_iUnion.mpr ⟨x,Ne.symm hx⟩)
  let A := ⋃ x ∈ t, Set.range (fun g : G => g x)
  have : Finite A := (t.finite_toSet.biUnion fun x _ => (lc x).range_finite).to_subtype
  let K := IntermediateField.adjoin ℚ A
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  have sep (a b : S) : ¬∀ x ∈ K, pull v a x = pull w b x := by
    intro h
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (ht (S.mul_mem b.property (S.inv_mem a.property)))
    obtain ⟨hx,k⟩ := Set.mem_iUnion.mp hx
    have l := h (a.val⁻¹ x) (IntermediateField.subset_adjoin ℚ A (Set.mem_biUnion hx
      (Set.mem_range_self _)))
    change w (b.val (a.val⁻¹ x)) ≠ v x at k
    exact k (by simpa using l.symm)
  let V : S ⊕ S → Val := Sum.elim (fun s => pull v s.val) (fun s => pull w s.val)
  let a : S ⊕ S → Qbar := Sum.elim (fun _ => p) (fun _ => 1)
  have hv' (i : S ⊕ S) : V i p = v p := by
    cases i <;> simp [V,ep]
  obtain ⟨x,_,b⟩ := approxMany K V (fun i => by
      cases i
      · exact hv.pull _
      · exact hw.pull _)
    (fun i j => (hv' i).trans (hv' j).symm)
    (by
      apply ((finiteRes K S v).union (finiteRes K S w)).subset
      rintro _ ⟨i,rfl⟩
      cases i
      · exact .inl (Set.mem_range_self _)
      · exact .inr (Set.mem_range_self _))
    a (by rintro (i|i) <;> simp [a]) (by
      rintro (i|i) (j|j) h
      · rfl
      · exact (sep i j h).elim
      · exact (sep j i (fun x hx => (h x hx).symm)).elim
      · rfl)
    (v p) hv.pos
  let : Fintype (orb S x) := Fintype.ofFinite _
  have ht' (y : orb S x) : v y = v p ∧ w y = 1 := by
    obtain ⟨i,hi⟩ := y.property
    rw [← hi]
    have i1 : v (i.val (x - p)) < v p := b (.inl i)
    have i2 : w (i.val (x - 1)) < v p := b (.inr i)
    rw [map_sub,map_natCast] at i1
    rw [map_sub,map_one] at i2
    exact ⟨v.map_eq_of_sub_lt i1,(w.map_eq_of_sub_lt (by rw [map_one]; exact i2.trans hv.2)).trans (map_one w)⟩
  have e := he _ (orbNorm S x)
  have : Nonempty (orb S x) := ⟨⟨x,1,rfl⟩⟩
  rw [map_prod,map_prod,Finset.prod_eq_one (fun i _ => (ht' i).2),
    Finset.prod_congr rfl (fun i _ => (ht' i).1),Finset.prod_const,Finset.card_univ] at e
  exact (pow_lt_one₀ zero_le hv.2 Fintype.card_pos.ne').ne e

end Approximation

/-! ## Decomposition groups and immediacy -/
def D (v : Val) : Subgroup G where
  carrier := {g | ∀ x, v (g x) = v x}
  one_mem' := fun _ => rfl
  mul_mem' := fun {a b} ha hb x => (ha (b x)).trans (hb x)
  inv_mem' := fun {a} ha x => by simpa using (ha (a⁻¹ x)).symm

theorem dClosed (v : Val) : IsClosed (D v : Set G) := by
  have e : (D v : Set G) = ⋂ x, {g : G | v (g x) = v x} := by
    ext; simp only [Set.mem_iInter,Set.mem_ofPred_eq]; rfl
  rw [e]
  exact isClosed_iInter fun x => ((lc x).comp v).isClosed_fiber _

theorem memD {v : Val} {g : G} : g ∈ D v ↔ ∀ x, v (g x) = v x := Iff.rfl

theorem pullD {v : Val} {g a : G} : g ∈ D (pull v a) ↔ a*g*a⁻¹ ∈ D v := by
  simp only [memD,pull_apply,AlgEquiv.mul_apply]
  constructor
  · intro h x; simpa using h (a⁻¹ x)
  · intro h x; simpa using h (a x)

def stab (x : Qbar) : Subgroup G where
  carrier := {g | g x = x}
  one_mem' := rfl
  mul_mem' := fun {g h} e f => by change g (h x) = x; rw [show h x = x from f]; exact e
  inv_mem' := fun {g} e => by
    change g⁻¹ x = x
    apply g.injective
    simpa using (show g x = x from e).symm

theorem stabOpen (x : Qbar) : IsOpen (stab x : Set G) := (lc x).isOpen_fiber _
theorem stabClosed (x : Qbar) : IsClosed (stab x : Set G) := (lc x).isClosed_fiber _

section
variable {S : Subgroup G} {v : Val} {p : ℕ} {x : Qbar}

theorem pullSep (cl : IsClosed (S : Set G)) (hv : above v p)
    (fx : x ∈ fix (S ⊓ D v)) (a b : S)
    (h : ∀ u ∈ fix (S ⊓ stab x), v (a.val u) = v (b.val u)) (ha : a.val x = x) : b.val x = x := by
  obtain ⟨k,hk,e⟩ := conjugate (S := S ⊓ stab x) (cl.inter (stabClosed _))
    (hv.pull a) (hv.pull b) (by simp) h
  have l : b.val*k*a.val⁻¹ ∈ D v := by
    intro y
    simpa using (e (a.val⁻¹ y)).symm
  have t := fixed.mp fx _ ⟨S.mul_mem (S.mul_mem b.property hk.1) (S.inv_mem a.property),l⟩
  change b.val (k (a.val⁻¹ x)) = x at t
  have e' : a.val⁻¹ x = x := (stab x).inv_mem (show a.val ∈ stab x from ha)
  rwa [e',show k x = x from hk.2] at t


theorem immediate (cl : IsClosed (S : Set G)) (hv : above v p)
    (fx : x ∈ fix (S ⊓ D v)) : ∃ y ∈ fix S, v y = v x := by
  classical
  by_cases xn : x = 0
  · exact ⟨0,zero_mem _,by rw [xn]⟩
  let K := fix (S ⊓ stab x)
  have kx : x ∈ K := fixed.mpr fun _ hg => hg.2
  let V := fun a : S => pull v a
  have fin : (Set.range fun i => absK (V i) K).Finite := by
    let f : orb S x → AbsoluteValue K ℝ := fun i => absK (V i.property.choose) K
    apply (Set.finite_range f).subset
    rintro _ ⟨i,rfl⟩
    let u : orb S x := ⟨_,Set.mem_range_self i⟩
    let j := u.property.choose
    have e : j.val x = i.val x := u.property.choose_spec
    have l : j.val⁻¹*i.val ∈ S ⊓ stab x :=
      ⟨S.mul_mem (S.inv_mem j.property) i.property,show j.val⁻¹ (i.val x) = x by rw [← e]; simp⟩
    refine ⟨u,?_⟩
    ext y
    have b := fixed.mp (show (y:Qbar) ∈ fix (S ⊓ stab x) from y.property) _ l
    have m : j.val (y:Qbar) = i.val y := by simpa using (congrArg j.val b).symm
    change (v (j.val y):ℝ) = (v (i.val y):ℝ)
    rw [m]
  let a := fun i : S => if i.val x = x then x else 1
  have ha (i : S) : a i ∈ K := by unfold a; split <;> simp [kx]
  have sep (i j : S) (h : ∀ y ∈ K, V i y = V j y) : a i = a j := by
    have e := Iff.intro (pullSep cl hv fx i j h)
      (pullSep cl hv fx j i fun y hy => (h y hy).symm)
    simp only [a,e]
  obtain ⟨b,hb,q⟩ := approxMany K V (fun i => hv.pull _) (by simp [V]) fin a ha sep
    (min 1 (v x)) (lt_min zero_lt_one (lt_of_le_of_ne zero_le ((map_ne_zero v).2 xn).symm))
  have bv : v b = v x := by
    have h := (q 1).trans_le (min_le_right ..)
    apply v.map_eq_of_sub_lt
    simpa [V,a] using h
  let : Fintype (orb S b) := Fintype.ofFinite _
  refine ⟨_,orbNorm S b,?_⟩
  rw [map_prod,Finset.prod_eq_single_of_mem (⟨b,1,rfl⟩ : orb S b) (Finset.mem_univ _)]
  · exact bv
  intro y _ ne
  obtain ⟨i,hi⟩ := y.property
  have l : i.val x ≠ x := fun e => ne (Subtype.ext (hi.symm.trans (fixed.mp hb _ ⟨i.property,e⟩)))
  have h := (q i).trans_le (min_le_left ..)
  change v (i.val (b - a i)) < 1 at h
  change i.val b = y.val at hi
  rw [show a i = 1 from if_neg l,map_sub,map_one,hi] at h
  exact (v.map_eq_of_sub_lt (by rw [map_one]; exact h)).trans (map_one v)
end


section
variable {v w : Val} {p : ℕ} {K : IF}

theorem approxTwo (hv : above v p) (hw : above w p) (ep : v p = w p)
    (sep : ¬ ∀ x ∈ K, v x = w x)
    {x y : Qbar} (hx : x ∈ K) (hy : y ∈ K)
    {r s : ℝ≥0} (hr : 0 < r) (hs : 0 < s) :
    ∃ a ∈ K, v (a-x) < r ∧ w (a-y) < s := by
  let V : Bool → Val := fun i => if i then v else w
  have h (i) : above (V i) p := by cases i <;> simp [V, hv, hw]
  have e (i j) : V i p = V j p := by cases i <;> cases j <;> simp [V,ep]
  have f (i j) (l : ∀ x ∈ K, V i x = V j x) : i = j := by
    cases i <;> cases j
    · rfl
    · exact (sep fun x hx => (l x hx).symm).elim
    · exact (sep l).elim
    · rfl
  obtain ⟨a,ha,m⟩ := approxPlaces K _ h e f (fun i => if i then x else y)
    (by intro i; split <;> assumption) (fun i => if i then r else s)
    (by intro i; split <;> assumption)
  exact ⟨a,ha,m true,m false⟩

def indiv (v : Val) (K : IF) (a : Qbar) := a ∈ K ∧ ∀ b ∈ K, v a ≠ v b ^ 3

theorem smallIndiv {a} (ha : indiv v K a) : ∃ b, indiv v K b ∧ 0 < v b ∧ v b < 1 := by
  have h : v a ≠ 0 := by simpa using ha.2 0 (zero_mem _)
  have k : v a ≠ 1 := by simpa using ha.2 1 (one_mem _)
  rcases k.lt_or_gt with l|l
  · exact ⟨a,ha,lt_of_le_of_ne zero_le h.symm,l⟩
  refine ⟨a⁻¹,⟨inv_mem ha.1,fun b hb t => ha.2 _ (inv_mem hb) ?_⟩,
    by rw [map_inv₀]; exact inv_pos.mpr (zero_lt_one.trans l),
    by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ l⟩
  rw [map_inv₀,inv_pow,← t,map_inv₀,inv_inv]

theorem selectTwo {a b} (hv : above v p) (hw : above w p) (ep : v p = w p)
    (sep : ¬ ∀ x ∈ K, v x = w x) (ha : indiv v K a) (hb : indiv w K b) :
    ∃ x, indiv v K x ∧ v (1+x) = 1 ∧ indiv w K (1+x) := by
  obtain ⟨c,hc,cp,cl⟩ := smallIndiv ha
  obtain ⟨d,hd,dp,_⟩ := smallIndiv hb
  obtain ⟨x,hx,h1,h2⟩ := approxTwo hv hw ep sep hc.1 (sub_mem hd.1 (one_mem K)) cp dp
  have hxv := v.map_eq_of_sub_lt h1
  have hxw := w.map_eq_of_sub_lt (x := d) (y := 1+x) (by
    rw [show 1+x-d = x-(d-1) by ring]; exact h2)
  refine ⟨x,⟨hx,by rw [hxv]; exact hc.2⟩,?_,⟨add_mem (one_mem _) hx,by
    rw [hxw]; exact hd.2⟩⟩
  exact (v.map_eq_of_sub_lt (x := 1) (by rw [add_sub_cancel_left,hxv,map_one]; exact cl)).trans
    (map_one v)

theorem dependentUnit {S : Subgroup G} (m : mu S) (test : cubeTest S)
    {x y : Qbar} (hx : x^3 ∈ fix S) (hy : y^3 = 1+x^3) (xn : x ∉ fix S) (yn : y ∉ fix S) :
    x*y ∈ fix S ∨ x/y ∈ fix S := by
  obtain ⟨s,hs,sx⟩ : ∃ s ∈ S, s x ≠ x := by simpa [fixed] using xn
  have nx : x ≠ 0 := fun e => xn (e ▸ zero_mem _)
  have ny : y ≠ 0 := fun e => yn (e ▸ zero_mem _)
  have sy : s y ≠ y := by
    intro e
    apply yn
    apply fixed.mpr
    intro t ht
    by_cases f : t x = x
    · exact dependence m test hx hy hs sx ht f
    have et := mt (ch_fix nx).mp f
    rcases tri (ch_cube ht hx nx) et (ch_cube hs hx nx) with k|k|k
    · exact (sx ((ch_fix nx).mp k)).elim
    · have l := dependence m test hx hy hs sx (S.mul_mem ht (S.inv_mem hs))
        (by rw [← ch_fix nx,ch_mul m ht (S.inv_mem hs) hx nx,ch_inv m hs hx nx,k,
          mul_inv_cancel₀ ((map_ne_zero _).2 nx)])
      have a : s⁻¹ y = y := (stab y).inv_mem e
      simpa [AlgEquiv.mul_apply,a] using l
    · have l := dependence m test hx hy hs sx (S.mul_mem ht hs)
        (by rw [← ch_fix nx,ch_mul m ht hs hx nx,k,mul_inv_cancel₀ ((map_ne_zero _).2 nx)])
      simpa [AlgEquiv.mul_apply,e] using l
  by_cases e : ch s y ≠ ch s x
  · obtain ⟨_,_,u,hu,hu'⟩ := badOf m test hx hy nx ny hs (mt (ch_fix nx).mp sx)
      (mt (ch_fix ny).mp sy) e
    left
    apply fixed.mpr
    intro g hg
    apply (ch_fix (mul_ne_zero nx ny)).mp
    rw [map_mul,← ch_same m hg ny (hu.trans hy.symm),← map_mul]
    have un : u ≠ 0 := fun h => pow_ne_zero 3 ny (by rw [hy,← hu,h]; simp)
    exact (ch_fix (mul_ne_zero nx un)).mpr (fixed.mp hu' g hg)
  push Not at e
  have hs' : s (x/y) = x/y := by
    rw [← ch_fix (div_ne_zero nx ny),map_div₀,e,div_self ((map_ne_zero _).2 nx)]
  right
  apply fixed.mpr
  intro t ht
  have aux (g : G) (hg : g ∈ S) (h : ch g x = 1) : g (x/y) = x/y := by
    have a := (ch_fix nx).mp h
    rw [map_div₀,a,dependence m test hx hy hs sx hg a]
  rcases tri (ch_cube hs hx nx) (mt (ch_fix nx).mp sx) (ch_cube ht hx nx) with k|k|k
  · exact aux t ht k
  · have l := aux _ (S.mul_mem ht (S.inv_mem hs))
      (by rw [ch_mul m ht (S.inv_mem hs) hx nx,ch_inv m hs hx nx,k,
        mul_inv_cancel₀ ((map_ne_zero _).2 nx)])
    have a : s⁻¹ (x/y) = x/y := (stab _).inv_mem hs'
    change t (s⁻¹ (x/y)) = _ at l
    rwa [a] at l
  have l := aux _ (S.mul_mem ht hs)
    (by rw [ch_mul m ht hs hx nx,k,inv_mul_cancel₀ ((map_ne_zero _).2 nx)])
  change t (s (x/y)) = _ at l
  rwa [hs'] at l
end


theorem uniqueV {S : Subgroup G} {v w : Val} {p : ℕ} {a b : Qbar}
    (m : mu S) (test : cubeTest S)
    (hv : above v p) (hw : above w p) (ep : v p = w p)
    (ha : indiv v (fix S) a) (hb : indiv w (fix S) b) :
    ∀ x ∈ fix S, v x = w x := by
  by_contra f
  obtain ⟨x,hx,u,hy⟩ := selectTwo hv hw ep f ha hb
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq x (show 0 < 3 by decide)
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (1+x) (show 0 < 3 by decide)
  have n : r ∉ fix S := fun h => hx.2 _ h (by rw [← map_pow,hr])
  have k : s ∉ fix S := fun h => hy.2 _ h (by rw [← map_pow,hs])
  have l : v s = 1 := (pow_left_inj₀ zero_le zero_le (show 3 ≠ 0 by decide)).mp (by
    rw [← map_pow,hs,u,one_pow])
  rcases dependentUnit m test (show r^3 ∈ fix S by rw [hr]; exact hx.1)
    (hs.trans (by rw [hr])) n k with e|e
  · exact hx.2 _ e (by rw [map_mul,l,mul_one,← map_pow,hr])
  exact hx.2 _ e (by rw [map_div₀,l,div_one,← map_pow,hr])

/-- Pro-3 normalizer condition in the ambient group. -/
def grows (S : Subgroup G) :=
  ∀ T : Subgroup G, IsClosed (T : Set G) → T < S →
    ∃ U : Subgroup G, T ≤ U ∧ U ≤ S ∧ IsClosed (U : Set G) ∧
      ∃ g ∈ S, g ∉ U ∧ g ∈ normalizer (U : Set G)

theorem inD {S : Subgroup G} (cl : IsClosed (S : Set G))
    (m : mu S) (test : ∀ U ≤ S, cubeTest U) (h : two S) (hG : grows S) :
    ∃ p : ℕ, ∃ v : Val, above v p ∧ S ≤ D v := by
  obtain ⟨O,a,an,t⟩ := valuationOf m (test S le_rfl) h
  obtain ⟨p,hp,v,vp,ne⟩ := valExtend _ O a an t
  have hv : above v p := ⟨hp,vp⟩
  refine ⟨p,v,hv,?_⟩
  by_contra e
  obtain ⟨U,le,us,cu,g,hg,ng,n⟩ := hG (S ⊓ D v) (cl.inter (dClosed _))
    (lt_of_le_not_ge inf_le_left (fun a' => e (le_trans a' inf_le_right)))
  have m' : mu U := fun _ ha => fixed.mpr fun _ h' => fixed.mp (m _ ha) _ (us h')
  have ia : indiv v (fix U) a := by
    refine ⟨fixed.mpr fun _ h' => fixed.mp a.property _ (us h'), fun b hb h' => ?_⟩
    obtain ⟨y,hy,ey⟩ := immediate cl hv (x := b) (fixed.mpr fun _ t' => fixed.mp hb _ (le t'))
    exact ne y hy (by rw [ey,h'])
  have ib : indiv (pull v g) (fix U) a := by
    refine ⟨ia.1,fun b hb h' => ia.2 (g b) ?_ ?_⟩
    · apply fixed.mpr
      intro z hz
      have ez := fixed.mp hb _ ((mem_normalizer_iff.mp
        (show g⁻¹ ∈ normalizer (U : Set G) from inv_mem n) z).mp hz)
      simpa [AlgEquiv.mul_apply] using congrArg g ez
    · simpa [fixed.mp a.property _ hg] using h'
  have eu := uniqueV m' (test U us) hv (hv.pull g) (by simp) ia ib
  obtain ⟨k,hk,t'⟩ := conjugate cu hv (hv.pull g) (by simp) eu
  have l : g*k ∈ D v := fun x => (t' x).symm
  exact ng ((U.mul_mem_cancel_right hk).mp (le ⟨S.mul_mem hg (us hk),l⟩))

/-! ## Profinite Sylow subgroups

Minimize closed subgroups of index prime to the given prime at every
finite level. Compactness supplies the lower bound of a chain. -/

def pro (p : ℕ) (S : Subgroup G) :=
  ∀ {X : Type} [Group X] [Finite X] (f : G →* X), IsOpen (f.ker : Set G) →
    IsPGroup p (S.map f)

def ample (p : ℕ) (S H : Subgroup G) :=
  ∀ {X : Type} [Group X] [Finite X] (f : G →* X), IsOpen (f.ker : Set G) →
    ¬p ∣ (S.map f).relIndex (H.map f)

theorem openCo {X : Type} [Group X] {f : G →* X} (o : IsOpen (f.ker : Set G))
    (P : Subgroup X) : IsOpen ((P.comap f : Subgroup G) : Set G) :=
  Subgroup.isOpen_mono (show f.ker ≤ P.comap f from fun _ h => by
    rw [mem_comap,MonoidHom.mem_ker.mp h]; exact one_mem _) o

theorem relMap {X : Type} [Group X] (f : G →* X) (A B : Subgroup G) :
    (A.map f).relIndex (B.map f) ∣ A.relIndex B := by
  rw [← relIndex_comap]
  exact relIndex_dvd_of_le_left _ (le_comap_map _ _)

theorem chainLower {p : ℕ} {H : Subgroup G} (c : Set (Subgroup G)) (hc : c.Nonempty)
    (d : IsChain (· ≥ ·) c) (h : ∀ s ∈ c, IsClosed (s : Set G) ∧ ample p s H) :
    ample p (sInf c) H := by
  classical
  intro X _ _ f o
  let W := ((sInf c).map f).comap f
  have : ∃ s ∈ c, s ≤ W := by
    by_contra! a
    let t := fun s : c => (s.val : Set G) ∩ (W : Set G)ᶜ
    have td : Directed (· ⊇ ·) t := by
      intro i j
      obtain ⟨k,hk,hi,hj⟩ := d.directedOn _ i.property _ j.property
      exact ⟨⟨k,hk⟩,Set.inter_subset_inter hi (Set.Subset.refl _),
        Set.inter_subset_inter hj (Set.Subset.refl _)⟩
    have tn (i : c) : (t i).Nonempty := by
      obtain ⟨x,hx,k⟩ := SetLike.not_le_iff_exists.mp (a i i.property)
      exact ⟨x,hx,k⟩
    have tl (i : c) : IsClosed (t i) :=
      (h _ i.property).1.inter (openCo o _).isClosed_compl
    have : Nonempty c := hc.to_subtype
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      t td tn (fun i => (tl i).isCompact) tl
    obtain ⟨s,hs⟩ := hc
    apply (Set.mem_iInter.mp hx ⟨s,hs⟩).2
    exact le_comap_map _ _ (mem_sInf.mpr fun s hs => (Set.mem_iInter.mp hx ⟨s,hs⟩).1)
  obtain ⟨s,hs,e⟩ := this
  have eq := le_antisymm (map_mono (sInf_le hs) : (sInf c).map f ≤ s.map f)
    (map_le_iff_le_comap.mpr e)
  rw [eq]
  exact (h s hs).2 f o

theorem sylExists {p : ℕ} (hp : p.Prime) {H : Subgroup G} (cl : IsClosed (H : Set G)) :
    ∃ S ≤ H, IsClosed (S : Set G) ∧ pro p S ∧ ample p S H := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let A : Set (Subgroup G) := {s | s ≤ H ∧ IsClosed (s : Set G) ∧ ample p s H}
  have h : H ∈ A := ⟨le_rfl,cl,fun _ _ => by rw [relIndex_self]; exact hp.not_dvd_one⟩
  obtain ⟨S,_,sm⟩ := zorn_le_nonempty₀ (α := (Subgroup G)ᵒᵈ) A (by
    intro c hc d y hy
    let C : Set (Subgroup G) := c
    let L : Subgroup G := sInf C
    refine ⟨L,⟨le_trans (show L ≤ OrderDual.ofDual y from sInf_le hy) (hc hy).1,
      ?_,chainLower C ⟨y,hy⟩ d (fun _ hs => (hc hs).2)⟩,fun z hz =>
        show L ≤ OrderDual.ofDual z from sInf_le hz⟩
    change IsClosed ((sInf C : Subgroup G) : Set G)
    rw [coe_sInf]
    exact isClosed_biInter fun _ hs => (hc hs).2.1) H h
  have k : S ∈ A := sm.1
  change Subgroup G at S
  refine ⟨S,k.1,k.2.1,?_,k.2.2⟩
  intro X _ _ f o
  let P : Sylow p (S.map f) := Classical.choice inferInstance
  let Q := P.1.map (S.map f).subtype
  let T := Q.comap f ⊓ S
  have ts : T ≤ S := inf_le_right
  have l : ¬ p ∣ T.relIndex S := by
    unfold T
    rw [inf_relIndex_right,relIndex_comap,relIndex]
    simpa [Q,subgroupOf,comap_map_eq_self_of_injective (S.map f).subtype_injective]
      using P.not_dvd_index
  have hT : T ∈ A := by
    refine ⟨ts.trans k.1,((Q.comap f).isClosed_of_isOpen (openCo o _)).inter k.2.1,?_⟩
    intro Y _ _ g og
    rw [← relIndex_mul_relIndex _ _ _ (map_mono ts) (map_mono k.1)]
    exact hp.not_dvd_mul (fun a => l (a.trans (relMap g _ _))) (k.2.2 _ og)
  have st : S ≤ T := sm.2 hT ts
  have sq : S.map f = Q := le_antisymm
    (map_le_iff_le_comap.mpr (st.trans inf_le_left)) (map_subtype_le _)
  rw [sq]
  exact P.2.map _


abbrev Level := OpenNormalSubgroup G
abbrev L (N : Level) : Subgroup G := N.toOpenSubgroup.toSubgroup
instance (N : Level) : (L N).Normal := N.isNormal'
theorem opL (N : Level) : IsOpen (L N : Set G) := N.isOpen'
instance (N : Level) : Finite (G ⧸ L N) := quotient_finite_of_isOpen _ (opL N)
abbrev red (N : Level) := QuotientGroup.mk' (L N)
theorem opRed (N : Level) : IsOpen ((red N).ker : Set G) := by
  rw [red,QuotientGroup.ker_mk']; exact opL N

theorem levelOpen {A : Set G} (o : IsOpen A) (g : G) (hg : g ∈ A) :
    ∃ N : Level, ∀ h, red N g = red N h → h ∈ A := by
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (o.preimage (continuous_const.mul continuous_id : Continuous (fun h : G => g*h)))
    (by simpa)
  refine ⟨N,fun h e => ?_⟩
  have t : g*(g⁻¹*h) ∈ A := hN (QuotientGroup.eq.mp e)
  simpa using t

theorem limitMem {S : Subgroup G} (cl : IsClosed (S : Set G)) {g : G}
    (h : ∀ N : Level, red N g ∈ S.map (red N)) : g ∈ S := by
  by_contra a
  obtain ⟨N,t⟩ := levelOpen cl.isOpen_compl g a
  obtain ⟨y,hy,k⟩ := h N
  exact t y k.symm hy

theorem pro.sub {p : ℕ} {S T : Subgroup G} (h : pro p S) (le : T ≤ S) : pro p T := by
  intro X _ _ f o
  exact (h f o).of_injective (inclusion (map_mono le)) (inclusion_injective _)

theorem pro.grows {p : ℕ} {S : Subgroup G} (h : pro p S) (hp : p.Prime)
    (cl : IsClosed (S : Set G)) : grows S := by
  have : Fact p.Prime := ⟨hp⟩
  intro T ct t
  obtain ⟨x,hx,xt⟩ := SetLike.exists_of_lt t
  obtain ⟨N,hn⟩ : ∃ N, red N x ∉ T.map (red N) := by
    by_contra! a; exact xt (limitMem ct a)
  let f := red N
  let P := (T.map f).subgroupOf (S.map f)
  have l : P < ⊤ := lt_top_iff_ne_top.mpr fun e =>
    hn (subgroupOf_eq_top.mp e (mem_map_of_mem f hx))
  have := (h f (opRed N)).isNilpotent
  obtain ⟨u,nu,pu⟩ := SetLike.exists_of_lt (Group.normalizerCondition_of_isNilpotent P l)
  obtain ⟨g,hg,e⟩ := u.property
  let U := (T.map f).comap f
  refine ⟨S ⊓ U,le_inf t.le (le_comap_map _ _),inf_le_left,
    cl.inter (U.isClosed_of_isOpen (openCo (opRed N) _)),g,hg,
    fun a => pu (mem_subgroupOf.mpr (e ▸ (mem_comap.mp a.2))),mem_normalizer_iff'.mpr ?_⟩
  intro y
  change y*g ∈ S ∧ f (y*g) ∈ T.map f ↔ g*y ∈ S ∧ f (g*y) ∈ T.map f
  rw [S.mul_mem_cancel_right hg,S.mul_mem_cancel_left hg,map_mul,map_mul,e]
  exact and_congr_right fun hy =>
    mem_normalizer_iff'.mp nu (⟨_,mem_map_of_mem f hy⟩ : S.map f)


theorem finiteFrattini {X : Type} [Group X] [Finite X] (A B : Subgroup X)
    [B.Normal] {p : ℕ} [Fact p.Prime] (pr : IsPGroup p A) (amp : ¬ p ∣ A.index)
    (g : X) : ∃ y : X, g⁻¹*y ∈ B ∧ ∀ x ∈ A, x ∈ B → y*x*y⁻¹ ∈ A := by
  have i : A.relIndex B = A.relIndex (A ⊔ B) := by
    apply mul_right_cancel₀ (show B.relIndex A ≠ 0 from Nat.card_pos.ne')
    calc
      _ = (A ⊓ B).relIndex (A ⊔ B) := by
        rw [← relIndex_mul_relIndex _ B _ inf_le_right le_sup_right,inf_relIndex_right,
          relIndex_sup_right]
      _ = _ := by
        rw [← relIndex_mul_relIndex _ A _ inf_le_left le_sup_left,inf_relIndex_left,mul_comm]
  have n : ¬p ∣ (A.subgroupOf B).index := fun h => amp
    ((show p ∣ A.relIndex (A ⊔ B) by rw [← i]; exact h).trans
      (relIndex_dvd_index_of_le le_sup_left))
  have pp : IsPGroup p (A.subgroupOf B) :=
    pr.of_injective ((B.subtype.comp (A.subgroupOf B).subtype).codRestrict A fun a => a.property)
      (by intro a b h; exact Subtype.ext (Subtype.ext (congrArg (fun a : A => (a:X)) h)))
  have t := Sylow.normalizer_sup_eq_top (pp.toSylow n)
  change normalizer ((A.subgroupOf B).map B.subtype : Set X) ⊔ B = ⊤ at t
  rw [subgroupOf_map_subtype] at t
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup_of_normal_right.mp (show g ∈ _ from t.ge (mem_top g))
  exact ⟨y,by simpa using B.inv_mem hz,fun x hx h =>
    ((mem_normalizer_iff.mp hy x).mp ⟨hx,h⟩).1⟩

theorem redFiner {N M : Level} (le : L M ≤ L N) {a b : G} (e : red M a = red M b) :
    red N a = red N b := QuotientGroup.eq.mpr (le (QuotientGroup.eq.mp e))

theorem frattiniLevel {S H : Subgroup G} {p : ℕ} (hp : p.Prime) (sh : S ≤ H)
    (pr : pro p S) (amp : ample p S H) (N M : Level) (g : G) (hg : g ∈ H) :
    ∃ y ∈ H, red N g = red N y ∧
      ∀ x ∈ S ⊓ L N, red M (y*x*y⁻¹) ∈ S.map (red M) := by
  have : Fact p.Prime := ⟨hp⟩
  let f := (red M).prod (red N)
  have o : IsOpen (f.ker : Set G) := by
    unfold f
    rw [MonoidHom.ker_prod]
    exact (opRed M).inter (opRed N)
  let K := H.map f
  let A := (S.map f).subgroupOf K
  let b := (MonoidHom.snd (G ⧸ L M) (G ⧸ L N)).comp K.subtype
  have pp : IsPGroup p A := (pr f o).of_equiv (subgroupOfEquivOfLe (map_mono sh)).symm
  obtain ⟨u,hu,t⟩ := finiteFrattini A b.ker pp (amp f o) ⟨_,mem_map_of_mem f hg⟩
  obtain ⟨y,hy,ey⟩ := u.property
  refine ⟨y,hy,?_,fun x hx => ?_⟩
  · change (red N g)⁻¹ * u.val.2 = 1 at hu
    rw [← ey] at hu
    exact inv_mul_eq_one.mp hu
  · let l : K := ⟨_,mem_map_of_mem f (sh hx.1)⟩
    have a := t l (show f x ∈ S.map f from mem_map_of_mem f hx.1)
      (show red N x = 1 from (QuotientGroup.eq_one_iff x).mpr hx.2)
    change u.val*f x*u.val⁻¹ ∈ S.map f at a
    rw [← ey,← map_inv,← map_mul,← map_mul] at a
    obtain ⟨z,hz,k⟩ := a
    exact ⟨z,hz,congrArg Prod.fst k⟩


theorem lcHom {X : Type} [Group X] {f : G →* X} (o : IsOpen (f.ker : Set G)) :
    IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
  refine Filter.mem_of_superset ((o.preimage (continuous_const.mul continuous_id :
    Continuous (fun h : G => g⁻¹*h))).mem_nhds (x := g) (by simp)) fun h hh => ?_
  have e := MonoidHom.mem_ker.mp (show g⁻¹*h ∈ f.ker from hh)
  rw [map_mul,map_inv] at e
  exact (inv_mul_eq_one.mp e).symm

theorem compactRefine (A : Level → Set G) (cl : ∀ N, IsClosed (A N))
    (down : ∀ {N M}, L M ≤ L N → A M ⊆ A N) (ne : ∀ N, (A N).Nonempty) :
    ∃ g, ∀ N, g ∈ A N := by
  have : Nonempty Level := ⟨⟨⊤, by change (⊤ : Subgroup G).Normal; infer_instance⟩⟩
  have d : Directed (· ⊇ ·) A := fun i j =>
    ⟨i ⊓ j,down (show L (i ⊓ j) ≤ L i from inf_le_left),
      down (show L (i ⊓ j) ≤ L j from inf_le_right)⟩
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A d ne
    (fun i => (cl i).isCompact) cl
  exact ⟨g,Set.mem_iInter.mp hg⟩

theorem frattini {S H : Subgroup G} {p : ℕ} (hp : p.Prime) (sh : S ≤ H)
    (cs : IsClosed (S : Set G)) (ch : IsClosed (H : Set G)) (pr : pro p S) (amp : ample p S H)
    (N : Level) (g : G) (hg : g ∈ H) :
    ∃ y ∈ H, red N g = red N y ∧ ∀ x ∈ S ⊓ L N, y*x*y⁻¹ ∈ S := by
  let A := fun M : Level => {y : G | y ∈ H ∧ red N g = red N y ∧
      ∀ x ∈ S ⊓ L N, red M (y*x*y⁻¹) ∈ S.map (red M)}
  have cl (M : Level) : IsClosed (A M) := by
    have a : IsClosed {y : G | red N g = red N y} := by
      convert (lcHom (opRed N)).isClosed_fiber (red N g) using 1
      ext; exact eq_comm
    have b : IsClosed {y : G | ∀ x ∈ S ⊓ L N, red M (y*x*y⁻¹) ∈ S.map (red M)} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun _ =>
        isOpen_compl_iff.mp (((lcHom (opRed M)).comp_continuous
          (show Continuous (fun y : G => y*x*y⁻¹) by fun_prop)) (S.map (red M) : Set (G ⧸ L M))ᶜ)
    exact ch.inter (a.inter b)
  have down : ∀ {i j}, L j ≤ L i → A j ⊆ A i := by
    intro i j l y h
    refine ⟨h.1,h.2.1,fun x hx => ?_⟩
    obtain ⟨z,hz,k⟩ := h.2.2 x hx
    exact ⟨z,hz,redFiner l k⟩
  obtain ⟨y,hy⟩ := compactRefine A cl down (fun M => frattiniLevel hp sh pr amp N M g hg)
  exact ⟨y,(hy N).1,(hy N).2.1,fun x hx => limitMem cs fun M => (hy M).2.2 x hx⟩

section
variable {p : ℕ} {S : Subgroup G} {g : G} {v w : Val}

theorem pro.fixesPow (h : pro p S) (hg : g ∈ S) (x : Qbar) :
    ∃ n : ℕ, (g^(p^n)) x = x := by
  obtain ⟨N,e⟩ := levelOpen (stabOpen x) 1 rfl
  obtain ⟨n,hn⟩ := h (red N) (opRed N) ⟨_,mem_map_of_mem _ hg⟩
  have k := congrArg Subtype.val hn
  change (red N g)^(p^n) = 1 at k
  exact ⟨n,e _ (by rw [map_one,map_pow,k])⟩

theorem pro.mu3 (h : pro 3 S) : mu S := by
  intro u hu
  apply fixed.mpr
  intro g hg
  by_cases un : u = 1
  · simp [un]
  rcases tri hu un (show (g u)^3 = 1 by rw [← map_pow,hu,map_one]) with e|e|e
  · exact (un (g.injective (e.trans (map_one g).symm))).elim
  · exact e
  obtain ⟨n,hn⟩ := h.fixesPow hg u
  suffices (g^(3^n)) u = g u from this.symm.trans hn
  obtain ⟨k,hk⟩ := (show Odd (3^n) from Odd.pow (by decide))
  have l (m : ℕ) : (g^(2*m)) u = u := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ,add_comm,pow_add,AlgEquiv.mul_apply,ih,sq,AlgEquiv.mul_apply,e,map_inv₀,e,inv_inv]
  rw [hk,add_comm,pow_add,AlgEquiv.mul_apply,l,pow_one]

theorem eigen (h : pro 3 S) {t : G} (ht : t ∈ S) {x : Qbar} (tx : t x ≠ x)
    (et : t (t (t x)) = x) {A : IF} (ax : x ∈ A) (atx : t x ∈ A) (attx : t (t x) ∈ A)
    (ma : ∀ u : Qbar, u^3 = 1 → u ∈ A) :
    ∃ a ∈ A, t (a^3) = a^3 ∧ t a ≠ a := by
  obtain ⟨u,hu⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar 3
  have un := hu.ne_one (by decide)
  have h3 := hu.pow_eq_one
  have f := fixed.mp (h.mu3 _ h3) t ht
  let a := x + u*t x + u^2*t (t x)
  let b := x + u^2*t x + u*t (t x)
  have ea : t a = u^2*a := by
    unfold a
    rw [map_add,map_add,map_mul,map_mul,map_pow,f,et]
    linear_combination -(t x + u*t (t x))*h3
  have eb : t b = u*b := by
    unfold b
    rw [map_add,map_add,map_mul,map_mul,map_pow,f,et]
    linear_combination -(t x)*h3
  have ua := ma u h3
  have aa : a ∈ A := A.add_mem (A.add_mem ax (A.mul_mem ua atx)) (A.mul_mem (pow_mem ua 2) attx)
  have ab : b ∈ A := A.add_mem (A.add_mem ax (A.mul_mem (pow_mem ua 2) atx)) (A.mul_mem ua attx)
  by_cases an : a = 0
  · refine ⟨b,ab,by rw [map_pow,eb,mul_pow,h3,one_mul],fun e => ?_⟩
    have bn : b = 0 := (mul_eq_zero.mp (show (u-1)*b = 0 by rw [sub_mul,one_mul,← eb,e,sub_self])).resolve_left
      (sub_ne_zero.mpr un)
    have u0 : u ≠ 0 := by intro e; simp [e] at h3
    apply tx
    apply t.injective
    unfold a at an
    unfold b at bn
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (mul_ne_zero u0 (sub_ne_zero.mpr un))
    linear_combination an - bn
  refine ⟨a,aa,by rw [map_pow,ea,mul_pow,← pow_mul,mul_comm 2 3,pow_mul,h3,one_pow,one_mul],?_⟩
  intro e
  exact (hu.pow_ne_one_of_pos_of_lt (show 2 ≠ 0 by decide) (by decide))
    (mul_right_cancel₀ an (ea.symm.trans (e.trans (one_mul a).symm)))


theorem cubicMove (h : pro 3 S) (hg : g ∈ S) (ne : g ≠ 1) :
    ∃ t ∈ S, ∃ n : ℕ, t = g^n ∧ ∃ a : Qbar, t (a^3) = a^3 ∧ t a ≠ a := by
  classical
  obtain ⟨x,hx⟩ : ∃ x : Qbar, g x ≠ x := by
    by_contra! k
    exact ne (AlgEquiv.ext k)
  have k := h.fixesPow hg x
  let i := Nat.find k
  have ip : i ≠ 0 := by
    intro l
    have e : (g^(3^i)) x = x := Nat.find_spec k
    rw [l,pow_zero,pow_one] at e
    exact hx e
  let t := g^(3^(i-1))
  have ht : t ∈ S := pow_mem hg _
  have tx : t x ≠ x := Nat.find_min k (show i-1 < i by omega)
  have et : t (t (t x)) = x := by
    change (t^2*t) x = x
    unfold t
    rw [← pow_succ,← pow_mul,← pow_succ,Nat.sub_add_cancel (by omega)]
    exact Nat.find_spec k
  obtain ⟨a,_,e,n⟩ := eigen h ht tx et (A := ⊤) (by simp) (by simp) (by simp) (by simp)
  exact ⟨t,ht,_,rfl,a,e,n⟩

theorem hensel3 (h : pro 3 S) (hg : g ∈ S) (gv : g ∈ D v)
    {x : Qbar} (hx : g (x^3) = x^3) (l : v (x^3-1) < v 3 ^ 3) : g x = x := by
  by_contra ne
  have xn : x ≠ 0 := by intro e; simp [e] at ne
  let u := ch g x
  have c : u^3 = 1 := by unfold u; rw [← map_pow]; exact (ch_fix (pow_ne_zero _ xn)).mpr hx
  have e : u^2 + u + 1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (show u ≠ 1 from mt (ch_fix xn).mp ne))
    linear_combination c
  have f := fixed.mp (h.mu3 _ c) g hg
  have a : g x = u*x := ch_apply g x
  have b : g (g x) = u^2*x := by rw [a,map_mul,f,a,sq,mul_assoc]
  have n : (x-1)*(g x-1)*(g (g x)-1) = x^3-1 := by
    rw [b,a]
    linear_combination (x-1)*x^2*c - (x-1)*x*e
  have eq (y) : v (g y-1) = v (y-1) := by simpa using memD.mp gv (y-1)
  rw [← n,map_mul,map_mul,eq,eq,eq,← sq,← pow_succ] at l
  have t := (pow_lt_pow_iff_left₀ zero_le zero_le (show 3 ≠ 0 by decide)).mp l
  have k : (x-1)+(g x-1)+(g (g x)-1) = -(3:Qbar) := by
    rw [b,a]
    linear_combination x*e
  have z := (v.map_add ((x-1)+(g x-1)) (g (g x)-1)).trans
    (max_le_max (v.map_add (x-1) (g x-1)) le_rfl)
  rw [k,v.map_neg,eq,eq,eq,max_self,max_self] at z
  exact t.not_ge z

theorem mal3 (h : pro 3 S) (hg : g ∈ S) (ne : g ≠ 1)
    (hv : above v p) (hw : above w p) (ep : v p = w p)
    (gv : g ∈ D v) (gw : g ∈ D w) : v = w := by
  obtain ⟨t,ht,n,rfl,a,ha,ta⟩ := cubicMove h hg ne
  have tv := (D v).pow_mem gv n
  have tw := (D w).pow_mem gw n
  have an : a ≠ 0 := by intro r; simp [r] at ta
  let T := D v ⊓ D w ⊓ stab (a^3)
  have cl : IsClosed (T : Set G) := ((dClosed v).inter (dClosed w)).inter (stabClosed _)
  by_contra k
  have sep : ¬∀ x ∈ fix T, v x = w x := by
    intro e
    obtain ⟨s,hs,l⟩ := conjugate cl hv hw ep e
    exact k (Valuation.ext fun x => (l x).trans (memD.mp hs.1.2 x))
  have h3 (r : Val) : 0 < r 3 := lt_of_le_of_ne zero_le ((map_ne_zero r).2 (by norm_num)).symm
  have a3 : 0 < v (a^3) := lt_of_le_of_ne zero_le ((map_ne_zero v).2 (pow_ne_zero _ an)).symm
  obtain ⟨x,hx,l,r⟩ := approxTwo hv hw ep sep
    (show a^3 ∈ fix T from fixed.mpr fun _ h' => h'.2)
    (one_mem _) (mul_pos (pow_pos (h3 v) 3) a3) (pow_pos (h3 w) 3)
  have tx := fixed.mp hx _ (show g^n ∈ T from ⟨⟨tv,tw⟩,ha⟩)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq x (show 0 < 3 by decide)
  have tz := hensel3 h ht tw (x := z) (by rw [hz,tx]) (by rw [hz]; exact r)
  have eq := hensel3 h ht tv (x := z/a) (by rw [div_pow,hz,map_div₀,tx,ha]) (by
    rw [div_pow,hz,div_sub_one (pow_ne_zero _ an),map_div₀,div_lt_iff₀ a3]; exact l)
  rw [map_div₀,tz] at eq
  have zn : z ≠ 0 := by
    intro e
    rw [← hz,e,zero_pow (by decide),zero_sub,Valuation.map_neg,map_one] at r
    exact r.not_ge (pow_le_one₀ zero_le (by simpa using vn w 3))
  rw [div_eq_mul_inv,div_eq_mul_inv] at eq
  exact ta (inv_injective (mul_left_cancel₀ zn eq))
end

/-! ## Finite tame actions -/

def Bi (X : Type) [Group X] :=
  ∃ a b : X, ∀ x : X, ∃ i j : ℕ, x = a^i*b^j

section
open IsLocalRing
variable {X : Type} [Group X] [Finite X] {R : Type} [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [MulSemiringAction X R]
  {p l : ℕ}

theorem cyclicAut (F : Type) [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    IsCyclic (RingAut F) := by
  let : Algebra (ZMod p) F := ZMod.algebra _ _
  let f : RingAut F →* (F ≃ₐ[ZMod p] F) := MonoidHom.mk' (fun g =>
    { g with
      commutes' := fun x => DFunLike.congr_fun (Subsingleton.elim
        (g.toRingHom.comp (algebraMap (ZMod p) F)) (algebraMap (ZMod p) F)) x })
    (fun _ _ => rfl)
  exact isCyclic_of_injective f (by intro a b h; ext x; exact DFunLike.congr_fun h x)

theorem Bi.ofHom {Y : Type} [Group Y] [IsCyclic Y] (f : X →* Y) (h : IsCyclic f.ker) :
    Bi X := by
  have : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  obtain ⟨a,ha⟩ := IsCyclic.exists_monoid_generator (α := f.ker)
  obtain ⟨b,hb⟩ := IsCyclic.exists_monoid_generator (α := f.range)
  obtain ⟨t,ht⟩ := f.rangeRestrict_surjective b
  refine ⟨a,t,fun x => ?_⟩
  obtain ⟨j,hj⟩ := hb (f.rangeRestrict x)
  change b^j = f.rangeRestrict x at hj
  rw [← ht,← map_pow] at hj
  have k : x*(t^j)⁻¹ ∈ f.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,show f (t^j) = f x from congrArg Subtype.val hj,
      mul_inv_cancel]
  obtain ⟨i,hi⟩ := ha ⟨_,k⟩
  exact ⟨i,j,by rw [show (a:X)^i = x*(t^j)⁻¹ from congrArg Subtype.val hi,inv_mul_cancel_right]⟩

omit [Finite X] in
theorem tameFaithful (hp : p.Prime) [CharP (ResidueField R) p]
    (hl : ¬ p ∣ l) (pr : IsPGroup l X)
    (faith : ∀ g : X, (∀ x : R, g • x = x) → g = 1)
    {u : R} (hu : Irreducible u) (g : X)
    (res : ∀ x : R, residue R (g • x) = residue R x)
    (a : Rˣ) (au : g • u = a.val * u) (ar : residue R a.val = 1) : g = 1 := by
  apply faith
  intro x
  by_contra ne
  let y := x - g • x
  have yn : y ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
  obtain ⟨n,b,hb⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible yn hu
  have aux (k : ℕ) : ∃ c : R, g^k • y = c * u^n ∧ residue R c = residue R b.val := by
    induction k with
    | zero => exact ⟨b,by rw [pow_zero,one_smul,hb],rfl⟩
    | succ k ih =>
      obtain ⟨c,e,hc⟩ := ih
      refine ⟨(g • c)*a.val^n,?_,by rw [map_mul,res,map_pow,ar,one_pow,mul_one,hc]⟩
      rw [pow_succ',mul_smul,e,smul_mul',smul_pow',au,mul_pow,mul_assoc]
  choose c hc hr using aux
  obtain ⟨m,hm⟩ := pr g
  have t : (∑ i ∈ Finset.range (l^m), c i) * u^n = 0 := by
    rw [Finset.sum_mul]
    simp_rw [← hc,y,smul_sub,← mul_smul,← pow_succ]
    rw [Finset.sum_range_sub' (fun i => g^i • x),hm,pow_zero,one_smul,sub_self]
  have e := congrArg (residue R) ((mul_eq_zero.mp t).resolve_right (pow_ne_zero n hu.ne_zero))
  simp only [map_sum,hr,Finset.sum_const,Finset.card_range,nsmul_eq_mul,map_zero] at e
  have bn := b.isUnit.map (residue R)
  exact hl (hp.dvd_of_dvd_pow ((CharP.cast_eq_zero_iff _ p _).mp
    ((mul_eq_zero.mp e).resolve_right bn.ne_zero)))


theorem biDvr (hp : p.Prime) [CharP (ResidueField R) p] [Finite (ResidueField R)]
    (hl : ¬ p ∣ l) (pr : IsPGroup l X)
    (faith : ∀ g : X, (∀ x : R, g • x = x) → g = 1) : Bi X := by
  have : Fact p.Prime := ⟨hp⟩
  have := cyclicAut (ResidueField R) p
  let f := MulSemiringAction.toRingAut X (ResidueField R)
  apply Bi.ofHom f
  obtain ⟨u,hu⟩ := IsDiscreteValuationRing.exists_irreducible R
  have r (g : f.ker) (x : R) : residue R (g.val • x) = residue R x :=
    DFunLike.congr_fun (MonoidHom.mem_ker.mp g.property) (residue R x)
  have t (g : f.ker) : ∃ a : Rˣ, g.val • u = a.val * u := by
    obtain ⟨a,e⟩ := IsDiscreteValuationRing.associated_of_irreducible R hu
      (hu.map (MulSemiringAction.toRingEquiv X R g.val))
    exact ⟨a,by rw [mul_comm]; exact e.symm⟩
  choose a ha using t
  let φ : f.ker →* (ResidueField R)ˣ := MonoidHom.mk'
    (fun g => Units.map (residue R).toMonoidHom (a g)) (by
      intro g h
      have e := ha (g*h)
      change (g.val*h.val) • u = _ at e
      rw [mul_smul,ha,smul_mul',ha,← mul_assoc] at e
      have k := mul_right_cancel₀ hu.ne_zero e
      apply Units.ext
      change residue R _ = residue R _ * residue R _
      rw [← k,map_mul,r,mul_comm])
  apply isCyclic_of_injective φ
  rw [← MonoidHom.ker_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro g hg
  apply Subtype.ext
  exact tameFaithful hp hl pr faith hu _ (r g) _ (ha g)
    (congrArg Units.val (MonoidHom.mem_ker.mp hg))
end

section
open NumberField IsDedekindDomain IsLocalRing
variable {K : Type} [Field K] [NumberField K] (v : Valuation K ℝ≥0)

omit [NumberField K] in
theorem integers (x : 𝓞 K) : v (x:K) ≤ 1 := by
  obtain ⟨y,e⟩ := IsIntegrallyClosed.isIntegral_iff.mp (show IsIntegral v.valuationSubring (x:K) from
    x.property.tower_top)
  rw [← e]
  exact y.property

def center : Ideal (𝓞 K) :=
  (maximalIdeal v.valuationSubring).comap
    ((algebraMap (𝓞 K) K).codRestrict v.valuationSubring.toSubring (integers v))

omit [NumberField K] in
theorem memCenter (x : 𝓞 K) : x ∈ center v ↔ v (x:K) < 1 :=
  Valuation.mem_maximalIdeal_iff K v (a := ⟨x,integers v x⟩)

instance centerPrime : (center v).IsPrime := by unfold center; infer_instance

theorem centerNe {p : ℕ} (hp : p.Prime) (vp : v p < 1) : center v ≠ ⊥ := by
  intro e
  have h := (memCenter v p).mpr (by simpa using vp)
  rw [e,Ideal.mem_bot] at h
  exact Nat.cast_ne_zero.mpr hp.ne_zero h

theorem ringAt (hn : center v ≠ ⊥) :
    HeightOneSpectrum.valuationSubringAtPrime K ⟨center v,inferInstance,hn⟩ =
      v.valuationSubring := by
  apply ValuationSubring.eq_of_le_of_ne_top
  · rintro x ⟨a,s,hs,rfl⟩
    change v ((a:K) * (s:K)⁻¹) ≤ 1
    rw [← div_eq_mul_inv]
    have e : v (s:K) = 1 := le_antisymm (integers v s)
      (not_lt.mp (mt (memCenter v _).mpr hs))
    rw [map_div₀,e,div_one]
    exact integers v a
  · rw [ne_eq,Valuation.valuationSubring_eq_top_iff,not_not]
    obtain ⟨x,hx,xn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    exact ⟨x,(map_ne_zero v).2 (fun k => xn (Subtype.ext k)),((memCenter v x).1 hx).ne⟩

theorem dvr (hn : center v ≠ ⊥) : IsDiscreteValuationRing v.valuationSubring := by
  rw [← ringAt v hn]
  suffices ∀ P : HeightOneSpectrum (𝓞 K), IsDiscreteValuationRing (P.valuationSubringAtPrime K) from
    this _
  intro P
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ P.ne_bot _

theorem finiteResField (hn : center v ≠ ⊥) : Finite (ResidueField v.valuationSubring) := by
  rw [← ringAt v hn]
  suffices ∀ P : HeightOneSpectrum (𝓞 K), Finite (ResidueField (P.valuationSubringAtPrime K)) from
    this _
  intro P
  have := Ideal.finiteQuotientOfFreeOfNeBot P.asIdeal P.ne_bot
  have : P.asIdeal.IsMaximal := P.isMaximal
  have : Finite P.asIdeal.ResidueField :=
    Finite.of_surjective _ P.asIdeal.bijective_algebraMap_quotient_residueField.2
  let e := IsLocalization.algEquiv P.asIdeal.primeCompl
    (Localization.AtPrime P.asIdeal) (P.valuationSubringAtPrime K)
  exact Finite.of_equiv P.asIdeal.ResidueField (ResidueField.mapAlgEquiv e).toEquiv

omit [NumberField K] in
theorem charRes {p : ℕ} (hp : p.Prime) (vp : v p < 1) :
    CharP (ResidueField v.valuationSubring) p := by
  rw [CharP.charP_iff_prime_eq_zero hp,← map_natCast (residue v.valuationSubring),
    residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff K v]
  simpa using vp
end


def rVal (v : Val) (K : IF) : Valuation K ℝ≥0 := v.comap K.val.toRingHom

section
variable {S : Subgroup G} {p l : ℕ} {v : Val} (K : IF) [Normal ℚ K]
abbrev res : G →* (K ≃ₐ[ℚ] K) := AlgEquiv.restrictNormalHom K

theorem resA (g : G) (x : K) : (res K g x : Qbar) = g (x:Qbar) :=
  g.restrictNormal_commutes K x

theorem kerRes : (res K).ker = K.fixingSubgroup := by
  ext g
  rw [MonoidHom.mem_ker,IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    have k := congrArg (fun a : K ≃ₐ[ℚ] K => (a ⟨x,hx⟩ : Qbar)) h
    exact (resA K g ⟨x,hx⟩).symm.trans k
  intro h
  ext x
  exact (resA K g x).trans (h _ x.property)

theorem opRes [FiniteDimensional ℚ K] : IsOpen ((res K).ker : Set G) := by
  rw [kerRes]; exact (isOpen_iff_finite K).mpr inferInstance

theorem subD (h : S ≤ D v) : S.map (res K) ≤
    (rVal v K).valuationSubring.decompositionSubgroup ℚ := by
  rintro _ ⟨g,hg,rfl⟩
  let A := (rVal v K).valuationSubring
  have k (x : K) : res K g x ∈ A ↔ x ∈ A := by
    change v (res K g x : Qbar) ≤ 1 ↔ v (x:Qbar) ≤ 1
    rw [resA,memD.mp (h hg)]
  apply MulAction.mem_stabilizer_iff.mpr
  ext x
  change x ∈ res K g • (A : Set K) ↔ x ∈ A
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨y,hy,rfl⟩; exact (k y).mpr hy
  intro hx
  exact ⟨(res K g)⁻¹ x,(k _).mp (by simpa),by change res K g ((res K g)⁻¹ x) = x; simp⟩

theorem localBi [FiniteDimensional ℚ K] (hv : above v p) (lp : ¬p ∣ l)
    (h : S ≤ D v) (pr : pro l S) : Bi (S.map (res K)) := by
  let A := (rVal v K).valuationSubring
  let X := S.map (res K)
  have : NumberField K := NumberField.mk
  have vp : rVal v K p < 1 := by
    change v ((p:K):Qbar) < 1
    simpa using hv.2
  have n := centerNe (rVal v K) hv.1 vp
  let : IsDiscreteValuationRing A := dvr _ n
  have : Finite (IsLocalRing.ResidueField A) := finiteResField _ n
  have : CharP (IsLocalRing.ResidueField A) p := charRes _ hv.1 vp
  let : MulSemiringAction X A := MulSemiringAction.compHom A (inclusion (subD K h))
  refine biDvr (R := A) hv.1 lp (pr _ (opRes K)) ?_
  intro g hg
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  have k (y : K) (hy : y ∈ A) : g.val y = y :=
    congrArg (fun a : A => (a:K)) (hg ⟨y,hy⟩)
  rcases A.mem_or_inv_mem x with a|a
  · exact k _ a
  have e := k _ a
  rw [map_inv₀,inv_inj] at e
  exact e
end

/-! ## Detecting independence on finite sets -/

theorem finiteLevel {W : Set G} (o : IsOpen W) (h : (1:G) ∈ W) :
    ∃ K : IF, FiniteDimensional ℚ K ∧ _root_.Normal ℚ K ∧ (K.fixingSubgroup : Set G) ⊆ W :=
  (krullTopology_mem_nhds_one_iff_of_normal _ _ _).mp (o.mem_nhds h)

def twoTest (S : Subgroup G) :=
  ∀ W : Set G, IsOpen W → 1 ∈ W → ∃ a ∈ S, ∃ b ∈ S, ∀ x ∈ S, ∃ i j : ℕ, (a^i*b^j)⁻¹*x ∈ W

theorem localTest {v : Val} {p l : ℕ} {S : Subgroup G}
    (hv : above v p) (lp : ¬p ∣ l) (h : S ≤ D v) (pr : pro l S) : twoTest S := by
  intro W o hw
  obtain ⟨K,hk,nk,le⟩ := finiteLevel o hw
  obtain ⟨u,w,t⟩ := localBi K hv lp h pr
  obtain ⟨a,ha,ea⟩ := u.property
  obtain ⟨b,hb,eb⟩ := w.property
  refine ⟨a,ha,b,hb,fun x hx => ?_⟩
  obtain ⟨i,j,k⟩ := t ⟨_,mem_map_of_mem _ hx⟩
  have e : res K x = u.val^i*w.val^j := congrArg Subtype.val k
  refine ⟨i,j,le ?_⟩
  rw [SetLike.mem_coe,← kerRes,MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_pow,map_pow,ea,eb,e,inv_mul_cancel]

theorem twoTest.map {S : Subgroup G} (test : twoTest S) (e : G ≃* G) (ce : Continuous e) :
    twoTest (S.map e.toMonoidHom) := by
  intro W o h
  obtain ⟨a,ha,b,hb,t⟩ := test (e ⁻¹' W) (o.preimage ce) (by simpa)
  refine ⟨e a,mem_map_of_mem _ ha,e b,mem_map_of_mem _ hb,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,j,hij⟩ := t x hx
  exact ⟨i,j,by simpa using hij⟩

theorem openTests {ι : Type} [Finite ι] (u : ι → Qbar) :
    IsOpen {g : G | ∀ i, g (u i) = u i} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => (lc _).isOpen_fiber _

theorem twoTest.points {S : Subgroup G} (test : twoTest S)
    {ι : Type} [Finite ι] (u : ι → Qbar) :
    ∃ a ∈ S, ∃ b ∈ S, ∀ x ∈ S, ∃ i j : ℕ, ∀ t, x (u t) = (a^i*b^j) (u t) := by
  obtain ⟨a,ha,b,hb,h⟩ := test _ (openTests u) (fun _ => rfl)
  refine ⟨a,ha,b,hb,fun x hx => ?_⟩
  obtain ⟨i,j,t⟩ := h x hx
  refine ⟨i,j,fun k => ?_⟩
  have f : (a^i*b^j)⁻¹ (x (u k)) = u k := t k
  simpa using congrArg (a^i*b^j) f

def orbAct (S : Subgroup G) (x : Qbar) : S →* Equiv.Perm (orb S x) := by
  have t (g : S) (y : orb S x) : g.val y ∈ orb S x := by
    obtain ⟨z,hz⟩ := y.property
    exact ⟨g*z,congrArg g.val hz⟩
  exact MonoidHom.mk' (fun g =>
    ⟨fun y => ⟨_,t g y⟩,fun y => ⟨_,t g⁻¹ y⟩,
      fun y => Subtype.ext (show g.val⁻¹ (g.val y) = _ by simp),
      fun y => Subtype.ext (show g.val (g.val⁻¹ y) = _ by simp)⟩)
    (fun _ _ => rfl)

theorem Bi.cube {X : Type} [Group X] [Finite X] (h : Bi X) (e : ∀ x : X, x^3 = 1) :
    ∀ x y : X, x*y = y*x := by
  obtain ⟨a,b,t⟩ := h
  have f (x : X) (i : ℕ) : x^i = x^(i%3) := by
    conv => lhs; rw [← Nat.mod_add_div i 3,pow_add,pow_mul,e,one_pow,mul_one]
  have k : Nat.card X ≤ 3^2 := by
    have l := Nat.card_le_card_of_surjective
      (fun p : Fin 3 × Fin 3 => a^(p.1.val)*b^(p.2.val)) (by
        intro x
        obtain ⟨i,j,u⟩ := t x
        exact ⟨(⟨i%3,by omega⟩,⟨j%3,by omega⟩),by simpa [← f] using u.symm⟩)
    simpa [Nat.card_prod,sq] using l
  have pr : IsPGroup 3 X := fun x => ⟨1,by simpa using e x⟩
  obtain ⟨n,hn⟩ := pr.exists_card_eq
  by_cases h' : n = 2
  · rw [h'] at hn
    have := IsPGroup.isMulCommutative_of_card_eq_prime_sq hn
    exact fun x y => mul_comm' x y
  have n1 : n ≤ 1 := by
    rw [hn,Nat.pow_le_pow_iff_right (by decide : 1 < 3)] at k
    omega
  have : IsCyclic X := isCyclic_of_card_dvd_prime (p := 3) (by
    rw [hn]; simpa using (pow_dvd_pow 3 n1))
  exact fun x y => mul_comm' x y


theorem twoTest.cube {S : Subgroup G} (h : twoTest S) : cubeTest S := by
  intro x e s hs t ht
  let f := orbAct S x
  have k : ∀ u : f.range, u^3 = 1 := by
    rintro ⟨_,g,rfl⟩
    apply Subtype.ext
    change (f g)^3 = 1
    rw [← map_pow]
    ext ⟨y,a,ha⟩
    have z := e _ (a⁻¹*g*a).property
    change (g.val^3) y = y
    rw [← ha]
    have b : ((a.val⁻¹*g.val*a.val)^3) x = x := z
    rw [show (a.val⁻¹*g.val*a.val)^3 = a.val⁻¹*g.val^3*a.val by simp only [pow_succ,pow_zero]; group] at b
    simpa [AlgEquiv.mul_apply] using congrArg a.val b
  have b : Bi f.range := by
    obtain ⟨a,ha,b,hb,c⟩ := h.points (fun y : orb S x => y.val)
    refine ⟨f.rangeRestrict ⟨a,ha⟩,f.rangeRestrict ⟨b,hb⟩,?_⟩
    rintro ⟨_,g,rfl⟩
    obtain ⟨i,j,m⟩ := c _ g.property
    refine ⟨i,j,?_⟩
    rw [← map_pow,← map_pow,← map_mul]
    apply Subtype.ext
    apply Equiv.ext
    exact fun y => Subtype.ext (m y)
  have r := b.cube k (f.rangeRestrict ⟨s,hs⟩) (f.rangeRestrict ⟨t,ht⟩)
  exact congrArg (fun z : f.range => (z.val (⟨x,1,rfl⟩ : orb S x)).val) r

section
variable {p l : ℕ} {v : Val} {S H : Subgroup G} {x : Qbar}

theorem ample.index (h : ample l S H) (T : Subgroup G) (ot : IsOpen (T : Set G))
    (st : S ≤ T) : ¬ l ∣ T.relIndex H := by
  obtain ⟨N,k⟩ := levelOpen ot 1 (one_mem T)
  have le : (red N).ker ≤ T :=
    fun g hg => k _ (by rw [map_one]; exact (MonoidHom.mem_ker.mp hg).symm)
  intro d
  apply h (red N) (opRed N)
  rw [← relIndex_comap,comap_map_eq]
  exact d.trans (relIndex_dvd_of_le_left H (sup_le st le))

theorem orbCard (H : Subgroup G) (x : Qbar) :
    Nat.card (orb H x) = (stab x).relIndex H :=
  Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H x)

theorem ample.orbit (h : ample l S H) (hx : x ∈ fix S) : ¬ l ∣ Nat.card (orb H x) := by
  rw [orbCard]
  exact h.index _ (stabOpen _) fun g hg => fixed.mp hx _ hg

theorem ratFix : fix ⊤ = ⊥ := by
  have h := fixedField_fixingSubgroup (⊥ : IF)
  rwa [IntermediateField.fixingSubgroup_bot] at h

theorem integralVal (hv : above v p) (hx : x ∈ fix (D v)) (xn : x ≠ 0) :
    ∃ z : ℤ, v x = v p ^ z := by
  obtain ⟨y,hy,e⟩ := immediate (S := ⊤) (by simp) hv (x := x) (by rw [top_inf_eq]; exact hx)
  rw [ratFix,IntermediateField.mem_bot] at hy
  obtain ⟨r,rfl⟩ := hy
  rw [← e]
  refine vr v hv.1 hv.2 r ?_
  rintro rfl
  rw [map_zero,map_zero] at e
  exact ((map_ne_zero v).mpr xn) e.symm

theorem denom (hv : above v p) (a : ample l S (D v)) (hx : x ∈ fix S) (xn : x ≠ 0) :
    ∃ n : ℕ, ¬ l ∣ n ∧ ∃ z : ℤ, v x ^ n = v p ^ z := by
  classical
  let : Fintype (orb (D v) x) := Fintype.ofFinite _
  have f (y : orb (D v) x) : v y = v x := by
    obtain ⟨g,hg⟩ := y.property
    rw [← hg]; exact memD.mp g.property x
  have nz : (∏ y : orb (D v) x, (y:Qbar)) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    fun y _ => (map_ne_zero v).mp (by rw [f]; exact (map_ne_zero v).mpr xn)
  obtain ⟨z,hz⟩ := integralVal hv (orbNorm _ _) nz
  refine ⟨_,a.orbit hx,z,?_⟩
  simpa only [map_prod,f,Finset.prod_const,Finset.card_univ,Nat.card_eq_fintype_card] using hz

theorem denomDvd (hv : above v p) (hl : l.Prime) (a : ample l S (D v))
    (hx : x ∈ fix S) {d k : ℕ} (hd : l ∣ d) (e : v x ^ d = v p ^ k)
    (dn : d ≠ 0) : l ∣ k := by
  have xn : x ≠ 0 := by
    intro t; rw [t,map_zero,zero_pow dn] at e
    exact (pow_ne_zero k hv.pos.ne') e.symm
  obtain ⟨n,hn,z,ez⟩ := denom hv a hx xn
  have k' : (k:ℤ)*n = z*d := by
    apply (zpow_right_strictAnti₀ hv.pos hv.2).injective
    dsimp only
    rw [zpow_mul,zpow_natCast,zpow_natCast,← e,← pow_mul,mul_comm,pow_mul,ez,zpow_mul,zpow_natCast]
  have t : (l:ℤ) ∣ (k:ℤ)*n := by
    rw [k']; exact dvd_mul_of_dvd_right (by exact_mod_cast hd) _
  exact (hl.dvd_mul.mp (by exact_mod_cast t : l ∣ k*n)).resolve_right hn


theorem orbBound (hp : p.Prime) (pr : pro p S) (x : Qbar)
    (h : Nat.card (orb S x) < p) : x ∈ fix S := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨N,k⟩ := levelOpen (stabOpen x) 1 rfl
  have le : (red N).ker ≤ stab x :=
    fun g hg => k _ (by rw [map_one]; exact (MonoidHom.mem_ker.mp hg).symm)
  have d := relIndex_dvd_of_le_left S le
  obtain ⟨n,e⟩ := (pr _ (opRed N)).exists_card_eq
  rw [relIndex_ker,e,← orbCard] at d
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp d
  have t : i = 0 := by
    by_contra j
    exact h.not_ge (by rw [hi]; exact le_self_pow₀ hp.one_lt.le j)
  rw [t,pow_zero] at hi
  have := (Nat.card_eq_one_iff_unique.mp hi).1
  exact fixed.mpr fun g hg => congrArg Subtype.val
    (Subsingleton.elim (⟨_,Set.mem_range_self (⟨g,hg⟩ : S)⟩ : orb S x) ⟨x,1,rfl⟩)

open Polynomial in
theorem rootsBound (n : ℕ) (x : Qbar) : (nthRootsFinset n x).card ≤ n := by
  classical
  unfold nthRootsFinset
  exact (Multiset.toFinset_card_le _).trans (card_nthRoots n x)

open Polynomial in
theorem pro.root (hp : p.Prime) (pr : pro p S) {n : ℕ} (hn : 0 < n) (np : n < p)
    (h : x^n ∈ fix S) : x ∈ fix S := by
  apply orbBound hp pr
  have f : orb S x ⊆ (nthRootsFinset n (x^n) : Set Qbar) := by
    rintro _ ⟨g,rfl⟩
    rw [Finset.mem_coe,mem_nthRootsFinset hn]
    exact (map_pow g.val x n).symm.trans (fixed.mp h _ g.property)
  exact (Set.ncard_le_ncard f).trans_lt (by rw [Set.ncard_coe_finset]
                                            exact (rootsBound ..).trans_lt np)

open Polynomial in
theorem pro.mu (hp : p.Prime) (pr : pro p S) (h : x^p = 1) : x ∈ fix S := by
  classical
  by_cases hx : x = 1
  · simp [hx]
  apply orbBound hp pr
  have k := hp.pos
  have f : orb S x ⊆ ((nthRootsFinset p (1:Qbar)).erase 1 : Set Qbar) := by
    rintro _ ⟨g,rfl⟩
    rw [Finset.mem_coe,Finset.mem_erase,mem_nthRootsFinset k]
    exact ⟨by simpa,by simp [← map_pow,h]⟩
  apply (Set.ncard_le_ncard f).trans_lt
  rw [Set.ncard_coe_finset,Finset.card_erase_of_mem ((mem_nthRootsFinset k _).mpr (one_pow _))]
  have := rootsBound p 1
  omega

theorem vpowers (hp : p.Prime) (v : Val) (u : Qbar) (hu : v u ≤ 1) :
    v (u^p-1-(u-1)^p) ≤ v p := by
  let w := u - 1
  have t : v w ≤ 1 := v.map_sub_le hu (map_one _).le
  let s := (Finset.range (p+1)).erase p
  let f := fun i => w^i * (p.choose i : Qbar)
  have h : ∑ i ∈ Finset.range (p+1), f i = u^p := by
    have l := add_pow w 1 p
    simpa [f,w] using l.symm
  have op : 0 ∈ s := Finset.mem_erase.mpr ⟨hp.ne_zero.symm,by simp⟩
  have e : (∑ i ∈ s.erase 0, f i) = u^p-1-(u-1)^p := by
    have e1 := Finset.sum_erase_add _ f op
    have e2 := Finset.sum_erase_add _ f (Finset.mem_range.mpr (Nat.lt_succ_self p))
    rw [h] at e2
    have j : f p = (u-1)^p := by simp [f,w]
    have k : f 0 = 1 := by simp [f]
    rw [j] at e2
    rw [k] at e1
    unfold s at *
    linear_combination e1 + e2
  rw [← e]
  apply v.map_sum_le
  intro i hi
  obtain ⟨ni,h'⟩ := Finset.mem_erase.mp hi
  obtain ⟨ne,h''⟩ := Finset.mem_erase.mp h'
  obtain ⟨m,e⟩ := hp.dvd_choose_self ni (lt_of_le_of_ne (Nat.le_of_lt_succ
    (Finset.mem_range.mp h'')) ne)
  unfold f
  rw [e,Nat.cast_mul,map_mul,map_pow,map_mul]
  exact (mul_le_of_le_one_left' (pow_le_one₀ zero_le t)).trans
    (mul_le_of_le_one_right' (vn v _))


theorem digitUnit (h : above v p) (a b : Fin p) (ne : a ≠ b) :
    v ((a.val:Qbar) - b.val) = 1 := by
  have aux (i j : Fin p) (k : j.val < i.val) : v ((i.val:Qbar) - j.val) = 1 := by
    rw [← Nat.cast_sub k.le]
    exact vunit v h.1 h.2 (fun d => (Nat.le_of_dvd (by omega) d).not_gt (by omega))
  rcases lt_or_gt_of_ne ne with h'|h'
  · rw [v.map_sub_swap]; exact aux b a h'
  exact aux a b h'

abbrev Dig (p : ℕ) := Fin p × Fin p × Fin p
def digit (u : Qbar) (i : Dig p) :=
  1 + u*(i.1.val + u*(i.2.1.val + u*i.2.2.val))

theorem digitVal {u : Qbar} (hu : v u < 1) (i : Dig p) : v (digit u i) = 1 := by
  have t (a : ℕ) (x : Qbar) (hx : v x ≤ 1) : v (a+u*x) ≤ 1 := by
    refine (v.map_add _ _).trans (max_le (vn v _) ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_right' hx).trans hu.le
  apply (v.map_eq_of_sub_lt (x := 1) ?_).trans (map_one v)
  rw [digit,add_sub_cancel_left,map_mul,map_one]
  exact (mul_le_of_le_one_right' (t _ _ (t _ _ (vn v _)))).trans_lt hu

theorem digitDiff (hv : above v p) {u : Qbar} (hu : v u < 1)
    (i j : Dig p) (ne : i ≠ j) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ v (digit u i - digit u j) = v u ^ k := by
  have bound (a b : ℕ) : v ((a:Qbar)-b) ≤ 1 := v.map_sub_le (vn v a) (vn v b)
  have eq (a b : Fin p) (h : a ≠ b) (x) (hx : v x ≤ 1) :
      v ((a.val:Qbar)-b.val+u*x) = 1 := by
    have e := digitUnit hv a b h
    apply (v.map_eq_of_sub_lt ?_).trans e
    rw [add_sub_cancel_left,e,map_mul]
    exact (mul_le_of_le_one_right' hx).trans_lt hu
  rw [show digit u i - digit u j =
    u*((i.1.val:Qbar)-j.1.val+u*((i.2.1.val:Qbar)-j.2.1.val+u*((i.2.2.val:Qbar)-j.2.2.val)))
    by unfold digit; ring,map_mul]
  by_cases a : i.1 = j.1
  · rw [a,sub_self,zero_add,map_mul]
    by_cases b : i.2.1 = j.2.1
    · have c : i.2.2 ≠ j.2.2 := fun c => ne (Prod.ext a (Prod.ext b c))
      refine ⟨3,by decide,by decide,?_⟩
      rw [b,sub_self,zero_add,map_mul,digitUnit hv _ _ c,mul_one]
      ring
    exact ⟨2,by decide,by decide,by rw [eq _ _ b _ (bound _ _),mul_one,sq]⟩
  refine ⟨1,le_rfl,by decide,?_⟩
  have l := (mul_le_of_le_one_right' (a := v u) (bound i.2.2.val j.2.2.val)).trans hu.le
  rw [← map_mul] at l
  rw [eq _ _ a _ ((v.map_add ..).trans (max_le (bound _ _) l)),mul_one,pow_one]

theorem noPower (hv : above v p) (hp : 5 ≤ p) (a : ample p S (D v))
    {u : Qbar} (hu : v u ^ (p-1) = v p) {k : ℕ} (k1 : 1 ≤ k) (k3 : k ≤ 3)
    {z : Qbar} (hz : z ∈ fix S) (vz : v z = 1) (eq : v (z^p-1) = v u^k) : False := by
  have t : v u < 1 := by
    apply lt_of_not_ge
    intro h
    exact hv.2.not_ge (hu ▸ one_le_pow₀ h)
  have t' : 0 < v u := by
    by_contra! e
    rw [le_antisymm e zero_le,zero_pow (by omega)] at hu
    exact hv.pos.ne hu
  have l : v p < v (z^p-1) := by
    rw [eq,← hu]
    exact pow_right_strictAnti₀ t' t (show k < p-1 by omega)
  have f := v.map_eq_of_sub_lt (x := z^p-1) (y := (z-1)^p) (by
    rw [v.map_sub_swap]; exact (vpowers hv.1 v z vz.le).trans_lt l)
  rw [eq,map_pow] at f
  have d := denomDvd hv hv.1 a (sub_mem hz (one_mem _)) (dvd_mul_right p (p-1))
    (k := k) (by rw [pow_mul,f,← pow_mul,mul_comm k,pow_mul,hu]) (by
      exact mul_ne_zero hv.1.ne_zero (by omega))
  exact (Nat.le_of_dvd k1 d).not_gt (by omega)


theorem wild (hv : above v p) (hp : 5 ≤ p) (a : ample p S (D v))
    (pr : pro p S) (t : twoTest S) : False := by
  classical
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (p:Qbar) (show 0 < p-1 by omega)
  have fu := pro.root hv.1 pr (show 0 < p-1 by omega) (by omega)
    (x := u) (by rw [hu]; exact natCast_mem _ _)
  have eu : v u ^ (p-1) = v p := by rw [← map_pow,hu]
  have lu : v u < 1 := lt_of_not_ge fun k => hv.2.not_ge (eu ▸ one_le_pow₀ k)
  choose z hz using fun i : Dig p => IsAlgClosed.exists_pow_nat_eq (digit u i) hv.1.pos
  have vz (i) : v (z i) = 1 := by
    apply (pow_left_inj₀ zero_le zero_le hv.1.ne_zero).mp
    rw [← map_pow,hz,digitVal lu,one_pow]
  have zn (i) : z i ≠ 0 := fun e => by simpa [e] using vz i
  obtain ⟨g,hg,h,hh,r⟩ := t.points z
  let F := Polynomial.nthRootsFinset p (1:Qbar)
  have m (s : G) (hs : s ∈ S) (i) : ch s (z i) ∈ F := by
    rw [Polynomial.mem_nthRootsFinset hv.1.pos,← map_pow]
    apply (ch_fix (pow_ne_zero _ (zn _))).mpr
    rw [hz]
    simp only [digit,map_add,map_mul,map_natCast,map_one,fixed.mp fu s hs]
  let f := fun i => ((⟨_,m g hg i⟩ : F),(⟨_,m h hh i⟩ : F))
  have inj : Injective f := by
    intro i j ij
    have pi : ch g (z i) = ch g (z j) := congrArg (fun a => a.1.val) ij
    have pj : ch h (z i) = ch h (z j) := congrArg (fun a => a.2.val) ij
    let x := z i/z j
    have fx (s : G) (k : ch s (z i) = ch s (z j)) (n : ℕ) : (s^n) x = x := by
      have q : s x = x := (ch_fix (div_ne_zero (zn i) (zn j))).mp
        (by rw [map_div₀,k,div_self ((map_ne_zero _).mpr (zn _))])
      exact (stab x).pow_mem q n
    have k : x ∈ fix S := by
      apply fixed.mpr
      intro y hy
      obtain ⟨b,c,q⟩ := r y hy
      change y (z i/z j) = _
      rw [map_div₀,q i,q j,← map_div₀,AlgEquiv.mul_apply,fx h pj,fx g pi]
    by_contra ne
    obtain ⟨l,l1,l3,e⟩ := digitDiff hv lu i j ne
    refine noPower hv hp a eu l1 l3 k (by unfold x; rw [map_div₀,vz,vz,div_one]) ?_
    have dj : digit u j ≠ 0 := by rw [← hz]; exact pow_ne_zero _ (zn _)
    unfold x
    rw [div_pow,hz,hz,div_sub_one dj,map_div₀,digitVal lu,div_one,e]
  have k := Nat.card_le_card_of_injective f inj
  simp only [Dig,Fintype.card_prod,Nat.card_eq_fintype_card,Fintype.card_coe,Fintype.card_fin] at k
  have c : F.card ≤ p := rootsBound _ _
  exact (Nat.mul_le_mul c c |>.trans' k).not_gt
    (lt_mul_of_one_lt_left (by positivity) hv.1.one_lt)
end

section Prime
open NumberField
variable {p : ℕ} {v w : Val}

theorem centerOver {F : Type} [Field F] [NumberField F] (r : Valuation F ℝ≥0)
    (hp : p.Prime) (vp : r p < 1) : (center r).LiesOver (Ideal.span {(p:ℤ)}) := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  apply (Int.ideal_span_isMaximal_of_prime p).eq_of_le (Ideal.IsPrime.ne_top inferInstance)
  rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_under,memCenter]
  simpa using vp

theorem centerEq (K : IF) [NumberField K] (hv : above v p) (hw : above w p)
    (e : v p = w p) (eq : center (rVal v K) = center (rVal w K)) :
    ∀ x ∈ K, v x = w x := by
  have vp : rVal v K p < 1 := by
    change v ((p:K):Qbar) < 1; simpa using hv.2
  have wp : rVal w K p < 1 := by
    change w ((p:K):Qbar) < 1; simpa using hw.2
  have a := ringAt _ (centerNe _ hv.1 vp)
  have b := ringAt _ (centerNe _ hw.1 wp)
  have d : (rVal v K).valuationSubring = (rVal w K).valuationSubring :=
    a.symm.trans ((congrArg (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime K)
      (by ext1; exact eq)).trans b)
  apply absK_sep hv e
  rw [AbsoluteValue.isEquiv_iff_lt_one_iff]
  intro x
  have k : rVal v K x < rVal v K 1 ↔ rVal w K x < rVal w K 1 :=
    ((Valuation.isEquiv_iff_valuationSubring _ _).mpr d).lt_iff_lt
  rw [map_one,map_one] at k
  change (rVal v K x:ℝ) < 1 ↔ (rVal w K x:ℝ) < 1
  exact_mod_cast k

variable (K : IF) [FiniteDimensional ℚ K] [Normal ℚ K]

omit [FiniteDimensional ℚ K] in
theorem centerStab (g : G) :
    res K g ∈ MulAction.stabilizer _ (center (rVal v K)) ↔
    center (rVal v K) = center (rVal (pull v g) K) := by
  rw [MulAction.mem_stabilizer_iff,smul_eq_iff_eq_inv_smul]
  have k : (res K g)⁻¹ • center (rVal v K) = center (rVal (pull v g) K) := by
    ext x
    rw [Ideal.mem_inv_pointwise_smul_iff,memCenter,memCenter]
    change v (res K g (x:K) : Qbar) < 1 ↔ v (g (x:Qbar)) < 1
    rw [resA]
  rw [k]

theorem imageD (hv : above v p) :
    (D v).map (res K) = MulAction.stabilizer _ (center (rVal v K)) := by
  have : NumberField K := NumberField.mk
  ext g
  obtain ⟨g,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := K) Qbar g
  rw [centerStab]
  constructor
  · rintro ⟨s,hs,ks⟩
    ext x
    rw [memCenter,memCenter]
    change v (x:Qbar) < 1 ↔ v (g (x:Qbar)) < 1
    change res K s = res K g at ks
    rw [← resA K g (x:K),← ks,resA,memD.mp hs]
  intro eq
  have l := centerEq K hv (hv.pull g) (by simp) eq
  obtain ⟨s,hs,k⟩ := conjugate (fixingSubgroup_isClosed K) hv (hv.pull g) (by simp)
    (by unfold fix; rw [fixedField_fixingSubgroup]; exact l)
  refine ⟨g*s,fun x => (k x).symm,?_⟩
  rw [← kerRes,MonoidHom.mem_ker] at hs
  rw [map_mul,hs,mul_one]
end Prime


section
open IsCyclotomicExtension NumberField
variable {v : Val} {S : Subgroup G} {p : ℕ}

theorem cycloOrder {n : ℕ} [NeZero n] (K : IF) [FiniteDimensional ℚ K]
    [NumberField K] [IsCyclotomicExtension {n} ℚ K] [Normal ℚ K]
    (hv : above v p) (hn : p.Coprime n) :
    Nat.card ((D v).map (res K)) = orderOf (ZMod.unitOfCoprime p hn) := by
  have : Fact p.Prime := ⟨hv.1⟩
  have vp : rVal v K p < 1 := by
    change v ((p:K):Qbar) < 1; simpa using hv.2
  have := centerOver (rVal v K) hv.1 vp
  have := (centerPrime _).isMaximal (centerNe _ hv.1 vp)
  have h := IsCyclotomicExtension.Rat.galEquivZMod_stabilizer n K p (center (rVal v K)) hn
  rw [imageD K hv,← Nat.card_zpowers,← h,MulEquiv.mapSubgroup_apply,card_map_of_injective]
  exact (IsCyclotomicExtension.Rat.galEquivZMod n K).injective

theorem highOrder (hp : p.Prime) (h : 5 ≤ p) :
    ∃ n : ℕ, ∃ c : p.Coprime (3^(n+1)), 3 ∣ orderOf (ZMod.unitOfCoprime p c) := by
  let n := p^2
  have c : p.Coprime (3^(n+1)) :=
    (hp.coprime_iff_not_dvd.mpr (show ¬p ∣ 3 from fun d => by
      have := Nat.le_of_dvd (by decide : 0 < 3) d; omega)).pow_right _
  let x := ZMod.unitOfCoprime p c
  refine ⟨n,c,?_⟩
  change 3 ∣ orderOf x
  by_contra e
  have d := orderOf_dvd_card (x := x)
  rw [ZMod.card_units_eq_totient,Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)] at d
  have f := ((Nat.prime_three.coprime_iff_not_dvd.mpr e).symm.pow_right n).dvd_of_dvd_mul_left d
  have t := congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp f)
  change (p : ZMod (3^(n+1)))^2 = 1 at t
  rw [← Nat.cast_pow,← Nat.cast_one (R := ZMod (3^(n+1))),ZMod.natCast_eq_natCast_iff'] at t
  have l : p^2 < 3^(n+1) := Nat.lt_two_pow_self.trans_le
    ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) n).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have l' : 1 < p^2 := one_lt_pow₀ hp.one_lt (by decide)
  rw [Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt (l'.trans l)] at t
  exact l'.ne' t

theorem unitDirection (hv : above v p) (hp : 5 ≤ p) (a : ample 3 S (D v)) :
    ∃ y : Qbar, v y = 1 ∧ y^3 ∈ fix S ∧ y ∉ fix S := by
  by_contra! b
  have f (m : ℕ) (x : Qbar) (e : x^(3^m) = 1) : x ∈ fix S := by
    induction m generalizing x with
    | zero => simp only [pow_zero,pow_one] at e; rw [e]; exact one_mem _
    | succ m ih =>
      have h : v x = 1 := (pow_left_inj₀ zero_le zero_le (show 3^(m+1) ≠ 0 by positivity)).mp
        (by rw [← map_pow,e,map_one,one_pow])
      exact b x h (ih _ (by rw [← pow_mul,mul_comm,← pow_succ,e]))
  obtain ⟨n,c,hc⟩ := highOrder hv.1 hp
  obtain ⟨x,hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar (3^(n+1))
  let K := IntermediateField.adjoin ℚ ({x} : Set Qbar)
  have : FiniteDimensional ℚ K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : NumberField K := NumberField.mk
  have : IsCyclotomicExtension {3^(n+1)} ℚ K := by
    change IsCyclotomicExtension {3^(n+1)} ℚ K.toSubalgebra
    unfold K
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic x)]
    exact hx.adjoin_isCyclotomicExtension ℚ
  have := IsCyclotomicExtension.isGalois {3^(n+1)} ℚ K
  have l : K ≤ fix S := IntermediateField.adjoin_simple_le_iff.mpr (f _ _ hx.pow_eq_one)
  have k : S.map (res K) = ⊥ := by
    rw [eq_bot_iff,map_le_iff_le_comap,MonoidHom.comap_bot,kerRes]
    exact fun g hg => (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun y hy =>
      fixed.mp (l hy) _ hg
  have d := a _ (opRes K)
  rw [k,relIndex_bot_left,cycloOrder K hv c] at d
  exact d hc


theorem deep (hv : above v p) (sh : S ≤ D v) (a : ample 3 S (D v)) (N : Level) :
    ∃ x ∈ S ⊓ L N, x ≠ 1 := by
  classical
  by_contra! t
  have i : Injective (fun x : S => red N x) := by
    intro x y e
    apply Subtype.ext
    apply inv_mul_eq_one.mp
    apply t _ ⟨S.mul_mem (S.inv_mem x.property) y.property,?_⟩
    change x.val⁻¹ * y.val ∈ L N
    rw [← QuotientGroup.ker_mk' (L N),MonoidHom.mem_ker,map_mul,map_inv]
    exact inv_mul_eq_one.mpr e
  have := Finite.of_injective _ i
  let : Fintype S := Fintype.ofFinite S
  let d := Fintype.card S
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (p:Qbar) (show 0 < 3^d by positivity)
  let b := ∏ g : S, (g.val x)
  have hb : b ∈ fix S := by
    apply fixed.mpr
    intro g hg
    unfold b
    rw [map_prod]
    exact Equiv.prod_comp (Equiv.mulLeft (⟨g,hg⟩ : S)) (fun s => s.val x)
  have eb : v b = v x ^ d := by
    unfold b d
    simp only [map_prod,fun g : S => memD.mp (sh g.property) x,Finset.prod_const,Finset.card_univ]
  have xn : x ≠ 0 := fun e => hv.pos.ne' (by rw [← hx,e,zero_pow (by positivity),map_zero])
  obtain ⟨m,hm,z,ez⟩ := denom hv a hb ((map_ne_zero v).mp (by rw [eb]; exact pow_ne_zero _ ((map_ne_zero v).mpr xn)))
  have k : ((d*m:ℕ):ℤ) = z*((3^d:ℕ):ℤ) := by
    apply (zpow_right_strictAnti₀ hv.pos hv.2).injective
    dsimp only
    rw [zpow_natCast,zpow_mul,zpow_natCast,← ez,eb,← pow_mul _ d m,← pow_mul,mul_comm (d*m) (3^d),pow_mul _ (3^d),
      ← map_pow v x,hx]
  have l : 3^d ∣ d*m := by
    exact_mod_cast (show ((3^d:ℕ):ℤ) ∣ ((d*m:ℕ):ℤ) by rw [k]; exact dvd_mul_left _ _)
  have j := ((Nat.prime_three.coprime_iff_not_dvd.mpr hm).pow_left d).dvd_of_dvd_mul_right l
  exact (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 3) d)).not_ge
    (Nat.le_of_dvd Fintype.card_pos j)
end

section
variable {S T : Subgroup G} {s : G} {x : Qbar} {p : ℕ} {v : Val}

theorem cubicSpan (m : mu S) (hx : x^3 ∈ fix S) (hs : s ∈ S) (ne : s x ≠ x)
    (k : S ⊓ stab x ≤ T) (t : s ∈ T) : S ≤ T := by
  have xn : x ≠ 0 := by intro e; simp [e] at ne
  intro g hg
  rcases tri (ch_cube hs hx xn) (mt (ch_fix xn).mp ne) (ch_cube hg hx xn) with e|e|e
  · exact k ⟨hg,(ch_fix xn).mp e⟩
  · apply (T.mul_mem_cancel_right (T.inv_mem t)).mp
    exact k ⟨S.mul_mem hg (S.inv_mem hs),(ch_fix xn).mp
      (by rw [ch_mul m hg (S.inv_mem hs) hx xn,ch_inv m hs hx xn,e,
        mul_inv_cancel₀ ((map_ne_zero _).2 xn)])⟩
  apply (T.mul_mem_cancel_right t).mp
  exact k ⟨S.mul_mem hg hs,(ch_fix xn).mp
    (by rw [ch_mul m hg hs hx xn,e,inv_mul_cancel₀ ((map_ne_zero _).2 xn)])⟩

theorem pro.map (pr : pro p S) (e : G ≃* G) (ce : Continuous e) : pro p (S.map e.toMonoidHom) := by
  intro X _ _ f o
  rw [map_map]
  exact pr _ (o.preimage ce)

theorem closedMap (cl : IsClosed (S : Set G)) (e : G ≃* G) (ce : Continuous e) :
    IsClosed (S.map e.toMonoidHom : Set G) :=
  (cl.isCompact.image ce).isClosed

theorem cubicLift (cl : IsClosed (S : Set G)) (pr : pro 3 S) (e : G ≃* G) (ce : Continuous e)
    (hs : s ∈ S) (hx : x^3 ∈ fix S) (ne : s x ≠ x) :
    ∃ a : Qbar, a^3 ∈ fix (S.map e.toMonoidHom) ∧ e s a ≠ a := by
  have xn : x ≠ 0 := by intro l; simp [l] at ne
  let U := S ⊓ stab x
  let V := U.map e.toMonoidHom
  have cv : IsClosed (V : Set G) := closedMap (cl.inter (stabClosed x)) e ce
  have y : ∃ b ∈ fix V, e s b ≠ b := by
    by_contra! t
    have r : (fix V).fixingSubgroup = V := fixingSubgroup_fixedField ⟨V,cv⟩
    have a : e s ∈ V := r ▸ (IntermediateField.mem_fixingSubgroup_iff _ _).mpr t
    obtain ⟨g,hg,eq⟩ := a
    have := e.injective eq
    subst g
    exact ne hg.2
  obtain ⟨b,hb,l⟩ := y
  have ub : s*s*s ∈ U := by
    refine ⟨S.mul_mem (S.mul_mem hs hs) hs,(ch_fix xn).mp ?_⟩
    rw [ch_mul pr.mu3 (S.mul_mem hs hs) hs hx xn,ch_mul pr.mu3 hs hs hx xn,← sq,
      ← pow_succ,ch_cube hs hx xn]
  have et : e s (e s (e s b)) = b := by
    simpa only [MulEquiv.coe_toMonoidHom,map_mul,AlgEquiv.mul_apply] using
      fixed.mp hb _ (mem_map_of_mem e.toMonoidHom ub)
  have st (z : Qbar) (hz : z ∈ fix V) : e s z ∈ fix V := by
    apply fixed.mpr
    rintro _ ⟨g,hg,rfl⟩
    have i : s⁻¹*g*s ∈ U := by
      refine ⟨S.mul_mem (S.mul_mem (S.inv_mem hs) hg.1) hs,(ch_fix xn).mp ?_⟩
      rw [ch_mul pr.mu3 (S.mul_mem (S.inv_mem hs) hg.1) hs hx xn,
        ch_mul pr.mu3 (S.inv_mem hs) hg.1 hx xn,ch_inv pr.mu3 hs hx xn,(ch_fix xn).mpr hg.2,
        mul_one,inv_mul_cancel₀ ((map_ne_zero _).2 xn)]
    simpa [AlgEquiv.mul_apply] using congrArg (e s) (fixed.mp hz _ (mem_map_of_mem e.toMonoidHom i))
  obtain ⟨a,ha,ea,na⟩ := eigen (pr.map e ce) (mem_map_of_mem _ hs) l et hb (st _ hb)
    (st _ (st _ hb)) (pro.mu3 (pro.map (pr.sub (show U ≤ S from inf_le_left)) e ce))
  refine ⟨a,fixed.mpr ?_,na⟩
  have le : U ≤ (stab (a^3)).comap e.toMonoidHom := fun _ hg =>
    fixed.mp (show a^3 ∈ fix V from pow_mem ha _) _ (mem_map_of_mem _ hg)
  rintro _ ⟨g,hg,rfl⟩
  exact cubicSpan pr.mu3 hx hs ne le ea hg


theorem transportTwo (hv : above v p) (hp : 5 ≤ p) (a : ample 3 S (D v))
    (cl : IsClosed (S : Set G)) (pr : pro 3 S) (e : G ≃* G) (ce : Continuous e) :
    two (S.map e.toMonoidHom) := by
  obtain ⟨y,vy,hy,ny⟩ := unitDirection hv hp a
  let r := rad p
  have hr : r^3 ∈ fix S := by rw [show r^3 = p from rad_pow _]; exact natCast_mem _ _
  have vr' : v r ^ 3 = v p := by rw [← map_pow,rad_pow]
  have rn : r ≠ 0 := by intro l; simp [l,hv.pos.ne'.symm] at vr'
  have yn : y ≠ 0 := by intro l; simp [l] at vy
  have bad (z : Qbar) (hz : z ∈ fix S) (vz : v z = v r) : False :=
    (by decide : ¬ 3 ∣ 1) (denomDvd hv Nat.prime_three a hz (dvd_refl 3)
      (by rw [vz,vr',pow_one]) (by decide))
  intro x hx
  by_contra! t
  let T := S.map e.toMonoidHom
  have k (z : Qbar) (hz : z^3 ∈ fix S) : T ⊓ stab x ≤ (stab z).comap e.symm.toMonoidHom := by
    rintro _ ⟨⟨g,hg,rfl⟩,gx⟩
    change e.symm (e g) z = z
    rw [e.symm_apply_apply]
    by_contra ne
    obtain ⟨b,hb,l⟩ := cubicLift cl pr e ce hg hz ne
    exact l (t _ (mem_map_of_mem _ hg) gx _ hb)
  obtain ⟨s,hs,sx⟩ : ∃ s ∈ S, e s x ≠ x := by
    by_contra! u
    apply ny
    apply fixed.mpr
    intro g hg
    have l : e.symm (e g) y = y := k y hy ⟨mem_map_of_mem _ hg,u _ hg⟩
    rwa [e.symm_apply_apply] at l
  have f (z : Qbar) (hz : z^3 ∈ fix S) (sz : s z = z) : z ∈ fix S := by
    have le := cubicSpan (pro.mu3 (pr.map e ce)) hx (mem_map_of_mem _ hs) sx (k z hz)
      (by change e.symm (e s) z = z; rwa [e.symm_apply_apply])
    apply fixed.mpr
    intro g hg
    have l : e.symm (e g) z = z := le (mem_map_of_mem _ hg)
    rwa [e.symm_apply_apply] at l
  have sy : ch s y ≠ 1 := fun l => ny (f y hy ((ch_fix yn).mp l))
  rcases tri (ch_cube hs hy yn) sy (ch_cube hs hr rn) with l|l|l
  · exact bad r (f r hr ((ch_fix rn).mp l)) rfl
  · apply bad (r/y) (f _ (by rw [div_pow]; exact div_mem hr hy)
      ((ch_fix (div_ne_zero rn yn)).mp (by rw [map_div₀,l,div_self ((map_ne_zero _).mpr yn)])))
    rw [map_div₀,vy,div_one]
  apply bad (r*y) (f _ (by rw [mul_pow]; exact mul_mem hr hy)
    ((ch_fix (mul_ne_zero rn yn)).mp (by rw [map_mul,l,inv_mul_cancel₀ ((map_ne_zero _).mpr yn)])))
  rw [map_mul,vy,mul_one]


theorem back (e : G ≃* G) (S : Subgroup G) :
    (S.map e.toMonoidHom).map e.symm.toMonoidHom = S := by
  rw [map_map]
  rw [show e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G by ext1 g; exact e.symm_apply_apply g,map_id]

theorem contInv (e : G ≃* G) (ce : Continuous e) : Continuous e.symm :=
  (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) ce).continuous_invFun

theorem transport (hv : above v p) (hp : 5 ≤ p) (e : G ≃* G) (ce : Continuous e) :
    ∃ w : Val, above w p ∧ (D v).map e.toMonoidHom ≤ D w := by
  have h3 := Nat.prime_three
  obtain ⟨S,sh,cl,pr,a⟩ := sylExists h3 (dClosed v)
  let T := S.map e.toMonoidHom
  have ct := closedMap cl e ce
  have pt : pro 3 T := pr.map e ce
  have t (U : Subgroup G) (u : U ≤ T) : cubeTest U := by
    have l : U.map e.symm.toMonoidHom ≤ S := (map_mono u).trans (back e S).le
    have lp : ¬p ∣ 3 := fun d => by have := Nat.le_of_dvd (by decide : 0 < 3) d; omega
    have k := twoTest.map (localTest hv lp (l.trans sh) (pr.sub l)) e ce
    rw [show (U.map e.symm.toMonoidHom).map e.toMonoidHom = U from back e.symm U] at k
    exact k.cube
  obtain ⟨q,w,hw,l⟩ := inD ct pt.mu3 t (transportTwo hv hp a cl pr e ce) (pt.grows h3 ct)
  have inc : (D v).map e.toMonoidHom ≤ D w := by
    rw [map_le_iff_le_comap]
    intro g hg
    apply limitMem (S := (D w).comap e.toMonoidHom) ((dClosed w).preimage ce)
    intro N
    obtain ⟨y,_,gy,j⟩ := frattini h3 sh cl (dClosed v) pr a N g hg
    obtain ⟨x,hx,nx⟩ := deep hv sh a N
    have h : e x ∈ T := mem_map_of_mem _ hx.1
    have f : e x ∈ D (pull w (e y)) := by
      rw [pullD,← map_inv,← map_mul,← map_mul]
      exact l (mem_map_of_mem _ (j x hx))
    have k := mal3 pt h (fun z => nx (e.injective (z.trans (map_one e).symm)))
      hw (hw.pull (e y)) (by simp) (l h) f
    exact ⟨y,fun u => (congrArg (fun r : Val => r u) k).symm,gy.symm⟩
  suffices p = q from ⟨w,this.symm ▸ hw,inc⟩
  by_contra ne
  obtain ⟨B,bl,_,pb,ab⟩ := sylExists hv.1 (dClosed v)
  have t := localTest hw (show ¬ q ∣ p from fun d =>
    ne ((Nat.prime_dvd_prime_iff_eq hw.1 hv.1).mp d).symm)
    ((map_mono bl).trans inc) (pro.map pb e ce)
  have b := twoTest.map t e.symm (contInv e ce)
  rw [back] at b
  exact wild hv hp ab pb b
end

/-! ## Splitting primes via the simple pole of the Dedekind zeta function

For a finite set of prime ideals we remove their multiples from a convergent
ideal sum. Only finite Euler products will be needed. -/
section
open NumberField Ideal Filter Topology
open scoped Classical
variable (K : Type) [Field K] [NumberField K]
abbrev Idl := Ideal (𝓞 K)
def weight (s : ℝ) (I : Idl K) : ℝ := (absNorm I : ℝ) ^ (-s)
def zeta (s : ℝ) : ℝ := ∑' I, weight K s I
theorem wtPos (s : ℝ) (I : Idl K) : 0 ≤ weight K s I := Real.rpow_nonneg (by positivity) _
theorem wtMul (s : ℝ) (I J : Idl K) : weight K s (I*J) = weight K s I * weight K s J := by
  unfold weight
  rw [map_mul,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]

theorem zetaEq (s : ℝ) (hs : 1 < s) (ne : dedekindZeta K s ≠ 0) :
    Summable (weight K s) ∧ (zeta K s : ℂ) = dedekindZeta K s := by
  let f : Idl K → ℕ := fun I => absNorm I
  let E := Equiv.sigmaFiberEquiv f
  let W := weight K s ∘ E
  let B := fun n : ℕ => ∑' y : {I // f I = n}, W ⟨n,y⟩
  have eq : dedekindZeta K s = (∑' n, B n : ℝ) := by
    unfold dedekindZeta LSeries
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    have : Finite {I // f I = n} := (finite_setOfPred_absNorm_eq (S := 𝓞 K) n).to_subtype
    have h : B n = Nat.card {I // f I = n} * (n:ℝ)^(-s) := by
      let : Fintype {I // f I = n} := Fintype.ofFinite _
      have k (y : {I // f I = n}) : W ⟨n,y⟩ = (n:ℝ)^(-s) := by
        change (f y:ℝ)^(-s) = _
        rw [y.property]
      simp only [B,k,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
    rw [h,LSeries.term_def]
    split_ifs with k
    · subst n; simp [Real.zero_rpow (show -s ≠ 0 by linarith)]
    rw [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_cpow (by positivity),
      Complex.ofReal_natCast,Complex.ofReal_neg,Complex.cpow_neg,div_eq_mul_inv]
  have b : Summable B := by
    by_contra h
    rw [tsum_eq_zero_of_not_summable h,Complex.ofReal_zero] at eq
    exact ne eq
  have h : Summable W := (summable_sigma_of_nonneg (fun x => wtPos K s (E x))).mpr
    ⟨fun n => by
      have : Finite {I // f I = n} := (finite_setOfPred_absNorm_eq (S := 𝓞 K) n).to_subtype
      let : Fintype {I // f I = n} := Fintype.ofFinite _
      exact (hasSum_fintype _).summable, b⟩
  exact ⟨E.summable_iff.mp h,by unfold zeta; rw [← E.tsum_eq,eq]; exact congrArg Complex.ofReal h.tsum_sigma⟩

theorem nearPole : ∀ᶠ s : ℝ in 𝓝[>] 1, Summable (weight K s) ∧
    dedekindZeta_residue K / 2 < (s-1)*zeta K s ∧
    (s-1)*zeta K s < 2 * dedekindZeta_residue K := by
  have t := (Complex.continuous_re.tendsto _).comp (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  have hp := dedekindZeta_residue_pos K
  simp only [Function.comp_def,Complex.ofReal_re] at t
  filter_upwards [self_mem_nhdsWithin,t.eventually (Ioo_mem_nhds
    (show dedekindZeta_residue K / 2 < _ by linarith)
    (show _ < 2 * dedekindZeta_residue K by linarith))] with s hs he
  have ne : dedekindZeta K s ≠ 0 := by
    intro h
    have a := he.1
    simp [h] at a
    linarith
  obtain ⟨sm,e⟩ := zetaEq K s hs ne
  exact ⟨sm,by simpa [← e,Complex.mul_re,Set.mem_Ioo] using he⟩


def sift (s : ℝ) (T : Finset (Idl K)) (I : Idl K) : ℝ :=
  if ∀ P ∈ T, ¬P ∣ I then weight K s I else 0

theorem removeFactors {s : ℝ} (sm : Summable (weight K s))
    (T : Finset (Idl K)) (ht : ∀ P ∈ T, Prime P) :
    HasSum (sift K s T) ((∏ P ∈ T, (1-weight K s P))*zeta K s) := by
  induction T using Finset.induction_on with
  | empty => simpa [show sift K s ∅ = weight K s by ext; simp [sift],zeta] using sm.hasSum
  | @insert P T np ih =>
    have pp := ht P (Finset.mem_insert_self _ _)
    have t (Q) (hq : Q ∈ T) := ht Q (Finset.mem_insert_of_mem hq)
    have k := ih t
    let F := fun I => if P ∣ I then sift K s T I else 0
    have a : HasSum F (weight K s P * ((∏ Q ∈ T, (1-weight K s Q))*zeta K s)) := by
      apply (Injective.hasSum_iff (g := fun x => P*x) (mul_right_injective₀ pp.ne_zero)
        (fun x h => if_neg (show ¬P ∣ x from fun ⟨y,e⟩ => h ⟨y,e.symm⟩))).mp
      apply (k.mul_left _).congr_fun
      intro I
      have e : (∀ Q ∈ T, ¬ Q ∣ P*I) ↔ ∀ Q ∈ T, ¬Q ∣ I := by
        refine ⟨fun h Q hq d => h Q hq (dvd_mul_of_dvd_right d _),fun h Q hq d => ?_⟩
        rcases (t Q hq).dvd_or_dvd d with l|l
        · exact np (associated_iff_eq.mp (((t Q hq).dvd_prime_iff_associated pp).mp l) ▸ hq)
        exact h _ hq l
      simp only [comp_apply,if_pos (dvd_mul_right _ _),sift,e,wtMul,mul_ite,mul_zero]
    rw [Finset.prod_insert np,mul_assoc,sub_mul,one_mul]
    apply (k.sub a).congr_fun
    intro I
    by_cases h : P ∣ I <;> simp [F,sift,h]


open IsDedekindDomain
abbrev baseP (p : ℕ) : Ideal ℤ := Ideal.span {(p : ℤ)}
theorem bpNe {p : ℕ} (h : p.Prime) : baseP p ≠ ⊥ :=
  mt Ideal.span_singleton_eq_bot.mp (by exact_mod_cast h.ne_zero)

def block (p : ℕ) : Finset (Idl K) :=
  if p.Prime then IsDedekindDomain.primesOverFinset (baseP p) (𝓞 K) else ∅

theorem blockMem {p : ℕ} (h : p.Prime) {P : Idl K} :
    P ∈ block K p ↔ P ∈ (baseP p).primesOver (𝓞 K) := by
  have : Fact p.Prime := ⟨h⟩
  rw [block,if_pos h,IsDedekindDomain.mem_primesOverFinset_iff (bpNe h)]

theorem blockSpec {p : ℕ} {P : Idl K} (h : P ∈ block K p) :
    Prime P ∧ p = absNorm (P.under ℤ) := by
  by_cases hp : p.Prime
  · have t := (blockMem K hp).mp h
    refine ⟨Ideal.prime_of_isPrime (ne_bot_of_mem_primesOver (bpNe hp) t) t.1,?_⟩
    have := t.2
    rw [← Ideal.LiesOver.over (p := baseP p)]
    simp [baseP,absNorm_span_singleton]
  simp [block,hp] at h

def through (n : ℕ) := (Finset.range n).biUnion (block K)
def fac (s : ℝ) (p : ℕ) := ∏ P ∈ block K p, (1-weight K s P)
def ef (s : ℝ) (n : ℕ) := ∏ p ∈ Finset.range n, fac K s p

theorem eulerLimit {s : ℝ} (hs : 1 < s) (sm : Summable (weight K s)) :
    Tendsto (fun n => ef K s n * zeta K s) atTop (𝓝 1) := by
  let g : Idl K → ℝ := fun I => if I = 1 then 1 else 0
  have pc (I : Idl K) : Tendsto (fun n => sift K s (through K n) I) atTop (𝓝 (g I)) := by
    apply tendsto_const_nhds.congr'
    by_cases u : IsUnit I
    · have h : I = 1 := (Ideal.isUnit_iff.mp u).trans Ideal.one_eq_top.symm
      subst I
      have a (n) (P) (hp : P ∈ through K n) : ¬P ∣ 1 := by
        obtain ⟨_,_,l⟩ := Finset.mem_biUnion.mp hp
        exact (blockSpec K l).1.not_dvd_one
      exact Eventually.of_forall fun n => by change g 1 = sift K s (through K n) 1; rw [sift,if_pos (a n)]; simp [g,weight]
    have h : I ≠ 1 := fun e => u (e ▸ isUnit_one)
    by_cases z : I = 0
    · subst I
      exact Eventually.of_forall fun n => by simp [g,sift,weight,Real.zero_rpow (show -s ≠ 0 by linarith)]
    obtain ⟨P,ir,d⟩ := WfDvdMonoid.exists_irreducible_factor u z
    have := Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp ir)
    obtain ⟨p,hp,eq⟩ := (Ideal.isPrime_int_iff.mp (show (P.under ℤ).IsPrime by infer_instance)).resolve_left
      (Ideal.under_ne_bot ℤ ir.ne_zero)
    have a : P ∈ block K p := (blockMem K hp).mpr ⟨this,⟨eq.symm⟩⟩
    filter_upwards [eventually_gt_atTop p] with n hn
    have b : P ∈ through K n := Finset.mem_biUnion.mpr ⟨p,Finset.mem_range.mpr hn,a⟩
    rw [sift,if_neg (fun r => r P b d),show g I = 0 from if_neg h]
  have e : (∑' I, g I) = 1 := by simp [g]
  rw [← e]
  apply (tendsto_tsum_of_dominated_convergence sm pc (Eventually.of_forall (fun n I => by
    unfold sift
    split <;> simp [Real.norm_of_nonneg (wtPos K s I),wtPos]))).congr
  intro n
  have t : ∀ P ∈ through K n, Prime P := by
    intro P hp
    obtain ⟨_,_,l⟩ := Finset.mem_biUnion.mp hp
    exact (blockSpec K l).1
  rw [(removeFactors K sm _ t).tsum_eq,through,Finset.prod_biUnion]
  · rfl
  intro p _ q _ ne
  exact Finset.disjoint_left.mpr fun _ a b =>
    ne ((blockSpec K a).2.trans (blockSpec K b).2.symm)
end

section
open NumberField Ideal Filter Topology Module
variable (K : IF) [NumberField K] [IsGalois ℚ K]
variable {p : ℕ} {v : Val}
abbrev degree (K : IF) := finrank ℚ K
abbrev idx (K : IF) (p : ℕ) := (baseP p).ramificationIdxIn (𝓞 K)
abbrev inertia (K : IF) (p : ℕ) := (baseP p).inertiaDegIn (𝓞 K)

theorem sizeD (hv : above v p) :
    Nat.card ((D v).map (res K)) = idx K p * inertia K p := by
  have : Fact p.Prime := ⟨hv.1⟩
  have vp : rVal v K p < 1 := by change v ((p:K):Qbar) < 1; simpa using hv.2
  have := centerOver _ hv.1 vp
  rw [imageD K hv]
  exact Ideal.card_stabilizer_eq (baseP p) _

theorem splitD (hv : above v p) :
    D v ≤ K.fixingSubgroup ↔ idx K p * inertia K p = 1 := by
  rw [← sizeD K hv,card_eq_one,eq_bot_iff,Subgroup.map_le_iff_le_comap,MonoidHom.comap_bot,kerRes]

theorem countP (hp : p.Prime) :
    (block K p).card * (idx K p * inertia K p) = degree K := by
  have : Fact p.Prime := ⟨hp⟩
  rw [degree,← IsGalois.card_aut_eq_finrank ℚ K,← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (baseP p) (𝓞 K) Gal(K/ℚ),← Set.ncard_coe_finset]
  rw [block,if_pos hp,IsDedekindDomain.coe_primesOverFinset (bpNe hp)]

theorem normP (hp : p.Prime) {P : Idl K} (h : P ∈ block K p) :
    absNorm P = p ^ inertia K p := by
  have : Fact p.Prime := ⟨hp⟩
  have a := (blockMem K hp).mp h
  have := a.1
  have := a.2
  have := a.1.isMaximal (ne_bot_of_mem_primesOver (bpNe hp) a)
  rw [absNorm_eq_pow_inertiaDeg' P hp,Ideal.inertiaDeg'_eq_inertiaDeg,inertia,
    Ideal.inertiaDegIn_eq_inertiaDeg _ P Gal(K/ℚ)]

theorem noRam (hp : p.Prime) (b : (discr K).natAbs < p) : idx K p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h : ¬(p:ℤ) ∣ discr K := by
    intro d
    exact b.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K))
      (by simpa using Int.natAbs_dvd_natAbs.mpr d))
  obtain ⟨P,hP,hL⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) (baseP p)
  rw [idx,Ideal.ramificationIdxIn_eq_ramificationIdx _ P Gal(K/ℚ),Ideal.ramificationIdx_eq_one_iff]
  exact (not_dvd_discr_iff_forall_liesOver K (𝓞 K) (Nat.prime_iff_prime_int.mp hp)).mp h P hP hL


theorem numP (hp : p.Prime) : (block K p).card ≤ degree K ∧ 1 ≤ inertia K p := by
  have f := countP K hp
  have h : 0 < degree K := finrank_pos
  rw [← f] at h
  have t := Nat.pos_of_mul_pos_left h
  exact ⟨f ▸ Nat.le_mul_of_pos_right _ t,Nat.pos_of_mul_pos_left t⟩

theorem facBound (hp : p.Prime) {s : ℝ} (hs : 1 < s)
    {a : ℕ} (ha : 2 ≤ a) (le : a ≤ p ^ inertia K p) :
    (1-(a:ℝ)⁻¹)^degree K ≤ fac K s p := by
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
  have h : 0 ≤ 1-(a:ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
  apply (pow_le_pow_of_le_one h (sub_le_self _ (by positivity)) (numP K hp).1).trans
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => h)
  intro P m
  apply sub_le_sub_left
  unfold weight
  rw [normP K hp m,← Real.rpow_neg_one]
  exact (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < (a:ℝ)) (by exact_mod_cast le)
    (by linarith : -s ≤ 0)).trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))

theorem facBasic (p : ℕ) {s : ℝ} (hs : 1 < s) :
    (1/2:ℝ)^degree K ≤ fac K s p ∧ fac K s p ≤ 1 := by
  have l : (1/2:ℝ)^degree K ≤ fac K s p := by
    by_cases hp : p.Prime
    · have t := facBound K hp hs (le_refl 2) (hp.two_le.trans (Nat.le_self_pow
        (show inertia K p ≠ 0 from Nat.ne_of_gt (numP K hp).2) _))
      norm_num at t
      exact t
    simp only [fac,block,if_neg hp,Finset.prod_empty]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨l,?_⟩
  by_cases hp : p.Prime
  · have t (P : Idl K) (h : P ∈ block K p) : (2:ℝ) ≤ absNorm P := by
      exact_mod_cast (show 2 ≤ absNorm P by rw [normP K hp h]; exact hp.two_le.trans (Nat.le_self_pow (Nat.ne_of_gt (numP K hp).2) _))
    apply Finset.prod_le_one _ (fun P _ => sub_le_self _ (wtPos K s P))
    exact fun P h => sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [t P h]) (by linarith))
  simp [fac,block,hp]

theorem facSplit (hv : above v p) (l : D v ≤ K.fixingSubgroup) (s : ℝ) :
    fac K s p = (1-(p:ℝ)^(-s))^degree K := by
  have b := (splitD K hv).mp l
  have k := countP K hv.1
  rw [b,mul_one] at k
  rw [fac,← k,← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro P h
  rw [weight,normP K hv.1 h,Nat.eq_one_of_mul_eq_one_left b,pow_one]


variable (M : IF) [NumberField M] [IsGalois ℚ M]

theorem facNN (p : ℕ) {s : ℝ} (hs : 1 < s) : 0 ≤ fac K s p :=
  le_trans (by positivity) (facBasic K p hs).1

theorem facCompare (hd : degree K * 2 ≤ degree M) {s : ℝ} (hs : 1 < s)
    (hp : 5 ≤ p) (hn : (discr K).natAbs < p)
    (sp : ∀ v, above v p → D v ≤ K.fixingSubgroup → D v ≤ M.fixingSubgroup) :
    (1-((p:ℝ)^2)⁻¹)^(degree K * 2) * fac M s p ≤ (fac K s p)^2 := by
  have a : (2:ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
  have b : 0 ≤ 1-((p:ℝ)^2)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by nlinarith))
  have c : (1-((p:ℝ)^2)⁻¹)^(degree K * 2) ≤ 1 :=
    pow_le_one₀ b (sub_le_self _ (by positivity))
  by_cases h : p.Prime
  · obtain ⟨v,hv'⟩ := valAt h
    have hv : above v p := ⟨h,hv'⟩
    by_cases l : D v ≤ K.fixingSubgroup
    · apply (mul_le_of_le_one_left (facNN M p hs) c).trans
      rw [facSplit K hv l,facSplit M hv (sp _ hv l),← pow_mul]
      exact pow_le_pow_of_le_one (sub_nonneg.mpr
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)))
        (sub_le_self _ (by positivity)) hd
    have n := (numP K h).2
    rw [splitD K hv,noRam K h hn,one_mul] at l
    have f := facBound K h hs (show 2 ≤ p^2 by nlinarith)
      (Nat.pow_le_pow_right h.pos (show 2 ≤ inertia K p by omega))
    rw [Nat.cast_pow] at f
    apply (mul_le_of_le_one_right (pow_nonneg b _) (facBasic M p hs).2).trans
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg b _) f _
  simpa [fac,block,h] using c

def small (N : ℕ) := (1/2:ℝ)^N / 2
theorem smallPos (N : ℕ) : 0 < small N := by unfold small; positivity

theorem efCompare (hd : degree K * 2 ≤ degree M) {N : ℕ} (hn : 5 ≤ N)
    (d : (discr K).natAbs < N)
    (sp : ∀ p ≥ N, ∀ v, above v p → D v ≤ K.fixingSubgroup → D v ≤ M.fixingSubgroup)
    {s : ℝ} (hs : 1 < s) {n : ℕ} (le : N ≤ n) :
    small N ^ (degree K * 2) * ef M s n ≤ (ef K s n)^2 := by
  have f (m : ℕ) : 0 ≤ ef M s m := Finset.prod_nonneg fun p _ => facNN M p hs
  let u := fun m : ℕ => (m:ℝ)/((m:ℝ)-1)
  have a (m : ℕ) (hm : N ≤ m) : 1 ≤ u m ∧ u m ≤ 2 := by
    have h : (5:ℝ) ≤ m := by exact_mod_cast hn.trans hm
    unfold u
    constructor
    · rw [le_div_iff₀ (by linarith)]; linarith
    rw [div_le_iff₀ (by linarith)]; linarith
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (smallPos N).le
    (le_mul_of_one_le_right (smallPos N).le (a n le).1) (degree K * 2)) (f n)).trans
  induction n,le using Nat.le_induction with
  | base =>
    apply (mul_le_of_le_one_right (pow_nonneg
      (mul_nonneg (smallPos N).le (zero_le_one.trans (a N le_rfl).1)) _)
      (Finset.prod_le_one (fun p _ => facNN M p hs) (fun p _ => (facBasic M p hs).2))).trans
    rw [pow_mul]
    apply pow_le_pow_left₀ (pow_nonneg (mul_nonneg (smallPos N).le
      (zero_le_one.trans (a N le_rfl).1)) _)
    apply (pow_le_pow_left₀ (mul_nonneg (smallPos N).le (zero_le_one.trans (a N le_rfl).1))
      (show small N * u N ≤ (1/2:ℝ)^N by
        apply (mul_le_mul_of_nonneg_left (a N le_rfl).2 (smallPos N).le).trans
        unfold small; exact le_of_eq (div_mul_cancel₀ _ (by norm_num))) _).trans
    rw [← pow_mul,mul_comm,pow_mul,← Finset.card_range N,← Finset.prod_const,Finset.card_range]
    exact Finset.prod_le_prod (fun _ _ => by positivity) (fun p _ => (facBasic K p hs).1)
  | succ m hm ih =>
    have h : (5:ℝ) ≤ m := by exact_mod_cast hn.trans hm
    have k : u (m+1) = u m * (1-((m:ℝ)^2)⁻¹) := by
      unfold u
      push_cast
      have hm0 : (m:ℝ) ≠ 0 := by linarith
      have hm1 : (m:ℝ)-1 ≠ 0 := by linarith
      rw [add_sub_cancel_right]
      field_simp
      ring
    have l := facCompare K M hd hs (hn.trans hm) (d.trans_le hm) (sp m hm)
    rw [ef,ef,Finset.prod_range_succ,Finset.prod_range_succ,k,← mul_assoc (small N),mul_pow (_ * u m),mul_pow _ _ 2,
      mul_mul_mul_comm]
    exact mul_le_mul ih l (mul_nonneg (by rw [pow_mul]; positivity) (facNN M m hs)) (sq_nonneg _)


theorem bauer (hd : degree K * 2 ≤ degree M)
    (sp : ∀ p ≥ 5, ∀ v, above v p → D v ≤ K.fixingSubgroup → D v ≤ M.fixingSubgroup) : False := by
  let N := (discr K).natAbs + 5
  have hn : 5 ≤ N := by unfold N; omega
  have d : (discr K).natAbs < N := by unfold N; omega
  let c := small N ^ (degree K * 2)
  have cp : 0 < c := pow_pos (smallPos _) _
  have pk := dedekindZeta_residue_pos K
  have pm := dedekindZeta_residue_pos M
  have smallS : ∀ᶠ s : ℝ in 𝓝[>] 1,
      (s-1)*(2*dedekindZeta_residue M) < c*(dedekindZeta_residue K / 2)^2 :=
    by
      have a : Tendsto (fun s : ℝ => (s-1)*(2*dedekindZeta_residue M)) (𝓝[>] 1) (𝓝 0) := by
        simpa [ContinuousWithinAt] using (show Continuous (fun s : ℝ => (s-1)*(2*dedekindZeta_residue M)) by
          fun_prop).continuousWithinAt (x := 1) (s := Set.Ioi 1)
      exact a.eventually (gt_mem_nhds (by positivity))
  have s1 : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s := self_mem_nhdsWithin
  obtain ⟨s,hs',⟨sk,lk,_⟩,⟨sm,_,um⟩,t⟩ :=
    (s1.and
      ((nearPole K).and ((nearPole M).and smallS))).exists
  have hs : 1 < s := hs'
  have ep : c * (zeta K s)^2 ≤ zeta M s := by
    have a := ((eulerLimit M hs sm).const_mul c).mul_const ((zeta K s)^2)
    have b := ((eulerLimit K hs sk).pow 2).mul_const (zeta M s)
    rw [mul_one] at a
    rw [one_pow,one_mul] at b
    apply le_of_tendsto_of_tendsto a b
    filter_upwards [eventually_ge_atTop N] with n l
    have i : c * ef M s n ≤ (ef K s n)^2 :=
      efCompare K M hd hn d (fun p hp => sp p (hn.trans hp)) hs l
    have z : 0 ≤ zeta M s := tsum_nonneg (wtPos M s)
    simpa only [mul_pow,mul_assoc,mul_left_comm,mul_comm] using
      mul_le_mul_of_nonneg_right i (mul_nonneg (sq_nonneg (zeta K s)) z)
  have ps := sub_pos.mpr hs
  exact t.not_ge (calc
    c*(dedekindZeta_residue K / 2)^2 ≤ c*((s-1)*zeta K s)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lk.le _) cp.le
    _ = (s-1)^2 * (c*zeta K s^2) := by ring
    _ ≤ (s-1)^2 * zeta M s := mul_le_mul_of_nonneg_left ep (sq_nonneg _)
    _ ≤ (s-1)*(2*dedekindZeta_residue M) := by
      rw [sq,mul_assoc]; exact mul_le_mul_of_nonneg_left um.le ps.le)
end

/-! ## Open normal subgroups -/
section
open NumberField
variable {p : ℕ} {v w : Val}

theorem fixBack {U : Subgroup G} (o : IsOpen (U : Set G)) :
    (fix U).fixingSubgroup = U := fixingSubgroup_fixedField ⟨U,U.isClosed_of_isOpen o⟩

theorem nfFix {U : Subgroup G} (o : IsOpen (U : Set G)) : NumberField (fix U) := by
  have : FiniteDimensional ℚ (fix U) := (isOpen_iff_finite _).mp (by rw [fixBack o]; exact o)
  exact NumberField.mk

instance nLevel (N : Level) : NumberField (fix (L N)) := nfFix (opL N)
instance gLevel (N : Level) : IsGalois ℚ (fix (L N)) :=
  (normal_iff_isGalois _).mp (by rw [fixBack (opL N)]; infer_instance)

theorem indexDegree (N : Level) : degree (fix (L N)) = (L N).index := by
  rw [degree,← IsGalois.card_aut_eq_finrank,index_eq_card]
  exact Nat.card_congr (normalAutEquivQuotient (k := ℚ)
    ⟨L N,(L N).isClosed_of_isOpen (opL N)⟩).toEquiv.symm

theorem splitTest (N : Level) (hv : above v p) (hw : above w p) (l : D v ≤ L N) :
    D w ≤ L N := by
  have k := splitD (fix (L N)) hv
  have k' := splitD (fix (L N)) hw
  rw [fixBack (opL N)] at k k'
  exact k'.mpr (k.mp l)

theorem splitCriterion (N M : Level)
    (sp : ∀ p ≥ 5, ∀ v, above v p → D v ≤ L N → D v ≤ L M) : L N ≤ L M := by
  by_contra ne
  let A := N ⊓ M
  have l : L A ≤ L N := inf_le_left
  have d : degree (fix (L N)) * 2 ≤ degree (fix (L A)) := by
    rw [indexDegree,indexDegree,← relIndex_mul_index l,mul_comm]
    apply Nat.mul_le_mul_right
    have k : (L A).relIndex (L N) ≠ 1 :=
      mt relIndex_eq_one.mp (fun t => ne (t.trans inf_le_right))
    have a : (L A).relIndex (L N) ≠ 0 := fun e =>
      index_ne_zero_of_finite (H := L A) (by rw [← relIndex_mul_index l,e,zero_mul])
    omega
  apply bauer _ _ d
  intro p hp v hv
  rw [fixBack (opL N),fixBack (opL A)]
  exact fun i => le_inf i (sp p hp v hv i)

theorem splitExists (N : Level) : ∃ p : ℕ, 5 ≤ p ∧ ∃ v, above v p ∧ D v ≤ L N := by
  by_contra! no
  obtain ⟨w,hw⟩ := valAt Nat.prime_three
  obtain ⟨S,sh,_,_,a⟩ := sylExists Nat.prime_three (dClosed w)
  obtain ⟨x,hx,nx⟩ := deep ⟨Nat.prime_three,hw⟩ sh a N
  apply nx
  have h (M : Level) : L N ≤ L M :=
    splitCriterion N M fun p hp v hv l => (no p hp v hv l).elim
  have t : x ∈ (⊥ : Subgroup G) := by
    apply limitMem (by simp)
    intro M
    have e : red M x = 1 := QuotientGroup.eq_one_iff _ |>.mpr (h M hx.2)
    rw [e]; exact one_mem _
  exact t

theorem preserve (N : Level) (e : G ≃* G) (ce : Continuous e) {x : G} (h : x ∈ L N) :
    e x ∈ L N := by
  let M : Level := ⟨⟨(L N).comap e.toMonoidHom,(opL N).preimage ce⟩,
    (show (L N).Normal from inferInstance).comap _⟩
  suffices L N ≤ L M from this h
  apply splitCriterion
  intro p hp v hv l
  obtain ⟨w,hw,t⟩ := transport hv hp e ce
  exact map_le_iff_le_comap.mp (t.trans (splitTest N hv hw l))
end

section
variable {p : ℕ} {v w : Val}

theorem rescale (hv : above v p) (hw : above w p) :
    ∃ u, above u p ∧ v p = u p ∧ D w = D u := by
  let r := Real.logb (w p) (v p)
  have a : 0 < (v p:ℝ) := by exact_mod_cast hv.pos
  have b : 0 < (w p:ℝ) := by exact_mod_cast hw.pos
  have c : (w p:ℝ) < 1 := by exact_mod_cast hw.2
  have d : 0 < r := Real.logb_pos_of_base_lt_one b c a (by exact_mod_cast hv.2)
  let f : ℝ≥0 →*₀ ℝ≥0 := { NNReal.rpowMonoidHom r with map_zero' := NNReal.zero_rpow d.ne' }
  have h : StrictMono f := fun _ _ l => NNReal.rpow_lt_rpow l d
  let u := w.map f h.monotone
  have k : v p = u p := NNReal.eq (Real.rpow_logb b c.ne a).symm
  refine ⟨u,⟨hv.1,k ▸ hv.2⟩,k,?_⟩
  ext g
  simp only [memD,u,Valuation.map_apply,h.injective.eq_iff]

theorem topAgree (hv : above v p) (hw : above w p) (e : v p = w p) :
    ∀ x ∈ fix ⊤, v x = w x := by
  have a (n : ℕ) : v n = w n := by
    by_cases h : n = 0
    · simp [h]
    obtain ⟨m,k,hk,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h p hv.1.ne_one
    rw [Nat.cast_mul,Nat.cast_pow,map_mul,map_mul,map_pow,map_pow,e,
      vunit v hv.1 hv.2 hk,vunit w hw.1 hw.2 hk]
  rw [ratFix]
  intro x hx
  obtain ⟨q,rfl⟩ := IntermediateField.mem_bot.mp hx
  change v (q : Qbar) = w (q : Qbar)
  simp only [Rat.cast_def,map_div₀,vz,a]

theorem maxD (hv : above v p) (hw : above w p) (h : D v ≤ D w) : D w ≤ D v := by
  obtain ⟨u,hu,e,f⟩ := rescale hv hw
  obtain ⟨S,sh,_,pr,a⟩ := sylExists Nat.prime_three (dClosed v)
  obtain ⟨x,hx,nx⟩ := deep hv sh a (⟨⊤, by change (⊤ : Subgroup G).Normal; infer_instance⟩)
  have g := sh hx.1
  rw [f] at h ⊢
  exact (congrArg D (mal3 pr hx.1 nx hv hu e g (h g))).ge

theorem align (hv : above v p) (hp : 5 ≤ p) (e : G ≃* G) (ce : Continuous e) :
    ∃ a : G, ∃ f : G ≃* G, Continuous f ∧ (∀ g, f g = a * e g * a⁻¹) ∧
      ∀ x, f x ∈ D v ↔ x ∈ D v := by
  obtain ⟨w,hw,t⟩ := transport hv hp e ce
  obtain ⟨u,hu,k,l⟩ := rescale hv hw
  obtain ⟨b,_,z⟩ := conjugate (S := ⊤) (by simp) hv hu k (topAgree hv hu k)
  have r : v = pull u b := Valuation.ext z
  let f := e.trans (MulAut.conj b⁻¹)
  have c : Continuous f := (continuous_const.mul ce).mul continuous_const
  have h (x : G) (hx : x ∈ D v) : f x ∈ D v := by
    rw [r,pullD]
    have i : b * f x * b⁻¹ = e x := by change b * (b⁻¹ * e x * (b⁻¹)⁻¹) * b⁻¹ = _; group
    rw [i,← l]
    exact t (mem_map_of_mem _ hx)
  obtain ⟨y,hy,j⟩ := transport hv hp f.symm (contInv f c)
  have d : D v ≤ D y := fun x hx => j ⟨f x,h x hx,f.symm_apply_apply x⟩
  exact ⟨b⁻¹,f,c,fun _ => rfl,fun x => ⟨fun hx =>
    maxD hv hy d (j ⟨f x,hx,f.symm_apply_apply x⟩),h x⟩⟩
end

/-! ## Detecting an open subgroup by a quadratic extension -/
section
variable {p : ℕ} {v : Val} {H : Subgroup G}

theorem opCore (o : IsOpen (H : Set G)) : IsOpen (H.normalCore : Set G) := by
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o (H.one_mem)
  exact isOpen_mono (normal_le_normalCore.mpr (show L N ≤ H from hN)) (opL N)

theorem squareFix (hv : above v p) (hp : 5 ≤ p) {z : Qbar}
    (h : z^2 ∈ fix (D v)) (a : v (z^2-1) < 1) : z ∈ fix (D v) := by
  apply fixed.mpr
  intro g hg
  have e := fixed.mp h g hg
  rw [map_pow,sq_eq_sq_iff_eq_or_eq_neg] at e
  rcases e with l|l
  · exact l
  have c : v (z+1) = v (z-1) := by
    have k := memD.mp hg (z-1)
    rwa [map_sub,map_one,l,show -z-1 = -(z+1) by ring,Valuation.map_neg] at k
  rw [show z^2-1 = (z+1)*(z-1) by ring,map_mul,c] at a
  have b : v (z-1) < 1 := lt_of_not_ge fun t => a.not_ge (one_le_mul_of_one_le_of_one_le t t)
  have k := v.map_sub (z+1) (z-1)
  have f : v 2 = 1 := by
    simpa using vunit v hv.1 hv.2 (n := 2) (fun d => by
      have := Nat.le_of_dvd (by decide : 0 < 2) d; omega)
  rw [show z+1-(z-1) = 2 by ring,c,f,max_self] at k
  exact (b.not_ge k).elim

theorem marker (hv : above v p) (hp : 5 ≤ p) (o : IsOpen (H : Set G))
    (l : D v ≤ H.normalCore) :
    ∃ z : Qbar, z^2 ∈ fix H ∧ (∃ d ∈ D v, d z ≠ z) ∧
      ∀ g : G, g ∉ H → g z ∈ fix (D v) := by
  classical
  have := nfFix o
  let V := fun g : G => pull v g
  let b := fun g : G => if g ∈ H then (p:Qbar) else 1
  have fin : (Set.range fun g => absK (V g) (fix H)).Finite := by
    apply (finiteRes (fix H) ⊤ v).subset
    rintro _ ⟨g,rfl⟩
    exact ⟨⟨g,mem_top _⟩,rfl⟩
  have sep (g k : G) (h : ∀ x ∈ fix H, V g x = V k x) : b g = b k := by
    obtain ⟨s,hs,t⟩ := conjugate (H.isClosed_of_isOpen o) (hv.pull g) (hv.pull k) (by simp) h
    have h1 : k*s*g⁻¹ ∈ D v := fun x => by
      simpa [AlgEquiv.mul_apply] using (t (g⁻¹ x)).symm
    have h2 : g⁻¹*k*s ∈ H := by
      have r : g⁻¹*(k*s*g⁻¹)*(g⁻¹)⁻¹ ∈ H := l h1 g⁻¹
      simpa [mul_assoc] using r
    have h3 := (H.mul_mem_cancel_right hs).mp h2
    have iff : g ∈ H ↔ k ∈ H := by
      simpa [mul_assoc] using (H.mul_mem_cancel_right h3 (y := g)).symm
    simp only [b,iff]
  obtain ⟨x,hx,h⟩ := approxMany (fix H) V (fun g => hv.pull g)
    (by simp [V]) fin b (fun g => by unfold b; split <;> simp) sep _ hv.pos
  have e : v x = v p := v.map_eq_of_sub_lt (by simpa [V,b] using h 1)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq x (show 0 < 2 by decide)
  refine ⟨z,hz.symm ▸ hx,?_,?_⟩
  · by_contra! a
    have k : v z ^ 2 = v p ^ 1 := by rw [← map_pow,hz,e,pow_one]
    exact (by decide : ¬2 ∣ 1) (denomDvd hv Nat.prime_two
      (S := D v) (fun _ _ => by rw [relIndex_self]; decide)
      (fixed.mpr a) (dvd_refl _) k (by decide))
  intro g ng
  apply squareFix hv hp
  · rw [← map_pow,hz]
    apply fixed.mpr
    intro d hd
    have t : g⁻¹*d*g ∈ H := by simpa using (show g⁻¹*d*(g⁻¹)⁻¹ ∈ H from l hd g⁻¹)
    simpa [AlgEquiv.mul_apply] using congrArg g (fixed.mp hx _ t)
  rw [← map_pow,hz]
  simpa [V,b,ng] using (h g).trans hv.2


theorem coreStab {z : Qbar} {s : G} :
    s ∈ (stab z).normalCore ↔ ∀ g : G, s (g z) = g z := by
  constructor
  · intro h g
    have a : (g⁻¹*s*(g⁻¹)⁻¹) z = z := h g⁻¹
    simpa [AlgEquiv.mul_apply] using congrArg g a
  intro h g
  change (g*s*g⁻¹) z = z
  simp [AlgEquiv.mul_apply,h]

theorem identify (hv : above v p) (hp : 5 ≤ p) (o : IsOpen (H : Set G))
    (l : D v ≤ H.normalCore) :
    ∃ N : Level, normalizer ((D v ⊔ L N : Subgroup G) : Set G) = H := by
  obtain ⟨z,hz,⟨d,hd,dz⟩,m⟩ := marker hv hp o l
  let N : Level := ⟨⟨(stab z).normalCore,opCore (stabOpen _)⟩,(stab z).normalCore_normal⟩
  let Y := D v ⊔ L N
  have c (g : G) (hg : g ∈ H) (s : G) (hs : s ∈ D v) : s (g z) = g (s z) := by
    have a := fixed.mp hz g hg
    have b := fixed.mp hz s (H.normalCore_le (l hs))
    rw [map_pow,sq_eq_sq_iff_eq_or_eq_neg] at a b
    rcases a with a|a <;> rcases b with b|b <;> simp [a,b]
  have t (g : G) (hg : g ∈ H) (s : G) (hs : s ∈ D v) : g*s*g⁻¹ ∈ Y := by
    have eq (k : G) : (g*s*g⁻¹) (k z) = s (k z) := by
      change g (s ((g⁻¹*k) z)) = s (k z)
      by_cases hk : k ∈ H
      · rw [c _ (H.mul_mem (H.inv_mem hg) hk) _ hs,c _ hk _ hs,AlgEquiv.mul_apply]
        simp
      have nk : g⁻¹*k ∉ H := fun f => hk ((H.mul_mem_cancel_left (H.inv_mem hg)).mp f)
      rw [fixed.mp (m _ nk) s hs,fixed.mp (m _ hk) s hs,AlgEquiv.mul_apply]
      simp
    have u : s⁻¹ * (g*s*g⁻¹) ∈ L N := coreStab.mpr fun k => by rw [AlgEquiv.mul_apply,eq]; simp
    exact (Y.mul_mem_cancel_left (Y.inv_mem (show s ∈ Y from (show D v ≤ Y from le_sup_left) hs))).mp
      (show s⁻¹ * (g*s*g⁻¹) ∈ Y from (show L N ≤ Y from le_sup_right) u)
  have f (g : G) (hg : g ∈ H) (x : G) (hx : x ∈ Y) : g*x*g⁻¹ ∈ Y := by
    obtain ⟨s,hs,u,hu,rfl⟩ := mem_sup_of_normal_right.mp hx
    rw [show g*(s*u)*g⁻¹ = (g*s*g⁻¹)*(g*u*g⁻¹) by group]
    exact Y.mul_mem (t g hg s hs) ((show L N ≤ Y from le_sup_right) ((N.isNormal').conj_mem _ hu _))
  refine ⟨N,le_antisymm ?_ ?_⟩
  · intro g hg
    by_contra ng
    have h : g*d*g⁻¹ ∈ Y := (mem_normalizer_iff.mp hg d).mp ((show D v ≤ Y from le_sup_left) hd)
    have a : Y ≤ stab (g z) := sup_le (fun s hs => fixed.mp (m g ng) s hs)
      (fun _ hs => coreStab.mp hs g)
    have b : (g*d*g⁻¹) (g z) = g z := a h
    apply dz
    exact g.injective (by simpa [AlgEquiv.mul_apply] using b)
  intro g hg
  refine mem_normalizer_iff.mpr (fun x => ⟨f g hg _,fun hx => ?_⟩)
  simpa [mul_assoc] using f g⁻¹ (H.inv_mem hg) _ hx
end

section
variable {v : Val} {p : ℕ} {f : G ≃* G}

theorem preserveIff (N : Level) (cf : Continuous f) (x : G) :
    f x ∈ L N ↔ x ∈ L N :=
  ⟨fun h => by simpa using preserve N f.symm (contInv f cf) h,preserve N f cf⟩

theorem preserveOpen (hv : above v p) (hp : 5 ≤ p) (cf : Continuous f)
    (df : ∀ x, f x ∈ D v ↔ x ∈ D v)
    {H : Subgroup G} (o : IsOpen (H : Set G)) (l : D v ≤ H.normalCore) (x : G) :
    f x ∈ H ↔ x ∈ H := by
  obtain ⟨N,k⟩ := identify hv hp o l
  let Y := D v ⊔ L N
  have a (y : G) : f y ∈ Y ↔ y ∈ Y := by
    change f y ∈ D v ⊔ L N ↔ y ∈ D v ⊔ L N
    rw [mem_sup_of_normal_right,mem_sup_of_normal_right]
    constructor
    · rintro ⟨d,hd,s,hs,t⟩
      obtain ⟨d,rfl⟩ := f.surjective d
      obtain ⟨s,rfl⟩ := f.surjective s
      exact ⟨d,(df d).mp hd,s,(preserveIff N cf s).mp hs,f.injective (by rw [map_mul,t])⟩
    rintro ⟨d,hd,s,hs,rfl⟩
    exact ⟨f d,(df d).mpr hd,f s,preserve N f cf hs,(map_mul _ _ _).symm⟩
  rw [← k,mem_normalizer_iff,mem_normalizer_iff]
  constructor
  · intro h y
    have i := h (f y)
    rw [← map_inv,← map_mul,← map_mul,a,a] at i
    exact i
  intro h y
  obtain ⟨y,rfl⟩ := f.surjective y
  rw [← map_inv,← map_mul,← map_mul,a,a]
  exact h y

theorem innerLevel (e : G ≃* G) (ce : Continuous e) (N : Level) :
    ∃ b : G, ∀ g, red N (e g) = red N (b*g*b⁻¹) := by
  obtain ⟨p,hp,v,hv,l⟩ := splitExists N
  obtain ⟨M,m⟩ := identify hv hp (opL N) ((normal_le_normalCore.mpr le_rfl : L N ≤ _).trans'
    l)
  let Y := D v ⊔ L M
  have my : L M ≤ Y := le_sup_right
  have yo : IsOpen (Y : Set G) := isOpen_mono my (opL M)
  obtain ⟨q,hq,w,hw,t⟩ := splitExists M
  obtain ⟨a,f,cf,u,df⟩ := align hw hq e ce
  have fy := preserveOpen hw hq cf df yo (t.trans (normal_le_normalCore.mpr my))
  have gfy (g x : G) : g * f x * g⁻¹ ∈ Y ↔ g * x * g⁻¹ ∈ Y := by
    let Z := Y.comap (MulAut.conj g).toMonoidHom
    have h : L M ≤ Z := fun z hz => my (M.isNormal'.conj_mem z hz g)
    exact preserveOpen hw hq cf df (isOpen_mono h (opL M)) (t.trans (normal_le_normalCore.mpr h)) x
  have h (g : G) : f g * g⁻¹ ∈ L N := by
    rw [← m,mem_normalizer_iff]
    intro z
    obtain ⟨x,hx⟩ := f.surjective (g⁻¹*z*g)
    have r : g * f x * g⁻¹ = z := by rw [hx]; group
    rw [← r,show f g * g⁻¹ * (g * f x * g⁻¹) * (f g * g⁻¹)⁻¹ = f (g*x*g⁻¹) by
      rw [map_mul,map_mul,map_inv]; group]
    exact (gfy g x).trans (fy _).symm
  refine ⟨a⁻¹,fun g => ?_⟩
  have r : red N (f g * g⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr (h g)
  rw [map_mul,map_inv,mul_inv_eq_one,u,map_mul,map_mul,map_inv] at r
  rw [map_mul,map_mul,inv_inv,map_inv,← r]
  group
end

theorem inner (e : G ≃* G) (ce : Continuous e) :
    ∃ b : G, ∀ g, e g = b*g*b⁻¹ := by
  let A := fun N : Level => {b : G | ∀ g, red N (e g) = red N (b*g*b⁻¹)}
  have cl (N : Level) : IsClosed (A N) := by
    simp only [A,Set.ofPred_forall]
    apply isClosed_iInter
    intro g
    convert ((lcHom (opRed N)).isClosed_fiber (red N (e g))).preimage
      (show Continuous (fun b : G => b*g*b⁻¹) by fun_prop) using 1
    ext; simp [eq_comm]
  obtain ⟨b,hb⟩ := compactRefine A cl (fun k _ h g => redFiner k (h g)) (innerLevel e ce)
  refine ⟨b,fun g => ?_⟩
  by_contra ne
  obtain ⟨N,t⟩ := levelOpen (isClosed_singleton (x := b*g*b⁻¹)).isOpen_compl (e g) ne
  exact t _ (hb N g) rfl

end Rigidity

theorem mo327847_sol_h3 : OMA.R_mo_327847_R2.H3 := by
  exact Rigidity.inner
end
end OMAMerge_H3
end OMAWrap_H3

theorem OMA.solution : type_of% @OMA.S_mo_327847.main :=
  OMA.R_mo_327847_R2.main
    OMAMerge_H1.mo327847_sol_h1
    OMAMerge_H2.mo327847_sol_h2
    OMAMerge_H3.mo327847_sol_h3
