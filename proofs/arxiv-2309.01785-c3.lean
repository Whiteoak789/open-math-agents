import OMAStatements.S_arxiv_2309_01785_c3
import Mathlib

/-!
Hand proof (sketch).  Up to signs the four involutions are `s i` with fixed spaces of dimension
at least 4, and `j = s1 s2 s3 s4` is `J` or `-J`.  Put `g = s1 s2`, `h = s3 s4`, so `j = g h`.
With the positive form `B`, the quadratic forms `B x (g x)` and `B (j x) (g x)` vanish on
4-dimensional subspaces, hence have positive index at most 2.  They are positive on
`W` (where `g = 1`) and on `W'` (where `h = 1`, `g = j`), so both have dimension 2.
The operator `g + g⁻¹` is a scalar `a` modulo `W`, and `h + h⁻¹` a scalar `b` modulo `W'`.
Comparing antilinear parts, `E = W + W'` is stable under `j`.  This gives `a ≥ 0`, while on the
orthogonal complement of `E` (a `j`-stable plane) the index bound gives `a ≤ 0`.
So both quadratic forms vanish there, which forces `g = 0` on that plane, a contradiction.

The lemmas `mem_E`, `dims`, `even_neg`, `big`, `form_inv` are taken from the merged proof
`proofs/arxiv-2309.01785-c2.lean` of this repository.
-/

open Matrix Module


namespace SpInv4

section core
variable {K V : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The configuration attached to a product of four involutions equal to `j`. -/
structure Cfg (B : V →ₗ[K] V →ₗ[K] K) (j g g' : V →ₗ[K] V) (W W' N N' : Submodule K V)
    (a b : K) : Prop where
  dim : finrank K V = 6
  sym : ∀ x y, B x y = B y x
  pos : ∀ x, x ≠ 0 → 0 < B x x
  jj : ∀ x, j (j x) = -x
  jo : ∀ x y, B (j x) (j y) = B x y
  gg' : ∀ x, g (g' x) = x
  g'g : ∀ x, g' (g x) = x
  gs : ∀ x y, B (j (g x)) (g y) = B (j x) y
  dW : 2 ≤ finrank K W
  dW' : 2 ≤ finrank K W'
  dN : 4 ≤ finrank K N
  dN' : 4 ≤ finrank K N'
  hW : ∀ x ∈ W, g x = x
  hW' : ∀ x ∈ W', g x = j x
  hN : ∀ x ∈ N, B x (g x) = 0
  hN' : ∀ x ∈ N', B (j x) (g x) = 0
  ha : ∀ x, g x + g' x - a • x ∈ W
  hb : ∀ x, -j (g x) + g' (j x) - b • x ∈ W'

namespace Cfg
variable {B : V →ₗ[K] V →ₗ[K] K} {j g g' : V →ₗ[K] V} {W W' N N' : Submodule K V} {a b : K}

omit [FiniteDimensional K V] in
lemma jl (c : Cfg B j g g' W W' N N' a b) (x y : V) : B (j x) y = - B x (j y) := by
  have := c.jo x (j y)
  rw [c.jj, map_neg] at this
  linear_combination -this

omit [FiniteDimensional K V] in
lemma jx (c : Cfg B j g g' W W' N N' a b) (x : V) : B x (j x) = 0 := by
  have h1 := c.jl x x
  have h2 := c.sym (j x) x
  linarith

omit [FiniteDimensional K V] in
lemma zero (c : Cfg B j g g' W W' N N' a b) {x : V} (h : B x x = 0) : x = 0 := by
  by_contra hx
  exact (c.pos x hx).ne' h

omit [FiniteDimensional K V] in
lemma nn (c : Cfg B j g g' W W' N N' a b) (x : V) : 0 ≤ B x x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (c.pos x hx).le

omit [FiniteDimensional K V] in
lemma symm (c : Cfg B j g g' W W' N N' a b) :
    Cfg B (-j) (-(j ∘ₗ g)) (g' ∘ₗ j) W' W N' N b a where
  dim := c.dim
  sym := c.sym
  pos := c.pos
  jj x := by simp [c.jj]
  jo x y := by simp [c.jo]
  gg' x := by simp [c.jj, c.gg']
  g'g x := by simp [c.jj, c.g'g]
  gs x y := by
    have h1 := c.gs x y
    have h2 := c.jl (g x) (g y)
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, c.jj]
    linear_combination -h1 + h2
  dW := c.dW'
  dW' := c.dW
  dN := c.dN'
  dN' := c.dN
  hW x hx := by simp [c.hW' x hx, c.jj]
  hW' x hx := by simp [c.hW x hx]
  hN x hx := by
    have h1 := c.hN' x hx
    have h2 := c.jl x (g x)
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg]
    linear_combination h1 - h2
  hN' x hx := by
    have h1 := c.hN x hx
    simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg, neg_neg, c.jo, h1]
  ha x := by
    have := c.hb x
    simpa using this
  hb x := by
    have := c.ha x
    simpa [c.jj] using this

/-- Two subspaces of total dimension more than 6 meet. -/
lemma meet (c : Cfg B j g g' W W' N N' a b) (X Y : Submodule K V)
    (h : 6 < finrank K X + finrank K Y) : ∃ x, x ∈ X ∧ x ∈ Y ∧ x ≠ 0 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq X Y
  have h2 := Submodule.finrank_le (X ⊔ Y)
  rw [c.dim] at h2
  have h3 : 0 < finrank K ↥(X ⊓ Y) := by omega
  obtain ⟨⟨x, hx1, hx2⟩, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.1 h3
  exact ⟨x, hx1, hx2, fun h => hx (Subtype.ext h)⟩

lemma posdim (c : Cfg B j g g' W W' N N' a b) (Y : Submodule K V)
    (h : ∀ x ∈ Y, x ≠ 0 → 0 < B x (g x)) : finrank K Y ≤ 2 := by
  by_contra hc
  obtain ⟨x, h1, h2, h3⟩ := c.meet N Y (by have := c.dN; omega)
  exact (h x h2 h3).ne' (c.hN x h1)

lemma fW (c : Cfg B j g g' W W' N N' a b) : finrank K W = 2 :=
  le_antisymm (c.posdim W fun x hx h => by rw [c.hW x hx]; exact c.pos x h) c.dW

lemma fW' (c : Cfg B j g g' W W' N N' a b) : finrank K W' = 2 := c.symm.fW

lemma inter (c : Cfg B j g g' W W' N N' a b) : W ⊓ W' = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨h1, h2⟩
  have h3 := c.hW' x h2
  rw [c.hW x h1] at h3
  apply c.zero
  have := c.jx x
  rwa [← h3] at this

lemma fE (c : Cfg B j g g' W W' N N' a b) : finrank K ↥(W ⊔ W') = 4 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W W'
  rw [c.inter, finrank_bot, c.fW, c.fW'] at h1
  omega

/-- `g + g⁻¹` and the form. -/
lemma tr (c : Cfg B j g g' W W' N N' a b) (x : V) : B x (g' x) = B (j x) (g (j x)) := by
  have h1 := c.gs (j x) (g' x)
  rw [c.gg', c.jj, map_neg, LinearMap.neg_apply, c.jl] at h1
  rw [c.sym (j x)]
  linear_combination h1

/-- `g + g⁻¹ - a`. -/
def S (g g' : V →ₗ[K] V) (a : K) : V →ₗ[K] V := g + g' - a • LinearMap.id

omit [FiniteDimensional K V] [LinearOrder K] [IsStrictOrderedRing K] in
lemma S_apply (x : V) : S g g' a x = g x + g' x - a • x := by simp [S]

lemma Smem (c : Cfg B j g g' W W' N N' a b) (x : V) : S g g' a x ∈ W := by
  rw [S_apply]; exact c.ha x

lemma Sself (c : Cfg B j g g' W W' N N' a b) (x y : V) :
    B (j (S g g' a x)) y = B (j x) (S g g' a y) := by
  have h1 := c.gs x (g' y)
  have h2 := c.gs (g' x) y
  rw [c.gg'] at h1 h2
  simp only [S_apply, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  linear_combination h1 - h2

lemma Sne (c : Cfg B j g g' W W' N N' a b) : ∃ x, S g g' a x ≠ 0 := by
  by_contra hc
  push Not at hc
  simp only [S_apply, sub_eq_zero] at hc
  have h0 : 0 < finrank K W := by have := c.dW; omega
  obtain ⟨⟨w, hw⟩, hw0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 h0
  have hw0 : w ≠ 0 := fun h => hw0 (Subtype.ext h)
  have h1 := hc w
  have h2 : g' w = w := by have := c.g'g w; rwa [c.hW w hw] at this
  rw [c.hW w hw, h2] at h1
  have h3 : (2 - a) * B w w = 0 := by
    have := congrArg (B w) h1
    simp only [map_add, map_smul, smul_eq_mul] at this
    linear_combination this
  have h4 : a = 2 := by
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · exact absurd (c.zero h) hw0
  have jinj : Function.Injective j := by
    intro x y h
    have := congrArg j h
    simpa [c.jj] using this
  obtain ⟨x, hx1, hx2, hx⟩ := c.meet N (N.map j) (by
    rw [← (Submodule.equivMapOfInjective j jinj N).finrank_eq]
    have := c.dN; omega)
  obtain ⟨y, hy, rfl⟩ := hx2
  have h5 := c.tr y
  have h6 := congrArg (B y) (hc y)
  have h7 := c.hN y hy
  have h8 := c.hN _ hx1
  simp only [map_add, map_smul, smul_eq_mul] at h6
  have h9 : B y y = 0 := by
    rw [h4] at h6
    linarith
  exact hx (by rw [c.zero h9, map_zero])

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma span2 (Y : Submodule K V) (hY : finrank K Y = 2) {u v : V} (hu : u ∈ Y) (hv : v ∈ Y)
    (h : ∀ s t : K, s • u + t • v = 0 → s = 0 ∧ t = 0) {z : V} (hz : z ∈ Y) :
    ∃ s t : K, s • u + t • v = z := by
  have hli : LinearIndependent K ![u, v] := LinearIndependent.pair_iff.2 h
  have h1 : finrank K (Submodule.span K (Set.range ![u, v])) = 2 := by
    rw [finrank_span_eq_card hli]; simp
  have h2 : Submodule.span K (Set.range ![u, v]) ≤ Y := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simpa
  have h3 := Submodule.eq_of_le_of_finrank_eq h2 (by rw [h1, hY])
  rw [← h3, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union] at hz
  exact Submodule.mem_span_pair.1 hz

lemma kerS (c : Cfg B j g g' W W' N N' a b) {x : V} (hx : S g g' a x = 0) {w0 : V}
    (hw0 : w0 ∈ W) : B (j w0) x = 0 := by
  by_contra h0
  obtain ⟨y, hy⟩ := c.Sne
  have hS : ∀ z, B (j (S g g' a z)) x = 0 := fun z => by rw [c.Sself, hx, map_zero]
  have hQ : ∀ z, B (j (S g g' a z)) z = 0 := fun z => by
    have h1 := c.Sself z z
    have h2 := c.jl (S g g' a z) z
    have h3 := c.sym (S g g' a z) (j z)
    linarith
  set w1 := S g g' a y with hw1
  have hp : 0 < B (j w1) (j w1) := by rw [c.jo]; exact c.pos _ hy
  have hz0 : S g g' a (j w1) = 0 := by
    obtain ⟨s, t, hst⟩ := span2 W c.fW hw0 (c.Smem y) (fun s t h => by
      have h1 := congrArg (fun z => B (j z) x) h
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hS, map_zero, LinearMap.zero_apply, mul_zero, add_zero] at h1
      have hs : s = 0 := (mul_eq_zero.1 h1).resolve_right h0
      refine ⟨hs, ?_⟩
      rw [hs, zero_smul, zero_add] at h
      exact (smul_eq_zero.1 h).resolve_right hy) (c.Smem (j w1))
    have h1 := hS (j w1)
    rw [← hst] at h1
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hS, mul_zero, add_zero] at h1
    have hs : s = 0 := (mul_eq_zero.1 h1).resolve_right h0
    have h2 := hQ (j w1)
    rw [← hst, hs, zero_smul, zero_add] at h2
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h2
    have ht : t = 0 := (mul_eq_zero.1 h2).resolve_right hp.ne'
    rw [← hst, hs, ht]; simp
  have h3 := hQ (y + j w1)
  have h4 := hQ y
  rw [← hw1] at h4
  rw [map_add (S g g' a), hz0, add_zero, ← hw1, map_add, h4, zero_add] at h3
  exact hp.ne' h3

/-- The easy direction. -/
lemma Sker (c : Cfg B j g g' W W' N N' a b) {x : V} (hx : ∀ w ∈ W, B (j w) x = 0) :
    S g g' a x = 0 := by
  have h1 : j (S g g' a x) = 0 := by
    apply c.zero
    rw [c.Sself, c.jl, c.sym, hx _ (c.Smem _), neg_zero]
  have := congrArg j h1
  simpa [c.jj] using this

lemma star (c : Cfg B j g g' W W' N N' a b) (x : V) :
    S g g' a x + j (S g g' a (j x)) =
      j (S (-(j ∘ₗ g)) (g' ∘ₗ j) b x) - S (-(j ∘ₗ g)) (g' ∘ₗ j) b (j x) := by
  simp only [S_apply, LinearMap.neg_apply, LinearMap.comp_apply, map_add, map_sub, map_neg,
    map_smul, c.jj, smul_neg, neg_neg]
  abel

lemma nondeg (c : Cfg B j g g' W W' N N' a b) : LinearMap.BilinForm.Nondegenerate B := by
  refine ⟨fun x hx => c.zero (hx x), fun x hx => c.zero (hx x)⟩

lemma isRefl (c : Cfg B j g g' W W' N N' a b) : LinearMap.BilinForm.IsRefl B := by
  intro x y h
  rw [c.sym]; exact h

lemma jinj (c : Cfg B j g g' W W' N N' a b) : Function.Injective j := by
  intro x y h
  have := congrArg j h
  simpa [c.jj] using this

lemma stab1 (c : Cfg B j g g' W W' N N' a b) (h : ∀ w ∈ W, j w ∈ W → w = 0) :
    ∀ x ∈ W ⊔ W', j x ∈ W ⊔ W' := by
  have hFD : W ⊔ W.map j ≤ W' ⊔ W'.map j := by
    intro f hf
    rw [← LinearMap.BilinForm.orthogonal_orthogonal c.nondeg c.isRefl (W' ⊔ W'.map j),
      LinearMap.BilinForm.mem_orthogonal_iff]
    intro x hx
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hx
    have h1 : ∀ w ∈ W', B w x = 0 := fun w hw => hx w (Submodule.mem_sup_left hw)
    have h2 : ∀ w ∈ W', B (j w) x = 0 := fun w hw =>
      hx _ (Submodule.mem_sup_right (Submodule.mem_map_of_mem hw))
    have h3 := c.symm.Sker (x := x) (fun w hw => by
      simp only [LinearMap.neg_apply, map_neg, h2 w hw, neg_zero])
    have h4 := c.symm.Sker (x := j x) (fun w hw => by
      simp only [LinearMap.neg_apply, map_neg, c.jo, h1 w hw, neg_zero])
    have h5 := c.star x
    rw [h3, h4, map_zero, sub_zero] at h5
    have h6 : S g g' a x = 0 := by
      apply h _ (c.Smem x)
      have h7 := congrArg j h5
      rw [map_add, c.jj, map_zero, add_neg_eq_zero] at h7
      rw [h7]; exact c.Smem _
    have h8 : S g g' a (j x) = 0 := by
      rw [h6, zero_add] at h5
      exact c.jinj (by rw [h5, map_zero])
    obtain ⟨u, hu, _, ⟨v, hv, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hf
    have h9 := c.kerS h8 hu
    have h10 := c.kerS h6 hv
    rw [c.jo] at h9
    rw [map_add, c.sym x u, c.sym x (j v), h9, h10, add_zero]
  have hm : ∀ X : Submodule K V, finrank K (X.map j) = finrank K X := fun X =>
    (Submodule.equivMapOfInjective j c.jinj X).finrank_eq.symm
  have hD : finrank K ↥(W' ⊔ W'.map j) ≤ 4 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W' (W'.map j)
    rw [hm, c.fW'] at h1
    omega
  have hF : finrank K ↥(W ⊔ W.map j) = 4 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (W.map j)
    have h2 : W ⊓ W.map j = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨h1, ⟨w, hw, rfl⟩⟩
      rw [h w hw h1]; simp
    rw [hm, c.fW, h2, finrank_bot] at h1
    omega
  have h1 : W ⊔ W.map j = W' ⊔ W'.map j := Submodule.eq_of_le_of_finrank_le hFD (by omega)
  have h2 : W ⊔ W' ≤ W' ⊔ W'.map j :=
    sup_le (le_trans le_sup_left h1.le) le_sup_left
  have h3 : W ⊔ W' = W' ⊔ W'.map j :=
    Submodule.eq_of_le_of_finrank_le h2 (by rw [c.fE]; exact hD)
  rw [h3]
  intro x hx
  obtain ⟨u, hu, _, ⟨v, hv, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add, c.jj]
  exact add_mem (Submodule.mem_sup_right (Submodule.mem_map_of_mem hu))
    (Submodule.mem_sup_left (neg_mem hv))

lemma indep (c : Cfg B j g g' W W' N N' a b) {w : V} (h0 : w ≠ 0) (s t : K)
    (h : s • w + t • j w = 0) : s = 0 ∧ t = 0 := by
  have h1 := congrArg (B w) h
  have h2 := congrArg (B (j w)) h
  simp only [map_add, map_smul, smul_eq_mul, c.jo, c.jx, map_zero, mul_zero, add_zero,
    c.sym (j w) w, zero_add] at h1 h2
  have h3 := (c.pos w h0).ne'
  exact ⟨(mul_eq_zero.1 h1).resolve_right h3, (mul_eq_zero.1 h2).resolve_right h3⟩

lemma line (c : Cfg B j g g' W W' N N' a b) (Y : Submodule K V) (hY : finrank K Y = 2) {w : V}
    (hw : w ∈ Y) (hjw : j w ∈ Y) (h0 : w ≠ 0) : ∀ x ∈ Y, j x ∈ Y := by
  intro x hx
  obtain ⟨s, t, rfl⟩ := span2 Y hY hw hjw (c.indep h0) hx
  rw [map_add, map_smul, map_smul, c.jj]
  exact add_mem (Y.smul_mem _ hjw) (Y.smul_mem _ (neg_mem hw))

lemma stab (c : Cfg B j g g' W W' N N' a b) : ∀ x ∈ W ⊔ W', j x ∈ W ⊔ W' := by
  by_cases h : ∀ w ∈ W, j w ∈ W → w = 0
  · exact c.stab1 h
  by_cases h' : ∀ w ∈ W', j w ∈ W' → w = 0
  · intro x hx
    have := c.symm.stab1 (fun w hw hjw => h' w hw (by simpa using hjw)) x (by rwa [sup_comm])
    rw [sup_comm] at this
    simpa using this
  push Not at h h'
  obtain ⟨w, h1, h2, h3⟩ := h
  obtain ⟨w', h1', h2', h3'⟩ := h'
  intro x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  exact add_mem (Submodule.mem_sup_left (c.line W c.fW h1 h2 h3 u hu))
    (Submodule.mem_sup_right (c.line W' c.fW' h1' h2' h3' v hv))

lemma a_nonneg (c : Cfg B j g g' W W' N N' a b) : 0 ≤ a := by
  have h0 : 0 < finrank K W' := by rw [c.fW']; omega
  obtain ⟨⟨x, hx⟩, hx0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 h0
  have hx0 : x ≠ 0 := fun h => hx0 (Subtype.ext h)
  have rel : ∀ w ∈ W, B w x = - B w (j x) := by
    intro w hw
    have h1 := c.gs w x
    rw [c.hW w hw, c.hW' x hx, c.jo, c.jl] at h1
    exact h1
  obtain ⟨w, hw, v, hv, hwv⟩ := Submodule.mem_sup.1 (c.stab x (Submodule.mem_sup_right hx))
  have h1 : 0 ≤ B (j x) (g (j x)) := by
    have e : B (j x) (g (j x)) = B w w := by
      rw [← hwv, map_add g, c.hW w hw, c.hW' v hv]
      have h2 := c.gs w v
      rw [c.hW w hw, c.hW' v hv, c.jo, c.jl] at h2
      simp only [map_add, LinearMap.add_apply, c.jx]
      rw [c.sym v w, h2]; ring
    rw [e]; exact c.nn w
  have h2 := c.tr x
  have h3 := c.Smem x
  have h4 : g' (j x) = x := by rw [← c.hW' x hx, c.g'g]
  have h5 : B (S g g' a x) x = 0 := by
    have h6 := c.gs (g' x) (g' (j x))
    rw [c.gg', c.gg', h4, c.jo] at h6
    have h7 := rel _ h3
    have h8 := c.jl (S g g' a x) x
    have h9 : B (j (S g g' a x)) x = 0 := by
      rw [S_apply, c.hW' x hx]
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, c.jj, map_neg, LinearMap.neg_apply]
      rw [c.sym (j x) x, c.jx]
      linear_combination -h6
    linarith
  rw [S_apply, c.hW' x hx] at h5
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul] at h5
  rw [c.sym (j x) x, c.jx, c.sym (g' x) x, h2] at h5
  by_contra hc
  push Not at hc
  have := mul_neg_of_neg_of_pos hc (c.pos x hx0)
  linarith

/-- On the complement of `W + W'`. -/
lemma perp (c : Cfg B j g g' W W' N N' a b) {x : V} (hx : ∀ e ∈ W ⊔ W', B e x = 0) :
    (∀ e ∈ W ⊔ W', B e (j x) = 0) ∧ (∀ e ∈ W ⊔ W', B e (g x) = 0) ∧ B x (g x) ≤ 0 ∧
      B x (g x) + B (j x) (g (j x)) = a * B x x := by
  have hj : ∀ e ∈ W ⊔ W', B e (j x) = 0 := fun e he => by
    have h1 := c.jl e x
    rw [hx _ (c.stab e he)] at h1
    linarith
  have hS : S g g' a x = 0 := c.Sker fun w hw => hx _ (c.stab _ (Submodule.mem_sup_left hw))
  rw [S_apply, sub_eq_zero] at hS
  have hgE : ∀ e ∈ W ⊔ W', g e ∈ W ⊔ W' := by
    intro e he
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 he
    rw [map_add, c.hW u hu, c.hW' v hv]
    exact add_mem (Submodule.mem_sup_left hu) (c.stab _ (Submodule.mem_sup_right hv))
  have hg' : ∀ e ∈ W ⊔ W', B e (g' x) = 0 := fun e he => by
    have h1 := c.gs (g' x) (j e)
    rw [c.gg', c.jo, c.jl, c.sym x, hx _ (c.stab _ (hgE _ (c.stab _ he))), neg_zero] at h1
    rw [c.sym]; exact h1.symm
  have hg : ∀ e ∈ W ⊔ W', B e (g x) = 0 := fun e he => by
    have h1 := congrArg (B e) hS
    rw [map_add, map_smul, hx e he, hg' e he] at h1
    simpa using h1
  refine ⟨hj, hg, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have hx0 : x ≠ 0 := by rintro rfl; simp at hc
    have hp := c.posdim (W ⊔ Submodule.span K {x}) (by
      intro y hy hy0
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hy
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hv
      have h1 := hg u (Submodule.mem_sup_left hu)
      have h2 := hx u (Submodule.mem_sup_left hu)
      have e : B (u + t • x) (g (u + t • x)) = B u u + t * t * B x (g x) := by
        rw [map_add g, map_smul, c.hW u hu]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          h1, c.sym x u, h2]
        ring
      rw [e]
      by_cases ht : t = 0
      · subst ht
        have : u ≠ 0 := by rintro rfl; simp at hy0
        have := c.pos u this
        simpa using this
      · have h3 := c.nn u
        have h4 : 0 < t * t * B x (g x) := mul_pos (mul_self_pos.2 ht) hc
        linarith)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span K {x})
    have h2 : W ⊓ Submodule.span K {x} = ⊥ := by
      rw [eq_bot_iff]
      rintro y ⟨h1, h2⟩
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 h2
      have := hx _ (Submodule.mem_sup_left h1)
      have h3 : B (t • x) (t • x) = 0 := by rw [map_smul, this]; simp
      exact c.zero h3
    rw [h2, finrank_bot, finrank_span_singleton hx0, c.fW] at h1
    omega
  · have h1 := congrArg (B x) hS
    rw [map_add, map_smul, c.tr, smul_eq_mul] at h1
    exact h1

theorem false (c : Cfg B j g g' W W' N N' a b) : False := by
  have hL := LinearMap.BilinForm.finrank_orthogonal c.nondeg (W ⊔ W')
  rw [c.dim, c.fE] at hL
  set L := LinearMap.BilinForm.orthogonal B (W ⊔ W') with hLdef
  have mL : ∀ x, x ∈ L ↔ ∀ e ∈ W ⊔ W', B e x = 0 := fun x =>
    LinearMap.BilinForm.mem_orthogonal_iff
  have h0 : 0 < finrank K L := by omega
  obtain ⟨⟨x, hx⟩, hx0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 h0
  have hx0 : x ≠ 0 := fun h => hx0 (Subtype.ext h)
  have hx' := (mL x).1 hx
  have key : ∀ {j g g' : V →ₗ[K] V} {W W' N N' : Submodule K V} {a b : K},
      Cfg B j g g' W W' N N' a b → (∀ e ∈ W ⊔ W', B e x = 0) → B x (g x) = 0 := by
    intro j g g' W W' N N' a b c hx
    obtain ⟨h1, h2, h3, h4⟩ := c.perp hx
    obtain ⟨_, _, h5, _⟩ := c.perp h1
    have := mul_nonneg c.a_nonneg (c.nn x)
    linarith
  have hA := key c hx'
  have hB := key c.symm (by rwa [sup_comm])
  simp only [LinearMap.neg_apply, LinearMap.comp_apply, map_neg] at hB
  obtain ⟨h1, h2, -, -⟩ := c.perp hx'
  obtain ⟨s, t, hst⟩ := span2 L hL hx ((mL _).2 h1) (c.indep hx0) ((mL _).2 h2)
  have h3 : B (g x) (g x) = 0 := by
    have h4 := c.jl x (g x)
    nth_rw 1 [← hst]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hA]
    rw [h4]
    linear_combination t * hB
  have h4 := c.zero h3
  have := c.g'g x
  rw [h4, map_zero] at this
  exact hx0 this.symm

end Cfg
end core

section scal
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A self-adjoint operator for an alternating form, living on the image (of dimension at most 2)
of `p`, is a multiple of `p`. -/
lemma scal1 (h2 : (2 : K) ≠ 0) (Ω : V →ₗ[K] V →ₗ[K] K) (alt : ∀ x y, Ω x y = -Ω y x)
    (nd : ∀ u, u ≠ 0 → ∃ y, Ω u y ≠ 0) (p M : V →ₗ[K] V)
    (pp : ∀ x, p (p x) = (2 : K) • p x) (ps : ∀ x y, Ω (p x) y = Ω x (p y))
    (Ms : ∀ x y, Ω (M x) y = Ω x (M y)) (Mp : ∀ x, M (p x) = (2 : K) • M x)
    (Mr : ∀ x, M x ∈ LinearMap.range p) (hr : finrank K (LinearMap.range p) ≤ 2) :
    ∃ c : K, ∀ x, M x = c • p x := by
  have alt0 : ∀ x, Ω x x = 0 := fun x => by
    have h := alt x x
    have : (2 : K) * Ω x x = 0 := by linear_combination h
    exact (mul_eq_zero.1 this).resolve_left h2
  by_cases h0 : ∀ x, p x = 0
  · refine ⟨0, fun x => ?_⟩
    obtain ⟨y, hy⟩ := Mr x
    rw [← hy, h0, zero_smul]
  push Not at h0
  obtain ⟨x0, hx0⟩ := h0
  obtain ⟨y, hy⟩ := nd _ hx0
  have huv : Ω (p x0) (p y) ≠ 0 := by
    rw [← ps, pp, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_ne_zero h2 hy
  set u := p x0 with hu
  set v := p y with hv
  have hvu : Ω v u ≠ 0 := by rw [alt]; exact neg_ne_zero.2 huv
  have hli : LinearIndependent K ![u, v] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have e1 := congrArg (fun z => Ω z v) h
    have e2 := congrArg (fun z => Ω z u) h
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, alt0,
      mul_zero, add_zero, zero_add, map_zero, LinearMap.zero_apply] at e1 e2
    exact ⟨(mul_eq_zero.1 e1).resolve_right huv, (mul_eq_zero.1 e2).resolve_right hvu⟩
  have h1 : finrank K (Submodule.span K (Set.range ![u, v])) = 2 := by
    rw [finrank_span_eq_card hli]; simp
  have h3 : Submodule.span K (Set.range ![u, v]) ≤ LinearMap.range p := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨x0, rfl⟩
    · exact ⟨y, rfl⟩
  have h4 := Submodule.eq_of_le_of_finrank_le h3 (by rw [h1]; exact hr)
  have sp : ∀ z ∈ LinearMap.range p, ∃ s t : K, s • u + t • v = z := by
    intro z hz
    rw [← h4, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union] at hz
    exact Submodule.mem_span_pair.1 hz
  have Mz : ∀ z, Ω (M z) z = 0 := fun z => by
    have e1 := Ms z z
    have e2 := alt z (M z)
    have : (2 : K) * Ω (M z) z = 0 := by linear_combination e1 + e2
    exact (mul_eq_zero.1 this).resolve_left h2
  obtain ⟨a, b, hab⟩ := sp _ (Mr u)
  obtain ⟨b', a', hab'⟩ := sp _ (Mr v)
  have hb : b = 0 := by
    have e := Mz u
    rw [← hab] at e
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, alt0,
      mul_zero, zero_add] at e
    exact (mul_eq_zero.1 e).resolve_right hvu
  have hb' : b' = 0 := by
    have e := Mz v
    rw [← hab'] at e
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, alt0,
      mul_zero, add_zero] at e
    exact (mul_eq_zero.1 e).resolve_right huv
  have haa : a = a' := by
    have e := Ms u v
    rw [← hab, ← hab', hb, hb'] at e
    simp only [zero_smul, add_zero, zero_add, map_smul, LinearMap.smul_apply, smul_eq_mul] at e
    exact mul_right_cancel₀ huv e
  refine ⟨a / 2, fun x => ?_⟩
  obtain ⟨s, t, hst⟩ := sp (p x) ⟨x, rfl⟩
  have e : (2 : K) • M x = a • p x := by
    rw [← Mp, ← hst, map_add, map_smul, map_smul, ← hab, ← hab', hb, hb', ← haa]
    module
  rw [div_eq_inv_mul, mul_smul, ← e, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- For two symplectic involutions `s`, `t` with small `-1`-spaces, `s t + t s` is a scalar modulo
the common fixed space. -/
lemma scal2 (h2 : (2 : K) ≠ 0) (Ω : V →ₗ[K] V →ₗ[K] K) (alt : ∀ x y, Ω x y = -Ω y x)
    (nd : ∀ u, u ≠ 0 → ∃ y, Ω u y ≠ 0) (s t : V →ₗ[K] V)
    (ss : ∀ x, s (s x) = x) (tt : ∀ x, t (t x) = x)
    (sS : ∀ x y, Ω (s x) (s y) = Ω x y) (tS : ∀ x y, Ω (t x) (t y) = Ω x y)
    (ds : finrank K V ≤ 2 + finrank K (LinearMap.ker (s - LinearMap.id)))
    (dt : finrank K V ≤ 2 + finrank K (LinearMap.ker (t - LinearMap.id))) :
    ∃ l : K, ∀ x, s (t x) + t (s x) - l • x ∈
      LinearMap.ker (s - LinearMap.id) ⊓ LinearMap.ker (t - LinearMap.id) := by
  obtain ⟨p, hp⟩ : ∃ p : V →ₗ[K] V, p = s - LinearMap.id := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : V →ₗ[K] V, q = t - LinearMap.id := ⟨_, rfl⟩
  rw [← hp] at ds ⊢
  rw [← hq] at dt ⊢
  have pa : ∀ x, p x = s x - x := fun x => by simp [hp]
  have qa : ∀ x, q x = t x - x := fun x => by simp [hq]
  have pp : ∀ x, p (p x) = (-2 : K) • p x := fun x => by
    simp only [pa, map_sub, ss]; module
  have qq : ∀ x, q (q x) = (-2 : K) • q x := fun x => by
    simp only [qa, map_sub, tt]; module
  have ps : ∀ x y, Ω (p x) y = Ω x (p y) := fun x y => by
    have h := sS x (s y)
    rw [ss] at h
    simp only [pa, map_sub, LinearMap.sub_apply, h]
  have qs : ∀ x y, Ω (q x) y = Ω x (q y) := fun x y => by
    have h := tS x (t y)
    rw [tt] at h
    simp only [qa, map_sub, LinearMap.sub_apply, h]
  have rp := LinearMap.finrank_range_add_finrank_ker p
  have rq := LinearMap.finrank_range_add_finrank_ker q
  have neg2 : (-2 : K) ≠ 0 := neg_ne_zero.2 h2
  have rn : ∀ r : V →ₗ[K] V, LinearMap.range (-r) = LinearMap.range r := fun r => by
    ext x
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨-y, by simp⟩
    · rintro ⟨y, rfl⟩; exact ⟨-y, by simp⟩
  obtain ⟨c, hc⟩ := scal1 h2 Ω alt nd (-p) (p ∘ₗ q ∘ₗ p)
    (fun x => by simp [pp]) (fun x y => by simp [ps])
    (fun x y => by simp [ps, qs]) (fun x => by simp [pp])
    (fun x => by rw [rn]; exact ⟨q (p x), rfl⟩) (by rw [rn]; omega)
  obtain ⟨d, hd⟩ := scal1 h2 Ω alt nd (-q) (q ∘ₗ p ∘ₗ q)
    (fun x => by simp [qq]) (fun x y => by simp [qs])
    (fun x y => by simp [ps, qs]) (fun x => by simp [qq])
    (fun x => by rw [rn]; exact ⟨p (q x), rfl⟩) (by rw [rn]; omega)
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, smul_neg] at hc hd
  have key : ∃ e : K, (∀ x, p (q (p x)) = -(e • p x)) ∧ ∀ x, q (p (q x)) = -(e • q x) := by
    by_cases h0 : ∀ x, p (q x) = 0
    · have h1 : ∀ x, q (p x) = 0 := by
        intro x
        by_contra hne
        obtain ⟨y, hy⟩ := nd _ hne
        rw [qs, ps, h0, map_zero] at hy
        exact hy rfl
      exact ⟨0, fun x => by simp [h1], fun x => by simp [h0]⟩
    · push Not at h0
      obtain ⟨x, hx⟩ := h0
      have e1 := hc (q x)
      rw [hd x, map_neg, map_smul, neg_inj] at e1
      have e2 : d = c := smul_left_injective K hx e1
      exact ⟨c, hc, by rw [← e2]; exact hd⟩
  obtain ⟨e, h1, h3⟩ := key
  refine ⟨-e - 2, fun x => ?_⟩
  have hs : ∀ x, s x = x + p x := fun x => by rw [pa]; abel
  have ht : ∀ x, t x = x + q x := fun x => by rw [qa]; abel
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · simp only [hs, ht, map_add, map_sub, map_smul, h1, pp]
    module
  · simp only [hs, ht, map_add, map_sub, map_smul, h3, qq]
    module

end scal

section four
variable {K V : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem four (B : V →ₗ[K] V →ₗ[K] K) (j : V →ₗ[K] V) (dim : finrank K V = 6)
    (sym : ∀ x y, B x y = B y x) (pos : ∀ x, x ≠ 0 → 0 < B x x)
    (jj : ∀ x, j (j x) = -x) (jo : ∀ x y, B (j x) (j y) = B x y)
    (s : Fin 4 → V →ₗ[K] V) (ss : ∀ i x, s i (s i x) = x)
    (sS : ∀ i x y, B (j (s i x)) (s i y) = B (j x) y)
    (ds : ∀ i, 4 ≤ finrank K (LinearMap.ker (s i - LinearMap.id)))
    (hj : ∀ x, j x = s 0 (s 1 (s 2 (s 3 x)))) : False := by
  have two : (2 : K) ≠ 0 := two_ne_zero
  have jl : ∀ x y, B (j x) y = - B x (j y) := fun x y => by
    have := jo x (j y)
    rw [jj, map_neg] at this
    linear_combination -this
  have sa : ∀ i x y, B (j (s i x)) y = B (j x) (s i y) := fun i x y => by
    have := sS i x (s i y)
    rwa [ss] at this
  have alt : ∀ x y, (B ∘ₗ j) x y = -(B ∘ₗ j) y x := fun x y => by
    simp only [LinearMap.comp_apply]
    rw [jl, sym x]
  have a0 : ∀ x, B (j x) x = 0 := fun x => by
    have h := alt x x
    simp only [LinearMap.comp_apply] at h
    linarith
  have nd : ∀ u, u ≠ 0 → ∃ y, (B ∘ₗ j) u y ≠ 0 := fun u hu => by
    refine ⟨j u, ?_⟩
    rw [LinearMap.comp_apply, jo]
    exact (pos u hu).ne'
  have mk : ∀ i x, x ∈ LinearMap.ker (s i - LinearMap.id) ↔ s i x = x := fun i x => by
    simp [LinearMap.mem_ker, sub_eq_zero]
  have dd : ∀ i k, 2 ≤ finrank K ↥(LinearMap.ker (s i - LinearMap.id) ⊓
      LinearMap.ker (s k - LinearMap.id)) := fun i k => by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (s i - LinearMap.id))
      (LinearMap.ker (s k - LinearMap.id))
    have h2 := Submodule.finrank_le (LinearMap.ker (s i - LinearMap.id) ⊔
      LinearMap.ker (s k - LinearMap.id))
    have h3 := ds i
    have h4 := ds k
    omega
  have sc := fun i k => scal2 two (B ∘ₗ j) alt nd (s i) (s k) (ss i) (ss k) (sS i) (sS k)
    (by have := ds i; omega) (by have := ds k; omega)
  obtain ⟨a, ha⟩ := sc 0 1
  obtain ⟨b, hb⟩ := sc 2 3
  have jg : ∀ x, j (s 0 (s 1 x)) = -(s 3 (s 2 x)) := fun x => by
    have h := hj (s 3 (s 2 x))
    rw [ss, ss] at h
    rw [← h, jj]
  refine Cfg.false (B := B) (j := j) (g := s 0 ∘ₗ s 1) (g' := s 1 ∘ₗ s 0)
    (W := LinearMap.ker (s 0 - LinearMap.id) ⊓ LinearMap.ker (s 1 - LinearMap.id))
    (W' := LinearMap.ker (s 2 - LinearMap.id) ⊓ LinearMap.ker (s 3 - LinearMap.id))
    (N := LinearMap.ker (s 3 - LinearMap.id)) (N' := LinearMap.ker (s 1 - LinearMap.id))
    (a := a) (b := b)
    { dim := dim, sym := sym, pos := pos, jj := jj, jo := jo
      gg' := fun x => by simp [ss]
      g'g := fun x => by simp [ss]
      gs := fun x y => by simp [sS]
      dW := dd _ _, dW' := dd _ _, dN := ds _, dN' := ds _
      hW := ?_, hW' := ?_, hN := ?_, hN' := ?_, ha := ha, hb := ?_ }
  · rintro x ⟨h1, h2⟩
    rw [LinearMap.comp_apply, (mk _ _).1 h2, (mk _ _).1 h1]
  · rintro x ⟨h1, h2⟩
    rw [hj, (mk _ _).1 h2, (mk _ _).1 h1, LinearMap.comp_apply]
  · intro x hx
    have h4 : B (j x) (s 2 x) = 0 := by
      have h5 := sa 2 x x
      have h6 := alt (s 2 x) x
      simp only [LinearMap.comp_apply] at h6
      linarith
    have h7 := jo x (s 0 (s 1 x))
    rw [jg, map_neg, ← sa, (mk _ _).1 hx] at h7
    rw [LinearMap.comp_apply, ← h7, h4, neg_zero]
  · intro x hx
    rw [LinearMap.comp_apply, (mk _ _).1 hx]
    have h5 := sa 0 x x
    have h6 := alt (s 0 x) x
    simp only [LinearMap.comp_apply] at h6
    linarith
  · intro x
    have h1 := hb x
    have h2 : s 1 (s 0 (j x)) = s 2 (s 3 x) := by rw [hj, ss, ss]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, jg, h2, neg_neg, add_comm (s 3 (s 2 x))]
    exact h1

end four

section lin
variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The `ε`-eigenspace. -/
abbrev E (L : V →ₗ[K] V) (ε : K) : Submodule K V := LinearMap.ker (L - ε • LinearMap.id)

omit [FiniteDimensional K V] in
lemma mem_E (L : V →ₗ[K] V) (ε : K) (x : V) : x ∈ E L ε ↔ L x = ε • x := by
  simp [E, LinearMap.mem_ker, sub_eq_zero]

lemma dims (h2 : (2 : K) ≠ 0) (L : V →ₗ[K] V) (hL : ∀ x, L (L x) = x) :
    finrank K (E L 1) + finrank K (E L (-1)) = finrank K V := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (E L 1) (E L (-1))
  have hinf : E L 1 ⊓ E L (-1) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨h1, h3⟩
    have h1 := (mem_E L 1 x).1 h1
    have h3 := (mem_E L (-1) x).1 h3
    rw [h1] at h3
    have : (2 : K) • x = 0 := by
      rw [two_smul]; nth_rw 1 [← one_smul K x]; rw [h3]; simp
    simpa [h2] using this
  have hsup : E L 1 ⊔ E L (-1) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [Submodule.mem_sup]
    refine ⟨(2:K)⁻¹ • (x + L x), ?_, (2:K)⁻¹ • (x - L x), ?_, ?_⟩
    · rw [mem_E, map_smul, map_add, hL, one_smul, add_comm]
    · rw [mem_E, map_smul, map_sub, hL]; module
    · rw [← smul_add, add_add_sub_cancel, ← two_smul K x, smul_smul, inv_mul_cancel₀ h2, one_smul]
  rw [hinf, hsup, finrank_bot, finrank_top] at h
  omega

lemma even_neg (h2 : (2 : K) ≠ 0) (L : V →ₗ[K] V) (hL : ∀ x, L (L x) = x) (hd : LinearMap.det L = 1) :
    Even (finrank K (E L (-1))) := by
  have he : E L (-1) ≤ (E L (-1)).comap L := by
    intro x hx
    rw [Submodule.mem_comap, mem_E, hL]
    rw [(mem_E _ _ _).1 hx]; simp
  have h := LinearMap.det_eq_det_mul_det (E L (-1)) L he
  have h1 : L.restrict (p := E L (-1)) (q := E L (-1)) (fun x hx => he hx) = (-1 : K) • LinearMap.id := by
    ext x
    have := (mem_E _ _ _).1 x.2
    simpa using this
  have h3 : (E L (-1)).mapQ (E L (-1)) L he = LinearMap.id := by
    ext x
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.id_apply]
    rw [Submodule.Quotient.eq, mem_E, map_sub, hL]
    simp
  rw [hd, h1, h3, LinearMap.det_id, mul_one, LinearMap.det_smul, LinearMap.det_id, mul_one] at h
  by_contra hc
  rw [Nat.not_even_iff_odd] at hc
  rw [hc.neg_one_pow] at h
  exact h2 (by linear_combination h)

/-- In dimension `4k+2` an involution of determinant one has an eigenspace of dimension at least `2k+2`. -/
lemma big (h2 : (2 : K) ≠ 0) (L : V →ₗ[K] V) (hL : ∀ x, L (L x) = x) (hd : LinearMap.det L = 1) (k : ℕ)
    (hV : finrank K V = 4 * k + 2) : ∃ ε : K, ε * ε = 1 ∧ 2 * k + 2 ≤ finrank K (E L ε) := by
  have h := dims h2 L hL
  obtain ⟨r, hr⟩ := even_neg h2 L hL hd
  by_cases hc : 2 * k + 2 ≤ finrank K (E L (-1))
  · exact ⟨-1, by simp, hc⟩
  · exact ⟨1, by simp, by omega⟩

end lin

section mat
variable {K : Type} [Field K] {m : ℕ}

lemma form_inv {c : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K} (hc : c ∈ symplecticGroup (Fin m) K)
    (x y : Fin m ⊕ Fin m → K) : (c *ᵥ x) ⬝ᵥ (J (Fin m) K *ᵥ (c *ᵥ y)) = x ⬝ᵥ (J (Fin m) K *ᵥ y) := by
  have h := SymplecticGroup.mem_iff'.1 hc
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h]

end mat

section final
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
open OMA.S_arxiv_2309_01785_c3

/-- The standard dot product as a bilinear map. -/
def dotB (K : Type) [Field K] :
    (Fin 3 ⊕ Fin 3 → K) →ₗ[K] (Fin 3 ⊕ Fin 3 → K) →ₗ[K] K :=
  LinearMap.mk₂ K (fun x y => x ⬝ᵥ y) add_dotProduct (fun c x y => smul_dotProduct c x y)
    dotProduct_add (fun c x y => dotProduct_smul c x y)

lemma dotB_apply (x y : Fin 3 ⊕ Fin 3 → K) : dotB K x y = x ⬝ᵥ y := rfl

lemma nofour (e : K) (he : e * e = 1) :
    ¬ IsProdFourInvolutions (e • J (Fin 3) K) := by
  rintro ⟨a, ha, b, hb, c, hc, d, hd, a2, b2, c2, d2, hG⟩
  have hV : finrank K (Fin 3 ⊕ Fin 3 → K) = 4 * 1 + 2 := by simp
  have two : (2 : K) ≠ 0 := two_ne_zero
  obtain ⟨A, hA⟩ : ∃ A : Fin 4 → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) K, A = ![a, b, c, d] :=
    ⟨_, rfl⟩
  have Am : ∀ i, A i ∈ symplecticGroup (Fin 3) K := by
    intro i; rw [hA]; fin_cases i <;> assumption
  have A2 : ∀ i, A i * A i = 1 := by
    intro i; rw [hA]; fin_cases i <;> assumption
  have inv : ∀ i x, toLin' (A i) (toLin' (A i) x) = x := by
    intro i x
    rw [toLin'_apply, toLin'_apply, mulVec_mulVec, A2, one_mulVec]
  have bg := fun i => big two (toLin' (A i)) (inv i)
    (by rw [LinearMap.det_toLin', SymplecticGroup.det_eq_one (Am i)]) 1 hV
  choose ε ε1 ε2 using bg
  obtain ⟨δ, hδ⟩ : ∃ δ : K, δ = ε 0 * ε 1 * ε 2 * ε 3 * e := ⟨_, rfl⟩
  have hδ1 : δ * δ = 1 := by
    rw [hδ]
    calc _ = (ε 0 * ε 0) * (ε 1 * ε 1) * (ε 2 * ε 2) * (ε 3 * ε 3) * (e * e) := by ring
      _ = 1 := by simp only [ε1, he, mul_one]
  have JJ : ∀ x : Fin 3 ⊕ Fin 3 → K, J (Fin 3) K *ᵥ (J (Fin 3) K *ᵥ x) = -x := fun x => by
    rw [mulVec_mulVec, J_squared, neg_mulVec, one_mulVec]
  refine four (dotB K) (δ • toLin' (J (Fin 3) K)) (by rw [hV]) (fun x y => dotProduct_comm x y)
    ?_ ?_ ?_ (fun i => ε i • toLin' (A i)) ?_ ?_ ?_ ?_
  · intro x hx
    have h0 : x ⬝ᵥ x ≠ 0 := fun h => hx (dotProduct_self_eq_zero.1 h)
    have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    rw [dotB_apply]
    exact lt_of_le_of_ne h1 (Ne.symm h0)
  · intro x
    simp only [LinearMap.smul_apply, toLin'_apply, mulVec_smul, JJ, smul_smul, hδ1, one_smul]
  · intro x y
    have h := form_inv (SymplecticGroup.J_mem (Fin 3) K) x y
    simp only [LinearMap.smul_apply, toLin'_apply, map_smul, smul_eq_mul, dotB_apply]
    have h1 : (J (Fin 3) K *ᵥ x) ⬝ᵥ (J (Fin 3) K *ᵥ y) = x ⬝ᵥ y := by
      have h2 := SymplecticGroup.mem_iff'.1 (SymplecticGroup.J_mem (Fin 3) K)
      rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, J_transpose, neg_mul,
        J_squared, neg_neg, one_mulVec]
    rw [h1, ← mul_assoc, hδ1, one_mul]
  · intro i x
    simp only [LinearMap.smul_apply, map_smul, inv, smul_smul, ε1, one_smul]
  · intro i x y
    have h := form_inv (Am i) y x
    simp only [LinearMap.smul_apply, toLin'_apply, map_smul, smul_eq_mul, dotB_apply]
    rw [dotProduct_comm _ (A i *ᵥ y), h, dotProduct_comm y]
    linear_combination δ * ((J (Fin 3) K *ᵥ x) ⬝ᵥ y) * ε1 i
  · intro i
    refine le_trans (ε2 i) (Submodule.finrank_mono ?_)
    intro x hx
    have hx := (mem_E _ _ _).1 hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, hx, smul_smul, ε1, one_smul,
      LinearMap.id_apply, sub_self]
  · intro x
    have h := congrArg (fun M => M *ᵥ x) hG
    have hJ : J (Fin 3) K *ᵥ x = e • (a *ᵥ (b *ᵥ (c *ᵥ (d *ᵥ x)))) := by
      simp only [mulVec_mulVec, ← mul_assoc]
      rw [← hG, smul_mulVec, smul_smul, he, one_smul]
    have h0 : A 0 = a := by rw [hA]; rfl
    have h1 : A 1 = b := by rw [hA]; rfl
    have h2 : A 2 = c := by rw [hA]; rfl
    have h3 : A 3 = d := by rw [hA]; rfl
    simp only [LinearMap.smul_apply, toLin'_apply, mulVec_smul, smul_smul, h0, h1, h2, h3, hJ]
    congr 1
    rw [hδ]
    linear_combination (ε 0 * ε 1 * ε 2 * ε 3) * he

end final

end SpInv4

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01785_c3.main := by
  have hJ : ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      ¬ OMA.S_arxiv_2309_01785_c3.IsProdFourInvolutions (J (Fin 3) K) := fun K _ _ _ h =>
    SpInv4.nofour (1 : K) (one_mul 1) (by rwa [one_smul])
  refine ⟨fun K _ _ _ => ⟨SymplecticGroup.neg_mem (SymplecticGroup.J_mem _ _), fun h =>
    SpInv4.nofour (-1 : K) (by simp) (by rwa [neg_one_smul]), SymplecticGroup.J_mem _ _,
    hJ K⟩, fun h => ?_⟩
  exact hJ ℚ (h ℚ two_ne_zero 1 le_rfl _ (SymplecticGroup.J_mem _ _))
