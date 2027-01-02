import OMAReductions.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Step neural-code-max-closed-dimension-grows.R1.H1.R1.H2.R1.H3.R1.H4.R1.H1
-- Credit: @Dyadd
-- Uses work by @leviathofnoesia, PythonProgrammer77 and Qwert-ly; the sources are linked at each part.

section
-- Credit: @leviathofnoesia
open OMA.S_neural_code_max_closed_dimension_grows

section
/-!
Closed code definitions from Qwert-ly and the cap lemma from PythonProgrammer77.
These excerpts avoid importing the conjecture as an unproved declaration.
https://github.com/lefttosolve2/open-math-agents/blob/a90d661d9e/statements/neural-code-max-closed-dimension-grows.lean
https://github.com/lefttosolve2/open-math-agents/blob/a90d661d9e/reductions/neural-code-max-closed-dimension-grows.R3.lean
-/
open Set
namespace ClosedGrowth

variable {n : ℕ}

lemma pattern {E : Type} (U : Fin n → Set E) (x : E) :
    ∃ s : Finset (Fin n), ∀ i, x ∈ U i ↔ i ∈ s := by
  classical
  exact ⟨Finset.univ.filter fun i => x ∈ U i, fun i => by simp⟩


lemma polytopeCuts {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite I]
    (q : I → E) (f : I → E →L[ℝ] ℝ)
    (sep : ∀ i j, i ≠ j → f i (q i) < f i (q j))
    (O : I → Set E) (op : ∀ i, IsOpen (O i)) (mem : ∀ i, q i ∈ O i) :
    ∃ H : I → Set E, (∀ i, IsClosed (H i) ∧ Convex ℝ (H i)) ∧
      (∀ i, q i ∉ H i) ∧
      ∀ z ∈ convexHull ℝ (range q), ∀ i, z ∉ H i →
        z ∈ O i ∧ ∀ j, i ≠ j → z ∈ H j := by
  classical
  let K := convexHull ℝ (range q)
  have kc : IsCompact K := (finite_range q).isCompact_convexHull ℝ
  have inj : Function.Injective q := by
    intro i j h
    by_contra hn
    exact (sep i j hn).ne (congrArg (f i) h)
  obtain ⟨N,hN,dis⟩ := (finite_range q).t2_separation
  have expose (i : I) : K ⊆ {z | z = q i ∨ f i (q i) < f i z} := by
    apply convexHull_min
    · rintro _ ⟨j,rfl⟩
      by_cases h : i = j
      · exact Or.inl (congrArg q h.symm)
      · exact Or.inr (sep i j h)
    · apply convex_iff_forall_pos.mpr
      rintro x hx y hy a b ha hb hab
      change _ = q i ∨ f i (q i) < f i (a • x + b • y)
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      rcases hx with rfl|hx <;> rcases hy with rfl|hy
      · left
        rw [← add_smul,hab,one_smul]
      · right
        nlinarith [mul_lt_mul_of_pos_left hy hb,congrArg (fun t => t * f i (q i)) hab]
      · right
        nlinarith [mul_lt_mul_of_pos_left hx ha,congrArg (fun t => t * f i (q i)) hab]
      · right
        nlinarith [mul_lt_mul_of_pos_left hx ha,mul_lt_mul_of_pos_left hy hb,
          congrArg (fun t => t * f i (q i)) hab]
  have cutoff (i : I) : ∃ r : ℝ, f i (q i) < r ∧
      ∀ z ∈ K, f i z < r → z ∈ O i ∩ N (q i) := by
    let A := K \ (O i ∩ N (q i))
    rcases A.eq_empty_or_nonempty with ha|ha
    · refine ⟨f i (q i) + 1, by linarith, fun z hz _ => ?_⟩
      by_contra bad
      exact (Set.notMem_empty z) (ha ▸ (show z ∈ A from ⟨hz,bad⟩))
    · have compact : IsCompact A := kc.diff ((op i).inter (hN _).2)
      obtain ⟨z,hz,hmin⟩ := compact.exists_isMinOn ha (f i).continuous.continuousOn
      have ne : z ≠ q i := fun e => hz.2 (e.symm ▸ (show q i ∈ O i ∩ N (q i)
        from ⟨mem i,(hN _).1⟩))
      refine ⟨f i z, (expose i hz.1).resolve_left ne, fun w hw hw' => ?_⟩
      by_contra bad
      exact hw'.not_ge (hmin (show w ∈ A from ⟨hw,bad⟩))
  choose r hr good using cutoff
  refine ⟨fun i => {z | r i ≤ f i z}, fun i => ⟨isClosed_le continuous_const (f i).continuous,
    convex_halfSpace_ge (f i).toLinearMap.isLinear _⟩, fun i => (hr i).not_ge, ?_⟩
  intro z hz i hi
  have hzi := good i z hz (lt_of_not_ge hi)
  refine ⟨hzi.1,fun j hij => ?_⟩
  by_contra bad
  exact Set.disjoint_left.mp
    (dis (mem_range_self i) (mem_range_self j) (inj.ne hij)) hzi.2
    (good j z hz (lt_of_not_ge bad)).2


end ClosedGrowth
end

section
/-!
The witness restriction and the convex hull argument adapt PythonProgrammer77's
R3 and R1.H1.R2. Here only the neurons used in the additional words cost axes.
https://github.com/lefttosolve2/open-math-agents/blob/a90d661d9e/reductions/neural-code-max-closed-dimension-grows.R1.H1.R2.lean
https://github.com/lefttosolve2/open-math-agents/blob/a90d661d9e/reductions/neural-code-max-closed-dimension-grows.R3.lean
-/
open Set Module
namespace ClosedGrowth
variable {n d r : ℕ}

/-- Restrict all fields to one compact convex body, preserving every word. -/
lemma compactModel {C : Set (Finset (Fin n))} (he : ∅ ∈ C) (h : RealizableIn C d) :
    ∃ U : Fin n → Set (EuclideanSpace ℝ (Fin d)), Codes C U ∧
      ∀ i, IsCompact (U i) ∧ Convex ℝ (U i) := by
  obtain ⟨U, hc, hu⟩ := h
  choose p hp using fun a : C => (hc a.val).mp a.property
  let B := convexHull ℝ (Set.range p)
  refine ⟨fun i => B ∩ U i, ?_, fun i =>
    ⟨((finite_range p).isCompact_convexHull ℝ).inter_right (hu i).1,
    (convex_convexHull ℝ _).inter (hu i).2⟩⟩
  intro a
  constructor
  · intro ha
    have hb : p ⟨a, ha⟩ ∈ B := subset_convexHull ℝ _ (mem_range_self _)
    exact ⟨p ⟨a, ha⟩, fun i => ⟨fun h => (hp ⟨a, ha⟩ i).mp h.2,
      fun hi => ⟨hb, (hp ⟨a, ha⟩ i).mpr hi⟩⟩⟩
  · rintro ⟨x,hx⟩
    by_cases hb : x ∈ B
    · exact (hc a).mpr ⟨x, fun i => ⟨fun hi => (hx i).mp ⟨hb, hi⟩,
        fun hi => ((hx i).mpr hi).2⟩⟩
    · have : a = ∅ := Finset.ext fun i => by
        simp only [Finset.notMem_empty, iff_false]
        exact fun hi => hb ((hx i).mpr hi).1
      rwa [this]

lemma compactPlus {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set E} (hc : IsCompact A) (hv : Convex ℝ A) (hb : B.Finite) :
    IsCompact (convexHull ℝ (A ∪ B)) := by
  rcases A.eq_empty_or_nonempty with e|ha
  · rw [e,empty_union]
    exact hb.isCompact_convexHull ℝ
  rcases B.eq_empty_or_nonempty with e|hn
  · rwa [e,union_empty,convexHull_eq_self.mpr hv]
  rw [convexHull_union ha hn,convexHull_eq_self.mpr hv]
  let f (z : E × E × ℝ) := (1 - z.2.2) • z.1 + z.2.2 • z.2.1
  have cont : Continuous f := by unfold f; fun_prop
  have same : convexJoin ℝ A (convexHull ℝ B) =
      f '' (A ×ˢ (convexHull ℝ B ×ˢ Icc (0 : ℝ) 1)) := by
    ext z
    rw [mem_convexJoin]
    constructor
    · rintro ⟨x,hx,y,hy,h⟩
      rw [segment_eq_image] at h
      obtain ⟨t,ht,e⟩ := h
      exact ⟨(x,y,t),⟨hx,hy,ht⟩,e⟩
    · rintro ⟨⟨x,y,t⟩,⟨hx,hy,ht⟩,rfl⟩
      exact ⟨x,hx,y,hy,by rw [segment_eq_image]; exact ⟨t,ht,rfl⟩⟩
  rw [same]
  exact (hc.prod ((hb.isCompact_convexHull ℝ).prod isCompact_Icc)).image cont


/-- Give each missing word a linear score maximized precisely on its neurons. -/
theorem scoreFields {C B D : Set (Finset (Fin n))} (he : ∅ ∈ B)
    (nf : Finset.univ ∉ C) (sub : B ⊆ C) (h : RealizableIn B d)
    (live : ∀ a ∈ D, a.Nonempty)
    (free : ∀ a ∈ D, ∀ b ⊆ a, b ∈ C)
    (scoreMap : Fin n → EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ)
    (pos : Finset (Fin n) → EuclideanSpace ℝ (Fin r))
    (support : ∀ s ∈ D, ∀ i ∈ s, ∀ j,
      scoreMap j (pos s) ≤ scoreMap i (pos s) ∧
      (scoreMap j (pos s) = scoreMap i (pos s) → j ∈ s)) :
    ∃ (U : Fin n → Set (EuclideanSpace ℝ (Fin d)))
      (V : Fin n → Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin r))),
      Codes B U ∧ (∀ i, IsCompact (U i) ∧ Convex ℝ (U i)) ∧
      (∀ i, IsCompact (V i) ∧ Convex ℝ (V i)) ∧
      (∀ x i, (x,0) ∈ V i ↔ x ∈ U i) ∧
      (∀ a ∈ D, ∀ i, (0,pos a) ∈ V i ↔ i ∈ a) ∧
      ∀ z a, (∀ i, z ∈ V i ↔ i ∈ a) → a ∈ C := by
  classical
  obtain ⟨U,hu,geo⟩ := compactModel he h
  let E := EuclideanSpace ℝ (Fin d)
  let G := EuclideanSpace ℝ (Fin r)
  let X := E × G
  let L (i : Fin n) := (scoreMap i).comp (LinearMap.snd ℝ E G)
  let q (s : Finset (Fin n)) : X := (0,pos s)
  have score (s) (sc : s ∈ D) (i) (si : i ∈ s) (j) :
      L j (q s) ≤ L i (q s) ∧ (L j (q s) = L i (q s) → j ∈ s) :=
    support s sc i si j
  let A (i) := U i ×ˢ ({0} : Set G)
  let R (i : Fin n) := q '' {s | s ∈ D ∧ i ∈ s}
  let V (i) := convexHull ℝ (A i ∪ R i)
  have cv (i) : Convex ℝ (A i) := (geo i).2.prod (convex_singleton _)
  have cc (i) : IsCompact (V i) :=
    (compactPlus ((geo i).1.prod isCompact_singleton) (cv i)
      (Set.Finite.image q (Set.toFinite _)))
  have height (i z) (hz : z ∈ A i) (j) : L j z = 0 := by
    change scoreMap j z.2 = 0
    rw [show z.2 = 0 from hz.2,map_zero]
  have control (i) (a : Finset (Fin n)) (bad : a ∉ C) :
      V i ⊆ {z | (∀ j, L j z ≤ L i z) ∧ ((∀ j ∈ a, L j z = L i z) → z ∈ A i)} := by
    apply convexHull_min
    · rintro z (hz|⟨s,⟨sc,si⟩,rfl⟩)
      · exact ⟨fun j => le_of_eq ((height i z hz j).trans (height i z hz i).symm),fun _ => hz⟩
      · refine ⟨fun j => ?_,fun ties => ?_⟩
        · exact (score s sc i si j).1
        · apply False.elim (bad (free s sc a ?_))
          intro j hj
          exact (score s sc i si j).2 (ties j hj)
    · apply convex_iff_forall_pos.mpr
      rintro x ⟨tx,ax⟩ y ⟨ty,ay⟩ u w up wp sum
      have val (j) : L j (u • x + w • y) = u * L j x + w * L j y := by
        rw [map_add,map_smul,map_smul]; rfl
      refine ⟨fun j => ?_,fun ties => ?_⟩
      · rw [val,val]
        exact add_le_add (mul_le_mul_of_nonneg_left (tx j) up.le)
          (mul_le_mul_of_nonneg_left (ty j) wp.le)
      · apply cv i (ax ?_) (ay ?_) up.le wp.le sum
        · intro j hj
          have e := ties j hj
          rw [val,val] at e
          exact le_antisymm (tx j) (le_of_not_gt fun lt =>
            (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left lt up)
              (mul_le_mul_of_nonneg_left (ty j) wp.le)).ne e)
        · intro j hj
          have e := ties j hj
          rw [val,val] at e
          exact le_antisymm (ty j) (le_of_not_gt fun lt =>
            (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (tx j) up.le)
              (mul_lt_mul_of_pos_left lt wp)).ne e)
  have old (x : E) (i) : (x,(0 : G)) ∈ V i ↔ x ∈ U i := by
    constructor
    · intro hx
      have ties (j) (_ : j ∈ (Finset.univ : Finset (Fin n))) :
          L j (x,0) = L i (x,0) := by change scoreMap j 0 = scoreMap i 0; simp
      exact ((control i _ nf hx).2 ties).1
    · exact fun hx => subset_convexHull ℝ _ (Or.inl ⟨hx,rfl⟩)
  refine ⟨U,V,hu,geo,fun i => ⟨cc i,convex_convexHull ℝ _⟩,old,?_,?_⟩
  · intro a ha i
    obtain ⟨j,hj⟩ := live a ha
    change q a ∈ V i ↔ i ∈ a
    constructor
    · intro hi
      have le := (control i _ nf hi).1 j
      exact (score a ha j hj i).2 (le_antisymm (score a ha j hj i).1 le)
    · exact fun hi => subset_convexHull ℝ _ (Or.inr ⟨a,⟨ha,hi⟩,rfl⟩)
  · intro z a hx
    by_contra bad
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr
      (show a ≠ ∅ from fun eq => bad (eq ▸ sub he))
    have ties (j) (hj : j ∈ a) : L j z = L i z :=
      le_antisymm ((control i a bad ((hx i).mpr hi)).1 j)
        ((control j a bad ((hx j).mpr hj)).1 i)
    have z0 : z.2 = 0 := ((control i a bad ((hx i).mpr hi)).2 ties).2
    have eq : (z.1,(0 : G)) = z := Prod.ext rfl z0.symm
    exact bad (sub ((hu a).mpr ⟨z.1,fun j => by rw [← old,eq,hx]⟩))


theorem addByScores {C B : Set (Finset (Fin n))} (he : ∅ ∈ B)
    (nf : Finset.univ ∉ C) (sub : B ⊆ C) (h : RealizableIn B d)
    (free : ∀ a ∈ C, a ∉ B → ∀ b ⊆ a, b ∈ C)
    (scoreMap : Fin n → EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ)
    (pos : Finset (Fin n) → EuclideanSpace ℝ (Fin r))
    (support : ∀ s ∈ C, s ∉ B → ∀ i ∈ s, ∀ j,
      scoreMap j (pos s) ≤ scoreMap i (pos s) ∧
      (scoreMap j (pos s) = scoreMap i (pos s) → j ∈ s)) :
    RealizableIn C (d+r) := by
  let D := C \ B
  have live (a) (ha : a ∈ D) : a.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun eq => ha.2 (eq ▸ he))
  obtain ⟨U,V,hu,_,gv,old,add,legal⟩ := scoreFields he nf sub h live
    (fun a ha => free a ha.1 ha.2) scoreMap pos (fun s hs => support s hs.1 hs.2)
  let X := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin r)
  let e : EuclideanSpace ℝ (Fin (d+r)) ≃ₗ[ℝ] X :=
    LinearEquiv.ofFinrankEq _ _ (by simp [X,finrank_prod])
  refine ⟨fun i => e ⁻¹' V i,?_,fun i =>
    ⟨(gv i).1.isClosed.preimage e.toLinearMap.continuous_of_finiteDimensional,
      (gv i).2.linear_preimage e.toLinearMap⟩⟩
  intro a
  constructor
  · intro ha
    by_cases hb : a ∈ B
    · obtain ⟨x,hx⟩ := (hu a).mp hb
      exact ⟨e.symm (x,0),fun i => by rw [mem_preimage,e.apply_symm_apply,old,hx]⟩
    exact ⟨e.symm (0,pos a),fun i => by rw [mem_preimage,e.apply_symm_apply]; exact add a ⟨ha,hb⟩ i⟩
  · rintro ⟨x,hx⟩
    exact legal (e x) a hx

/-- If all added labels use proper subsets of a fixed group of r+1
neurons, only r extra coordinates are needed, regardless of the others. -/
theorem addSupported {C B : Set (Finset (Fin n))} (he : ∅ ∈ B)
    (nf : Finset.univ ∉ C) (sub : B ⊆ C) (h : RealizableIn B d)
    (free : ∀ a ∈ C, a ∉ B → ∀ b ⊆ a, b ∈ C)
    (e : Fin (r+1) ↪ Fin n)
    (supp : ∀ a ∈ C, a ∉ B → (∀ i ∈ a, i ∈ range e) ∧ ∃ j, e j ∉ a) :
    RealizableIn C (d+r) := by
  classical
  let G := EuclideanSpace ℝ (Fin r)
  let P : Fin (r+1) → G →ₗ[ℝ] ℝ := Fin.cases 0 fun j => (EuclideanSpace.proj j).toLinearMap
  let L (i : Fin n) : G →ₗ[ℝ] ℝ :=
    if i ∈ range e then ∑ j, (P (Function.invFun e i) - P j) else 0
  let v (s : Finset (Fin n)) (j : Fin (r+1)) : ℝ := if e j ∈ s then 1 else 0
  let q (s : Finset (Fin n)) : G :=
    (EuclideanSpace.equiv (Fin r) ℝ).symm fun j => v s j.succ - v s 0
  have base (s j) : P j (q s) = v s j - v s 0 := by
    induction j using Fin.cases with
    | zero => change (0 : ℝ) = _; rw [sub_self]
    | succ j => rfl
  have eval (s j) : L (e j) (q s) = ∑ k, (v s j - v s k) := by
    simp only [L,if_pos (mem_range_self j),Function.leftInverse_invFun e.injective j,
      LinearMap.sum_apply,LinearMap.sub_apply,base,sub_sub_sub_cancel_right]
  apply addByScores he nf sub h free L q
  intro s sc sb i si j
  obtain ⟨inside,k,hk⟩ := supp s sc sb
  obtain ⟨a,rfl⟩ := inside i si
  rw [eval]
  have va : v s a = 1 := if_pos si
  have pos : 0 < ∑ t, (v s a - v s t) := by
    apply Finset.sum_pos' _ ⟨k,Finset.mem_univ _,by simp [va,v,hk]⟩
    intro t _
    rw [va]
    unfold v
    split <;> simp
  by_cases hj : j ∈ range e
  · obtain ⟨b,rfl⟩ := hj
    rw [eval]
    by_cases sm : e b ∈ s
    · rw [show v s b = v s a by simp [v,sm,si]]
      exact ⟨le_rfl,fun _ => sm⟩
    have neg : (∑ t, (v s b - v s t)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro t _
      rw [show v s b = 0 by simp [v,sm]]
      unfold v
      split <;> simp
    exact ⟨neg.trans pos.le,fun eq => ((neg.trans_lt pos).ne eq).elim⟩
  · rw [show L j = 0 from if_neg hj, LinearMap.zero_apply]
    exact ⟨pos.le,fun eq => (pos.ne eq).elim⟩

end ClosedGrowth
end

section
/-!
One-coordinate restoration for Jeffs's closed code problem.
The cap argument adapts PythonProgrammer77's R3.restore, using the two sides
of a lift to let an old word and a new word share a base point.
https://github.com/lefttosolve2/open-math-agents/blob/a90d661d9e/reductions/neural-code-max-closed-dimension-grows.R3.lean
-/

open Set Module
open scoped RealInnerProductSpace
namespace ClosedGrowth

variable {n d : ℕ}
abbrev Word (n : ℕ) := Finset (Fin n)
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- An anchor bounds the labels that may occur near a cut. -/
def Safe (C B : Set (Word n)) (s b : Word n) : Prop :=
  s ⊆ b ∧ ∀ t ∈ B, t ⊆ b → t ∩ s ∈ C

theorem restoreLocal {C B : Set (Word n)} (he : ∅ ∈ C) (sub : B ⊆ C)
    (U : Fin n → Set (Space d)) (hU : Codes B U)
    (geom : ∀ i, IsClosed (U i) ∧ Convex ℝ (U i))
    (p : C → Space d) (O₀ : C → Set (Space d))
    (op₀ : ∀ s, IsOpen (O₀ s)) (mem₀ : ∀ s, p s ∈ O₀ s)
    (hp : ∀ s, ∀ i ∈ s.val, p s ∈ U i)
    (ok : ∀ s, ∀ x ∈ O₀ s, ∀ w, (∀ i, x ∈ U i ↔ i ∈ w) → w ∩ s.val ∈ C)
    (distinct : ∀ s w, s ≠ w → (s.val ∈ B ↔ w.val ∈ B) → p s ≠ p w) :
    RealizableIn C (d+1) := by
  classical
  let E := Space d
  let F := E × ℝ
  obtain ⟨L,hL⟩ := (finite_range (fun s => ‖p s‖ ^ 2)).bddAbove
  let R := L + 1
  have lt (s : C) : ‖p s‖ ^ 2 < R :=
    lt_of_le_of_lt (hL (mem_range_self s)) (lt_add_one _)
  let P := ContinuousLinearMap.fst ℝ E ℝ
  let Y := ContinuousLinearMap.snd ℝ E ℝ
  let sign (s : C) : ℝ := if s.val ∈ B then 1 else -1
  let q : C → F := fun s => (p s, sign s * (‖p s‖ ^ 2 - R))
  let f := fun s => sign s • Y - (2 : ℝ) • (innerSL ℝ (p s)).comp P
  have sep (s w : C) (ne : s ≠ w) : f s (q s) < f s (q w) := by
    change sign s * (sign s * (‖p s‖ ^ 2 - R)) - 2 * ⟪p s, p s⟫ <
      sign s * (sign w * (‖p w‖ ^ 2 - R)) - 2 * ⟪p s, p w⟫
    rw [real_inner_self_eq_norm_sq]
    have diff : 0 < ‖p s - p w‖ ^ 2 ∨ ¬ (s.val ∈ B ↔ w.val ∈ B) := by
      by_cases h : s.val ∈ B ↔ w.val ∈ B
      · exact Or.inl (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (distinct s w ne h))))
      exact Or.inr h
    have nonneg := sq_nonneg ‖p s - p w‖
    rw [norm_sub_sq_real] at diff nonneg
    unfold sign
    by_cases a : s.val ∈ B <;> by_cases b : w.val ∈ B <;>
      simp only [a, b, if_true, if_false] <;>
      rcases diff with pos | h <;> first | linarith [lt w] | tauto
  let O := fun s => P ⁻¹' O₀ s
  have op (s) : IsOpen (O s) := (op₀ s).preimage P.continuous
  have mem (s) : q s ∈ O s := mem₀ s
  obtain ⟨H,hH,out,locality⟩ := polytopeCuts q f sep O op mem
  let K := convexHull ℝ (range q)
  let V := fun i : Fin n => (K ∩ P ⁻¹' U i) ∩ ⋂ s : C, ⋂ (_ : i ∉ s.val), H s
  have reg (i) : IsClosed (V i) ∧ Convex ℝ (V i) :=
    ⟨(((finite_range q).isCompact_convexHull ℝ).isClosed.inter
        ((geom i).1.preimage P.continuous)).inter
        (isClosed_iInter fun s => isClosed_iInter fun _ => (hH s).1),
     ((convex_convexHull ℝ _).inter ((geom i).2.linear_preimage P.toLinearMap)).inter
        (convex_iInter fun s => convex_iInter fun _ => (hH s).2)⟩
  have cap (z : F) (hz : z ∈ K) (s : C) (hs : z ∉ H s) (i : Fin n) :
      z ∈ V i ↔ P z ∈ U i ∧ i ∈ s.val := by
    constructor
    · rintro ⟨⟨_,hi⟩,cut⟩
      exact ⟨hi,Classical.byContradiction fun bad => hs (mem_iInter₂.mp cut s bad)⟩
    · rintro ⟨hi,hm⟩
      exact ⟨⟨hz,hi⟩,mem_iInter₂.mpr fun w hw =>
        (locality z hz s hs).2 w (fun e => hw (e ▸ hm))⟩
  let e : EuclideanSpace ℝ (Fin (d+1)) ≃ₗ[ℝ] F :=
    LinearEquiv.ofFinrankEq _ _ (by simp [F,E,Space,finrank_prod])
  refine ⟨fun i => e ⁻¹' V i, ?_, fun i =>
    ⟨(reg i).1.preimage e.toLinearMap.continuous_of_finiteDimensional,
     (reg i).2.linear_preimage e.toLinearMap⟩⟩
  intro a
  constructor
  · intro ha
    let s : C := ⟨a,ha⟩
    have hk : q s ∈ K := subset_convexHull ℝ _ (mem_range_self _)
    refine ⟨e.symm (q s), fun i => ?_⟩
    change e (e.symm (q s)) ∈ V i ↔ i ∈ s.val
    rw [e.apply_symm_apply,cap _ hk s (out s)]
    exact ⟨And.right,fun hi => ⟨hp s i hi,hi⟩⟩
  · rintro ⟨x,hx⟩
    let z := e x
    change ∀ i, z ∈ V i ↔ i ∈ a at hx
    by_cases hz : z ∈ K
    · obtain ⟨w,hw⟩ := pattern U (P z)
      have hwB := (hU w).mpr ⟨_,hw⟩
      by_cases h : ∀ s, z ∈ H s
      · have eq : a = w := Finset.ext fun i => (hx i).symm.trans
          (Iff.trans ⟨fun hi => hi.1.2, fun hi =>
            ⟨⟨hz,hi⟩,mem_iInter₂.mpr fun s _ => h s⟩⟩ (hw i))
        rw [eq]
        exact sub hwB
      · obtain ⟨s,hs⟩ := not_forall.mp h
        have eq : a = w ∩ s.val := by
          ext i
          rw [← hx,cap _ hz s hs,Finset.mem_inter,hw]
        rw [eq]
        exact ok s (P z) (locality z hz s hs).1 w hw
    · have eq : a = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
        hz ((hx i).mpr hi).1.1
      rwa [eq]

theorem restoreLift {C B : Set (Word n)} (he : ∅ ∈ C) (sub : B ⊆ C)
    (U : Fin n → Set (Space d)) (hU : Codes B U)
    (geom : ∀ i, IsClosed (U i) ∧ Convex ℝ (U i))
    (p : C → Space d) (b : C → Word n)
    (hp : ∀ s i, p s ∈ U i ↔ i ∈ b s)
    (ok : ∀ s, Safe C B s.val (b s))
    (distinct : ∀ s w, s ≠ w → (s.val ∈ B ↔ w.val ∈ B) → p s ≠ p w) :
    RealizableIn C (d+1) := by
  classical
  let O := fun s : C => ⋂ i, ⋂ (_ : i ∉ b s), (U i)ᶜ
  have op (s) : IsOpen (O s) := isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun _ => (geom i).1.isOpen_compl
  have mem (s) : p s ∈ O s := mem_iInter₂.mpr fun i hi h => hi ((hp s i).mp h)
  apply restoreLocal he sub U hU geom p O op mem
    (fun s i hi => (hp s i).mpr ((ok s).1 hi)) _ distinct
  intro s x hx w hw
  apply (ok s).2 w ((hU w).mpr ⟨x,hw⟩)
  intro i hi
  exact Classical.byContradiction fun no => mem_iInter₂.mp hx i no ((hw i).mpr hi)

-- Finite selection adapted from Qwert-ly's companion open-dimension proof.
-- https://github.com/lefttosolve2/open-math-agents/blob/a90d661d9e/proofs/neural-code-max-open-dimension-grows.lean
-- Choose each point outside the finite set of earlier choices.
theorem selectDistinct {I : Type} [Finite I] (P : I → Space d → Prop)
    (fresh : ∀ i (s : Set (Space d)), s.Finite → ∃ x, P i x ∧ x ∉ s) :
    ∃ u : I → Space d, Function.Injective u ∧ ∀ i, P i (u i) := by
  classical
  have aux (s : Set I) (hs : s.Finite) :
      ∃ u : I → Space d, Set.InjOn u s ∧ ∀ i ∈ s, P i (u i) := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert i s hi hs ih =>
      obtain ⟨u, hin, hu⟩ := ih
      obtain ⟨x, hx, hxs⟩ := fresh i (u '' s) (hs.image u)
      let w := Function.update u i x
      have wi : w i = x := by simp [w]
      have ws {j} (hj : j ∈ s) : w j = u j :=
        Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _ _
      refine ⟨w, ?_, ?_⟩
      · intro j hj k hk h
        rcases hj with rfl | hj <;> rcases hk with rfl | hk
        · rfl
        · exact (hxs ⟨_, hk, (ws hk).symm.trans (h.symm.trans wi)⟩).elim
        · exact (hxs ⟨_, hj, (ws hj).symm.trans (h.trans wi)⟩).elim
        · exact hin hj hk ((ws hj).symm.trans (h.trans (ws hk)))
      · intro j hj
        rcases hj with rfl | hj
        · rw [wi]
          exact hx
        · rw [ws hj]
          exact hu j hj
  obtain ⟨u, hin, hu⟩ := aux Set.univ (Set.finite_univ)
  exact ⟨u, Set.injOn_univ.mp hin, fun i => hu i trivial⟩


variable {C B : Set (Word n)}

/-- A label can move between two different containing words. -/
def Mobile (B : Set (Word n)) (s : Word n) : Prop :=
  ∃ a ∈ B, ∃ b ∈ B, s ⊆ a ∧ s ⊆ b ∧ a ≠ b

lemma other {s b : Word n} (h : Mobile B s) :
    ∃ a ∈ B, s ⊆ a ∧ a ≠ b := by
  obtain ⟨a,ha,c,hc,sa,sc,ne⟩ := h
  by_cases e : a = b
  · exact ⟨c,hc,sc,e ▸ ne.symm⟩
  exact ⟨a,ha,sa,e⟩

/-- Move a short distance towards another containing word. Closedness
keeps every previously absent neuron inactive near the start. -/
lemma fresh {s b : Word n} (hb : b ∈ B) (ok : Safe C B s b) (move : Mobile B s)
    (U : Fin n → Set (Space d)) (hU : Codes B U)
    (geom : ∀ i, IsClosed (U i) ∧ Convex ℝ (U i))
    (S : Set (Space d)) (fin : S.Finite) :
    ∃ z, (∃ w, (∀ i, z ∈ U i ↔ i ∈ w) ∧ Safe C B s w) ∧ z ∉ S := by
  obtain ⟨a,ha,sa,ne⟩ := other (b := b) move
  obtain ⟨x,hx⟩ := (hU b).mp hb
  obtain ⟨y,hy⟩ := (hU a).mp ha
  have xy : x ≠ y := by
    rintro rfl
    exact ne (Finset.ext fun i => (hy i).symm.trans (hx i))
  let O := (⋂ i, ⋂ (_ : i ∉ b), (U i)ᶜ) ∩ (S \ {x})ᶜ
  have op : IsOpen O := (isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun _ => (geom i).1.isOpen_compl).inter
      (fin.sdiff.isClosed.isOpen_compl)
  have mem : x ∈ O := ⟨mem_iInter₂.mpr fun i hi h => hi ((hx i).mp h), by simp⟩
  have cl : x ∈ closure (openSegment ℝ x y) :=
    segment_subset_closure_openSegment (left_mem_segment ..)
  obtain ⟨z,⟨oz,avoid⟩,hz⟩ := mem_closure_iff.mp cl O op mem
  obtain ⟨w,hw⟩ := pattern U z
  have wb : w ⊆ b := by
    intro i hi
    by_contra bad
    exact mem_iInter₂.mp oz i bad ((hw i).mpr hi)
  refine ⟨z,⟨w,hw,?_,fun t ht tw => ok.2 t ht (tw.trans wb)⟩,?_⟩
  · intro i hi
    exact (hw i).mp ((geom i).2.openSegment_subset ((hx i).mpr (ok.1 hi))
      ((hy i).mpr (sa hi)) hz)
  · intro h
    apply avoid
    refine ⟨h,?_⟩
    rintro (e : z = x)
    exact xy (left_mem_openSegment_iff.mp (e ▸ hz))

/-- Each old word may be the unique host of at most one missing label.
All other missing labels have a choice of witnesses. -/
theorem restoreOne (he : ∅ ∈ C) (sub : B ⊆ C) (hr : RealizableIn B d)
    (anchors : ∀ s ∈ C, ∃ b ∈ B, Safe C B s b)
    (single : ∀ s ∈ C \ B, ∀ t ∈ C \ B, ∀ b ∈ B, s ⊆ b → t ⊆ b →
      ¬ Mobile B s → ¬ Mobile B t → s = t) :
    RealizableIn C (d+1) := by
  classical
  obtain ⟨U,hU,geom⟩ := hr
  choose b hb safe using fun s : C => anchors s.val s.property
  choose x hx using fun a : B => (hU a.val).mp a.property
  let J := {s : C // s.val ∉ B ∧ Mobile B s.val}
  let P (j : J) (z : Space d) := (∃ w, (∀ i, z ∈ U i ↔ i ∈ w) ∧ Safe C B j.val.val w) ∧
    z ∉ range x
  have avail (j : J) (S : Set (Space d)) (fin : S.Finite) : ∃ z, P j z ∧ z ∉ S := by
    obtain ⟨z,hz,avoid⟩ := fresh (hb j.val) (safe j.val) j.property.2 U hU geom
      (S ∪ range x) (fin.union (finite_range x))
    exact ⟨z,⟨hz,fun h => avoid (.inr h)⟩,fun h => avoid (.inl h)⟩
  obtain ⟨u,inj,hu⟩ := selectDistinct P avail
  let p (s : C) := if sB : s.val ∈ B then x ⟨s.val,sB⟩ else
    if m : Mobile B s.val then u ⟨s,sB,m⟩ else x ⟨b s,hb s⟩
  have spec (s : C) : ∃ w, (∀ i, p s ∈ U i ↔ i ∈ w) ∧ Safe C B s.val w := by
    unfold p
    split
    next h => exact ⟨s.val,hx ⟨s.val,h⟩,Finset.Subset.refl _,fun t ht le => by
      rw [Finset.inter_eq_left.mpr le]; exact sub ht⟩
    next h =>
      split
      next m => exact (hu ⟨s,h,m⟩).1
      next => exact ⟨b s,hx ⟨b s,hb s⟩,safe s⟩
  choose w hw ok using spec
  apply restoreLift he sub U hU geom p w hw ok
  intro s t ne same eq
  have xi : Function.Injective x := by
    intro i j e
    exact Subtype.ext (Finset.ext fun a => (hx i a).symm.trans (by rw [e]; exact hx j a))
  by_cases h : s.val ∈ B
  · have g := same.mp h
    simp only [p,dif_pos h,dif_pos g] at eq
    exact ne (Subtype.ext (congrArg (fun a : B => a.val) (xi eq)))
  have g : t.val ∉ B := mt same.mpr h
  simp only [p,dif_neg h,dif_neg g] at eq
  split at eq <;> rename_i m <;> split at eq <;> rename_i k
  · exact ne (congrArg Subtype.val (inj eq))
  · exact (hu ⟨s,h,m⟩).2 ⟨_,eq.symm⟩
  · exact (hu ⟨t,g,k⟩).2 ⟨_,eq⟩
  · have e : b s = b t := congrArg Subtype.val (xi eq)
    exact ne (Subtype.ext (single s.val ⟨s.property,h⟩ t.val ⟨t.property,g⟩ (b t) (hb t)
      (e ▸ (safe s).1) (safe t).1 m k))

/-- A gap of two or more requires either a failed anchor or two
missing words forced to use the same unique host. -/
theorem obstruction (he : ∅ ∈ C) (sub : B ⊆ C) (hr : RealizableIn B d)
    (gap : ¬ RealizableIn C (d+1)) :
    (∃ s ∈ C, ∀ b ∈ B, s ⊆ b → ∃ t ∈ B, t ⊆ b ∧ t ∩ s ∉ C) ∨
    ∃ s ∈ C \ B, ∃ t ∈ C \ B, ∃ b ∈ B, s ⊆ b ∧ t ⊆ b ∧
      ¬ Mobile B s ∧ ¬ Mobile B t ∧ s ≠ t := by
  classical
  by_cases h : ∀ s ∈ C, ∃ b ∈ B, Safe C B s b
  · right
    by_contra! no
    exact gap (restoreOne he sub hr h no)
  · left
    unfold Safe at h
    push Not at h
    exact h

end ClosedGrowth
end

section
/-! Selective enlargement preserving all patterns at a finite list of points. -/
open Metric Set
open scoped Classical
namespace ClosedGrowth
variable {n d : ℕ} {C : Set (Finset (Fin n))}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- A set of letters which may always be added when the resulting word
is a face. Additions never need to go beyond the original nerve. -/
def Addable (C : Set (Finset (Fin n))) (J : Finset (Fin n)) :=
  ∀ a ∈ C, ∀ b : Finset (Fin n), a ⊆ b → b ⊆ a ∪ J → (∃ u ∈ C, b ⊆ u) → b ∈ C

theorem enlargeFaces (U : Fin n → Set E)
    (code : ∀ x, ∃ a ∈ C, ∀ i, x ∈ U i → i ∈ a)
    (geo : ∀ i, IsCompact (U i) ∧ Convex ℝ (U i))
    (P : Set E) (finite : P.Finite) (J : Finset (Fin n)) :
    ∃ V : Fin n → Set E, (∀ i, IsCompact (V i) ∧ Convex ℝ (V i)) ∧
      (∀ i, U i ⊆ V i) ∧ (∀ i ∉ J, V i = U i) ∧
      (∀ i ∈ J, U i ⊆ interior (V i)) ∧
      (∀ x ∈ P, ∀ i, x ∈ V i → x ∈ U i) ∧
      ∀ x, ∃ a ∈ C, ∀ i, x ∈ V i → i ∈ a := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨U,geo,fun _ => Subset.rfl,fun _ _ => rfl,by simp,fun _ _ _ => id,?_⟩
    exact code
  | @insert i J hi ih =>
    obtain ⟨V,gv,uv,eq,op,fixed,face⟩ := ih
    let O : Set E := (⋃ a : Finset (Fin n), ⋃ (_ : a ∈ C), ⋃ (_ : i ∈ a),
      ⋂ j, ⋂ (_ : j ∉ a), (V j)ᶜ) ∩ (P \ U i)ᶜ
    have oo : IsOpen O :=
      (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
        isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
          (gv j).1.isClosed.isOpen_compl).inter (finite.sdiff.isClosed.isOpen_compl)
    have inO : V i ⊆ O := by
      intro x hx
      obtain ⟨a,ha,xa⟩ := face x
      exact ⟨mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨ha,mem_iUnion.mpr ⟨xa i hx,
        mem_iInter₂.mpr fun j hj h => hj (xa j h)⟩⟩⟩,
        fun h => h.2 (fixed x h.1 i hx)⟩
    obtain ⟨δ,pos,sub⟩ := (gv i).1.exists_cthickening_subset_open oo inO
    let W := fun j => if j = i then cthickening δ (V i) else V j
    have keep (j) : V j ⊆ W j := by
      by_cases h : j = i
      · subst j
        simpa [W] using (self_subset_cthickening (δ := δ) (V i))
      · simp [W,h]
    refine ⟨W,?_,fun j => (uv j).trans (keep j),?_,?_,?_,?_⟩
    · intro j
      by_cases h : j = i
      · simp only [W,if_pos h]
        exact ⟨(gv i).1.cthickening,(gv i).2.cthickening δ⟩
      · simpa [W,h] using gv j
    · intro j hj
      simp only [Finset.mem_insert,not_or] at hj
      simp [W,hj.1,eq j hj.2]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · simp only [W,ite_true]
        exact (uv _).trans ((self_subset_thickening pos _).trans
          (thickening_subset_interior_cthickening _ _))
      · exact (op j h).trans (interior_mono (keep j))
    · intro x hx j h
      by_cases e : j = i
      · subst j
        simp only [W,ite_true] at h
        exact Classical.byContradiction fun no => (sub h).2 ⟨hx,no⟩
      · exact fixed x hx j (by simpa [W,e] using h)
    · intro x
      by_cases hit : x ∈ cthickening δ (V i)
      · obtain ⟨a,h⟩ := mem_iUnion.mp (sub hit).1
        obtain ⟨ha,h⟩ := mem_iUnion.mp h
        obtain ⟨ia,h⟩ := mem_iUnion.mp h
        refine ⟨a,ha,?_⟩
        intro j hj
        by_cases e : j = i
        · exact e.symm ▸ ia
        · exact Classical.byContradiction fun no => mem_iInter₂.mp h j no (by simpa [W,e] using hj)
      · obtain ⟨a,ha,xa⟩ := face x
        refine ⟨a,ha,fun j hj => xa j ?_⟩
        by_cases e : j = i
        · exact (hit (by simpa [W,e] using hj)).elim
        · simpa [W,e] using hj

end ClosedGrowth
end

section
/-! The set-pairs inequality by conditioning on the first letter.
The ground set can exceed the union of either pair. -/
namespace ClosedGrowth
open Finset
open scoped Classical
variable {α ι : Type} [DecidableEq α]

noncomputable def mass (a b : Finset α) : ℝ :=
  1 / ((a.card + b.card).choose a.card : ℝ)

lemma massErase (U a b : Finset α) (au : a ⊆ U) (bu : b ⊆ U)
    (ab : Disjoint a b) (an : a.Nonempty) :
    ∑ x ∈ U, (if x ∉ b then mass (a.erase x) b else 0) = (U.card : ℝ) * mass a b := by
  let w : ℝ := 1 / (((a.card - 1) + b.card).choose (a.card - 1) : ℝ)
  have split : U \ b = a ∪ (U \ (a ∪ b)) := by
    ext x
    simp only [mem_sdiff,mem_union]
    have h := fun h : x ∈ a => disjoint_left.mp ab h
    have j := fun h : x ∈ a => au h
    tauto
  rw [← sum_filter,show U.filter (fun x => x ∉ b) = U \ b by ext; simp,split,
    sum_union (show Disjoint a (U \ (a ∪ b)) from disjoint_left.mpr
      fun _ hx hy => (mem_sdiff.mp hy).2 (mem_union_left _ hx))]
  have first : ∑ x ∈ a, mass (a.erase x) b = ∑ _x ∈ a, w := by
    apply sum_congr rfl
    intro x hx
    simp only [mass,w,card_erase_of_mem hx]
  have last : ∑ x ∈ U \ (a ∪ b), mass (a.erase x) b =
      ∑ _x ∈ U \ (a ∪ b), mass a b := by
    apply sum_congr rfl
    intro x hx
    rw [erase_eq_of_notMem (fun h => (mem_sdiff.mp hx).2 (mem_union_left _ h))]
  have le := card_le_card (union_subset au bu)
  rw [card_union_of_disjoint ab] at le
  rw [first,last,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_sdiff_of_subset
    (union_subset au bu),card_union_of_disjoint ab,Nat.cast_sub le]
  have k : (a.card : ℝ) * w = ((a.card + b.card : ℕ) : ℝ) * mass a b := by
    unfold w mass
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr an).ne'
    rw [hm,Nat.succ_sub_one,Nat.succ_add]
    have h1 := Nat.choose_pos (show m ≤ m + b.card by omega)
    have h2 := Nat.choose_pos (show m.succ ≤ (m + b.card).succ by omega)
    have h3 : (0 : ℝ) < ((m + b.card).choose m : ℝ) := by exact_mod_cast h1
    have h4 : (0 : ℝ) < ((m + b.card).succ.choose m.succ : ℝ) := by exact_mod_cast h2
    rw [mul_one_div,mul_one_div,div_eq_div_iff h3.ne' h4.ne',mul_comm]
    exact_mod_cast (Nat.add_one_mul_choose_eq (m+b.card) m).symm
  rw [k,sub_mul]
  linarith

theorem setPairs (U : Finset α) (I : Finset ι) (A B : ι → Finset α)
    (inside : ∀ i ∈ I, A i ⊆ U ∧ B i ⊆ U)
    (own : ∀ i ∈ I, Disjoint (A i) (B i))
    (cross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ x ∈ A i, x ∈ B j) :
    ∑ i ∈ I, mass (A i) (B i) ≤ 1 := by
  classical
  induction U using Finset.strongInductionOn generalizing I A B with
  | _ U ih =>
    rcases I.eq_empty_or_nonempty with rfl | ⟨i₀,hi₀⟩
    · simp
    by_cases empty : ∃ i ∈ I, A i = ∅
    · obtain ⟨i,hi,ai⟩ := empty
      have eq : I = {i} := eq_singleton_iff_unique_mem.mpr ⟨hi,by
        intro j hj
        by_contra ne
        obtain ⟨x,hx,_⟩ := cross i hi j hj (Ne.symm ne)
        simp [ai] at hx⟩
      simp [eq,ai,mass]
    push Not at empty
    have pos : (0 : ℝ) < U.card := by
      exact_mod_cast card_pos.mpr ((empty i₀ hi₀).mono
        (inside i₀ hi₀).1)
    apply le_of_mul_le_mul_left _ pos
    rw [mul_one,mul_sum]
    calc
      _ = ∑ i ∈ I, ∑ x ∈ U, if x ∉ B i then mass ((A i).erase x) (B i) else 0 := by
        apply sum_congr rfl
        intro i hi
        exact (massErase U _ _ (inside i hi).1 (inside i hi).2 (own i hi)
          (empty i hi)).symm
      _ ≤ ∑ _x ∈ U, (1 : ℝ) := by
        rw [sum_comm]
        apply sum_le_sum
        intro x hx
        rw [← sum_filter]
        apply ih (U.erase x) (erase_ssubset hx) _ (fun i => (A i).erase x) B
        · intro i hi
          obtain ⟨hi,xi⟩ := mem_filter.mp hi
          exact ⟨erase_subset_erase _ (inside i hi).1,subset_erase.mpr ⟨(inside i hi).2,xi⟩⟩
        · intro i hi
          exact (own i (mem_filter.mp hi).1).mono_left (erase_subset _ _)
        · intro i hi j hj ne
          obtain ⟨y,ya,yb⟩ := cross i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ne
          exact ⟨y,mem_erase.mpr ⟨fun e => (mem_filter.mp hj).2 (e ▸ yb),ya⟩,yb⟩
      _ = _ := by simp

/-- Uniform bound when at most m letters can occur in any pair. -/
theorem pairCount (U : Finset α) (I : Finset ι) (A B : ι → Finset α) (m : ℕ)
    (inside : ∀ i ∈ I, A i ⊆ U ∧ B i ⊆ U)
    (own : ∀ i ∈ I, Disjoint (A i) (B i))
    (cross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ x ∈ A i, x ∈ B j)
    (size : ∀ i ∈ I, (A i).card + (B i).card ≤ m) :
    I.card ≤ m.choose (m/2) := by
  have hp : (0 : ℝ) < (m.choose (m/2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show m/2 ≤ m by omega)
  have h : ∑ _i ∈ I, 1 / (m.choose (m/2) : ℝ) ≤ 1 := by
    refine le_trans (sum_le_sum ?_) (setPairs U I A B inside own cross)
    intro i hi
    unfold mass
    apply one_div_le_one_div_of_le
    · exact_mod_cast Nat.choose_pos (Nat.le_add_right (A i).card (B i).card)
    · exact_mod_cast (Nat.choose_le_choose (A i).card (size i hi)).trans
        (Nat.choose_le_middle _ m)
  rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_iff₀ hp,one_mul] at h
  exact_mod_cast h

/-- Deleting a shared core and one private letter from each maximum. -/
theorem tagCount [Fintype α] (F : Finset (Finset α)) (s : Finset α)
    (tag : ∀ M ∈ F, ∃ i ∈ M, s ⊆ M.erase i ∧
      ∀ N ∈ F, M.erase i ⊆ N → N = M) :
    F.card ≤ (Fintype.card α - s.card - 1).choose ((Fintype.card α - s.card - 1)/2) := by
  classical
  by_cases h : Nonempty α
  · let _ : Inhabited α := Classical.inhabited_of_nonempty h
    choose! i hi rest using tag
    apply pairCount univ F (fun M => M.erase (i M) \ s) (fun M => Mᶜ)
    · exact fun _ _ => ⟨subset_univ _,subset_univ _⟩
    · intro M _
      exact disjoint_left.mpr fun x hx xc => (mem_compl.mp xc)
        (mem_erase.mp (mem_sdiff.mp hx).1).2
    · intro M hm N hn ne
      by_contra! no
      apply ne.symm
      apply (rest M hm).2 N hn
      intro x hx
      by_cases xs : x ∈ s
      · exact (erase_subset _ _ ((rest N hn).1 xs))
      exact not_not.mp (fun xn => no x (mem_sdiff.mpr ⟨hx,xs⟩) (mem_compl.mpr xn))
    · intro M hm
      have a := card_le_card (rest M hm).1
      have b := card_le_univ M
      rw [card_sdiff_of_subset (rest M hm).1,card_compl]
      have c := card_erase_add_one (hi M hm)
      omega
  · have emp : F = ∅ := eq_empty_iff_forall_notMem.mpr fun M hm =>
      h ⟨(tag M hm).choose⟩
    simp [emp]

end ClosedGrowth
end

section
open Finset
open scoped Classical
namespace ClosedGrowth
variable {α ι : Type} [DecidableEq α]

theorem massStep (U : Finset α) (I : Finset ι) (A B : ι → Finset α)
    (inside : ∀ i ∈ I, A i ⊆ U ∧ B i ⊆ U)
    (own : ∀ i ∈ I, Disjoint (A i) (B i))
    (cross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ x ∈ A i, x ∈ B j)
    (live : ∀ i ∈ I, (A i).Nonempty)
    (eq : ∑ i ∈ I, mass (A i) (B i) = 1) (y : α) (hy : y ∈ U) :
    ∑ i ∈ I.filter (fun i => y ∉ B i), mass ((A i).erase y) (B i) = 1 := by
  classical
  let f (x : α) := ∑ i ∈ I, if x ∉ B i then mass ((A i).erase x) (B i) else 0
  have each (x) (hx : x ∈ U) : f x ≤ 1 := by
    unfold f
    rw [← sum_filter]
    apply setPairs (U.erase x) _ (fun i => (A i).erase x) B
    · intro i hi
      obtain ⟨hi,xi⟩ := mem_filter.mp hi
      exact ⟨erase_subset_erase _ (inside i hi).1,subset_erase.mpr ⟨(inside i hi).2,xi⟩⟩
    · intro i hi
      exact (own i (mem_filter.mp hi).1).mono_left (erase_subset _ _)
    · intro i hi j hj ne
      obtain ⟨y,ya,yb⟩ := cross i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ne
      exact ⟨y,mem_erase.mpr ⟨fun e => (mem_filter.mp hj).2 (e ▸ yb),ya⟩,yb⟩
  have total : ∑ x ∈ U, f x = ∑ _x ∈ U, (1 : ℝ) := by
    unfold f
    rw [sum_comm]
    calc
      _ = ∑ i ∈ I, (U.card : ℝ) * mass (A i) (B i) := by
        apply sum_congr rfl
        intro i hi
        exact massErase U _ _ (inside i hi).1 (inside i hi).2 (own i hi) (live i hi)
      _ = _ := by rw [← mul_sum,eq]; simp
  rw [sum_filter]
  exact le_antisymm (each y hy) (le_of_not_gt fun bad =>
    (sum_lt_sum each ⟨y,hy,bad⟩).ne total)

theorem massGap (U : Finset α) (I : Finset ι) (A B : ι → Finset α)
    (inside : ∀ i ∈ I, A i ⊆ U ∧ B i ⊆ U)
    (own : ∀ i ∈ I, Disjoint (A i) (B i))
    (cross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ x ∈ A i, x ∈ B j)
    (T : Finset α) (tu : T ⊆ U) (x : α) (xu : x ∈ U) (xt : x ∉ T)
    (avoid : ∀ i ∈ I, ¬ A i ⊆ T) (dead : ∀ i ∈ I, Disjoint T (B i) → x ∈ B i) :
    ∑ i ∈ I, mass (A i) (B i) < 1 := by
  classical
  induction T using Finset.induction_on generalizing I U A with
  | empty =>
    apply lt_of_le_of_ne (setPairs U I A B inside own cross)
    intro eq
    have live (i) (hi : i ∈ I) : (A i).Nonempty :=
      nonempty_iff_ne_empty.mpr fun e => avoid i hi (by rw [e])
    have next := massStep U I A B inside own cross live eq x xu
    have none : I.filter (fun i => x ∉ B i) = ∅ := eq_empty_iff_forall_notMem.mpr
      fun i h => (mem_filter.mp h).2 (dead i (mem_filter.mp h).1 (by simp))
    rw [none,sum_empty] at next
    exact zero_ne_one next
  | @insert y T yt ih =>
    apply lt_of_le_of_ne (setPairs U I A B inside own cross)
    intro eq
    have live (i) (hi : i ∈ I) : (A i).Nonempty :=
      nonempty_iff_ne_empty.mpr fun e => avoid i hi (by rw [e]; simp)
    have next := massStep U I A B inside own cross live eq y (tu (mem_insert_self _ _))
    have xy : x ≠ y := fun e => xt (mem_insert.mpr (Or.inl e))
    refine (ih (U.erase y) (I.filter fun i => y ∉ B i) (fun i => (A i).erase y)
      ?_ ?_ ?_ ?_ (mem_erase.mpr ⟨xy,xu⟩) (fun h => xt (mem_insert_of_mem h)) ?_ ?_).ne next
    · intro i hi
      obtain ⟨hi,yi⟩ := mem_filter.mp hi
      exact ⟨erase_subset_erase _ (inside i hi).1,subset_erase.mpr ⟨(inside i hi).2,yi⟩⟩
    · intro i hi
      exact (own i (mem_filter.mp hi).1).mono_left (erase_subset _ _)
    · intro i hi j hj ne
      obtain ⟨z,za,zb⟩ := cross i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ne
      exact ⟨z,mem_erase.mpr ⟨fun e => (mem_filter.mp hj).2 (e ▸ zb),za⟩,zb⟩
    · exact subset_erase.mpr ⟨fun _ h => tu (mem_insert_of_mem h),yt⟩
    · intro i hi le
      apply avoid i (mem_filter.mp hi).1
      intro z hz
      by_cases e : z = y
      · exact mem_insert.mpr (Or.inl e)
      exact mem_insert_of_mem (le (mem_erase.mpr ⟨e,hz⟩))
    · intro i hi h
      apply dead i (mem_filter.mp hi).1
      exact disjoint_insert_left.mpr ⟨(mem_filter.mp hi).2,h⟩

end ClosedGrowth
end

section
open Finset
open scoped Classical
namespace ClosedGrowth
variable {α ι : Type}

/-- Uniform bound when at most m letters can occur in any pair. -/
theorem pairCountGap (I : Finset ι) (A B : ι → Finset α) (m : ℕ)
    (size : ∀ i ∈ I, (A i).card + (B i).card ≤ m)
    (gap : ∑ i ∈ I, mass (A i) (B i) < 1) :
    I.card < m.choose (m/2) := by
  have hp : (0 : ℝ) < (m.choose (m/2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show m/2 ≤ m by omega)
  have h : ∑ _i ∈ I, 1 / (m.choose (m/2) : ℝ) < 1 := by
    refine lt_of_le_of_lt (sum_le_sum ?_) gap
    intro i hi
    unfold mass
    apply one_div_le_one_div_of_le
    · exact_mod_cast Nat.choose_pos (Nat.le_add_right (A i).card (B i).card)
    · exact_mod_cast (Nat.choose_le_choose (A i).card (size i hi)).trans
        (Nat.choose_le_middle _ m)
  rw [sum_const,nsmul_eq_mul,mul_one_div,div_lt_iff₀ hp,one_mul] at h
  exact_mod_cast h

/-- If even one maximal word omits each possible deleted letter, the
set-pairs bound is strict. Only the sampled maxima need private ridges. -/
theorem tagGap [DecidableEq α] [Fintype α] (F : Finset (Finset α)) (C : Set (Finset α))
    (maxF : ∀ M ∈ F, Maximal (· ∈ C) M)
    (tag : ∀ M ∈ F, ∃ i ∈ M, (∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M) ∧
      ∃ N, Maximal (· ∈ C) N ∧ i ∉ N) :
    F.card < (Fintype.card α - 1).choose ((Fintype.card α - 1)/2) := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | non
  · rw [card_empty]
    exact Nat.choose_pos (by omega)
  obtain ⟨L,hl⟩ := non
  have : Nonempty α := ⟨(tag L hl).choose⟩
  let _ : Inhabited α := Classical.inhabited_of_nonempty this
  choose! i hi priv omits using tag
  let A (M : Finset α) := M.erase (i M)
  have sub (M) : A M ⊆ M := erase_subset _ _
  have inside : ∀ M ∈ F, A M ⊆ univ ∧ Mᶜ ⊆ univ :=
    fun _ _ => ⟨subset_univ _,subset_univ _⟩
  have own : ∀ M ∈ F, Disjoint (A M) Mᶜ :=
    fun M _ => disjoint_left.mpr fun y hy yc => (mem_compl.mp yc) (sub M hy)
  have cross : ∀ M ∈ F, ∀ N ∈ F, M ≠ N → ∃ x ∈ A M, x ∈ Nᶜ := by
    intro M hm N hn ne
    by_contra! no
    exact ne.symm (priv M hm N (maxF N hn) fun y hy =>
      not_not.mp fun yn => no y hy (mem_compl.mpr yn))
  apply pairCountGap F A (fun N => Nᶜ)
  · intro M hm
    have e := card_erase_add_one (hi M hm)
    have := card_le_univ M
    unfold A
    rw [card_compl]
    omega
  apply lt_of_le_of_ne (setPairs univ F A (fun N => Nᶜ) inside own cross)
  intro eq
  obtain ⟨P,hp,small⟩ := F.exists_min_image (fun M => (A M).card) ⟨L,hl⟩
  obtain ⟨N,hn,out⟩ := omits P hp
  let G := F.filter fun M => i M = i P ∧ (A M).card = (A P).card
  obtain ⟨M,mg,best⟩ := G.exists_max_image (fun M => (A M ∩ N).card)
    ⟨P,mem_filter.mpr ⟨hp,rfl,rfl⟩⟩
  obtain ⟨hm,same,sz⟩ := mem_filter.mp mg
  have om : i M ∉ N := fun h => out (same ▸ h)
  have diff : M ≠ N := fun e => om (e ▸ hi M hm)
  obtain ⟨j,ja,jn⟩ := not_subset.mp (show ¬ A M ⊆ N from
    fun le => diff.symm (priv M hm N hn le))
  obtain ⟨x,xn,xm⟩ := not_subset.mp (show ¬ N ⊆ M from
    fun le => diff (Finset.Subset.antisymm (hn.2 (maxF M hm).1 le) le))
  let D := (A M).erase j
  have dex : D ⊆ M := (erase_subset _ _).trans (sub M)
  have exchange (y : α) (ym : y ∉ M) : ∃ K ∈ F, A K = insert y D := by
    have large : (insert y D).card = (A P).card := by
      rw [card_insert_of_notMem (fun h => ym (dex h)),← sz]
      exact card_erase_add_one ja
    by_contra! no
    refine (massGap univ F A (fun K => Kᶜ) inside own cross (insert y D)
      (subset_univ _) j (mem_univ _) ?_ ?_ ?_).ne eq
    · exact fun h => (mem_insert.mp h).elim (fun e => ym (e ▸ sub M ja))
        (notMem_erase _ _)
    · intro K hk le
      exact no K hk (eq_of_subset_of_card_le le (large.le.trans (small K hk)))
    · intro K hk dis
      have inc : insert y D ⊆ K := fun z hz => not_not.mp fun zk =>
        disjoint_left.mp dis hz (mem_compl.mpr zk)
      apply mem_compl.mpr
      intro jk
      have e := priv M hm K (maxF K hk) (fun z hz => by
        by_cases zj : z = j
        · exact zj.symm ▸ jk
        exact inc (mem_insert_of_mem (mem_erase.mpr ⟨zj,hz⟩)))
      exact ym (e ▸ inc (mem_insert_self _ _))
  obtain ⟨K,hk,ak⟩ := exchange x xm
  have ik : i K = i M := by
    by_contra ne
    have km : i K ∉ M := by
      intro h
      have e := priv M hm K (maxF K hk) (fun z hz => by
        by_cases zj : z = j
        · have e : i K = j := by
            by_contra hne
            have a : i K ∈ A K := ak.symm ▸ mem_insert_of_mem
              (show i K ∈ D from mem_erase.mpr ⟨hne,mem_erase.mpr ⟨ne,h⟩⟩)
            exact notMem_erase _ _ a
          exact (zj.trans e.symm).symm ▸ hi K hk
        apply sub K
        rw [ak]
        exact mem_insert_of_mem (mem_erase.mpr ⟨zj,hz⟩))
      exact ne (congrArg i e)
    obtain ⟨Q,hq,aq⟩ := exchange (i K) km
    have e := priv Q hq K (maxF K hk) (by
      change A Q ⊆ K
      rw [aq]
      exact insert_subset (hi K hk) (fun z hz => sub K (ak.symm ▸ mem_insert_of_mem hz)))
    have a : i K ∈ A Q := by rw [aq]; exact mem_insert_self _ _
    rw [← e] at a
    exact notMem_erase _ _ a
  have kg : K ∈ G := by
    refine mem_filter.mpr ⟨hk,ik.trans same,?_⟩
    rw [ak,card_insert_of_notMem (fun h => xm (dex h)),← sz]
    exact card_erase_add_one ja
  apply (best K kg).not_gt
  apply card_lt_card
  rw [ak]
  refine ⟨fun z hz => ?_,fun le => xm (sub M (mem_inter.mp (le
    (mem_inter.mpr ⟨mem_insert_self _ _,xn⟩))).1)⟩
  obtain ⟨za,zn⟩ := mem_inter.mp hz
  exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨fun e => jn (e ▸ zn),za⟩),zn⟩

end ClosedGrowth
end

section
/-!
A last missed maximal word. A compact convex restriction that misses
some disjoint compact targets can be enlarged to miss exactly one.
The other targets do not need to be convex.
-/
open Set
namespace ClosedGrowth

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite I]

theorem lastMiss (F : I → Set E) (compact : ∀ i, IsCompact (F i))
    (inh : ∀ i, (F i).Nonempty) (apart : ∀ i j, i ≠ j → Disjoint (F i) (F j))
    (S : Set E) (sc : IsCompact S) (sv : Convex ℝ S) (sn : S.Nonempty)
    (miss : ∃ i, Disjoint S (F i)) :
    ∃ K : Set E, S ⊆ K ∧ IsCompact K ∧ Convex ℝ K ∧
      ∃ i, Disjoint K (F i) ∧ ∀ j, j ≠ i → (K ∩ F j).Nonempty := by
  classical
  let M (K : Set E) := {i | Disjoint K (F i)}
  let A : Set (Set I) := {T | T.Nonempty ∧
    ∃ K : Set E, S ⊆ K ∧ IsCompact K ∧ Convex ℝ K ∧ M K = T}
  have an : A.Nonempty := ⟨M S,miss,S,Subset.rfl,sc,sv,rfl⟩
  obtain ⟨T,minimal⟩ := (Set.toFinite A).exists_minimal an
  obtain ⟨⟨a,ha⟩,K,sk,kc,kv,rfl⟩ := minimal.1
  have kn := sn.mono sk
  let W := ⋃ i ∈ M K, F i
  have wc : IsCompact W := (Set.toFinite (M K)).isCompact_biUnion fun i _ => compact i
  have wn : W.Nonempty := (inh a).mono (subset_biUnion_of_mem ha)
  obtain ⟨⟨z,w⟩,⟨zw,wk⟩,best⟩ := (wc.prod kc).exists_isMinOn (wn.prod kn)
    (continuous_fst.dist continuous_snd).continuousOn
  obtain ⟨i,im,zi⟩ := mem_iUnion₂.mp zw
  have pos : 0 < dist z w := dist_pos.mpr fun e =>
    disjoint_left.mp (show Disjoint K (F i) from im) wk (e ▸ zi)
  let D := convexHull ℝ (insert z K)
  have kd : K ⊆ D := (subset_insert z K).trans (subset_convexHull ℝ _)
  have dc : IsCompact D := by
    unfold D
    rw [show insert z K = K ∪ {z} by ext; simp]
    exact compactPlus kc kv (finite_singleton _)
  have first (v : E) (vd : v ∈ D) (vw : v ∈ W) : v = z := by
    unfold D at vd
    rw [convexHull_insert kn,convexHull_eq_self.mpr kv,convexJoin_singleton_left] at vd
    obtain ⟨y,yk,b,c,hb,hc,sum,eq⟩ := mem_iUnion₂.mp vd
    by_cases h : c = 0
    · have one : b = 1 := by linarith
      simpa [h,one] using eq.symm
    have le : dist z w ≤ dist v (b • w + c • y) :=
      best (show (v,b • w + c • y) ∈ W ×ˢ K from ⟨vw,kv wk yk hb hc sum⟩)
    rw [← eq,dist_eq_norm (b • z + c • y),add_sub_add_right_eq_sub,
      ← smul_sub,norm_smul,Real.norm_of_nonneg hb,← dist_eq_norm] at le
    exact ((mul_lt_of_lt_one_left pos (show b < 1 by
      linarith [lt_of_le_of_ne hc (Ne.symm h)])).not_ge le).elim
  refine ⟨K,sk,kc,kv,i,im,?_⟩
  intro j ji
  by_contra lost
  have jm : j ∈ M K := disjoint_left.mpr fun v vk vj => lost ⟨v,vk,vj⟩
  have jd : j ∈ M D := by
    apply disjoint_left.mpr
    intro v vd vj
    have vz := first v vd (mem_iUnion₂.mpr ⟨j,jm,vj⟩)
    exact disjoint_left.mp (apart j i ji) (vz ▸ vj) zi
  have md : M D ∈ A := ⟨⟨j,jd⟩,D,sk.trans kd,dc,convex_convexHull ℝ _,rfl⟩
  have back : M K ⊆ M D := minimal.2 md fun l hl =>
    (show Disjoint D (F l) from hl).mono_left kd
  exact disjoint_left.mp (show Disjoint D (F i) from back im)
    (subset_convexHull ℝ _ (mem_insert z K)) zi

end ClosedGrowth
end

section
/-!
Euler cancellation for missing words, excerpted from PythonProgrammer77's
R1.H1.R2. The retention theorem uses it after enlarging a convex section.
https://github.com/lefttosolve2/open-math-agents/blob/a90d661d9e/reductions/neural-code-max-closed-dimension-grows.R1.H1.R2.lean
-/
open Set Module
namespace ClosedGrowth
variable {n d : ℕ}

open scoped Classical

lemma cancel (H : Finset (Finset (Fin n))) (i : Fin n)
    (down : ∀ t ∈ H, t.erase i ∈ H) (up : ∀ t ∈ H, insert i t ∈ H) :
    ∑ t ∈ H, (-1 : ℤ)^t.card = 0 := by
  let flip (t : Finset (Fin n)) := if i ∈ t then t.erase i else insert i t
  refine Finset.sum_involution (fun t _ => flip t) ?_ ?_ ?_ ?_
  · intro t _
    unfold flip
    by_cases h : i ∈ t
    · rw [if_pos h,← Finset.card_erase_add_one h,pow_succ]
      ring
    · rw [if_neg h,Finset.card_insert_of_notMem h,pow_succ]
      ring
  · intro t _ _ eq
    by_cases h : i ∈ t
    · have bad : i ∉ flip t := by simp [flip,h]
      exact bad (eq.symm ▸ h)
    · have bad : i ∈ flip t := by simp [flip,h]
      exact h (eq ▸ bad)
  · intro t ht
    unfold flip
    split
    · exact down _ ht
    · exact up _ ht
  · intro t _
    by_cases h : i ∈ t
    · simp [flip,h,Finset.insert_erase h]
    · simp [flip,h,Finset.erase_insert h]

section Geometry
variable {E : Type}
variable (U : Fin n → Set E) (s : Finset (Fin n))

lemma mem_hits {P : Set E} {t : Finset (Fin n)} :
    t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j) ↔ s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j := by
  classical
  simp

lemma mono_hits {P Q : Set E} (pq : P ⊆ Q) : (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j) ⊆ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ Q, ∀ j ∈ t, x ∈ U j) := by
  intro t ht
  obtain ⟨st,x,hx,h⟩ := (mem_hits U s).mp ht
  exact (mem_hits U s).mpr ⟨st,x,pq hx,h⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Count intersections on the two sides of a hyperplane. Any convex
intersection seen on both closed sides is seen on the section. -/
lemma splitSum (g : ∀ i, Convex ℝ (U i)) (P : Set E) (hp : Convex ℝ P)
    (f : E →L[ℝ] ℝ) (z : ℝ) :
    (∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^t.card) +
    (∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (P ∩ {x | f x = z}), ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^t.card) =
    (∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (P ∩ {x | f x ≤ z}), ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^t.card) +
    (∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (P ∩ {x | z ≤ f x}), ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^t.card) := by
  let L := P ∩ {x | f x ≤ z}
  let R := P ∩ {x | z ≤ f x}
  let Q := P ∩ {x | f x = z}
  have un : (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j) = (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ L, ∀ j ∈ t, x ∈ U j) ∪ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ R, ∀ j ∈ t, x ∈ U j) := by
    apply Finset.Subset.antisymm _ (Finset.union_subset
      (mono_hits U s inter_subset_left) (mono_hits U s inter_subset_left))
    intro t ht
    obtain ⟨st,x,hx,h⟩ := (mem_hits U s).mp ht
    apply Finset.mem_union.mpr
    rcases le_total (f x) z with low|high
    · exact Or.inl ((mem_hits U s).mpr ⟨st,x,⟨hx,low⟩,h⟩)
    · exact Or.inr ((mem_hits U s).mpr ⟨st,x,⟨hx,high⟩,h⟩)
  have both : (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ Q, ∀ j ∈ t, x ∈ U j) = (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ L, ∀ j ∈ t, x ∈ U j) ∩ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ R, ∀ j ∈ t, x ∈ U j) := by
    apply Finset.Subset.antisymm
    · intro t ht
      obtain ⟨st,x,⟨hx,he⟩,h⟩ := (mem_hits U s).mp ht
      change f x = z at he
      exact Finset.mem_inter.mpr ⟨(mem_hits U s).mpr ⟨st,x,⟨hx,he.le⟩,h⟩,
        (mem_hits U s).mpr ⟨st,x,⟨hx,he.ge⟩,h⟩⟩
    · intro t ht
      obtain ⟨hl,hr⟩ := Finset.mem_inter.mp ht
      obtain ⟨st,x,⟨hx,lo⟩,ux⟩ := (mem_hits U s).mp hl
      obtain ⟨_,y,⟨hy,hi⟩,uy⟩ := (mem_hits U s).mp hr
      obtain ⟨w,hw,eq⟩ := (convex_segment x y).isPreconnected.intermediate_value
        (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
        f.continuous.continuousOn (show z ∈ Icc (f x) (f y) from ⟨lo,hi⟩)
      exact (mem_hits U s).mpr ⟨st,w,⟨hp.segment_subset hx hy hw,eq⟩,
        fun j hj => (g j).segment_subset (ux _ hj) (uy _ hj) hw⟩
  rw [un,show (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (P ∩ {x | f x = z}), ∀ j ∈ t, x ∈ U j) = _ from both]
  exact Finset.sum_union_inter

/-- An alternating sum with all compatible indices vanishes when the
sets indexed outside s cover P. Induct on the set of intersections. -/
theorem coverSum (g : ∀ i, IsClosed (U i) ∧ Convex ℝ (U i))
    (P : Set E) (pc : IsCompact P) (pv : Convex ℝ P)
    (incl : ∀ x ∈ P, ∀ i ∈ s, x ∈ U i) (cov : ∀ x ∈ P, ∃ i ∉ s, x ∈ U i) :
    ∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^t.card = 0 := by
  classical
  suffices main : ∀ k : ℕ, ∀ D : Set E, ((Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j)).card ≤ k → D ⊆ P →
      IsCompact D → Convex ℝ D → ∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^t.card = 0 from
    main _ P le_rfl (Set.Subset.refl _) pc pv
  intro k
  induction k with
  | zero =>
    intro D num _ _ _
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero num),Finset.sum_empty]
  | succ k ih =>
    intro D num dp dc dv
    rcases D.eq_empty_or_nonempty with rfl|⟨x,dx⟩
    · simp
    obtain ⟨i,is',xi⟩ := cov x (dp dx)
    have down (t) (ht : t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j)) : t.erase i ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j) := by
      obtain ⟨st,y,hy,h⟩ := (mem_hits U s).mp ht
      exact (mem_hits U s).mpr ⟨Finset.subset_erase.mpr ⟨st,is'⟩,y,hy,
        fun j hj => h j (Finset.mem_of_mem_erase hj)⟩
    by_cases up : ∀ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j), insert i t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j)
    · exact cancel _ i down up
    push Not at up
    obtain ⟨t,ht,miss⟩ := up
    obtain ⟨st,y,dy,uy⟩ := (mem_hits U s).mp ht
    let A := D ∩ ⋂ j ∈ t, U j
    have dis : Disjoint A (U i) := by
      apply Set.disjoint_left.mpr
      rintro w ⟨dw,uw⟩ wi
      apply miss
      refine (mem_hits U s).mpr ⟨st.trans (Finset.subset_insert _ _),w,dw,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact wi
      · exact mem_iInter₂.mp uw _ hj
    have ac : IsCompact A := dc.inter_right
      (isClosed_iInter fun j => isClosed_iInter fun _ => (g j).1)
    have av : Convex ℝ A := dv.inter (convex_iInter fun j => convex_iInter fun _ => (g j).2)
    obtain ⟨f,z,z',lo,lt,hi⟩ := geometric_hahn_banach_compact_closed av ac (g i).2 (g i).1 dis
    let L := D ∩ {w | f w ≤ z}
    let R := D ∩ {w | z ≤ f w}
    let Q := D ∩ {w | f w = z}
    have gone : insert i s ∉ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ L, ∀ j ∈ t, x ∈ U j) := by
      intro h
      obtain ⟨_,w,⟨_,wl⟩,ww⟩ := (mem_hits U s).mp h
      exact (lt.trans (hi w (ww i (Finset.mem_insert_self _ _)))).not_ge wl
    have gone' : t ∉ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ R, ∀ j ∈ t, x ∈ U j) := by
      intro h
      obtain ⟨_,w,⟨dw,wr⟩,ww⟩ := (mem_hits U s).mp h
      exact (lo w ⟨dw,mem_iInter₂.mpr ww⟩).not_ge wr
    have seen : insert i s ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j) := by
      refine (mem_hits U s).mpr ⟨Finset.subset_insert _ _,x,dx,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact xi
      · exact incl x (dp dx) j hj
    have lesser {W : Set E} (wd : W ⊆ D) {a} (da : a ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ D, ∀ j ∈ t, x ∈ U j))
        (wa : a ∉ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ W, ∀ j ∈ t, x ∈ U j)) : ((Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ W, ∀ j ∈ t, x ∈ U j)).card ≤ k := by
      have hlt := Finset.card_lt_card
        ((Finset.ssubset_iff_of_subset (mono_hits U s wd)).mpr ⟨a,da,wa⟩)
      omega
    have lm := lesser (W := L) inter_subset_left seen gone
    have rm := lesser (W := R) inter_subset_left ht gone'
    have ql : Q ⊆ L := fun _ h => ⟨h.1,le_of_eq h.2⟩
    have qm := le_trans (Finset.card_le_card (mono_hits U s ql)) lm
    have sl := ih L lm (inter_subset_left.trans dp)
      (dc.inter_right (isClosed_le f.continuous continuous_const))
      (dv.inter (convex_halfSpace_le f.toLinearMap.isLinear _))
    have sr := ih R rm (inter_subset_left.trans dp)
      (dc.inter_right (isClosed_le continuous_const f.continuous))
      (dv.inter (convex_halfSpace_ge f.toLinearMap.isLinear _))
    have sq := ih Q qm (inter_subset_left.trans dp)
      (dc.inter_right (isClosed_eq f.continuous continuous_const))
      (dv.inter (convex_hyperplane f.toLinearMap.isLinear _))
    have sp := splitSum U s (fun i => (g i).2) D dv f z
    rw [show ∑ a ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (D ∩ {w | f w = z}), ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^a.card = 0 from sq,
      show ∑ a ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (D ∩ {w | f w ≤ z}), ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^a.card = 0 from sl,
      show ∑ a ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ (D ∩ {w | z ≤ f w}), ∀ j ∈ t, x ∈ U j), (-1 : ℤ)^a.card = 0 from sr,
      add_zero,add_zero] at sp
    exact sp
end Geometry

lemma mem_cofaces {C : Set (Finset (Fin n))} {s t : Finset (Fin n)} :
    t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a) ↔ s ⊆ t ∧ ∃ a ∈ C, t ⊆ a := by
  classical
  simp

/-- A missing label forces the alternating sum on all its cofaces
(including the face itself, if present) to vanish. -/
theorem missing {C : Set (Finset (Fin n))} (he : ∅ ∈ C) (h : RealizableIn C d)
    {s : Finset (Fin n)} (miss : s ∉ C) :
    ∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a), (-1 : ℤ)^t.card = 0 := by
  obtain ⟨U,hu,g⟩ := compactModel he h
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr (show s ≠ ∅ from fun e => miss (e ▸ he))
  let P := ⋂ j ∈ s, U j
  have pc : IsCompact P :=
    (g i).1.of_isClosed_subset (isClosed_iInter fun j => isClosed_iInter fun _ => (g j).1.isClosed)
      (fun _ hx => mem_iInter₂.mp hx i hi)
  have pv : Convex ℝ P := convex_iInter fun j => convex_iInter fun _ => (g j).2
  have cover (x) (hx : x ∈ P) : ∃ j ∉ s, x ∈ U j := by
    by_contra! out
    exact miss ((hu s).mpr ⟨x,fun j => ⟨fun h => Classical.byContradiction fun hj => out j hj h,
      fun h => mem_iInter₂.mp hx j h⟩⟩)
  have eq : (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a) = (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ x ∈ P, ∀ j ∈ t, x ∈ U j) := by
    ext t
    rw [mem_cofaces,mem_hits]
    constructor
    · rintro ⟨st,a,ha,ta⟩
      obtain ⟨x,hx⟩ := (hu a).mp ha
      exact ⟨st,x,mem_iInter₂.mpr fun j hj => (hx j).mpr (ta (st hj)),
        fun j hj => (hx j).mpr (ta hj)⟩
    · rintro ⟨st,x,_,hx⟩
      obtain ⟨a,ha⟩ := pattern U x
      exact ⟨st,a,(hu a).mpr ⟨x,ha⟩,fun j hj => (ha j).mp (hx _ hj)⟩
  rw [eq]
  exact coverSum U s (fun j => ⟨(g j).1.isClosed,(g j).2⟩) P pc pv
    (fun _ hx => mem_iInter₂.mp hx) cover

/-- A realizable subcode may lose cofaces, but any loss above a
missing label has zero total signed count. -/
theorem balance {C D : Set (Finset (Fin n))} (de : ∅ ∈ D) (dc : D ⊆ C)
    (h : RealizableIn C d) (r : RealizableIn D e)
    {s : Finset (Fin n)} (miss : s ∉ C) :
    ∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a) \ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ D, t ⊆ a), (-1 : ℤ)^t.card = 0 := by
  have sub : (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ D, t ⊆ a) ⊆ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a) := by
    intro t ht
    obtain ⟨st,a,ha,ta⟩ := mem_cofaces.mp ht
    exact mem_cofaces.mpr ⟨st,a,dc ha,ta⟩
  have eq := Finset.sum_sdiff (f := fun t => (-1 : ℤ)^t.card) sub
  rw [missing de r (show s ∉ D from fun hs => miss (dc hs)), add_zero,
    missing (dc de) h miss] at eq
  exact eq

/-- A nonempty collection of cofaces of a single parity cannot vanish. -/
theorem keep {C D : Set (Finset (Fin n))} (de : ∅ ∈ D) (dc : D ⊆ C)
    (h : RealizableIn C d) (r : RealizableIn D e)
    {s : Finset (Fin n)} (miss : s ∉ C) {k : ℕ}
    (uniform : ∀ t ∈ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a), t ∉ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ D, t ⊆ a) → (-1 : ℤ)^t.card = (-1 : ℤ)^k) :
    (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a) ⊆ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ D, t ⊆ a) := by
  intro t ht
  by_contra lost
  let L := (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ C, t ⊆ a) \ (Finset.univ.filter fun t : Finset (Fin n) => s ⊆ t ∧ ∃ a ∈ D, t ⊆ a)
  have pos : 0 < L.card :=
    Finset.card_pos.mpr ⟨t,Finset.mem_sdiff.mpr ⟨ht,lost⟩⟩
  have eq : ∑ u ∈ L, (-1 : ℤ)^u.card = L.card • ((-1 : ℤ)^k) :=
    Finset.sum_eq_card_nsmul fun u hu =>
      uniform u (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hu).2
  have zero : ∑ u ∈ L, (-1 : ℤ)^u.card = 0 := balance de dc h r miss
  rw [eq,nsmul_eq_mul] at zero
  exact (mul_ne_zero (by exact_mod_cast pos.ne') (pow_ne_zero k (by norm_num))) zero
end ClosedGrowth
end

section
/-! A witness rule that works across different sizes of maximal words. -/
open Set
open scoped Classical
namespace ClosedGrowth
variable {n d : ℕ} {C : Set (Finset (Fin n))}

/-- Maximal words that have at least one forbidden subset. -/
def Critical (C : Set (Finset (Fin n))) (M : Finset (Fin n)) : Prop :=
  Maximal (· ∈ C) M ∧ ∃ s ⊆ M, s ∉ C

def Region (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) (a : Finset (Fin n)) :=
  {x | ∀ i ∈ a, x ∈ U i}

/-- The restriction need only hit those one-letter deletions containing
the chosen missing word which belong to no other maximal word. -/
theorem retainMaxima (he : ∅ ∈ C)
    (U : Fin n → Set (EuclideanSpace ℝ (Fin d))) (hu : Codes C U)
    (geo : ∀ i, IsCompact (U i) ∧ Convex ℝ (U i))
    (S : Set (EuclideanSpace ℝ (Fin d))) (sc : IsCompact S) (sv : Convex ℝ S)
    (sn : S.Nonempty)
    (seed : ∀ M, Critical C M → ∃ s ⊆ M, s ∉ C ∧ ∀ i ∈ M, i ∉ s →
      (∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M) →
        (S ∩ Region U (M.erase i)).Nonempty) :
    ∀ M, Critical C M → (S ∩ Region U M).Nonempty := by
  let I := {M // Critical C M}
  let F (M : I) := Region U M.val
  have nz (M : I) : M.val.Nonempty := by
    obtain ⟨s,sm,miss⟩ := M.property.2
    exact (Finset.nonempty_iff_ne_empty.mpr (show s ≠ ∅ from fun e => miss (e ▸ he))).mono sm
  have cp (M : I) : IsCompact (F M) := by
    obtain ⟨i,hi⟩ := nz M
    refine (geo i).1.of_isClosed_subset ?_ (fun x hx => hx i hi)
    have eq : F M = ⋂ j ∈ M.val, U j := by ext; simp [F,Region]
    rw [eq]
    exact isClosed_iInter fun j => isClosed_iInter fun _ => (geo j).1.isClosed
  have live (M : I) : (F M).Nonempty := by
    obtain ⟨x,hx⟩ := (hu _).mp M.property.1.1
    exact ⟨x,fun i hi => (hx i).mpr hi⟩
  have apart (M N : I) (ne : M ≠ N) : Disjoint (F M) (F N) := by
    apply disjoint_left.mpr
    intro x xm xn
    obtain ⟨w,hw⟩ := pattern U x
    have wc := (hu w).mpr ⟨x,hw⟩
    have mw : M.val ⊆ w := fun i hi => (hw i).mp (xm i hi)
    have nw : N.val ⊆ w := fun i hi => (hw i).mp (xn i hi)
    exact ne (Subtype.ext (Finset.Subset.antisymm
      (mw.trans (N.property.1.2 wc nw)) (nw.trans (M.property.1.2 wc mw))))
  intro A ha
  by_contra bad
  obtain ⟨K,sk,kc,kv,M,miss,others⟩ := lastMiss F cp live apart S sc sv sn
    ⟨⟨A,ha⟩,disjoint_left.mpr fun x xs xa => bad ⟨x,xs,xa⟩⟩
  obtain ⟨s,sm,absent,need⟩ := seed M.val M.property
  let V := fun i => K ∩ U i
  let B := {a : Finset (Fin n) | ∃ x, ∀ i, x ∈ V i ↔ i ∈ a}
  have real : RealizableIn B d :=
    ⟨V,fun _ => Iff.rfl,fun i => ⟨kc.isClosed.inter (geo i).1.isClosed,kv.inter (geo i).2⟩⟩
  have be : ∅ ∈ B := by
    obtain ⟨x,hx⟩ := (hu _).mp he
    exact ⟨x,fun i => ⟨fun hi => (hx i).mp hi.2,fun hi => (Finset.notMem_empty i hi).elim⟩⟩
  have sub : B ⊆ C := by
    rintro a ⟨x,hx⟩
    by_cases h : x ∈ K
    · exact (hu a).mpr ⟨x,fun i => ⟨fun hi => (hx i).mp ⟨h,hi⟩,
        fun hi => ((hx i).mpr hi).2⟩⟩
    · have e : a = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => h ((hx i).mpr hi).1
      rwa [e]
  have hit {t} (st : s ⊆ t) {x} (kx : x ∈ K) (xt : x ∈ Region U t) :
      t ∈ (Finset.univ.filter fun a : Finset (Fin n) => s ⊆ a ∧ ∃ b ∈ B, a ⊆ b) := by
    obtain ⟨w,hw⟩ := pattern V x
    exact mem_cofaces.mpr ⟨st,w,⟨x,hw⟩,fun i hi => (hw i).mp ⟨kx,xt i hi⟩⟩
  have recover := keep be sub (show RealizableIn C d from
    ⟨U,hu,fun i => ⟨(geo i).1.isClosed,(geo i).2⟩⟩) real absent (k := M.val.card)
  have uniform : ∀ t ∈ (Finset.univ.filter fun t : Finset (Fin n) =>
      s ⊆ t ∧ ∃ a ∈ C, t ⊆ a), t ∉ (Finset.univ.filter fun t : Finset (Fin n) =>
      s ⊆ t ∧ ∃ a ∈ B, t ⊆ a) → (-1 : ℤ)^t.card = (-1 : ℤ)^M.val.card := by
    intro t ht lost
    obtain ⟨st,a,ac,ta⟩ := mem_cofaces.mp ht
    have only (N) (hn : Maximal (· ∈ C) N) (tn : t ⊆ N) : N = M.val := by
      let j : I := ⟨N,hn,s,st.trans tn,absent⟩
      by_contra ne
      obtain ⟨x,kx,xj⟩ := others j (fun e => ne (congrArg Subtype.val e))
      exact lost (hit st kx (fun i hi => xj i (tn hi)))
    obtain ⟨N,an,hn⟩ := (Set.toFinite C).exists_le_maximal ac
    have tm : t ⊆ M.val := (only N hn (ta.trans an)) ▸ (ta.trans an)
    have mt : M.val ⊆ t := by
      intro i hi
      by_contra it
      have te := Finset.subset_erase.mpr ⟨tm,it⟩
      obtain ⟨x,xs,xe⟩ := need i hi (fun h => it (st h))
        (fun L hl el => only L hl (te.trans el))
      exact lost (hit st (sk xs) (fun j hj => xe j (te hj)))
    rw [Finset.Subset.antisymm tm mt]
  obtain ⟨_,b,⟨x,hx⟩,mb⟩ := mem_cofaces.mp (recover uniform
    (mem_cofaces.mpr ⟨sm,M.val,M.property.1.1,Finset.Subset.refl _⟩))
  obtain ⟨i,hi⟩ := nz M
  exact disjoint_left.mp miss ((hx i).mpr (mb hi)).1 (fun j hj => ((hx j).mpr (mb hj)).2)

end ClosedGrowth
end

section
/-! A dimension bound from local Euler sums. Interpolation follows
PythonProgrammer77's R1.H1.R2, using the center and basis vectors.
https://github.com/lefttosolve2/open-math-agents/blob/a90d661d9e/reductions/neural-code-max-closed-dimension-grows.R1.H1.R2.lean
-/
open Set Metric ContinuousLinearMap
open scoped Classical
namespace ClosedGrowth
variable {n d r : ℕ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma interpolateFull (p : Fin (r + 1) → E) :
    ∃ F : (EuclideanSpace ℝ (Fin r)) →ᵃ[ℝ] E, ∀ j, ∃ v, ‖v‖ ≤ 1 ∧ F v = p j := by
  let b := p (Fin.last r)
  let L : (EuclideanSpace ℝ (Fin r)) →L[ℝ] E :=
    ∑ i : Fin r, (EuclideanSpace.proj i).smulRight (p i.castSucc - b)
  let e : Fin r → (EuclideanSpace ℝ (Fin r)) := fun i => EuclideanSpace.single i 1
  have he (i : Fin r) : ‖e i‖ = 1 := by simp [e]
  have hL (i : Fin r) : L (e i) = p i.castSucc - b := by
    unfold L
    rw [sum_apply]
    change (∑ j : Fin r, e i j • (p j.castSucc - b)) = _
    simp [e, ite_smul]
  refine ⟨L.toLinearMap.toAffineMap + AffineMap.const ℝ (EuclideanSpace ℝ (Fin r)) b, ?_⟩
  intro j
  induction j using Fin.lastCases with
  | last =>
    refine ⟨0,by simp,?_⟩
    change L 0 + b = _
    rw [map_zero,zero_add]
  | cast i =>
    refine ⟨e i, (he i).le, ?_⟩
    change L (e i) + b = _
    rw [hL, sub_add_cancel]

lemma interpolate {I : Type} [Fintype I]
    (hc : Fintype.card I ≤ r + 1) (p : I → E) :
    ∃ F : (EuclideanSpace ℝ (Fin r)) →ᵃ[ℝ] E, ∀ j, ∃ v, ‖v‖ ≤ 1 ∧ F v = p j := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin (r + 1)) by simpa using hc)
  obtain ⟨F, hF⟩ := interpolateFull (r := r) (Function.extend f p (fun _ => 0))
  refine ⟨F, fun j => ?_⟩
  simpa only [f.injective.extend_apply] using hF (f j)

end


def Needs (a : Finset (Fin n)) (C : Set (Finset (Fin n))) : Prop :=
  ∃ s ⊆ a, s ∉ C

/-- The alternating sum over the faces containing a. -/
noncomputable def weight (C : Set (Finset (Fin n))) (a : Finset (Fin n)) : ℤ :=
  ∑ t ∈ (Finset.univ.filter fun t : Finset (Fin n) =>
    a ⊆ t ∧ ∃ b ∈ C, t ⊆ b), (-1 : ℤ)^t.card

variable {C S : Set (Finset (Fin n))}

/-- A small sample retaining the maximal words with a forbidden subset. -/
theorem sample (he : ∅ ∈ C) (h : RealizableIn C d)
    (sub : S ⊆ C) (hr : 1 ≤ r) (size : Nat.card S ≤ r+1)
    (ridges : ∀ M, Critical C M → ∃ s ⊆ M, s ∉ C ∧ ∀ i ∈ M, i ∉ s →
      (∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M) →
        ∃ a ∈ S, M.erase i ⊆ a) :
    ∃ A, ∅ ∈ A ∧ S ⊆ A ∧ A ⊆ C ∧ (∀ M, Critical C M → M ∈ A) ∧ RealizableIn A r := by
  classical
  obtain ⟨U,hU,geo⟩ := compactModel he h
  choose p hp using fun a : S => (hU a.val).mp (sub a.property)
  rw [Nat.card_eq_fintype_card] at size
  obtain ⟨L,hl⟩ := interpolate (r := r) size p
  let E := EuclideanSpace ℝ (Fin r)
  let K := closedBall (0 : E) 1
  let V := fun i => K ∩ (L ⁻¹' U i)
  let A := {a : Finset (Fin n) | ∃ x, ∀ i, x ∈ V i ↔ i ∈ a}
  refine ⟨A,?_,?_,?_,?_,V,fun _ => Iff.rfl,fun i =>
    ⟨isClosed_closedBall.inter ((geo i).1.isClosed.preimage L.continuous_of_finiteDimensional),
     (convex_closedBall _ _).inter ((geo i).2.affine_preimage L)⟩⟩
  · let x : E := (2 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ 1
    have bad : x ∉ K := by
      simp [K,E,x,mem_closedBall,norm_smul]
    exact ⟨x,fun i => iff_of_false (fun h => bad h.1) (Finset.notMem_empty _)⟩
  · intro a ha
    obtain ⟨x,hx,hL⟩ := hl ⟨a,ha⟩
    have ok : x ∈ K := by simpa [K,mem_closedBall] using hx
    refine ⟨x,fun i => ?_⟩
    change (x ∈ K ∧ L x ∈ U i) ↔ _
    rw [and_iff_right ok,hL]
    exact hp ⟨a,ha⟩ i
  · rintro a ⟨x,hx⟩
    by_cases inside : x ∈ K
    · refine (hU a).mpr ⟨L x,fun i => ?_⟩
      exact (and_iff_right inside).symm.trans (hx i)
    · have eq : a = ∅ :=
        Finset.eq_empty_of_forall_notMem fun i hi => inside ((hx i).mpr hi).1
      rwa [eq]

  · intro M hm
    have seed : ∀ N, Critical C N → ∃ s ⊆ N, s ∉ C ∧ ∀ i ∈ N, i ∉ s →
        (∀ T, Maximal (· ∈ C) T → N.erase i ⊆ T → T = N) →
          (L '' K ∩ Region U (N.erase i)).Nonempty := by
      intro N hn
      obtain ⟨s,hs,miss,touch⟩ := ridges N hn
      refine ⟨s,hs,miss,?_⟩
      intro i hi ni priv
      obtain ⟨a,ha,ea⟩ := touch i hi ni priv
      obtain ⟨x,hx,hL⟩ := hl ⟨a,ha⟩
      exact ⟨p ⟨a,ha⟩,⟨x,by simpa [K,mem_closedBall] using hx,hL⟩,
        fun j hj => (hp ⟨a,ha⟩ j).mpr (ea hj)⟩
    have comp := (isCompact_closedBall (0 : E) 1).image L.continuous_of_finiteDimensional
    have cv := (convex_closedBall (0 : E) (1 : ℝ)).affine_image L
    obtain ⟨_,⟨x,hx,rfl⟩,xm⟩ := retainMaxima he U hU geo (L '' K) comp cv
      ⟨L 0,0,by simp [K],rfl⟩ seed M hm
    obtain ⟨w,hw⟩ := pattern U (L x)
    have mw : M ⊆ w := fun j hj => (hw j).mp (xm j hj)
    have eq := Finset.Subset.antisymm mw (hm.1.2 ((hU _).mpr ⟨_,hw⟩) mw)
    rw [eq]
    exact ⟨x,fun j => (and_iff_right hx).trans (hw j)⟩

/-- A word absent from the sample but with a forbidden subset must have
zero weight, since all of its cofaces survive in the sample. -/
theorem sampleCore (he : ∅ ∈ C) (h : RealizableIn C d)
    (sub : S ⊆ C) (hr : 1 ≤ r) (size : Nat.card S ≤ r+1)
    (zeros : ∀ a ∈ C, Needs a C → weight C a = 0 → a ∈ S)
    (ridges : ∀ M, Critical C M → ∃ s ⊆ M, s ∉ C ∧ ∀ i ∈ M, i ∉ s →
      (∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M) →
        ∃ a ∈ S, M.erase i ⊆ a) :
    ∃ A, ∅ ∈ A ∧ S ⊆ A ∧ A ⊆ C ∧ RealizableIn A r ∧
      ∀ a ∈ C, a ∉ A → ∀ b ⊆ a, b ∈ C := by
  obtain ⟨A,ae,sa,ac,retain,ar⟩ := sample he h sub hr size ridges
  refine ⟨A,ae,sa,ac,ar,?_⟩
  intro a ha lost s ss
  by_contra miss
  have eq : (Finset.univ.filter fun t : Finset (Fin n) => a ⊆ t ∧ ∃ b ∈ C, t ⊆ b) =
      (Finset.univ.filter fun t : Finset (Fin n) => a ⊆ t ∧ ∃ b ∈ A, t ⊆ b) := by
    ext t
    rw [mem_cofaces,mem_cofaces]
    constructor
    · rintro ⟨at',b,hb,tb⟩
      obtain ⟨M,bm,hm⟩ := (Set.toFinite C).exists_le_maximal hb
      have tm : t ⊆ M := tb.trans bm
      exact ⟨at',M,retain M ⟨hm,s,ss.trans (at'.trans tm),miss⟩,tm⟩
    · rintro ⟨at',b,hb,tb⟩
      exact ⟨at',b,ac hb,tb⟩
  apply lost
  apply sa
  apply zeros a ha ⟨s,ss,miss⟩
  unfold weight
  rw [eq]
  exact missing ae ar lost

/-- A general dimension bound using only a sample and the neurons
occurring in the remaining downward-closed part of the code. -/
theorem sampleBound {p : ℕ} (he : ∅ ∈ C) (nf : Finset.univ ∉ C) (h : RealizableIn C d)
    (sub : S ⊆ C) (hr : 1 ≤ r) (size : Nat.card S ≤ r+1)
    (zeros : ∀ a ∈ C, Needs a C → weight C a = 0 → a ∈ S)
    (ridges : ∀ M, Critical C M → ∃ s ⊆ M, s ∉ C ∧ ∀ i ∈ M, i ∉ s →
      (∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M) →
        ∃ a ∈ S, M.erase i ⊆ a)
    (e : Fin (p+1) ↪ Fin n)
    (supp : ∀ a ∈ C, a ∉ S → (∀ b ⊆ a, b ∈ C) →
      (∀ i ∈ a, i ∈ range e) ∧ ∃ j, e j ∉ a) :
    RealizableIn C (r+p) := by
  obtain ⟨A,ae,sa,ac,ar,free⟩ := sampleCore he h sub hr size zeros ridges
  -- Keep the chosen words in the restriction for the support test.
  exact addSupported ae nf ac ar free e (fun a ha na => supp a ha (fun sa' => na (sa sa')) (free a ha na))

end ClosedGrowth
end

section
/-! Uniform expansion preserves every singleton exclusion simultaneously. -/
open Set Metric Filter
open scoped Classical Topology
namespace ClosedGrowth
variable {n d : ℕ} {C B : Set (Word n)}

/-- All words with a common interior witness in a legal arrangement
can be restored simultaneously at a cost of one dimension. -/
theorem restoreInterior (he : ∅ ∈ C) (hd : 1 ≤ d)
    (V : Fin n → Set (Space d)) (geo : ∀ i, IsClosed (V i) ∧ Convex ℝ (V i))
    (legal : ∀ x w, (∀ i, x ∈ V i ↔ i ∈ w) → w ∈ C)
    (hosts : ∀ a ∈ C, ∃ x, ∀ i ∈ a, x ∈ interior (V i)) :
    RealizableIn C (d+1) := by
  classical
  let _ : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  let O (s : C) := ⋂ i, ⋂ (_ : i ∈ s.val), interior (V i)
  have op (s) : IsOpen (O s) := isOpen_iInter_of_finite fun _ =>
    isOpen_iInter_of_finite fun _ => isOpen_interior
  have avail (s : C) (T : Set (Space d)) (fin : T.Finite) : ∃ x, x ∈ O s ∧ x ∉ T := by
    obtain ⟨x,hx⟩ := hosts _ s.property
    exact (infinite_of_mem_nhds x ((op s).mem_nhds (mem_iInter₂.mpr hx))).exists_notMem_finite fin
  obtain ⟨p,inj,mem⟩ := selectDistinct (fun s x => x ∈ O s) avail
  let A := {w : Word n | ∃ x, ∀ i, x ∈ V i ↔ i ∈ w}
  have ac : A ⊆ C := by rintro w ⟨x,hx⟩; exact legal x w hx
  apply restoreLocal (B := A) he ac V (fun _ => Iff.rfl) geo p O op mem
    (fun s i hi => interior_subset (mem_iInter₂.mp (mem s) i hi)) _ (fun s t ne _ => inj.ne ne)
  intro s x hx w hw
  have sw : s.val ⊆ w := fun i hi => (hw i).mp (interior_subset (mem_iInter₂.mp hx i hi))
  rw [Finset.inter_eq_right.mpr sw]
  exact s.property

/-- A missing face stays absent under uniform expansion if some letter
in it has no witness supported inside that face. -/
theorem unionExpansion (he : ∅ ∈ B) (sub : B ⊆ C) (h : RealizableIn B d)
    (hd : 1 ≤ d) (holes : ∀ a ∈ C, ∀ t ⊆ a, t ∉ C →
      ∃ i ∈ t, ∀ b ∈ B, i ∈ b → ¬ b ⊆ t)
    (cofinal : ∀ a ∈ C, ∃ b ∈ B, a ⊆ b) : RealizableIn C (d+1) := by
  classical
  obtain ⟨U,hu,geo⟩ := compactModel he h
  have faces : ∀ x, ∃ a ∈ B, ∀ i, x ∈ U i → i ∈ a := by
    intro x
    obtain ⟨a,ha⟩ := pattern U x
    exact ⟨a,(hu a).mpr ⟨x,ha⟩,fun i => (ha i).mp⟩
  obtain ⟨W,_,_,_,wide,_,nerve⟩ := enlargeFaces U faces geo ∅ finite_empty Finset.univ
  have small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, cthickening δ (U i) ⊆ W i := by
    apply eventually_all.mpr
    intro i
    obtain ⟨r,rp,rs⟩ := (geo i).1.exists_cthickening_subset_open
      isOpen_interior (wide i (Finset.mem_univ _))
    exact (eventually_lt_nhds rp |>.filter_mono nhdsWithin_le_nhds).mono fun δ hδ =>
      (cthickening_mono (le_of_lt hδ) _).trans (rs.trans interior_subset)
  obtain ⟨δ,tiny,pos⟩ := (small.and self_mem_nhdsWithin).exists
  change 0 < δ at pos
  let V := fun i => cthickening δ (U i)
  apply restoreInterior (sub he) hd V (fun i => ⟨isClosed_cthickening,(geo i).2.cthickening δ⟩)
  · intro x w hw
    obtain ⟨a,ha,xa⟩ := nerve x
    have wa : w ⊆ a := fun i hi => xa i (tiny i ((hw i).mpr hi))
    by_contra no
    obtain ⟨i,iw,lost⟩ := holes a (sub ha) w wa no
    have v := (hw i).mpr iw
    rw [show V i = ⋃ y ∈ U i, closedBall y δ from
      (geo i).1.cthickening_eq_biUnion_closedBall pos.le] at v
    obtain ⟨y,yi,yx⟩ := mem_iUnion₂.mp v
    obtain ⟨b,hb⟩ := pattern U y
    apply lost b ((hu b).mpr ⟨y,hb⟩) ((hb i).mp yi)
    exact fun j hj => (hw j).mp (closedBall_subset_cthickening ((hb j).mpr hj) δ yx)
  · intro a ha
    obtain ⟨b,hb,ab⟩ := cofinal a ha
    obtain ⟨x,hx⟩ := (hu b).mp hb
    exact ⟨x,fun i hi => thickening_subset_interior_cthickening δ _
      (self_subset_thickening pos _ ((hx i).mpr (ab hi)))⟩

theorem singletonExpansion (he : ∅ ∈ B) (sub : B ⊆ C) (h : RealizableIn B d)
    (hd : 1 ≤ d) (holes : ∀ a ∈ C, ∀ t ⊆ a, t ∉ C → ∃ i, t = {i})
    (cofinal : ∀ a ∈ C, ∃ b ∈ B, a ⊆ b) : RealizableIn C (d+1) := by
  apply unionExpansion he sub h hd _ cofinal
  intro a ha t ta miss
  obtain ⟨i,rfl⟩ := holes a ha t ta miss
  refine ⟨i,Finset.mem_singleton_self _,fun b hb ib le => ?_⟩
  exact miss ((Finset.Subset.antisymm le (Finset.singleton_subset_iff.mpr ib)) ▸ sub hb)

end ClosedGrowth
end

section
/-! Preserve forbidden patterns by enlarging fields in stages. -/
open Set Metric
open scoped Classical
namespace ClosedGrowth
variable {n d : ℕ} {C B : Set (Word n)}

def Shield (C : Set (Word n)) (J t : Word n) :=
  ∀ b ∈ C, t \ J ⊆ b → ∃ j ∈ J, j ∉ t ∧ j ∈ b

def Covered (U : Fin n → Set (Space d)) (t : Word n) :=
  ∀ x, (∀ i ∈ t, x ∈ U i) → ∃ j ∉ t, x ∈ interior (U j)

/-- One stage can preserve any finite collection of interior covers. -/
theorem widen (U : Fin n → Set (Space d))
    (geo : ∀ i, IsCompact (U i) ∧ Convex ℝ (U i)) (J : Word n) :
    ∃ V : Fin n → Set (Space d), (∀ i, IsCompact (V i) ∧ Convex ℝ (V i)) ∧
      (∀ i, U i ⊆ V i) ∧ (∀ i ∉ J, V i = U i) ∧
      (∀ i ∈ J, U i ⊆ interior (V i)) ∧ ∀ t, Covered U t → Covered V t := by
  induction J using Finset.induction_on with
  | empty => exact ⟨U,geo,fun _ => Subset.rfl,fun _ _ => rfl,by simp,fun _ => id⟩
  | @insert i J hi ih =>
    obtain ⟨V,gv,uv,eq,op,keep⟩ := ih
    let O : Set (Space d) := ⋂ t : {t // Covered V t},
      ((⋃ j, ⋃ (_ : j ∈ t.val.erase i), (V j)ᶜ) ∪
        (⋃ j, ⋃ (_ : j ∉ t.val), interior (V j)))
    have oo : IsOpen O := isOpen_iInter_of_finite fun t =>
      (isOpen_iUnion fun j => isOpen_iUnion fun _ => (gv j).1.isClosed.isOpen_compl).union
        (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior)
    have vo : V i ⊆ O := by
      intro x xi
      refine mem_iInter.mpr fun t => ?_
      by_cases h : ∀ j ∈ t.val, x ∈ V j
      · obtain ⟨j,hj,xj⟩ := t.property x h
        exact Or.inr (mem_iUnion₂.mpr ⟨j,hj,xj⟩)
      push Not at h
      obtain ⟨j,hj,xj⟩ := h
      exact Or.inl (mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨fun e => xj (e.symm ▸ xi),hj⟩,xj⟩)
    obtain ⟨δ,pos,sub⟩ := (gv i).1.exists_cthickening_subset_open oo vo
    let W := fun j => if j = i then cthickening δ (V i) else V j
    have vw (j) : V j ⊆ W j := by
      by_cases h : j = i
      · subst j
        simpa [W] using (self_subset_cthickening (δ := δ) (V i))
      · simp [W,h]
    refine ⟨W,?_,fun j => (uv j).trans (vw j),?_,?_,?_⟩
    · intro j
      by_cases h : j = i
      · simp only [W,if_pos h]
        exact ⟨(gv i).1.cthickening,(gv i).2.cthickening δ⟩
      · simpa [W,h] using gv j
    · intro j hj
      simp only [Finset.mem_insert,not_or] at hj
      simp [W,hj.1,eq j hj.2]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · simp only [W,ite_true]
        exact (uv _).trans ((self_subset_thickening pos _).trans
          (thickening_subset_interior_cthickening _ _))
      · exact (op j h).trans (interior_mono (vw j))
    · intro t ht x xw
      suffices h : ∃ j ∉ t, x ∈ interior (V j) by
        obtain ⟨j,hj,xj⟩ := h
        exact ⟨j,hj,interior_mono (vw j) xj⟩
      by_cases it : i ∈ t
      · have xi : x ∈ cthickening δ (V i) := by simpa [W] using xw i it
        rcases mem_iInter.mp (sub xi) ⟨t,keep t ht⟩ with miss | done
        · obtain ⟨j,hj,xj⟩ := mem_iUnion₂.mp miss
          obtain ⟨ne,jt⟩ := Finset.mem_erase.mp hj
          exact (xj (by simpa [W,ne] using xw j jt)).elim
        obtain ⟨j,hj,xj⟩ := mem_iUnion₂.mp done
        exact ⟨j,hj,xj⟩
      apply keep t ht x
      intro j hj
      have ne : j ≠ i := fun e => it (e ▸ hj)
      simpa [W,ne] using xw j hj

/-- A sequence of nested sets of already enlarged letters. At each
stage, every old witness covering the remaining part of t supplies
an interior letter outside t. Earlier guarantees persist. -/
theorem flagModel (U : Fin n → Set (Space d)) (hu : Codes B U)
    (geo : ∀ i, IsCompact (U i) ∧ Convex ℝ (U i))
    (J : ℕ → Word n) (mono : Monotone J) (k : ℕ) :
    ∃ V : Fin n → Set (Space d), (∀ i, IsCompact (V i) ∧ Convex ℝ (V i)) ∧
      (∀ i, U i ⊆ V i) ∧ (∀ i ∉ J k, V i = U i) ∧
      ∀ t, (∃ l ≤ k, Shield B (J l) t) → Covered V t := by
  induction k with
  | zero =>
    obtain ⟨V,gv,uv,eq,op,_⟩ := widen U geo (J 0)
    refine ⟨V,gv,uv,eq,?_⟩
    rintro t ⟨l,hl,sh⟩ x hx
    obtain rfl : l = 0 := by omega
    obtain ⟨b,hb⟩ := pattern U x
    obtain ⟨j,hj,jt,jb⟩ := sh b ((hu b).mpr ⟨x,hb⟩) (by
      intro i hi
      obtain ⟨it,ij⟩ := Finset.mem_sdiff.mp hi
      exact (hb i).mp (by rw [← eq i ij]; exact hx i it))
    exact ⟨j,jt,op j hj ((hb j).mpr jb)⟩
  | succ k ih =>
    obtain ⟨V,gv,uv,eq,haveOld⟩ := ih
    obtain ⟨W,gw,vw,fixW,op,keep⟩ := widen V gv (J (k+1))
    have fixed (i) (hi : i ∉ J (k+1)) : W i = U i :=
      (fixW i hi).trans (eq i (fun h => hi (mono (Nat.le_succ k) h)))
    refine ⟨W,gw,fun i => (uv i).trans (vw i),fixed,?_⟩
    rintro t ⟨l,hl,sh⟩
    rcases hl.eq_or_lt with rfl | lt
    · intro x hx
      obtain ⟨b,hb⟩ := pattern U x
      obtain ⟨j,hj,jt,jb⟩ := sh b ((hu b).mpr ⟨x,hb⟩) (by
        intro i hi
        obtain ⟨it,ij⟩ := Finset.mem_sdiff.mp hi
        exact (hb i).mp (by rw [← fixed i ij]; exact hx i it))
      exact ⟨j,jt,op j hj (uv j ((hb j).mpr jb))⟩
    exact keep t (haveOld t ⟨l,by omega,sh⟩)

theorem flagExpansion (he : ∅ ∈ B) (sub : B ⊆ C) (h : RealizableIn B d)
    (hd : 1 ≤ d) (J : ℕ → Word n) (mono : Monotone J) (k : ℕ)
    (avoid : ∀ t, t ∉ C → ∃ l ≤ k, Shield B (J l) t)
    (cofinal : ∀ a ∈ C, ∃ b ∈ B, a ⊆ b) : RealizableIn C (d+1) := by
  obtain ⟨U,hu,geo⟩ := compactModel he h
  obtain ⟨V,gv,uv,_,old⟩ := flagModel U hu geo J mono k
  obtain ⟨W,gw,_,_,op,keep⟩ := widen V gv Finset.univ
  apply restoreInterior (sub he) hd W (fun i => ⟨(gw i).1.isClosed,(gw i).2⟩)
  · intro x w hw
    by_contra no
    obtain ⟨j,hj,xj⟩ := keep w (old w (avoid w no)) x (fun i hi => (hw i).mpr hi)
    exact hj ((hw j).mp (interior_subset xj))
  · intro a ha
    obtain ⟨b,hb,ab⟩ := cofinal a ha
    obtain ⟨x,hx⟩ := (hu b).mp hb
    exact ⟨x,fun i hi => op i (Finset.mem_univ _) (uv i ((hx i).mpr (ab hi)))⟩

end ClosedGrowth
end

section
open scoped Classical
namespace ClosedGrowth
variable {n d : ℕ} {C : Set (Word n)}

def Tagged (C : Set (Word n)) (M : Word n) : Prop :=
  ∃ i ∈ M, (∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M) ∧
    ∃ N, Maximal (· ∈ C) N ∧ i ∉ N

/-- Sample only those maxima with a private ridge whose deleted letter
is omitted by another maximum. The equality case of set pairs is excluded. -/
theorem taggedSample (hn : 4 ≤ n) (he : ∅ ∈ C) (h : RealizableIn C d)
    (active : ∀ M, Maximal (· ∈ C) M → Tagged C M ∨ ∃ s ⊆ M, s ∉ C ∧
      ∀ i ∈ M, i ∉ s → ∃ N, Maximal (· ∈ C) N ∧ i ∉ N) :
    ∃ k, 1 ≤ k ∧ k+1 < (n-1).choose ((n-1)/2) ∧
      ∃ A, ∅ ∈ A ∧ A ⊆ C ∧ RealizableIn A k ∧ ∀ a ∈ C, ∃ b ∈ A, a ⊆ b := by
  classical
  let w := (n-1).choose ((n-1)/2)
  have big : 3 ≤ w := by
    have a := Nat.choose_le_middle 1 (n-1)
    rw [Nat.choose_one_right] at a
    exact le_trans (by omega) a
  let S := {M | Maximal (· ∈ C) M ∧ Tagged C M}
  have size : Nat.card S < w := by
    rw [Nat.card_eq_fintype_card,← (Set.toFinite S).card_toFinset]
    have count := tagGap (Set.toFinite S).toFinset C
      (fun _ hm => ((Set.toFinite S).mem_toFinset.mp hm).1)
      (fun _ hm => ((Set.toFinite S).mem_toFinset.mp hm).2)
    rw [Fintype.card_fin] at count
    exact count
  obtain ⟨A,ae,sa,ac,kept,ar⟩ := sample (S := S) (r := w-2) he h
    (fun _ hm => hm.1.1) (by omega) (by omega) (by
      intro M hm
      rcases active M hm.1 with tag | ⟨s,sm,miss,omits⟩
      · obtain ⟨s,sm,miss⟩ := hm.2
        exact ⟨s,sm,miss,fun i _ _ _ => ⟨M,⟨hm.1,tag⟩,Finset.erase_subset _ _⟩⟩
      exact ⟨s,sm,miss,fun i hi ni priv =>
        ⟨M,⟨hm.1,i,hi,priv,omits i hi ni⟩,Finset.erase_subset _ _⟩⟩)
  refine ⟨w-2,by omega,show w-2+1 < w by omega,A,ae,ac,ar,?_⟩
  intro a ha
  obtain ⟨M,am,hm⟩ := (Set.toFinite C).exists_le_maximal ha
  rcases active M hm with tag | ⟨s,sm,no,_⟩
  · exact ⟨M,sa ⟨hm,tag⟩,am⟩
  exact ⟨M,kept M ⟨hm,s,sm,no⟩,am⟩

theorem unionBound (hn : 4 ≤ n) (he : ∅ ∈ C) (h : RealizableIn C d)
    (holes : ∀ a ∈ C, ∀ t ⊆ a, t ∉ C →
      ∃ i ∈ t, ∀ b ∈ C, i ∈ b → ¬ b ⊆ t)
    (active : ∀ M, Maximal (· ∈ C) M → Tagged C M ∨ ∃ s ⊆ M, s ∉ C ∧
      ∀ i ∈ M, i ∉ s → ∃ N, Maximal (· ∈ C) N ∧ i ∉ N) :
    ∃ k < (n-1).choose ((n-1)/2), RealizableIn C k := by
  obtain ⟨k,hk,lt,A,ae,ac,ar,cof⟩ := taggedSample hn he h active
  refine ⟨k+1,lt,unionExpansion ae ac ar hk ?_ cof⟩
  intro a ha t ta no
  obtain ⟨i,hi,kill⟩ := holes a ha t ta no
  exact ⟨i,hi,fun b hb => kill b (ac hb)⟩

theorem flagBound (hn : 4 ≤ n) (he : ∅ ∈ C) (h : RealizableIn C d)
    (J : ℕ → Word n) (mono : Monotone J) (m : ℕ)
    (avoid : ∀ t, t ∉ C → ∃ l ≤ m, Shield C (J l) t)
    (active : ∀ M, Maximal (· ∈ C) M → Tagged C M ∨ ∃ s ⊆ M, s ∉ C ∧
      ∀ i ∈ M, i ∉ s → ∃ N, Maximal (· ∈ C) N ∧ i ∉ N) :
    ∃ k < (n-1).choose ((n-1)/2), RealizableIn C k := by
  obtain ⟨k,hk,lt,A,ae,ac,ar,cof⟩ := taggedSample hn he h active
  refine ⟨k+1,lt,flagExpansion ae ac ar hk J mono m ?_ cof⟩
  intro t no
  obtain ⟨l,le,sh⟩ := avoid t no
  exact ⟨l,le,fun b hb => sh b (ac hb)⟩

/-- Every untagged maximum touches a missing singleton, and one missing singleton
is itself an intersection of maxima. -/
theorem singletonBound (hn : 4 ≤ n) (he : ∅ ∈ C) (h : RealizableIn C d)
    (holes : ∀ a ∈ C, ∀ t ⊆ a, t ∉ C → ∃ i, t = {i})
    (touch : ∀ M, Maximal (· ∈ C) M → Tagged C M ∨ ∃ j ∈ M, ({j} : Word n) ∉ C)
    (j : Fin n) (missing : ({j} : Word n) ∉ C)
    (avoid : ∀ i ≠ j, ∃ N, Maximal (· ∈ C) N ∧ i ∉ N) :
    ∃ k < (n-1).choose ((n-1)/2), RealizableIn C k := by
  apply unionBound hn he h
  · intro a ha t ta no
    obtain ⟨i,rfl⟩ := holes a ha t ta no
    refine ⟨i,Finset.mem_singleton_self _,fun b hb ib le => ?_⟩
    exact no ((Finset.Subset.antisymm le (Finset.singleton_subset_iff.mpr ib)) ▸ hb)
  · intro M hm
    by_cases jm : j ∈ M
    · exact Or.inr ⟨{j},Finset.singleton_subset_iff.mpr jm,missing,
        fun i _ ni => avoid i (fun e => ni (Finset.mem_singleton.mpr e))⟩
    rcases touch M hm with tag | ⟨k,km,no⟩
    · exact Or.inl tag
    exact Or.inr ⟨{k},Finset.singleton_subset_iff.mpr km,no,
      fun i hi _ => avoid i (fun e => jm (e ▸ hi))⟩

end ClosedGrowth
end
end

section
open OMA.S_neural_code_max_closed_dimension_grows

section
/-! Codes with a thick model. -/
open Set Metric Filter
open scoped Classical Topology
namespace ClosedGrowth
variable {n d r : ℕ} {C A : Set (Word n)}

/-- Every pattern of the fields is a codeword. -/
def Legal (C : Set (Word n)) (V : Fin n → Set (Space d)) : Prop :=
  ∀ x w, (∀ i, x ∈ V i ↔ i ∈ w) → w ∈ C

def Inner (V : Fin n → Set (Space d)) (a : Word n) : Set (Space d) :=
  ⋂ i, ⋂ (_ : i ∈ a), interior (V i)

lemma mem_inner {V : Fin n → Set (Space d)} {a : Word n} {x} :
    x ∈ Inner V a ↔ ∀ i ∈ a, x ∈ interior (V i) := mem_iInter₂

lemma inner_open (V : Fin n → Set (Space d)) (a : Word n) : IsOpen (Inner V a) :=
  isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => isOpen_interior

lemma inner_convex (V : Fin n → Set (Space d)) (geo : ∀ i, Convex ℝ (V i)) (a : Word n) :
    Convex ℝ (Inner V a) :=
  convex_iInter fun i => convex_iInter fun _ => (geo i).interior

lemma inner_region (V : Fin n → Set (Space d)) (a : Word n) : Inner V a ⊆ Region V a :=
  fun _ hx i hi => interior_subset (mem_inner.mp hx i hi)

/-- A thick model in positive dimension with compact fields. -/
lemma compactThick (he : ∅ ∈ C) (V : Fin n → Set (Space d))
    (geo : ∀ i, IsClosed (V i) ∧ Convex ℝ (V i)) (legal : Legal C V)
    (hosts : ∀ a ∈ C, (Inner V a).Nonempty) :
    ∃ W : Fin n → Set (Space (d+1)), (∀ i, IsCompact (W i) ∧ Convex ℝ (W i)) ∧
      Legal C W ∧ (∀ a ∈ C, (Inner W a).Nonempty) ∧ ∃ x, ∀ i, x ∉ W i := by
  let e : Space (d+1) ≃ₗ[ℝ] (Space d × ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Space,Module.finrank_prod])
  let L : Space (d+1) →ₗ[ℝ] Space d := (LinearMap.fst ℝ _ _).comp e.toLinearMap
  have cont : Continuous L := L.continuous_of_finiteDimensional
  choose p hp using fun a : C => hosts a.val a.property
  let q (a : C) : Space (d+1) := e.symm (p a,0)
  have hq (a) : L (q a) = p a := by
    change (e (e.symm (p a,0))).1 = p a
    rw [e.apply_symm_apply]
  obtain ⟨R,hR⟩ := (finite_range fun a => ‖q a‖).bddAbove
  have small (a : C) : q a ∈ ball (0 : Space (d+1)) (|R|+1) := by
    rw [mem_ball_zero_iff]
    have := hR (mem_range_self a)
    have := le_abs_self R
    linarith
  let W := fun i => closedBall (0 : Space (d+1)) (|R|+1) ∩ L ⁻¹' V i
  refine ⟨W,fun i => ⟨(isCompact_closedBall _ _).inter_right ((geo i).1.preimage cont),
    (convex_closedBall _ _).inter ((geo i).2.linear_preimage L)⟩,?_,?_,?_⟩
  · intro x w hw
    by_cases hx : x ∈ closedBall (0 : Space (d+1)) (|R|+1)
    · exact legal (L x) w fun i => (and_iff_right hx).symm.trans (hw i)
    have : w = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => hx ((hw i).mpr hi).1
    rwa [this]
  · intro a ha
    refine ⟨q ⟨a,ha⟩,mem_inner.mpr fun i hi => ?_⟩
    rw [interior_inter]
    refine ⟨ball_subset_interior_closedBall (small _),
      preimage_interior_subset_interior_preimage cont ?_⟩
    change L (q ⟨a,ha⟩) ∈ interior (V i)
    rw [hq]
    exact mem_inner.mp (hp ⟨a,ha⟩) i hi
  · refine ⟨(|R|+2) • EuclideanSpace.single 0 1,fun i hi => ?_⟩
    have := mem_closedBall_zero_iff.mp hi.1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)] at this
    simp at this

/-- Witness restriction when the fields realize a subcode with the same maxima.
Adapted from leviathofnoesia's retainMaxima. -/
theorem retainSub (ae : ∅ ∈ A) (ac : A ⊆ C) (top : ∀ M, Maximal (· ∈ C) M → M ∈ A)
    (U : Fin n → Set (Space d)) (hu : Codes A U)
    (geo : ∀ i, IsCompact (U i) ∧ Convex ℝ (U i))
    (S : Set (Space d)) (sc : IsCompact S) (sv : Convex ℝ S) (sn : S.Nonempty)
    (seed : ∀ M, Critical C M → ∃ s ⊆ M, s ∉ C ∧ ∀ i ∈ M, i ∉ s →
      (∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M) →
        (S ∩ Region U (M.erase i)).Nonempty) :
    ∀ M, Critical C M → (S ∩ Region U M).Nonempty := by
  let I := {M // Critical C M}
  let F (M : I) := Region U M.val
  have nz (M : I) : M.val.Nonempty := by
    obtain ⟨s,sm,miss⟩ := M.property.2
    exact (Finset.nonempty_iff_ne_empty.mpr
      (show s ≠ ∅ from fun e => miss (e ▸ ac ae))).mono sm
  have cp (M : I) : IsCompact (F M) := by
    obtain ⟨i,hi⟩ := nz M
    refine (geo i).1.of_isClosed_subset ?_ (fun x hx => hx i hi)
    have eq : F M = ⋂ j ∈ M.val, U j := by ext; simp [F,Region]
    rw [eq]
    exact isClosed_iInter fun j => isClosed_iInter fun _ => (geo j).1.isClosed
  have live (M : I) : (F M).Nonempty := by
    obtain ⟨x,hx⟩ := (hu _).mp (top _ M.property.1)
    exact ⟨x,fun i hi => (hx i).mpr hi⟩
  have apart (M N : I) (ne : M ≠ N) : Disjoint (F M) (F N) := by
    apply disjoint_left.mpr
    intro x xm xn
    obtain ⟨w,hw⟩ := pattern U x
    have wc := ac ((hu w).mpr ⟨x,hw⟩)
    have mw : M.val ⊆ w := fun i hi => (hw i).mp (xm i hi)
    have nw : N.val ⊆ w := fun i hi => (hw i).mp (xn i hi)
    exact ne (Subtype.ext (Finset.Subset.antisymm
      (mw.trans (N.property.1.2 wc nw)) (nw.trans (M.property.1.2 wc mw))))
  intro Q hQ
  by_contra bad
  obtain ⟨K,sk,kc,kv,M,miss,others⟩ := lastMiss F cp live apart S sc sv sn
    ⟨⟨Q,hQ⟩,disjoint_left.mpr fun x xs xa => bad ⟨x,xs,xa⟩⟩
  obtain ⟨s,sm,absent,need⟩ := seed M.val M.property
  let V := fun i => K ∩ U i
  let B := {a : Finset (Fin n) | ∃ x, ∀ i, x ∈ V i ↔ i ∈ a}
  have real : RealizableIn B d :=
    ⟨V,fun _ => Iff.rfl,fun i => ⟨kc.isClosed.inter (geo i).1.isClosed,kv.inter (geo i).2⟩⟩
  have be : ∅ ∈ B := by
    obtain ⟨x,hx⟩ := (hu _).mp ae
    exact ⟨x,fun i => ⟨fun hi => (hx i).mp hi.2,fun hi => (Finset.notMem_empty i hi).elim⟩⟩
  have sub : B ⊆ A := by
    rintro a ⟨x,hx⟩
    by_cases h : x ∈ K
    · exact (hu a).mpr ⟨x,fun i => ⟨fun hi => (hx i).mp ⟨h,hi⟩,
        fun hi => ((hx i).mpr hi).2⟩⟩
    · have e : a = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => h ((hx i).mpr hi).1
      rwa [e]
  have hit {t} (st : s ⊆ t) {x} (kx : x ∈ K) (xt : x ∈ Region U t) :
      t ∈ (Finset.univ.filter fun a : Finset (Fin n) => s ⊆ a ∧ ∃ b ∈ B, a ⊆ b) := by
    obtain ⟨w,hw⟩ := pattern V x
    exact mem_cofaces.mpr ⟨st,w,⟨x,hw⟩,fun i hi => (hw i).mp ⟨kx,xt i hi⟩⟩
  have recover := keep be sub (show RealizableIn A d from
    ⟨U,hu,fun i => ⟨(geo i).1.isClosed,(geo i).2⟩⟩) real (fun h => absent (ac h))
      (k := M.val.card)
  have uniform : ∀ t ∈ (Finset.univ.filter fun t : Finset (Fin n) =>
      s ⊆ t ∧ ∃ a ∈ A, t ⊆ a), t ∉ (Finset.univ.filter fun t : Finset (Fin n) =>
      s ⊆ t ∧ ∃ a ∈ B, t ⊆ a) → (-1 : ℤ)^t.card = (-1 : ℤ)^M.val.card := by
    intro t ht lost
    obtain ⟨st,a,aa,ta⟩ := mem_cofaces.mp ht
    have only (N) (hn : Maximal (· ∈ C) N) (tn : t ⊆ N) : N = M.val := by
      let j : I := ⟨N,hn,s,st.trans tn,absent⟩
      by_contra ne
      obtain ⟨x,kx,xj⟩ := others j (fun e => ne (congrArg Subtype.val e))
      exact lost (hit st kx (fun i hi => xj i (tn hi)))
    obtain ⟨N,an,hn⟩ := (Set.toFinite C).exists_le_maximal (ac aa)
    have tm : t ⊆ M.val := (only N hn (ta.trans an)) ▸ (ta.trans an)
    have mt : M.val ⊆ t := by
      intro i hi
      by_contra it
      have te := Finset.subset_erase.mpr ⟨tm,it⟩
      obtain ⟨x,xs,xe⟩ := need i hi (fun h => it (st h))
        (fun L hl el => only L hl (te.trans el))
      exact lost (hit st (sk xs) (fun j hj => xe j (te hj)))
    rw [Finset.Subset.antisymm tm mt]
  obtain ⟨_,b,⟨x,hx⟩,mb⟩ := mem_cofaces.mp (recover uniform
    (mem_cofaces.mpr ⟨sm,M.val,top _ M.property.1,Finset.Subset.refl _⟩))
  obtain ⟨i,hi⟩ := nz M
  exact disjoint_left.mp miss ((hx i).mpr (mb hi)).1 (fun j hj => ((hx j).mpr (mb hj)).2)

/-- In a thick model the section meets the interior of every critical region.
Otherwise separate the two and move the section a little further away. -/
theorem retainInner (ce : ∅ ∈ C) (V : Fin n → Set (Space d))
    (geo : ∀ i, IsCompact (V i) ∧ Convex ℝ (V i)) (legal : Legal C V)
    (hosts : ∀ a ∈ C, (Inner V a).Nonempty) (out : ∃ x, ∀ i, x ∉ V i)
    (S : Set (Space d)) (sc : IsCompact S) (sv : Convex ℝ S) (sn : S.Nonempty)
    (seed : ∀ M, Critical C M → ∃ s ⊆ M, s ∉ C ∧ ∀ i ∈ M, i ∉ s →
      (∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M) →
        (S ∩ Inner V (M.erase i)).Nonempty) :
    ∀ M, Critical C M → (S ∩ Inner V M).Nonempty := by
  intro M hM
  by_contra bad
  have dis : Disjoint (Inner V M) S := disjoint_left.mpr fun x h hs => bad ⟨x,hs,h⟩
  obtain ⟨f,u,lo,hi⟩ := geometric_hahn_banach_open
    (inner_convex V (fun i => (geo i).2) M) (inner_open V M) sv dis
  obtain ⟨o,ho⟩ := hosts M hM.1.1
  obtain ⟨z,hz⟩ := sn
  let v := z - o
  have fv : 0 < f v := by
    have := lo o ho
    have := hi z hz
    change 0 < f (z - o)
    rw [map_sub]
    linarith
  have low (x) (hx : x ∈ Region V M) : f x ≤ u := by
    by_contra! gt
    have fo := lo o ho
    have den : 0 < f x - f o := by linarith
    let t := (f x - u) / (f x - f o)
    have tp : 0 < t := div_pos (by linarith) den
    have t1 : t ≤ 1 := (div_le_one den).mpr (by linarith)
    have mem : x + t • (o - x) ∈ Inner V M := mem_inner.mpr fun i hi' =>
      (geo i).2.add_smul_sub_mem_interior (hx i hi') (mem_inner.mp ho i hi') ⟨tp,t1⟩
    have := lo _ mem
    rw [map_add,map_smul,map_sub,smul_eq_mul] at this
    have calc' : t * (f x - f o) = f x - u := div_mul_cancel₀ _ den.ne'
    nlinarith
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ N : Word n, ∀ i : Fin n,
      (S ∩ Inner V (N.erase i)).Nonempty →
        (((fun x => x + t • v) '' S) ∩ Inner V (N.erase i)).Nonempty := by
    refine eventually_all.mpr fun N => eventually_all.mpr fun i => ?_
    by_cases h : (S ∩ Inner V (N.erase i)).Nonempty
    · obtain ⟨x,xs,xi⟩ := h
      have cont : Continuous fun t : ℝ => x + t • v := by fun_prop
      have mem : (fun t : ℝ => x + t • v) 0 ∈ Inner V (N.erase i) := by simpa using xi
      filter_upwards [cont.continuousAt.eventually_mem
        ((inner_open V (N.erase i)).mem_nhds mem)] with t ht _
      exact ⟨_,⟨x,xs,rfl⟩,ht⟩
    · exact Eventually.of_forall fun _ h' => (h h').elim
  obtain ⟨t,ht,pos⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  change 0 < t at pos
  let A := {w : Word n | ∃ x, ∀ i, x ∈ V i ↔ i ∈ w}
  have ac : A ⊆ C := by rintro w ⟨x,hx⟩; exact legal x w hx
  have ae : ∅ ∈ A := by
    obtain ⟨x,hx⟩ := out
    exact ⟨x,fun i => iff_of_false (hx i) (Finset.notMem_empty _)⟩
  have top (N) (hn : Maximal (· ∈ C) N) : N ∈ A := by
    obtain ⟨x,hx⟩ := hosts N hn.1
    obtain ⟨w,hw⟩ := pattern V x
    have sub : N ⊆ w := fun i hi => (hw i).mp (inner_region V N hx i hi)
    have : N = w := Finset.Subset.antisymm sub (hn.2 (legal x w hw) sub)
    rw [this]
    exact ⟨x,hw⟩
  have move : Continuous fun x : Space d => x + t • v := by fun_prop
  have conv : Convex ℝ ((fun x => x + t • v) '' S) := by
    have := sv.translate (t • v)
    simpa only [add_comm] using this
  obtain ⟨_,⟨x,xs,rfl⟩,xm⟩ := retainSub ae ac top V (fun _ => Iff.rfl) geo _
    (sc.image move) conv ⟨_,z,hz,rfl⟩ (fun N hN => by
      obtain ⟨s,sn',miss,need⟩ := seed N hN
      refine ⟨s,sn',miss,fun i iN is priv => ?_⟩
      obtain ⟨y,ys,yi⟩ := ht N i (need i iN is priv)
      exact ⟨y,ys,inner_region V _ yi⟩) M hM
  have := low _ xm
  have := hi x xs
  rw [map_add,map_smul,smul_eq_mul] at *
  have := mul_pos pos fv
  linarith

/-- The section through chosen maxima. Its critical maxima keep interior witnesses. -/
theorem thickSection (ce : ∅ ∈ C) (V : Fin n → Set (Space d))
    (geo : ∀ i, IsCompact (V i) ∧ Convex ℝ (V i)) (legal : Legal C V)
    (hosts : ∀ a ∈ C, (Inner V a).Nonempty) (out : ∃ x, ∀ i, x ∉ V i)
    (S : Set (Word n)) (sub : S ⊆ C) (hr : 1 ≤ r) (size : Nat.card S ≤ r+1)
    (active : ∀ M, Critical C M → M ∈ S ∨ ∃ s ⊆ M, s ∉ C ∧ ∀ i ∈ M, i ∉ s →
      ¬ ∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M) :
    ∃ W : Fin n → Set (Space r), (∀ i, IsCompact (W i) ∧ Convex ℝ (W i)) ∧
      Legal C W ∧ (∃ x, ∀ i, x ∉ W i) ∧
      ∀ M, (Critical C M ∨ M ∈ S) → (Inner W M).Nonempty := by
  choose p hp using fun a : S => hosts a.val (sub a.property)
  rw [Nat.card_eq_fintype_card] at size
  obtain ⟨L,hl⟩ := interpolate (r := r) size p
  have cont : Continuous L := L.continuous_of_finiteDimensional
  let K := closedBall (0 : Space r) 1
  let W := fun i => K ∩ L ⁻¹' V i
  have hit (M) (h : Critical C M ∨ M ∈ S) : (L '' K ∩ Inner V M).Nonempty := by
    have samp (N) (hN : N ∈ S) : (L '' K ∩ Inner V N).Nonempty := by
      obtain ⟨x,hx,hL⟩ := hl ⟨N,hN⟩
      exact ⟨L x,⟨x,by simpa [K,mem_closedBall] using hx,rfl⟩,hL ▸ hp ⟨N,hN⟩⟩
    rcases h with h | h
    · refine retainInner ce V geo legal hosts out (L '' K) ((isCompact_closedBall _ _).image cont)
        ((convex_closedBall _ _).affine_image L) ⟨L 0,0,by simp [K],rfl⟩ ?_ M h
      intro N hN
      rcases active N hN with hS | ⟨s,sN,miss,no⟩
      · obtain ⟨s,sN,miss⟩ := hN.2
        refine ⟨s,sN,miss,fun i _ _ _ => ?_⟩
        obtain ⟨x,xk,xi⟩ := samp N hS
        exact ⟨x,xk,mem_inner.mpr fun j hj => mem_inner.mp xi j (Finset.mem_of_mem_erase hj)⟩
      · exact ⟨s,sN,miss,fun i iN is priv => (no i iN is priv).elim⟩
    · exact samp M h
  refine ⟨W,fun i => ⟨(isCompact_closedBall _ _).inter_right ((geo i).1.isClosed.preimage cont),
    (convex_closedBall _ _).inter ((geo i).2.affine_preimage L)⟩,?_,?_,?_⟩
  · intro x w hw
    by_cases hx : x ∈ K
    · exact legal (L x) w fun i => (and_iff_right hx).symm.trans (hw i)
    have : w = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => hx ((hw i).mpr hi).1
    rwa [this]
  · refine ⟨(2 : ℝ) • EuclideanSpace.single ⟨0,by omega⟩ 1,fun i hi => ?_⟩
    have := mem_closedBall_zero_iff.mp hi.1
    rw [norm_smul] at this
    norm_num at this
  · intro M hM
    obtain ⟨_,⟨x,xk,rfl⟩,xi⟩ := hit M hM
    have op : IsOpen (L ⁻¹' Inner V M) := (inner_open V M).preimage cont
    have cl : x ∈ closure (ball (0 : Space r) 1) := by
      rw [closure_ball _ one_ne_zero]; exact xk
    obtain ⟨y,yi,yb⟩ := mem_closure_iff.mp cl _ op xi
    refine ⟨y,mem_inner.mpr fun i hi => ?_⟩
    rw [interior_inter]
    exact ⟨ball_subset_interior_closedBall yb,
      preimage_interior_subset_interior_preimage cont (mem_inner.mp yi i hi)⟩

/-- Restore words with an interior host, keeping the words already present. -/
theorem restoreMixed {D : Set (Word n)} (he : ∅ ∈ D) (hd : 1 ≤ d)
    (W : Fin n → Set (Space d)) (geo : ∀ i, IsClosed (W i) ∧ Convex ℝ (W i))
    (legal : Legal D W)
    (hosts : ∀ a ∈ D, (Inner W a).Nonempty ∨ ∃ x, ∀ i, x ∈ W i ↔ i ∈ a) :
    RealizableIn D (d+1) := by
  let _ : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  let B := {w : Word n | ∃ x, ∀ i, x ∈ W i ↔ i ∈ w}
  have bd : B ⊆ D := by rintro w ⟨x,hx⟩; exact legal x w hx
  let I := {s : D // s.val ∉ B}
  obtain ⟨u,inj,mem⟩ := selectDistinct (fun (s : I) x => x ∈ Inner W s.val.val) (by
    intro s T fin
    obtain ⟨x,hx⟩ := (hosts _ s.val.property).resolve_right s.property
    exact (infinite_of_mem_nhds x ((inner_open W _).mem_nhds hx)).exists_notMem_finite fin)
  choose e he' using fun b : B => b.property
  let p (s : D) : Space d := if h : s.val ∈ B then e ⟨s.val,h⟩ else u ⟨s,h⟩
  have pB (s : D) (h : s.val ∈ B) : ∀ i, p s ∈ W i ↔ i ∈ s.val := by
    simp only [p,dif_pos h]; exact he' ⟨s.val,h⟩
  have pN (s : D) (h : s.val ∉ B) : p s ∈ Inner W s.val := by
    simp only [p,dif_neg h]; exact mem ⟨s,h⟩
  let T (s : D) := {x | ∀ w : Word n, (∀ i, x ∈ W i ↔ i ∈ w) → w ∩ s.val ∈ D}
  refine restoreLocal (B := B) he bd W (fun _ => Iff.rfl) geo p (fun s => interior (T s))
    (fun _ => isOpen_interior) ?_ ?_ (fun s x hx => interior_subset hx) ?_
  · intro s
    by_cases h : s.val ∈ B
    · refine mem_interior.mpr ⟨⋂ i, ⋂ (_ : i ∉ s.val), (W i)ᶜ,?_,
        isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
          (geo i).1.isOpen_compl,
        mem_iInter₂.mpr fun i hi hx => hi ((pB s h i).mp hx)⟩
      intro x hx w hw
      have : w ⊆ s.val := fun i hi => Classical.byContradiction fun no =>
        mem_iInter₂.mp hx i no ((hw i).mpr hi)
      rw [Finset.inter_eq_left.mpr this]
      exact legal x w hw
    · refine mem_interior.mpr ⟨Inner W s.val,?_,inner_open W _,pN s h⟩
      intro x hx w hw
      have : s.val ⊆ w := fun i hi => (hw i).mp (inner_region W _ hx i hi)
      rw [Finset.inter_eq_right.mpr this]
      exact s.property
  · intro s i hi
    by_cases h : s.val ∈ B
    · exact (pB s h i).mpr hi
    · exact inner_region W _ (pN s h) i hi
  · intro s w ne same eq
    by_cases h : s.val ∈ B
    · have h' := same.mp h
      apply ne
      ext i
      rw [← pB s h i,eq,pB w h' i]
    · have h' : w.val ∉ B := fun q => h (same.mpr q)
      simp only [p,dif_neg h,dif_neg h'] at eq
      exact ne (congrArg Subtype.val (inj eq))

lemma wide (m : ℕ) (hm : 5 ≤ m) : m+4 ≤ m.choose (m/2) := by
  apply le_trans _ (Nat.choose_le_middle 2 m)
  rw [Nat.choose_two_right]
  have le : 2 * (m+4) ≤ m * (m-1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show 5+k-1 = 4+k by omega]
    nlinarith
  omega

end ClosedGrowth
end
end

section
open OMA.S_neural_code_max_closed_dimension_grows
section
/-! Exposed vertices. Source: PythonProgrammer77 and Qwert-ly, pull requests 400182 and 401068. -/
open Set Metric Filter Module
open scoped RealInnerProductSpace Topology
namespace ClosedGrowth
variable {n d r : ℕ}
lemma freshPoint (hr : 2 ≤ r) {W : Set (EuclideanSpace ℝ (Fin r))} (ho : IsOpen W)
    (v : (EuclideanSpace ℝ (Fin r))) (hv : ‖v‖ = 1) (hw : v ∈ W) (s : Set (EuclideanSpace ℝ (Fin r))) (hs : s.Finite) :
    ∃ x : (EuclideanSpace ℝ (Fin r)), (‖x‖ = 1 ∧ x ∈ W) ∧ x ∉ s := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp ho v hw
  have hd : 0 < dist (-v) v := by
    apply dist_pos.mpr
    intro h
    have he : ⟪-v, v⟫ = ⟪v, v⟫ := by rw [h]
    rw [inner_neg_left, real_inner_self_eq_norm_sq, hv] at he
    norm_num at he
  obtain ⟨t, ht, hts⟩ := (Set.Ioo_infinite (lt_min hε hd)).exists_notMem_finite
    (hs.image fun x => dist x v)
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin r)) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    simpa using (show 1 < r by omega)
  have hconn := isPreconnected_sphere hrank (0 : (EuclideanSpace ℝ (Fin r))) 1
  obtain ⟨x, hx, he⟩ := hconn.intermediate_value
    (show v ∈ sphere (0 : (EuclideanSpace ℝ (Fin r))) 1 by simpa using hv)
    (show -v ∈ sphere (0 : (EuclideanSpace ℝ (Fin r))) 1 by simpa using hv)
    (f := fun x => dist x v) (continuous_id.dist continuous_const).continuousOn
    (show t ∈ Set.Icc (dist v v) (dist (-v) v) from
      ⟨by simpa using ht.1.le, (lt_min_iff.mp ht.2).2.le⟩)
  exact ⟨x, ⟨by simpa using hx, hsub (mem_ball.mpr (he.trans_lt (lt_min_iff.mp ht.2).1))⟩,
    fun h => hts ⟨x, h, he⟩⟩

/-- Split an exposed vertex into arbitrarily many nearby exposed vertices.
Each new outward normal strictly exposes the chosen old vertex and is
also a distinct unit vector. Use one common small displacement. -/
lemma splitVertices {I J : Type} [Finite I] [Finite J] (hr : 2 ≤ r)
    (p : I → EuclideanSpace ℝ (Fin r)) (b : J → I)
    (ex : ∀ i, ∃ f : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ, ∀ j, i ≠ j → f (p j) < f (p i))
    (W : I → Set (EuclideanSpace ℝ (Fin r))) (op : ∀ i, IsOpen (W i))
    (hp : ∀ i, p i ∈ W i) :
    ∃ (q : J → EuclideanSpace ℝ (Fin r)) (g : J → EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ),
      (∀ s t, s ≠ t → g s (q s) < g s (q t)) ∧ ∀ s, q s ∈ W (b s) := by
  classical
  let E := EuclideanSpace ℝ (Fin r)
  let D := fun i => ⋂ j, ⋂ (_ : i ≠ j), {u : E | ⟪u,p j⟫ < ⟪u,p i⟫}
  have dop (i) : IsOpen (D i) := isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)
  have unit (i) : ∃ u : E, ‖u‖ = 1 ∧ u ∈ D i := by
    obtain ⟨f,hf⟩ := ex i
    let v := (InnerProductSpace.toDual ℝ E).symm f
    have spec (x : E) : ⟪v,x⟫ = f x := InnerProductSpace.toDual_symm_apply
    by_cases zero : v = 0
    · let a : Fin r := ⟨0,by omega⟩
      refine ⟨EuclideanSpace.single a 1,by simp [E],mem_iInter₂.mpr fun j nej => ?_⟩
      have bad := hf j nej
      rw [← spec,← spec,zero,inner_zero_left,inner_zero_left] at bad
      exact (lt_irrefl _ bad).elim
    · refine ⟨NormedSpace.normalize v,NormedSpace.norm_normalize zero,mem_iInter₂.mpr fun j ne => ?_⟩
      change ⟪‖v‖⁻¹ • v,p j⟫ < ⟪‖v‖⁻¹ • v,p i⟫
      rw [real_inner_smul_left,real_inner_smul_left,spec,spec]
      exact mul_lt_mul_of_pos_left (hf j ne) (inv_pos.mpr (norm_pos_iff.mpr zero))
  have fresh (s : J) (A : Set E) (h : A.Finite) :
      ∃ u, (‖u‖ = 1 ∧ u ∈ D (b s)) ∧ u ∉ A := by
    obtain ⟨v,hv,hw⟩ := unit (b s)
    exact freshPoint hr (dop _) v hv hw A h
  obtain ⟨u,inj,hu⟩ := selectDistinct (fun s z => ‖z‖ = 1 ∧ z ∈ D (b s)) fresh
  let R := ⋂ s, {t : ℝ | p (b s) + t • u s ∈ W (b s)}
  have ro : IsOpen R := isOpen_iInter_of_finite fun s =>
    (op _).preimage (continuous_const.add (continuous_id.smul continuous_const))
  have mem : 0 ∈ R := mem_iInter.mpr fun s => by simp [hp]
  obtain ⟨a,ha,sub⟩ := Metric.isOpen_iff.mp ro 0 mem
  obtain ⟨t,ht,hta⟩ := exists_between ha
  have tr : t ∈ R := sub (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos ht] using hta)
  refine ⟨fun s => p (b s) + t • u s,fun s => -innerSL ℝ (u s),?_,fun s => mem_iInter.mp tr s⟩
  intro s w ne
  have cmp : ⟪u s,p (b w)⟫ ≤ ⟪u s,p (b s)⟫ := by
    by_cases e : b s = b w
    · rw [e]
    · exact le_of_lt (show ⟪u s,p (b w)⟫ < ⟪u s,p (b s)⟫ from mem_iInter₂.mp (hu s).2 _ e)
  have sq := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (inj.ne ne)))
  rw [norm_sub_sq_real,(hu s).1,(hu w).1] at sq
  change -⟪u s,p (b s) + t • u s⟫ < -⟪u s,p (b w) + t • u w⟫
  rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,(hu s).1]
  exact neg_lt_neg (add_lt_add_of_le_of_lt cmp (mul_lt_mul_of_pos_left (by linarith) ht))

end ClosedGrowth
end

section
/-! When every critical maximum is sampled, caps at the simplex vertices need no new axis. -/
open Set Metric Filter
open scoped Classical Topology
namespace ClosedGrowth
variable {n d r : ℕ} {C : Set (Word n)}

/-- An affine map with prescribed values at the vertices of a simplex. -/
lemma vertexMap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Fin (r+1) → E) :
    ∃ (F : Space r →ᵃ[ℝ] E) (v : Fin (r+1) → Space r), (∀ j, F (v j) = p j) ∧
      ∀ i, ∃ f : Space r →L[ℝ] ℝ, ∀ j, i ≠ j → f (v j) < f (v i) := by
  let b := p (Fin.last r)
  let L : Space r →L[ℝ] E :=
    ∑ i : Fin r, (EuclideanSpace.proj i).smulRight (p i.castSucc - b)
  let e : Fin r → Space r := fun i => EuclideanSpace.single i 1
  have hL (i : Fin r) : L (e i) = p i.castSucc - b := by
    unfold L
    rw [_root_.sum_apply]
    change (∑ j : Fin r, e i j • (p j.castSucc - b)) = _
    simp [e, ite_smul]
  let v : Fin (r+1) → Space r := Fin.lastCases 0 e
  have vl : v (Fin.last r) = 0 := by simp [v]
  have vc (i : Fin r) : v i.castSucc = e i := by simp [v]
  refine ⟨L.toLinearMap.toAffineMap + AffineMap.const ℝ (Space r) b,v,?_,?_⟩
  · intro j
    induction j using Fin.lastCases with
    | last =>
      rw [vl]
      change L 0 + b = _
      rw [map_zero,zero_add]
    | cast i =>
      rw [vc]
      change L (e i) + b = _
      rw [hL,sub_add_cancel]
  · intro i
    induction i using Fin.lastCases with
    | last =>
      let f : Space r →L[ℝ] ℝ := -∑ k : Fin r, EuclideanSpace.proj k
      refine ⟨f,fun j ne => ?_⟩
      induction j using Fin.lastCases with
      | last => exact (ne rfl).elim
      | cast j =>
        rw [vl,vc,map_zero]
        have : f (e j) = -1 := by
          change (-∑ k : Fin r, (EuclideanSpace.proj k : Space r →L[ℝ] ℝ)) (e j) = -1
          rw [_root_.neg_apply,_root_.sum_apply]
          change -(∑ k : Fin r, e j k) = -1
          simp [e]
        rw [this]
        norm_num
    | cast i =>
      refine ⟨EuclideanSpace.proj i,fun j ne => ?_⟩
      change v j i < v i.castSucc i
      induction j using Fin.lastCases with
      | last => rw [vl,vc]; simp [e]
      | cast j =>
        have ij : i ≠ j := fun h => ne (congrArg Fin.castSucc h)
        rw [vc,vc]
        simp [e,ij]

/-- Private caps for a chosen list of words. Other legal patterns may survive. -/
lemma patchSome (he : ∅ ∈ C) (hr : 1 ≤ r) {I : Set (Word n)} (ic : I ⊆ C)
    (q : I → Space r) (f : I → Space r →L[ℝ] ℝ)
    (sep : ∀ s t, s ≠ t → f s (q s) < f s (q t))
    (O : I → Set (Space r)) (op : ∀ s, IsOpen (O s)) (mem : ∀ s, q s ∈ O s)
    (V : Fin n → Set (Space r)) (vc : ∀ i, IsClosed (V i) ∧ Convex ℝ (V i))
    (inside : ∀ s : I, ∀ z ∈ O s, ∀ i ∈ s.val, z ∈ V i) (legal : Legal C V) :
    ∃ D : Set (Word n), ∅ ∈ D ∧ I ⊆ D ∧ D ⊆ C ∧ RealizableIn D r := by
  obtain ⟨H,hH,out,locality⟩ := polytopeCuts q f sep O op mem
  let K := convexHull ℝ (range q)
  have kc : IsCompact K := (finite_range q).isCompact_convexHull ℝ
  let U (i : Fin n) := (K ∩ V i) ∩ ⋂ s : I, ⋂ (_ : i ∉ s.val), H s
  have reg (i) : IsClosed (U i) ∧ Convex ℝ (U i) :=
    ⟨(kc.isClosed.inter (vc i).1).inter
        (isClosed_iInter fun s => isClosed_iInter fun _ => (hH s).1),
      ((convex_convexHull ℝ _).inter (vc i).2).inter
        (convex_iInter fun s => convex_iInter fun _ => (hH s).2)⟩
  have cap (z) (hz : z ∈ K) (s : I) (hs' : z ∉ H s) (i : Fin n) :
      z ∈ U i ↔ i ∈ s.val := by
    constructor
    · rintro ⟨_,cut⟩
      exact Classical.byContradiction fun bad => hs' (mem_iInter₂.mp cut s bad)
    · intro h
      obtain ⟨hw,ho⟩ := locality z hz s hs'
      exact ⟨⟨hz,inside s z hw i h⟩,mem_iInter₂.mpr fun w hw' =>
        ho w (fun e => hw' (e ▸ h))⟩
  refine ⟨{a | ∃ z, ∀ i, z ∈ U i ↔ i ∈ a},?_,?_,?_,U,fun _ => Iff.rfl,reg⟩
  · obtain ⟨R,hR⟩ := kc.isBounded.subset_closedBall (0 : Space r)
    refine ⟨(|R|+1) • EuclideanSpace.single ⟨0,by omega⟩ 1,fun i =>
      iff_of_false (fun h => ?_) (Finset.notMem_empty _)⟩
    have := mem_closedBall_zero_iff.mp (hR h.1.1)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)] at this
    simp at this
    linarith [le_abs_self R]
  · intro a ha
    exact ⟨q ⟨a,ha⟩,cap _ (subset_convexHull ℝ _ (mem_range_self _)) ⟨a,ha⟩ (out _)⟩
  · rintro a ⟨z,hz⟩
    by_cases hk : z ∈ K
    · by_cases h : ∀ s, z ∈ H s
      · exact legal z a (fun i => ⟨fun hi => (hz i).mp ⟨⟨hk,hi⟩,mem_iInter₂.mpr fun s _ => h s⟩,
          fun hi => ((hz i).mpr hi).1.2⟩)
      · obtain ⟨s,hs'⟩ := not_forall.mp h
        have eq : a = s.val := Finset.ext fun i => (hz i).symm.trans (cap _ hk s hs' i)
        exact eq.symm ▸ ic s.property
    · have eq : a = ∅ := Finset.eq_empty_of_forall_notMem fun i hi' =>
        hk ((hz i).mpr hi').1.1
      rwa [eq]

/-- Sampling every critical maximum saves the restoration axis. -/
theorem thickVertices (ce : ∅ ∈ C) (V : Fin n → Set (Space d))
    (geo : ∀ i, IsClosed (V i) ∧ Convex ℝ (V i)) (legal : Legal C V)
    (hosts : ∀ a ∈ C, (Inner V a).Nonempty)
    (S : Set (Word n)) (sub : S ⊆ C) (sn : S.Nonempty) (hr : 2 ≤ r)
    (size : Nat.card S ≤ r+1) :
    ∃ D : Set (Word n), ∅ ∈ D ∧ (∀ a ∈ C, (∃ M ∈ S, a ⊆ M) → a ∈ D) ∧ D ⊆ C ∧
      RealizableIn D r := by
  choose p hp using fun a : S => hosts a.val (sub a.property)
  rw [Nat.card_eq_fintype_card] at size
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Fin (r+1)) by simpa using size)
  obtain ⟨L,v,hv,ex⟩ := vertexMap (r := r) (Function.extend g p fun _ => 0)
  have cont : Continuous L := L.continuous_of_finiteDimensional
  have at' (M : S) : L (v (g M)) = p M := by rw [hv,g.injective.extend_apply]
  let I := {a | a ∈ C ∧ ∃ M ∈ S, a ⊆ M}
  choose b hb using fun a : I => a.property.2
  let W := fun i => L ⁻¹' V i
  obtain ⟨q,f,sep,mem⟩ := splitVertices (I := S) (J := I) hr (fun M => v (g M))
    (fun a => ⟨b a,(hb a).1⟩) (fun M => by
      obtain ⟨f,hf⟩ := ex (g M)
      exact ⟨f,fun N ne => hf _ (g.injective.ne ne)⟩)
    (fun M => L ⁻¹' Inner V M.val) (fun M => (inner_open V _).preimage cont)
    (fun M => by change L (v (g M)) ∈ Inner V M.val; rw [at']; exact hp M)
  obtain ⟨D,de,id',dc,real⟩ := patchSome (I := I) ce (by omega) (fun _ h => h.1) q f sep
    (fun a => L ⁻¹' Inner V (b a)) (fun a => (inner_open V _).preimage cont) mem W
    (fun i => ⟨(geo i).1.preimage cont,(geo i).2.affine_preimage L⟩)
    (fun a z hz i hi => inner_region V _ hz i ((hb a).2 hi))
    (fun x w hw => legal (L x) w hw)
  exact ⟨D,de,fun a ha h => id' ⟨ha,h⟩,dc,real⟩

end ClosedGrowth
end
end

section
open OMA.S_neural_code_max_closed_dimension_grows

section
/-! Partial thickening. Only the letters of G grow. A word below a critical maximum M
can be cut out near a witness of M when every pattern between G ∩ M and M meets it legally. -/
open Set Metric Filter
open scoped Classical Topology
namespace ClosedGrowth
variable {n d r : ℕ} {C A : Set (Word n)}

theorem partialThick (ac : A ⊆ C) (U : Fin n → Set (Space d)) (hu : Codes A U)
    (geo : ∀ i, IsCompact (U i) ∧ Convex ℝ (U i)) (G : Word n)
    (test : ∀ H, H ∉ C → (∃ a ∈ C, H ⊆ a) → (∀ x ∈ C, H \ G ⊆ x → ¬ x ⊆ H) ∨
      ∃ i ∈ H, i ∈ G ∧ ∀ x ∈ C, i ∈ x → ∃ j ∈ x, j ∈ G ∧ j ∉ H)
    (P : Set (Space d)) (fin : P.Finite) :
    ∃ V : Fin n → Set (Space d), (∀ i, IsClosed (V i) ∧ Convex ℝ (V i)) ∧
      (∀ i, U i ⊆ V i) ∧ (∀ i ∈ G, U i ⊆ interior (V i)) ∧
      (∀ x ∈ P, ∀ i, x ∈ V i → x ∈ U i) ∧ Legal C V := by
  have faces : ∀ x, ∃ a ∈ A, ∀ i, x ∈ U i → i ∈ a := by
    intro x
    obtain ⟨a,ha⟩ := pattern U x
    exact ⟨a,(hu a).mpr ⟨x,ha⟩,fun i => (ha i).mp⟩
  obtain ⟨W,_,_,_,big,fixed,nerve⟩ := enlargeFaces U faces geo P fin Finset.univ
  have small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, cthickening δ (U i) ⊆ W i := by
    apply eventually_all.mpr
    intro i
    obtain ⟨r,rp,rs⟩ := (geo i).1.exists_cthickening_subset_open
      isOpen_interior (big i (Finset.mem_univ _))
    exact (eventually_lt_nhds rp |>.filter_mono nhdsWithin_le_nhds).mono fun δ hδ =>
      (cthickening_mono (le_of_lt hδ) _).trans (rs.trans interior_subset)
  obtain ⟨δ,tiny,pos⟩ := (small.and self_mem_nhdsWithin).exists
  change 0 < δ at pos
  let V := fun i => if i ∈ G then cthickening δ (U i) else U i
  have vin (i) (hi : i ∈ G) : V i = cthickening δ (U i) := if_pos hi
  have vout (i) (hi : i ∉ G) : V i = U i := if_neg hi
  have up (i) : U i ⊆ V i := by
    by_cases h : i ∈ G
    · rw [vin i h]; exact self_subset_cthickening _
    · rw [vout i h]
  have vw (i) : V i ⊆ W i := by
    by_cases h : i ∈ G
    · rw [vin i h]; exact tiny i
    · exact (vout i h).subset.trans ((self_subset_cthickening _).trans (tiny i))
  refine ⟨V,?_,up,?_,fun x hx i hi => fixed x hx i (vw i hi),?_⟩
  · intro i
    by_cases h : i ∈ G
    · rw [vin i h]; exact ⟨isClosed_cthickening,(geo i).2.cthickening δ⟩
    · rw [vout i h]; exact ⟨(geo i).1.isClosed,(geo i).2⟩
  · intro i hi
    rw [vin i hi]
    exact (self_subset_thickening pos _).trans (thickening_subset_interior_cthickening _ _)
  · intro x w hw
    obtain ⟨a,ha,xa⟩ := nerve x
    have wa : w ⊆ a := fun i hi => xa i (vw i ((hw i).mpr hi))
    by_contra no
    rcases test w no ⟨a,ac ha,wa⟩ with h | ⟨i,iw,iG,meet⟩
    · obtain ⟨b,hb⟩ := pattern U x
      refine h b (ac ((hu b).mpr ⟨x,hb⟩)) ?_ fun i hi => (hw i).mp (up i ((hb i).mpr hi))
      intro i hi
      obtain ⟨iw,iG⟩ := Finset.mem_sdiff.mp hi
      exact (hb i).mp (by rw [← vout i iG]; exact (hw i).mpr iw)
    · have v := (hw i).mpr iw
      rw [vin i iG,(geo i).1.cthickening_eq_biUnion_closedBall pos.le] at v
      obtain ⟨y,yi,yx⟩ := mem_iUnion₂.mp v
      obtain ⟨b,hb⟩ := pattern U y
      obtain ⟨j,jb,jG,jw⟩ := meet b (ac ((hu b).mpr ⟨y,hb⟩)) ((hb i).mp yi)
      apply jw
      apply (hw j).mp
      rw [vin j jG]
      exact closedBall_subset_cthickening ((hb j).mpr jb) δ yx

/-- Restore safe words near witnesses of maxima, two axes in all. -/
theorem restoreSafe {D : Set (Word n)} (he : ∅ ∈ D)
    (V : Fin n → Set (Space d)) (geo : ∀ i, IsClosed (V i) ∧ Convex ℝ (V i))
    (legal : Legal D V)
    (hosts : ∀ a ∈ D, (∃ x, ∀ i, x ∈ V i ↔ i ∈ a) ∨
      ∃ z, (∀ i ∈ a, z ∈ V i) ∧ ∃ O, IsOpen O ∧ z ∈ O ∧
        ∀ x ∈ O, ∀ w : Word n, (∀ i, x ∈ V i ↔ i ∈ w) → w ∩ a ∈ D) :
    RealizableIn D (d+1+1) := by
  let e : Space (d+1) ≃ₗ[ℝ] (Space d × ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Space,Module.finrank_prod])
  let L : Space (d+1) →ₗ[ℝ] Space d := (LinearMap.fst ℝ _ _).comp e.toLinearMap
  have cont : Continuous L := L.continuous_of_finiteDimensional
  let W := fun i => L ⁻¹' V i
  let B := {w : Word n | ∃ x, ∀ i, x ∈ W i ↔ i ∈ w}
  have bd : B ⊆ D := by rintro w ⟨x,hx⟩; exact legal (L x) w hx
  have hl (x : Space d) (t : ℝ) : L (e.symm (x,t)) = x := by
    change (e (e.symm (x,t))).1 = x
    rw [e.apply_symm_apply]
  have local' (s : D) : ∃ z, (∀ i ∈ s.val, z ∈ V i) ∧ (s.val ∈ B → ∀ i, z ∈ V i ↔ i ∈ s.val) ∧
      ∃ O, IsOpen O ∧ z ∈ O ∧
        ∀ x ∈ O, ∀ w : Word n, (∀ i, x ∈ V i ↔ i ∈ w) → w ∩ s.val ∈ D := by
    by_cases h : ∃ x, ∀ i, x ∈ V i ↔ i ∈ s.val
    · obtain ⟨z,hz⟩ := h
      refine ⟨z,fun i hi => (hz i).mpr hi,fun _ => hz,⋂ i, ⋂ (_ : i ∉ s.val), (V i)ᶜ,
        isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
          (geo i).1.isOpen_compl,
        mem_iInter₂.mpr fun i hi hx => hi ((hz i).mp hx),?_⟩
      intro x hx w hw
      have : w ⊆ s.val := fun i hi => Classical.byContradiction fun no =>
        mem_iInter₂.mp hx i no ((hw i).mpr hi)
      rw [Finset.inter_eq_left.mpr this]
      exact legal x w hw
    · obtain ⟨z,hz,O,op,zO,ok⟩ := (hosts _ s.property).resolve_left h
      refine ⟨z,hz,fun hB => ?_,O,op,zO,ok⟩
      obtain ⟨x,hx⟩ := hB
      exact (h ⟨L x,hx⟩).elim
  choose z inside exact' O op zO ok using local'
  let num : D → ℝ := fun s => ((Fintype.equivFin D s).val : ℝ)
  have inj : Function.Injective num := fun s t h =>
    (Fintype.equivFin D).injective (Fin.ext (Nat.cast_injective (R := ℝ) h))
  let p (s : D) : Space (d+1) := e.symm (z s,num s)
  refine restoreLocal (B := B) he bd W (fun _ => Iff.rfl)
    (fun i => ⟨(geo i).1.preimage cont,(geo i).2.linear_preimage L⟩) p
    (fun s => L ⁻¹' O s) (fun s => (op s).preimage cont) ?_ ?_ ?_ ?_
  · intro s
    change L (p s) ∈ O s
    rw [hl]
    exact zO s
  · intro s i hi
    change L (p s) ∈ V i
    rw [hl]
    exact inside s i hi
  · exact fun s x hx w hw => ok s (L x) hx w hw
  · intro s t ne _ eq
    have := congrArg (fun x => (e x).2) eq
    simp only [p,e.apply_symm_apply] at this
    exact ne (inj this)

end ClosedGrowth
end
end

section
/-! Combinatorial interface. -/
namespace FacetCount

abbrev Face (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (Face n)
abbrev Chain (n : ℕ) := Face n → ZMod 2

variable {n : ℕ}

/-- Augmented, unoriented deletion column. In particular a singleton hits ∅. -/
def column (X : Face n) : Chain n := fun Y =>
  if Y ⊆ X ∧ Y.card + 1 = X.card then 1 else 0

/-- Rows are all faces of the full simplex. Columns are indexed by the given family. -/
def boundaryMatrix (D : Family n) : Matrix (Face n) (↥D) (ZMod 2) :=
  Matrix.of fun Y X => column X.val Y

noncomputable def boundaryRank (D : Family n) : ℕ := (boundaryMatrix D).rank

/-- Use one ambient chain space for all grades. -/
def boundary (c : Chain n) (r : Face n) : ZMod 2 :=
  ∑ i ∈ Finset.univ.filter (· ∉ r), c (insert i r)

def Supported (D : Family n) (c : Chain n) : Prop := ∀ X, c X ≠ 0 → X ∈ D

def Acyclic (D : Family n) : Prop :=
  ∀ c : Chain n, Supported D c → (∀ r, boundary c r = 0) →
    ∃ b : Chain n, Supported D b ∧ ∀ r, boundary b r = c r

def link (facets : Family n) (s : Face n) : Family n :=
  (facets.filter fun M => s ⊆ M).biUnion fun M => (M \ s).powerset

def Private (facets : Family n) (M : Face n) (i : Fin n) : Prop :=
  i ∈ M ∧ ∀ N ∈ facets, M.erase i ⊆ N → N = M

/-- A single tag per active facet suffices. Unclassified facets are allowed. -/
structure Hypotheses (facets active free : Family n) (s : Face n) : Prop where
  antichain : ∀ M ∈ facets, ∀ N ∈ facets, M ⊆ N → M = N
  active_sub : active ⊆ facets
  free_sub : free ⊆ facets
  separate : Disjoint active free
  nonempty : s.Nonempty
  host : ∃ M ∈ facets, s ⊆ M
  omit_letter : ∀ i : Fin n, i ∉ s → ∃ M ∈ facets, s ⊆ M ∧ i ∉ M
  no_free : ∀ M ∈ free, ¬ s ⊆ M
  tags : ∀ M ∈ active, ∃ i, Private facets M i ∧ (s ⊆ M → i ∉ s)
  exact_link : Acyclic (link facets s)

/-- Uniform subfaces, with duplicate columns removed. -/
def level (D : Family n) (j : ℕ) : Family n :=
  D.biUnion fun M => M.powersetCard j

def large (free : Family n) (k : ℕ) : Family n :=
  free.filter fun M => k ≤ M.card

def smallCompl (free : Family n) (k : ℕ) : Family n :=
  (free.filter fun M => M.card < k).image fun M => Finset.univ \ M

def splitWith (rank : Family n → ℕ) (free : Family n) (k : ℕ) : ℕ :=
  rank (level (large free k) k) + rank (level (smallCompl free k) (n - k + 1))

def pricesWith (rank : Family n → ℕ) (free : Family n) : Finset ℕ :=
  insert free.card (insert (n - 1) ((Finset.Icc 2 (n - 1)).image (splitWith rank free)))

def costWith (rank : Family n → ℕ) (free : Family n) : ℕ :=
  (pricesWith rank free).min' ⟨free.card, Finset.mem_insert_self _ _⟩

noncomputable def splitPrice (free : Family n) (k : ℕ) : ℕ :=
  splitWith boundaryRank free k

noncomputable def q (free : Family n) : ℕ := costWith boundaryRank free

def width (m : ℕ) : ℕ := m.choose (m / 2)

/-- The geometric attachment can dispatch on these three alternatives. -/
theorem q_cases (free : Family n) :
    q free = free.card ∨ q free = n - 1 ∨
      ∃ k : ℕ, 2 ≤ k ∧ k ≤ n - 1 ∧ q free = splitPrice free k := by
  have hq : q free ∈ pricesWith boundaryRank free := Finset.min'_mem _ ⟨free.card, Finset.mem_insert_self _ _⟩
  unfold pricesWith at hq
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_image] at hq
  rcases hq with h | h | ⟨k, hk, he⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨k, (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2, he.symm⟩)


end FacetCount
end

section
namespace FacetCount
open Module
variable {n : ℕ}

/-- The accepted boundary as a linear endomorphism. -/
def bdLin : Chain n →ₗ[ZMod 2] Chain n where
  toFun := boundary
  map_add' a b := by ext r; exact Finset.sum_add_distrib
  map_smul' a b := by
    ext r
    simp [boundary, Finset.mul_sum]

theorem boundary_sq (z : Chain n) (r : Face n) : boundary (boundary z) r = 0 := by
  unfold boundary
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun p _ => ⟨p.2,p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ _
    change z (insert j (insert i r)) + z (insert i (insert j r)) = 0
    rw [Finset.insert_comm]
    exact CharTwo.add_self_eq_zero _
  · rintro ⟨i,j⟩ h _ eq
    simp only [Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_insert,not_or] at h
    exact h.2.1 (congrArg Sigma.fst eq)
  · rintro ⟨i,j⟩ h
    simp only [Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_insert,not_or] at h ⊢
    exact ⟨h.2.2,fun e => h.2.1 e.symm,h.1⟩
  · rintro ⟨i,j⟩ _
    rfl

def atom (X : Face n) : Chain n := fun Y => if Y = X then 1 else 0

theorem boundary_atom (X : Face n) : boundary (atom X) = column X := by
  ext Y
  unfold boundary column atom
  by_cases h : Y ⊆ X ∧ Y.card + 1 = X.card
  · rw [if_pos h]
    obtain ⟨i, hi, rfl⟩ := Finset.exists_eq_insert_iff.mpr h
    rw [Finset.sum_eq_single_of_mem i (by simp [hi])]
    · simp
    · intro j hj hji
      apply if_neg
      intro eq
      have hjY : j ∉ Y := (Finset.mem_filter.mp hj).2
      have hj' : j ∈ insert i Y := eq ▸ Finset.mem_insert_self _ _
      exact hji ((Finset.mem_insert.mp hj').resolve_right hjY)
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    exact if_neg fun e => h (Finset.exists_eq_insert_iff.mp
      ⟨i, (Finset.mem_filter.mp hi).2, e⟩)

theorem boundary_column (X Y : Face n) : boundary (column X) Y = 0 := by
  rw [← boundary_atom, boundary_sq]

def colSpace (D : Family n) : Submodule (ZMod 2) (Chain n) :=
  Submodule.span (ZMod 2) (column '' (D : Set (Face n)))

theorem rank_colSpace (D : Family n) : boundaryRank D = finrank (ZMod 2) (colSpace D) := by
  rw [boundaryRank, Matrix.rank_eq_finrank_span_cols]
  have hh : Set.range (boundaryMatrix D).col = column '' (D : Set (Face n)) := by
    ext c
    constructor
    · rintro ⟨X,rfl⟩
      exact ⟨X.val,X.property,rfl⟩
    · rintro ⟨X,hX,rfl⟩
      exact ⟨⟨X,hX⟩,rfl⟩
  rw [hh]
  rfl

theorem column_mem {D : Family n} {X : Face n} (h : X ∈ D) : column X ∈ colSpace D :=
  Submodule.subset_span ⟨X,h,rfl⟩

theorem colSpace_mono {D E : Family n} (h : D ⊆ E) : colSpace D ≤ colSpace E :=
  Submodule.span_mono (Set.image_mono h)

theorem colSpace_cycle {D : Family n} {z : Chain n} (hz : z ∈ colSpace D) :
    boundary z = 0 := by
  have h : colSpace D ≤ LinearMap.ker bdLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨X,_,rfl⟩
    exact LinearMap.mem_ker.mpr (funext (boundary_column X))
  exact LinearMap.mem_ker.mp (h hz)

theorem boundary_mem {D : Family n} {z : Chain n} (hz : Supported D z) :
    boundary z ∈ colSpace D := by
  have he : z = ∑ X : Face n, z X • atom X := by
    ext Y
    simp [Finset.sum_apply,atom]
  change bdLin z ∈ colSpace D
  rw [he, map_sum]
  apply Submodule.sum_mem
  intro X _
  rw [map_smul]
  by_cases hx : z X = 0
  · simp [hx]
  · apply Submodule.smul_mem
    change boundary (atom X) ∈ _
    rw [boundary_atom]
    exact column_mem (hz X hx)

end FacetCount
end

section
namespace FacetCount
open Module Finset
open scoped Classical

variable {n : ℕ}
abbrev CS (n : ℕ) := Submodule (ZMod 2) (Chain n)

def Cycles (V : CS n) : Prop := ∀ z ∈ V, boundary z = 0

/-- A cycle is determined by coordinates avoiding one fixed letter. -/
theorem root_injective (o : Fin n) {z : Chain n} (h : boundary z = 0)
    (hz : ∀ X, o ∉ X → z X = 0) : z = 0 := by
  ext X
  by_cases ho : o ∈ X
  · have e := congrFun h (X.erase o)
    unfold boundary at e
    rw [sum_eq_single_of_mem o (by simp),insert_erase ho] at e
    · exact e
    · intro i _ hi
      exact hz _ (by simp [Ne.symm hi])
  · exact hz X ho

def Leading (o : Fin n) (z : Chain n) (X : Face n) : Prop :=
  o ∉ X ∧ z X ≠ 0 ∧ ∀ Y : Face n, o ∉ Y → z Y ≠ 0 → toColex Y ≤ toColex X

noncomputable def pivots (o : Fin n) (V : CS n) : Family n :=
  univ.filter fun X => ∃ z ∈ V, Leading o z X

theorem mem_pivots {o : Fin n} {V : CS n} {X : Face n} :
    X ∈ pivots o V ↔ ∃ z ∈ V, Leading o z X := by
  simp [pivots]

theorem pivots_mono (o : Fin n) {V W : CS n} (h : V ≤ W) :
    pivots o V ⊆ pivots o W := by
  intro X hX
  obtain ⟨z,hz,l⟩ := mem_pivots.mp hX
  exact mem_pivots.mpr ⟨z,h hz,l⟩

theorem exists_lead (o : Fin n) {z : Chain n} (h : boundary z = 0) (hn : z ≠ 0) :
    ∃ X, Leading o z X := by
  let D := univ.filter fun X => o ∉ X ∧ z X ≠ 0
  have ne : D.Nonempty := by
    by_contra hem
    apply hn
    apply root_injective o h
    intro X ho
    by_contra hz
    exact hem ⟨X,mem_filter.mpr ⟨mem_univ _,ho,hz⟩⟩
  obtain ⟨X,hX,hmax⟩ := exists_max_image D toColex ne
  obtain ⟨ho,hz⟩ := (mem_filter.mp hX).2
  exact ⟨X,ho,hz,fun Y hY hy => hmax Y (mem_filter.mpr ⟨mem_univ _,hY,hy⟩)⟩

/-- Eliminate the largest pivot by taking the kernel of its coordinate. -/
theorem pivot_step (o : Fin n) (V : CS n) {X : Face n} (hx : X ∈ pivots o V)
    (hmax : ∀ Y ∈ pivots o V, toColex Y ≤ toColex X) :
    ∃ W : CS n, W ≤ V ∧ pivots o W = (pivots o V).erase X ∧
      finrank (ZMod 2) V = finrank (ZMod 2) W + 1 := by
  let f : V →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj X).comp V.subtype
  let W := (LinearMap.ker f).map V.subtype
  have memW (z : Chain n) : z ∈ W ↔ z ∈ V ∧ z X = 0 := by
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v.property,LinearMap.mem_ker.mp hv⟩
    · rintro ⟨hv,he⟩
      exact ⟨⟨z,hv⟩,LinearMap.mem_ker.mpr he,rfl⟩
  have sub : W ≤ V := fun z hz => ((memW z).mp hz).1
  obtain ⟨u,hu,ho,hn,_⟩ := mem_pivots.mp hx
  refine ⟨W,sub,?_,?_⟩
  · ext Y
    rw [mem_erase]
    constructor
    · intro hy
      refine ⟨?_,pivots_mono o sub hy⟩
      rintro rfl
      obtain ⟨z,hz,_,hne,_⟩ := mem_pivots.mp hy
      exact hne ((memW z).mp hz).2
    · rintro ⟨hne,hy⟩
      obtain ⟨z,hz,lead⟩ := mem_pivots.mp hy
      refine mem_pivots.mpr ⟨z,(memW z).mpr ⟨hz,?_⟩,lead⟩
      by_contra hx'
      exact hne (toColex.injective (le_antisymm (hmax Y hy) (lead.2.2 X ho hx')))
  · have surj : Function.Surjective f := by
      intro a
      refine ⟨(a / u X) • (⟨u,hu⟩ : V), ?_⟩
      rw [map_smul]
      exact div_mul_cancel₀ a hn
    have e := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surj,finrank_top,Module.finrank_self] at e
    unfold W
    rw [Submodule.finrank_map_subtype_eq, ← e, add_comm]

theorem pivots_card (o : Fin n) (V : CS n) (hc : Cycles V) :
    (pivots o V).card = finrank (ZMod 2) V := by
  by_cases h : (pivots o V).Nonempty
  · obtain ⟨X,hx,hmax⟩ := exists_max_image _ toColex h
    obtain ⟨W,hsub,he,hr⟩ := pivot_step o V hx hmax
    have ih := pivots_card o W (fun z hz => hc z (hsub hz))
    rw [he,card_erase_of_mem hx] at ih
    have hp := card_pos.mpr h
    omega
  · have eb : V = ⊥ := by
      refine eq_bot_iff.mpr ?_
      intro z hz
      change z = 0
      by_contra hne
      obtain ⟨X,hl⟩ := exists_lead o (hc z hz) hne
      exact h ⟨X,mem_pivots.mpr ⟨z,hz,hl⟩⟩
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,eb,finrank_bot]
termination_by finrank (ZMod 2) V
decreasing_by omega

end FacetCount
end

section
namespace FacetCount
open Module Finset
variable {n : ℕ}

def supportedSpace (D : Family n) : CS n where
  carrier := {z | Supported D z}
  zero_mem' := by intro X h; exact False.elim (h rfl)
  add_mem' := by
    intro z w hz hw X h
    by_contra hx
    have ez : z X = 0 := Classical.byContradiction fun hn => hx (hz X hn)
    have ew : w X = 0 := Classical.byContradiction fun hn => hx (hw X hn)
    exact h (by simp [ez,ew])
  smul_mem' := by
    intro a z hz X h
    apply hz X
    intro e
    exact h (by simp [e])

def restrictD (D : Family n) : supportedSpace D →ₗ[ZMod 2] (↥D → ZMod 2) where
  toFun z X := z.val X.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem supported_dim (D : Family n) : finrank (ZMod 2) (supportedSpace D) = D.card := by
  have hb : Function.Bijective (restrictD D) := by
    constructor
    · intro z w h
      apply Subtype.ext
      ext X
      by_cases hx : X ∈ D
      · exact congrFun h ⟨X,hx⟩
      · have ez : z.val X = 0 := Classical.byContradiction fun hn => hx (z.property X hn)
        have ew : w.val X = 0 := Classical.byContradiction fun hn => hx (w.property X hn)
        exact ez.trans ew.symm
    · intro c
      let z : Chain n := fun X => if h : X ∈ D then c ⟨X,h⟩ else 0
      have hz : Supported D z := by
        intro X hx
        by_contra hn
        exact hx (by simp [z,hn])
      refine ⟨⟨z,hz⟩,?_⟩
      ext X
      change z X.val = _
      simp [z,X.property]
  rw [(LinearEquiv.ofBijective _ hb).finrank_eq,finrank_fintype_fun_eq_card,Fintype.card_coe]

def bdD (D : Family n) := (bdLin (n := n)).comp (supportedSpace D).subtype

theorem bdD_range (D : Family n) : LinearMap.range (bdD D) = colSpace D := by
  apply le_antisymm
  · rintro _ ⟨z,rfl⟩
    exact boundary_mem z.property
  · apply Submodule.span_le.mpr
    rintro _ ⟨X,hX,rfl⟩
    have h : Supported D (atom X) := by
      intro Y hy
      by_cases he : Y = X
      · exact he.symm ▸ hX
      · exact False.elim (hy (by simp [atom,he]))
    exact ⟨⟨atom X,h⟩,boundary_atom X⟩

def cycleSpace (D : Family n) : CS n :=
  (LinearMap.ker (bdD D)).map (supportedSpace D).subtype

theorem mem_cycleSpace {D : Family n} {z : Chain n} :
    z ∈ cycleSpace D ↔ Supported D z ∧ boundary z = 0 := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v.property,LinearMap.mem_ker.mp hv⟩
  · rintro ⟨hs,hc⟩
    exact ⟨⟨z,hs⟩,LinearMap.mem_ker.mpr hc,rfl⟩

theorem rank_nullity (D : Family n) :
    boundaryRank D + finrank (ZMod 2) (cycleSpace D) = D.card := by
  have h := (bdD D).finrank_range_add_finrank_ker
  rw [bdD_range, supported_dim] at h
  rw [rank_colSpace, cycleSpace, Submodule.finrank_map_subtype_eq,h]

def cutAt (i : Fin n) (z : Chain n) : Chain n :=
  fun X => if i ∈ X then 0 else z (insert i X)

theorem cutAt_boundary (i : Fin n) {z : Chain n} (hz : boundary z = 0) :
    cutAt i z = boundary (fun X => if i ∈ X then z X else 0) := by
  ext X
  unfold cutAt boundary
  by_cases hi : i ∈ X
  · simp only [hi,mem_insert,or_true,ite_true]
    exact (congrFun hz X).symm
  · rw [if_neg hi,sum_eq_single_of_mem i (by simp [hi])]
    · simp
    · intro j _ hj
      simp [hi,Ne.symm hj]

theorem cutAt_mem {D : Family n} {z : Chain n} (hs : Supported D z)
    (hc : boundary z = 0) (i : Fin n) : cutAt i z ∈ colSpace D := by
  rw [cutAt_boundary i hc]
  apply boundary_mem
  intro X hx
  apply hs X
  intro e
  exact hx (by simp [e])

theorem leading_cutAt {o i : Fin n} {z : Chain n} {X : Face n}
    (hl : Leading o z X) (hi : i ∈ X) : Leading o (cutAt i z) (X.erase i) := by
  obtain ⟨ho,hn,hm⟩ := hl
  refine ⟨fun h => ho (mem_of_mem_erase h),by simp [cutAt, insert_erase hi, hn],?_⟩
  intro Y hY hy
  have hiy : i ∉ Y := fun h => hy (by simp [cutAt,h])
  have hne : o ≠ i := fun e => ho (e.symm ▸ hi)
  have h := hm (insert i Y) (by simp [hne,hY]) (by simpa [cutAt,hiy] using hy)
  have e := (Finset.Colex.toColex_sdiff_le_toColex_sdiff
    (singleton_subset_iff.mpr (mem_insert_self i Y)) (singleton_subset_iff.mpr hi)).mpr h
  simpa [sdiff_singleton_eq_erase,hiy] using e

theorem pivot_shadow (o : Fin n) {V : CS n} {D : Family n}
    (h : ∀ z ∈ V, Supported D z ∧ boundary z = 0) :
    shadow (pivots o V) ⊆ pivots o (colSpace D) := by
  intro Y hy
  obtain ⟨X,hX,i,hi,rfl⟩ := mem_shadow_iff.mp hy
  obtain ⟨z,hz,hl⟩ := mem_pivots.mp hX
  exact mem_pivots.mpr ⟨_,cutAt_mem (h z hz).1 (h z hz).2 i,leading_cutAt hl hi⟩

theorem nullity_shadow (o : Fin n) (D : Family n) :
    ∃ P : Family n, P ⊆ D ∧ (∀ X ∈ P, o ∉ X) ∧
      boundaryRank D + P.card = D.card ∧ (shadow P).card ≤ boundaryRank D := by
  refine ⟨pivots o (cycleSpace D),?_,?_,?_,?_⟩
  · intro X hx
    obtain ⟨z,hz,_,hne,_⟩ := mem_pivots.mp hx
    exact (mem_cycleSpace.mp hz).1 X hne
  · intro X hx
    obtain ⟨_,_,ho,_⟩ := mem_pivots.mp hx
    exact ho
  · rw [pivots_card o _ (fun _ hz => (mem_cycleSpace.mp hz).2),rank_nullity]
  · have h := card_le_card (pivot_shadow o (V := cycleSpace D) (D := D)
      fun _ hz => mem_cycleSpace.mp hz)
    rw [pivots_card o _ (fun _ hz => colSpace_cycle hz),← rank_colSpace] at h
    exact h

end FacetCount
end

section
namespace FacetCount
open Module Finset
variable {n : ℕ}

def Uniform (D : Family n) (j : ℕ) : Prop := ∀ X ∈ D, X.card = j

theorem span_support {D : Family n} {z : Chain n} (hz : z ∈ colSpace D) :
    Supported (shadow D) z := by
  have le : colSpace D ≤ supportedSpace (shadow D) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨X,hX,rfl⟩
    intro Y hy
    by_cases h : Y ⊆ X ∧ Y.card + 1 = X.card
    · exact mem_shadow_iff_exists_mem_card_add_one.mpr ⟨X,hX,h.1,h.2.symm⟩
    · exact False.elim (hy (if_neg h))
  exact le hz

theorem uniform_shadow {D : Family n} {k : ℕ} (hu : Uniform D k) :
    Uniform (shadow D) (k - 1) := by
  intro X hx
  obtain ⟨Y,hy,_,he⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hx
  rw [hu Y hy] at he
  omega

theorem col_pivots (o : Fin n) (D : Family n) :
    (pivots o (colSpace D)).card = boundaryRank D := by
  rw [rank_colSpace]
  exact pivots_card o _ (fun _ h => colSpace_cycle h)

theorem col_shadow (o : Fin n) (D : Family n) :
    shadow (pivots o (colSpace D)) ⊆ pivots o (colSpace (shadow D)) :=
  pivot_shadow o fun _ h => ⟨span_support h,colSpace_cycle h⟩

theorem grade_bound (o : Fin n) {D : Family n} {k : ℕ} (hu : Uniform D k) :
    boundaryRank D ≤ (n - 1).choose (k - 1) := by
  have inc : pivots o (colSpace D) ⊆ (univ.erase o).powersetCard (k-1) := by
    intro X hx
    obtain ⟨z,hz,ho,hn,_⟩ := mem_pivots.mp hx
    exact mem_powersetCard.mpr ⟨fun i h => mem_erase.mpr
      ⟨fun e => ho (e ▸ h),mem_univ _⟩,uniform_shadow hu X (span_support hz X hn)⟩
  have h := card_le_card inc
  rw [col_pivots,card_powersetCard,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_fin] at h
  exact h

/-- Taking complementary coordinates converts the deletion relation to its transpose. -/
theorem column_dual (X Y : Face n) : column X Yᶜ = column Y Xᶜ := by
  have hs : Yᶜ ⊆ X ↔ Xᶜ ⊆ Y := by
    simpa using (compl_subset_compl (s := X) (t := Yᶜ)).symm
  have ha := card_le_univ X
  have hb := card_le_univ Y
  rw [Fintype.card_fin] at ha hb
  unfold column
  simp only [hs,card_compl,Fintype.card_fin]
  have he : n - Y.card + 1 = X.card ↔ n - X.card + 1 = Y.card := by omega
  simp only [he]

def testMap (D E : Family n) : colSpace D →ₗ[ZMod 2] (↥E → ZMod 2) where
  toFun z Y := z.val (Y.valᶜ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fullGrade (n k : ℕ) : Family n := univ.powersetCard k

theorem mem_fullGrade {X : Face n} {k : ℕ} : X ∈ fullGrade n k ↔ X.card = k := by
  simp [fullGrade]

theorem testMap_rank {k l : ℕ} (hs : k+l=n+1) {E : Family n} (he : Uniform E l) :
    boundaryRank E ≤ finrank (ZMod 2) (LinearMap.range (testMap (fullGrade n k) E)) := by
  rw [boundaryRank,Matrix.rank_eq_finrank_span_row]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨X,rfl⟩
  by_cases hx : Xᶜ.card = k
  · refine ⟨⟨column Xᶜ,column_mem (mem_fullGrade.mpr hx)⟩,?_⟩
    funext Y
    change column Xᶜ Y.valᶜ = column Y.val X
    rw [column_dual,compl_compl]
  · refine ⟨0,?_⟩
    funext Y
    change 0 = column Y.val X
    have hne : X.card + 1 ≠ Y.val.card := by
      rw [he _ Y.property]
      rw [card_compl,Fintype.card_fin] at hx
      omega
    simp [column,hne]

def Orth (D E : Family n) : Prop := ∀ X ∈ D, ∀ Y ∈ E, ¬ Yᶜ ⊆ X

theorem Orth.symm {D E : Family n} (h : Orth D E) : Orth E D := by
  intro Y hy X hx hs
  apply h X hx Y hy
  simpa using (compl_subset_compl.mpr hs)

theorem pair_bound (o : Fin n) {k l : ℕ} (hs : k+l=n+1)
    {D E : Family n} (hd : Uniform D k) (he : Uniform E l) (h : Orth D E) :
    boundaryRank D + boundaryRank E ≤ (n - 1).choose (k - 1) := by
  let A := fullGrade n k
  let f := testMap A E
  have sub : colSpace D ≤ (LinearMap.ker f).map (colSpace A).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨X,hx,rfl⟩
    refine ⟨⟨column X,column_mem (mem_fullGrade.mpr (hd X hx))⟩,?_,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext Y
    change column X Y.valᶜ = 0
    simp [column,h X hx Y.val Y.property]
  have hD := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq, ← rank_colSpace] at hD
  have hE : boundaryRank E ≤ finrank (ZMod 2) (LinearMap.range f) := testMap_rank hs he
  have sum := f.finrank_range_add_finrank_ker
  have top := grade_bound o (D := A) (k := k) (fun _ hx => mem_fullGrade.mp hx)
  rw [rank_colSpace] at top
  omega

end FacetCount
end

section
namespace FacetCount
open Module Finset
variable {n : ℕ}

theorem rank_mono {D E : Family n} (h : D ⊆ E) : boundaryRank D ≤ boundaryRank E := by
  rw [rank_colSpace,rank_colSpace]
  exact Submodule.finrank_mono (colSpace_mono h)

theorem rank_eq_span {D E : Family n} (h : D ⊆ E) (he : boundaryRank E ≤ boundaryRank D) :
    colSpace D = colSpace E := by
  rw [rank_colSpace,rank_colSpace] at he
  exact Submodule.eq_of_le_of_finrank_le (colSpace_mono h) he

theorem private_step {D : Family n} {X : Face n} {i : Fin n} (hi : i ∈ X)
    (hp : ∀ Y ∈ D, ¬ X.erase i ⊆ Y) :
    boundaryRank D < boundaryRank (insert X D) := by
  by_contra! h
  have hc : column X ∈ colSpace D := by
    rw [rank_eq_span (subset_insert X D) h]
    exact column_mem (mem_insert_self _ _)
  have hn : column X (X.erase i) ≠ 0 := by
    rw [column, if_pos ⟨erase_subset _ _,card_erase_add_one hi⟩]
    exact one_ne_zero
  obtain ⟨Y,hy,hs,_⟩ := mem_shadow_iff_exists_mem_card_add_one.mp
    (span_support hc _ hn)
  exact hp Y hy hs

/-- A row per new column unseen by any other column, including the old family. -/
theorem private_rank (D T : Family n)
    (ht : ∀ X ∈ T, ∃ i ∈ X, (∀ Y ∈ D, ¬ X.erase i ⊆ Y) ∧
      ∀ Y ∈ T, X.erase i ⊆ Y → Y = X) :
    boundaryRank D + T.card ≤ boundaryRank (D ∪ T) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert X T hx ih =>
    obtain ⟨i,hi,hD,hT⟩ := ht X (mem_insert_self _ _)
    have ih' := ih (by
      intro Y hy
      obtain ⟨j,hj,hd,ht'⟩ := ht Y (mem_insert_of_mem hy)
      exact ⟨j,hj,hd,fun Z hz => ht' Z (mem_insert_of_mem hz)⟩)
    have step : boundaryRank (D ∪ T) < boundaryRank (insert X (D ∪ T)) := by
      apply private_step hi
      intro Y hy hs
      rcases mem_union.mp hy with h | h
      · exact hD Y h hs
      · exact hx ((hT Y (mem_insert_of_mem h) hs) ▸ h)
    rw [card_insert_of_notMem hx,union_insert]
    omega

theorem uniform_level (D : Family n) (j : ℕ) : Uniform (level D j) j := by
  intro X hx
  obtain ⟨_,_,hm⟩ := mem_biUnion.mp hx
  exact (mem_powersetCard.mp hm).2

theorem mem_level {D : Family n} {j : ℕ} {X : Face n} :
    X ∈ level D j ↔ ∃ M ∈ D, X ⊆ M ∧ X.card = j := by
  simp [level,mem_powersetCard]

theorem level_mono {D E : Family n} (h : D ⊆ E) (j : ℕ) : level D j ⊆ level E j := by
  intro X hx
  obtain ⟨M,hm,hs,hc⟩ := mem_level.mp hx
  exact mem_level.mpr ⟨M,h hm,hs,hc⟩

theorem shadow_level (D : Family n) (j : ℕ) :
    shadow (level D (j+1)) ⊆ level D j := by
  intro X hx
  obtain ⟨Y,hy,hs,he⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hx
  obtain ⟨M,hm,hym,hc⟩ := mem_level.mp hy
  exact mem_level.mpr ⟨M,hm,hs.trans hym,by omega⟩

theorem uniform_union {D E : Family n} {k : ℕ} (h : Uniform D k) (g : Uniform E k) :
    Uniform (D ∪ E) k := by
  intro X hx
  exact (mem_union.mp hx).elim (h X) (g X)

theorem active_level_bound {P T : Family n} {j : ℕ}
    (ht : T ⊆ P) (hp : ∀ X ∈ T, ∃ i, Private P X i) :
    boundaryRank (shadow (level P (j+1))) + (T.filter fun M => M.card = j).card ≤
      boundaryRank (level P j) := by
  let U := T.filter fun M => M.card = j
  have sub : shadow (level P (j+1)) ∪ U ⊆ level P j := by
    intro X hx
    rcases mem_union.mp hx with h | h
    · exact shadow_level P j h
    · obtain ⟨hm,hc⟩ := mem_filter.mp h
      exact mem_level.mpr ⟨X,ht hm,Subset.rfl,hc⟩
  refine le_trans (private_rank _ U ?_) (rank_mono sub)
  intro X hx
  obtain ⟨hm,hc⟩ := mem_filter.mp hx
  obtain ⟨i,hi,priv⟩ := hp X hm
  refine ⟨i,hi,?_,fun Y hy => priv Y (ht (mem_filter.mp hy).1)⟩
  intro Y hy hs
  obtain ⟨Z,hz,hyz,_⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hy
  obtain ⟨M,hM,hzm,hcZ⟩ := mem_level.mp hz
  have eq := priv M hM ((hs.trans hyz).trans hzm)
  have hle := card_le_card hzm
  rw [eq] at hle
  omega

end FacetCount
end

section
namespace FacetCount
open Module Finset
variable {n : ℕ}

/-- Local LYM with the omitted root deducted from the number of extensions. -/
theorem incidence (o : Fin n) {D : Family n} {j : ℕ} (hu : Uniform D j)
    (ho : ∀ X ∈ D, o ∉ X) :
    D.card * j ≤ (shadow D).card * (n-j) := by
  refine card_mul_le_card_mul' (fun X Y : Face n => X ⊆ Y) (fun X hx => ?_) (fun X hx => ?_)
  · rw [← hu X hx, ← card_image_of_injOn X.erase_injOn]
    apply card_le_card
    intro Y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨erase_mem_shadow hx hi,erase_subset _ _⟩
  · obtain ⟨Z,hz,hxz,he⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hx
    have hoX : o ∉ X := fun h => ho Z hz (hxz h)
    have eq : (Xᶜ.erase o).card = n-j := by
      rw [card_erase_of_mem (mem_compl.mpr hoX),card_compl,Fintype.card_fin]
      rw [hu Z hz] at he
      omega
    rw [← eq]
    refine le_trans (card_le_card (t := (Xᶜ.erase o).image fun i => insert i X) ?_) card_image_le
    intro Y hy
    obtain ⟨hm,hs⟩ := mem_filter.mp hy
    obtain ⟨a,ha,rfl⟩ := exists_eq_insert_iff.mpr
      ⟨hs,by rw [hu Y hm, ← he, hu Z hz]⟩
    apply mem_image_of_mem
    refine mem_erase.mpr ⟨?_,mem_compl.mpr ha⟩
    rintro rfl
    exact ho _ hm (mem_insert_self _ _)

theorem pivots_uniform (o : Fin n) {D : Family n} {j : ℕ} (h : Uniform D j) :
    Uniform (pivots o (colSpace D)) (j-1) := by
  intro X hx
  obtain ⟨z,hz,_,hn,_⟩ := mem_pivots.mp hx
  exact uniform_shadow h X (span_support hz X hn)

theorem pivots_avoid (o : Fin n) (V : CS n) : ∀ X ∈ pivots o V, o ∉ X := by
  intro X hx
  obtain ⟨_,_,ho,_⟩ := mem_pivots.mp hx
  exact ho

theorem rank_descent (o : Fin n) {D : Family n} {j : ℕ} (h : Uniform D (j+1))
    (hpos : 0 < j) (hm : n ≤ 2*j) : boundaryRank D ≤ boundaryRank (shadow D) := by
  have u : Uniform (pivots o (colSpace D)) j := pivots_uniform o h
  have hinc := incidence o u (pivots_avoid o _)
  have hsize := card_le_card (col_shadow o D)
  rw [col_pivots] at hinc hsize
  exact Nat.le_of_mul_le_mul_right (hinc.trans (Nat.mul_le_mul hsize (by omega))) hpos

/-- Count all selected entries above a threshold by successive descent. -/
theorem descend (o : Fin n) {P T : Family n} (ht : T ⊆ P)
    (hp : ∀ X ∈ T, ∃ i, Private P X i) (j : ℕ) (hj : 0 < j) (hm : n ≤ 2*j) :
    (T.filter fun M => j ≤ M.card).card ≤ boundaryRank (level P j) := by
  by_cases h : n < j
  · have e : (T.filter fun M => j ≤ M.card) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro X hx
      have hl := (mem_filter.mp hx).2
      have hu := card_le_univ X
      rw [Fintype.card_fin] at hu
      omega
    simp [e]
  · have ih := descend o ht hp (j+1) (by omega) (by omega)
    have hs := ih.trans (rank_descent o (uniform_level P (j+1)) hj hm)
    have hh := active_level_bound (j := j) ht hp
    have split := card_filter_add_card_filter_not (s := T.filter fun M => j ≤ M.card)
      (fun M => j+1 ≤ M.card)
    have e₁ : ((T.filter fun M => j ≤ M.card).filter fun M => j+1 ≤ M.card) =
        T.filter fun M => j+1 ≤ M.card := by
      ext M
      simp only [mem_filter, and_assoc]
      apply and_congr_right; intro _
      omega
    have e₂ : ((T.filter fun M => j ≤ M.card).filter fun M => ¬j+1 ≤ M.card) =
        T.filter fun M => M.card = j := by
      ext M
      simp only [mem_filter, and_assoc]
      apply and_congr_right; intro _
      omega
    rw [e₁,e₂] at split
    omega
termination_by n+1-j
decreasing_by omega

end FacetCount
end

section
namespace FacetCount
open Finset
variable {n : ℕ} {P A F : Family n} {s : Face n}

def above (A : Family n) (k : ℕ) := A.filter fun M => k < M.card
def middle (A : Family n) (k : ℕ) := A.filter fun M => M.card = k
def below (A : Family n) (k : ℕ) := A.filter fun M => M.card < k
def plus (A F : Family n) (k : ℕ) := above A k ∪ large F k
def dualTag (i : Face n → Fin n) (M : Face n) := (M.erase (i M))ᶜ
def negActive (A : Family n) (i : Face n → Fin n) (k : ℕ) :=
  (below A k).image (dualTag i)
def minus (A F : Family n) (i : Face n → Fin n) (k : ℕ) :=
  negActive A i k ∪ smallCompl F k

structure Tags (P A : Family n) (s : Face n) (i : Face n → Fin n) : Prop where
  priv : ∀ M ∈ A, Private P M (i M)
  retain : ∀ M ∈ A, s ⊆ M → i M ∉ s

theorem choose_tags (h : Hypotheses P A F s) : ∃ i, Tags P A s i := by
  classical
  obtain ⟨a,ha⟩ := h.nonempty
  have aux : ∀ M : Face n, ∃ j, M ∈ A → Private P M j ∧ (s ⊆ M → j ∉ s) := by
    intro M
    by_cases hm : M ∈ A
    · obtain ⟨j,hj⟩ := h.tags M hm
      exact ⟨j,fun _ => hj⟩
    · exact ⟨a,fun h' => (hm h').elim⟩
  choose i hi using aux
  exact ⟨i,fun M hm => (hi M hm).1,fun M hm => (hi M hm).2⟩

variable {i : Face n → Fin n} {k l : ℕ}

theorem plus_mem (h : Hypotheses P A F s) {M : Face n} (hm : M ∈ plus A F k) :
    M ∈ P ∧ k ≤ M.card ∧ (M ∈ F ∨ k < M.card) := by
  rcases mem_union.mp hm with a | b
  · obtain ⟨ha,hc⟩ := mem_filter.mp a
    exact ⟨h.active_sub ha,le_of_lt hc,Or.inr hc⟩
  · obtain ⟨hf,hc⟩ := mem_filter.mp b
    exact ⟨h.free_sub hf,hc,Or.inl hf⟩

theorem neg_mem {Y : Face n} (hy : Y ∈ minus A F i k) :
    (∃ M ∈ A, M.card < k ∧ dualTag i M = Y) ∨
    (∃ M ∈ F, M.card < k ∧ Mᶜ = Y) := by
  simpa only [minus,negActive,below,smallCompl,mem_union,mem_image,mem_filter,
    compl_eq_univ_sdiff,and_assoc] using hy

theorem neg_excludes (h : Hypotheses P A F s) (t : Tags P A s i)
    {Y X : Face n} (hy : Y ∈ minus A F i k) (hx : X ∈ P) (hc : k ≤ X.card) :
    ¬ Yᶜ ⊆ X := by
  intro hs
  rcases neg_mem hy with ⟨M,hm,hl,rfl⟩ | ⟨M,hm,hl,rfl⟩
  · rw [dualTag,compl_compl] at hs
    have he := (t.priv M hm).2 X hx hs
    rw [he] at hc
    omega
  · rw [compl_compl] at hs
    have he := h.antichain M (h.free_sub hm) X hx hs
    rw [he] at hl
    omega

theorem middle_private (h : Hypotheses P A F s) (t : Tags P A s i) (k : ℕ) :
    boundaryRank (level (plus A F k) k) + (middle A k).card ≤
      boundaryRank (level (plus A F k) k ∪ middle A k) := by
  apply private_rank
  intro X hx
  obtain ⟨hm,hc⟩ := mem_filter.mp hx
  obtain ⟨hi,hp⟩ := t.priv X hm
  refine ⟨i X,hi,?_,fun Y hy => hp Y (h.active_sub (mem_filter.mp hy).1)⟩
  intro Y hy hxy
  obtain ⟨M,hM,hym,_⟩ := mem_level.mp hy
  obtain ⟨hmp,_,hf⟩ := plus_mem h hM
  have eq := hp M hmp (hxy.trans hym)
  rw [eq] at hf
  rcases hf with hf | hl
  · exact disjoint_left.mp h.separate hm hf
  · omega

theorem central_sum (o : Fin n) (h : Hypotheses P A F s) (t : Tags P A s i)
    (hs : k+l=n+1) :
    boundaryRank (level (plus A F k) k) + (middle A k).card +
      boundaryRank (level (minus A F i k) l) ≤ (n-1).choose (k-1) := by
  refine le_trans (Nat.add_le_add_right (middle_private h t k) _)
    (pair_bound o hs (uniform_union (uniform_level _ _) (fun X hx => (mem_filter.mp hx).2))
      (uniform_level _ _) ?_)
  intro X hx Y hy he
  obtain ⟨N,hN,hyn,_⟩ := mem_level.mp hy
  have hn : Nᶜ ⊆ X := (compl_subset_compl.mpr hyn).trans he
  rcases mem_union.mp hx with ha | hb
  · obtain ⟨M,hM,hxm,_⟩ := mem_level.mp ha
    obtain ⟨hmp,hc,_⟩ := plus_mem h hM
    exact neg_excludes h t hN hmp hc (hn.trans hxm)
  · obtain ⟨ha,hc⟩ := mem_filter.mp hb
    exact neg_excludes h t hN (h.active_sub ha) hc.ge hn

theorem neg_card (h : Hypotheses P A F s) (t : Tags P A s i) (k : ℕ) :
    (negActive A i k).card = (below A k).card := by
  apply card_image_of_injOn
  intro M hm N hn he
  have eq : M.erase (i M) = N.erase (i N) := compl_injective he
  apply Eq.symm
  apply (t.priv M (mem_filter.mp hm).1).2 N (h.active_sub (mem_filter.mp hn).1)
  rw [eq]
  exact erase_subset _ _

theorem neg_private (h : Hypotheses P A F s) (t : Tags P A s i)
    {X : Face n} (hx : X ∈ negActive A i k) :
    ∃ j, Private (minus A F i k) X j := by
  obtain ⟨M,hm,rfl⟩ := mem_image.mp hx
  have ha : M ∈ A := (mem_filter.mp hm).1
  obtain ⟨hi,_⟩ := t.priv M ha
  refine ⟨i M,by simp [dualTag],?_⟩
  intro Y hy hs
  have eq : (dualTag i M).erase (i M) = Mᶜ := by
    ext j
    by_cases hj : j = i M
    · subst j; simp [hi]
    · simp [dualTag,hj]
  rw [eq] at hs
  rcases neg_mem hy with ⟨N,hn,_,rfl⟩ | ⟨N,hn,_,rfl⟩
  · have he := (t.priv N hn).2 M (h.active_sub ha) (compl_subset_compl.mp hs)
    rw [he]
  · have he := h.antichain N (h.free_sub hn) M (h.active_sub ha) (compl_subset_compl.mp hs)
    exact (disjoint_left.mp h.separate ha (he ▸ hn)).elim

end FacetCount
end

section
namespace FacetCount
open Finset
variable {n : ℕ} {P A F : Family n} {s : Face n} {i : Face n → Fin n} {k l : ℕ}

theorem q_count (F : Family n) : q F ≤ F.card :=
  min'_le _ _ (mem_insert_self _ _)

theorem q_dim (F : Family n) : q F ≤ n-1 :=
  min'_le _ _ (mem_insert_of_mem (mem_insert_self _ _))

theorem q_split (F : Family n) (h : 2 ≤ k) (h' : k ≤ n-1) : q F ≤ splitPrice F k :=
  min'_le _ _ (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_Icc.mpr ⟨h,h'⟩))))

theorem count_split (A : Family n) (k : ℕ) :
    (above A k).card + (middle A k).card + (below A k).card = A.card := by
  have h := card_filter_add_card_filter_not (s := A) (fun M => M.card < k)
  have h' := card_filter_add_card_filter_not (s := A.filter fun M => ¬ M.card < k)
    (fun M => k < M.card)
  have eq₁ : ((A.filter fun M => ¬ M.card < k).filter fun M => k < M.card) = above A k := by
    ext X
    simp only [above,mem_filter,and_assoc]
    apply and_congr_right; intro _
    omega
  have eq₂ : ((A.filter fun M => ¬ M.card < k).filter fun M => ¬ k < M.card) = middle A k := by
    ext X
    simp only [middle,mem_filter,and_assoc]
    apply and_congr_right; intro _
    omega
  rw [eq₁,eq₂] at h'
  unfold below
  omega

structure Balanced (A : Family n) (k l : ℕ) : Prop where
  sum : k+l = n+1
  kp : 3 ≤ k
  lp : 3 ≤ l
  kl : n ≤ 2*k
  ll : n ≤ 2*l
  kb : n = 2*k → 2*(above A k).card ≤ A.card
  lb : n = 2*l → 2*(below A k).card ≤ A.card

theorem balanced_exists (hn : 5 ≤ n) (A : Family n) : ∃ k l, Balanced A k l := by
  let r := n/2
  by_cases h : n = 2*r
  · by_cases ha : 2*(above A r).card ≤ A.card
    · exact ⟨r,r+1,by constructor <;> omega⟩
    · have he : below A (r+1) = A.filter fun M => ¬ r < M.card := by
        ext X
        simp only [below,mem_filter,Nat.lt_succ_iff,not_lt]
      have hc := card_filter_add_card_filter_not (s := A) (fun M => r < M.card)
      change (above A r).card + _ = A.card at hc
      rw [← he] at hc
      exact ⟨r+1,r,by constructor <;> omega⟩
  · exact ⟨r+1,r+1,by unfold r at *; constructor <;> omega⟩

theorem balanced_width (b : Balanced A k l) : (n-1).choose (k-1) = width (n-1) := by
  obtain ⟨hs,hk,hl,h₁,h₂,_,_⟩ := b
  unfold width
  by_cases h : k-1=(n-1)/2
  · rw [h]
  · exact Nat.choose_symm_of_eq_add (by omega)

structure EntryList (D T : Family n) (j : ℕ) : Prop where
  sub : T ⊆ D
  high : ∀ X ∈ T, j < X.card
  privateRows : ∀ X ∈ T, ∃ a, Private D X a

theorem plus_list (h : Hypotheses P A F s) (t : Tags P A s i) (k : ℕ) :
    EntryList (plus A F k) (above A k) k := by
  refine ⟨subset_union_left,fun _ hx => (mem_filter.mp hx).2,?_⟩
  intro X hx
  obtain ⟨hi,hp⟩ := t.priv X (mem_filter.mp hx).1
  exact ⟨i X,hi,fun Y hy => hp Y (plus_mem h hy).1⟩

theorem minus_list (h : Hypotheses P A F s) (t : Tags P A s i) (hs : k+l=n+1) :
    EntryList (minus A F i k) (negActive A i k) l := by
  refine ⟨subset_union_left,?_,fun _ hx => neg_private h t hx⟩
  intro X hx
  obtain ⟨M,hm,rfl⟩ := mem_image.mp hx
  obtain ⟨ha,hc⟩ := mem_filter.mp hm
  rw [dualTag,card_compl,Fintype.card_fin,card_erase_of_mem (t.priv M ha).1]
  have hpos := card_pos.mpr (show M.Nonempty from ⟨i M,(t.priv M ha).1⟩)
  omega

theorem entry_shadow (o : Fin n) {D T : Family n} {j : ℕ} (h : EntryList D T j)
    (hm : n ≤ 2*j) (hj : 0 < j) :
    ∃ B : Family n, Uniform B j ∧ (∀ X ∈ B, o ∉ X) ∧
      T.card ≤ B.card ∧ (shadow B).card ≤ boundaryRank (level D j) := by
  let B := pivots o (colSpace (level D (j+1)))
  refine ⟨B,pivots_uniform o (uniform_level _ _),pivots_avoid _ _,?_,?_⟩
  · have e : (T.filter fun X => j+1 ≤ X.card) = T := filter_true_of_mem h.high
    have a := descend o h.sub h.privateRows (j+1) (by omega) (by omega)
    rw [e] at a
    unfold B
    rw [col_pivots]
    exact a
  · have a := card_le_card (col_shadow o (level D (j+1)))
    rw [col_pivots] at a
    exact a.trans (rank_mono (shadow_level D j))

theorem entry_rank (o : Fin n) {D T : Family n} {j : ℕ} (h : EntryList D T j)
    (hm : n ≤ 2*j) (hj : 0 < j) : T.card ≤ boundaryRank (level D j) := by
  have a := descend o h.sub h.privateRows j hj hm
  rw [filter_true_of_mem (fun X hx => (h.high X hx).le)] at a
  exact a

theorem budget (o : Fin n) (h : Hypotheses P A F s) (t : Tags P A s i) (b : Balanced A k l) :
    let Rp := boundaryRank (level (plus A F k) k)
    let Rm := boundaryRank (level (minus A F i k) l)
    A.card ≤ width (n-1) ∧
    Rp ≤ (above A k).card + (width (n-1) - A.card) ∧
    Rm ≤ (negActive A i k).card + (width (n-1) - A.card) ∧
    Rp + Rm + A.card ≤ width (n-1) + (above A k).card + (negActive A i k).card := by
  have hs := central_sum o h t b.sum
  rw [balanced_width b] at hs
  have hp := entry_rank o (plus_list h t k) b.kl (by have := b.kp; omega)
  have hm := entry_rank o (minus_list h t b.sum) b.ll (by have := b.lp; omega)
  have he := neg_card h t k
  have hc := count_split A k
  dsimp only
  omega

end FacetCount
end

section
namespace FacetCount
open Finset
variable {n j : ℕ} {D E : Family n} {X : Face n}

theorem fresh_deletions (h : ∀ Y ∈ D, ¬ X ⊆ Y) :
    X.card ≤ (shadow ({X} : Family n) \ shadow D).card + D.card := by
  classical
  have missing : ∀ Y : ↥D, ∃ i ∈ X, i ∉ Y.val := by
    intro Y
    by_contra! hc
    exact h Y.val Y.property (fun i hi => hc i hi)
  choose f hf hg using missing
  let B := D.attach.image f
  have small : B.card ≤ D.card := by
    simpa using (card_image_le (s := D.attach) (f := f))
  have inc : (X \ B).image X.erase ⊆ shadow ({X} : Family n) \ shadow D := by
    intro Y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,hb⟩ := mem_sdiff.mp hi
    refine mem_sdiff.mpr ⟨erase_mem_shadow (mem_singleton_self _) hx,?_⟩
    intro hs
    obtain ⟨Z,hz,hsub,_⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hs
    have he : f ⟨Z,hz⟩ = i := by
      by_contra hn
      exact hg ⟨Z,hz⟩ (hsub (mem_erase.mpr ⟨hn,hf _⟩))
    exact hb (mem_image.mpr ⟨⟨Z,hz⟩,mem_attach _ _,he⟩)
  have hc := card_le_card inc
  rw [card_image_of_injOn (X.erase_injOn.mono (show (↑(X \ B) : Set (Fin n)) ⊆ ↑X from
    fun _ h' => (mem_sdiff.mp h').1))] at hc
  have he := card_sdiff_add_card_inter X B
  have hle := card_le_card (inter_subset_right (s₁ := X) (s₂ := B))
  omega

theorem add_shadow {x : Face n} (h : x ∉ D) (hu : Uniform D j) (hc : x.card = j) :
    (shadow D).card + j ≤ (shadow (insert x D)).card + D.card := by
  have hh : ∀ Y ∈ D, ¬ x ⊆ Y := by
    intro Y hy hs
    exact h ((eq_of_subset_of_card_le hs (by rw [hu Y hy,hc])) ▸ hy)
  have h₁ := fresh_deletions hh
  have h₂ : shadow ({x} : Family n) \ shadow D ⊆ shadow (insert x D) \ shadow D := by
    exact sdiff_subset_sdiff_left _ (shadow_mono (singleton_subset_iff.mpr (mem_insert_self _ _)))
  have h₃ := card_sdiff_add_card_eq_card (shadow_mono (subset_insert x D))
  have h₄ := card_le_card h₂
  omega

theorem shadow_increment (h : D ⊆ E) (hu : Uniform E j) :
    (shadow D).card + E.card * j + D.card.choose 2 ≤
      (shadow E).card + D.card * j + E.card.choose 2 := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases he : E ⊆ D
    · rw [Subset.antisymm h he]
    obtain ⟨x,hx,hn⟩ := exists_of_ssubset (show D ⊂ E from ⟨h,he⟩)
    have sub : D ⊆ E.erase x := subset_erase.mpr ⟨h,hn⟩
    have u : Uniform (E.erase x) j := fun Y hy => hu Y (mem_of_mem_erase hy)
    have hh := ih (E.erase x) (erase_ssubset hx) sub u
    have hg := add_shadow (notMem_erase x E) u (hu x hx)
    rw [insert_erase hx] at hg
    have hp := Nat.choose_succ_succ' (E.erase x).card 1
    rw [card_erase_add_one hx,Nat.choose_one_right] at hp
    norm_num at hp
    have hm := congrArg (· * j) (card_erase_add_one hx)
    simp only [Nat.add_mul,one_mul] at hm
    omega

theorem overlap_bound (hu : Uniform D j) :
    D.card * j ≤ (shadow D).card + D.card.choose 2 := by
  simpa using shadow_increment (empty_subset D) hu

theorem overlap_at (hu : Uniform D j) {m : ℕ} (h : m ≤ D.card) :
    m * j ≤ (shadow D).card + m.choose 2 := by
  obtain ⟨E,hs,hc⟩ := exists_subset_card_eq h
  have hh := overlap_bound (D := E) (j := j) fun X hx => hu X (hs hx)
  rw [hc] at hh
  exact hh.trans (Nat.add_le_add_right (card_le_card (shadow_mono hs)) _)

theorem nullity_test (o : Fin n) (hu : Uniform D j) {m : ℕ}
    (h : boundaryRank D + m ≤ D.card) :
    m * j ≤ boundaryRank D + m.choose 2 := by
  obtain ⟨B,hs,_,he,hb⟩ := nullity_shadow o D
  have hh := overlap_at (D := B) (j := j) (m := m) (fun X hx => hu X (hs hx)) (by omega)
  omega

end FacetCount
end

section
namespace FacetCount
open Finset Module
variable {n j : ℕ} {P T F : Family n}

/-- Consecutive grades fit by the cycle equation. -/
theorem two_levels (P : Family n) (j : ℕ) :
    boundaryRank (level P j) + boundaryRank (level P (j+1)) ≤ (level P j).card := by
  have sub : colSpace (level P (j+1)) ≤ cycleSpace (level P j) := by
    intro z hz
    exact mem_cycleSpace.mpr ⟨fun X hx => shadow_level P j (span_support hz X hx),
      colSpace_cycle hz⟩
  have h := Submodule.finrank_mono sub
  rw [← rank_colSpace] at h
  have e := rank_nullity (level P j)
  omega

theorem nullity_below (o : Fin n) {D : Family n} (hu : Uniform D j)
    (h : boundaryRank D < j) : D.card = boundaryRank D := by
  have he := rank_nullity D
  by_contra e
  have hh := nullity_test o hu (m := 1) (by omega)
  simp at hh
  omega

theorem full_subset {X : Face n} (hx : X ∈ P) :
    X.card.choose j ≤ (level P j).card := by
  have sub : X.powersetCard j ⊆ level P j := by
    intro Y hy
    exact mem_level.mpr ⟨X,hx,mem_powersetCard.mp hy⟩
  simpa using card_le_card sub

theorem no_larger (h : (level P j).card < j+1) : ∀ X ∈ P, X.card ≤ j := by
  intro X hx
  by_contra! ht
  have hh := (Nat.choose_le_choose j ht).trans (full_subset (j := j) hx)
  rw [Nat.choose_succ_self_right] at hh
  omega

theorem level_union (T F : Family n) (j : ℕ) :
    level (T ∪ F) j = level T j ∪ level F j := by
  ext X
  simp only [mem_union,mem_level]
  constructor
  · rintro ⟨M,hm,h⟩
    rcases hm with ha | hb
    · exact Or.inl ⟨M,ha,h⟩
    · exact Or.inr ⟨M,hb,h⟩
  · rintro (⟨M,hm,h⟩ | ⟨M,hm,h⟩)
    · exact ⟨M,Or.inl hm,h⟩
    · exact ⟨M,Or.inr hm,h⟩

theorem level_same (h : Uniform T j) : level T j = T := by
  ext X
  constructor
  · intro hx
    obtain ⟨M,hm,hs,hc⟩ := mem_level.mp hx
    rwa [eq_of_subset_of_card_le hs (by rw [hc,h M hm])]
  · exact fun hx => mem_level.mpr ⟨X,hx,Subset.rfl,h X hx⟩

theorem level_down (h : Uniform T (j+1)) : level T j = shadow T := by
  ext X
  rw [mem_level,mem_shadow_iff_exists_mem_card_add_one]
  constructor
  · rintro ⟨M,hm,hs,hc⟩
    exact ⟨M,hm,hs,by rw [h M hm,hc]⟩
  · rintro ⟨M,hm,hs,hc⟩
    exact ⟨M,hm,hs,by rw [h M hm] at hc;omega⟩

/-- If an immediate deletion of an active entry is covered by a free entry, the
free entry already contributes to the next level. -/
theorem shared_shadow (_h : Uniform T (j+1)) (hs : ∀ X ∈ T, ∀ Y ∈ F, ¬ Y ⊆ X) :
    shadow T ∩ level F j ⊆ shadow (level F (j+1)) := by
  intro X hx
  obtain ⟨ht,hf⟩ := mem_inter.mp hx
  obtain ⟨M,hm,hxm,_⟩ := mem_shadow_iff_exists_mem_card_add_one.mp ht
  obtain ⟨N,hn,hxn,hc⟩ := mem_level.mp hf
  have hne : X ≠ N := fun e => hs M hm N hn (e ▸ hxm)
  obtain ⟨a,ha,ha'⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hxn,hne⟩)
  exact mem_shadow_iff_insert_mem.mpr ⟨a,ha',mem_level.mpr
    ⟨N,hn,insert_subset ha hxn,by rw [card_insert_of_notMem ha',hc]⟩⟩

theorem shadow_gain (h : Uniform T (j+1)) (hs : ∀ X ∈ T, ∀ Y ∈ F, ¬ Y ⊆ X) :
    (shadow (level (T ∪ F) (j+1))).card + (level F j).card ≤
      (level (T ∪ F) j).card + (shadow (level F (j+1))).card := by
  have sub : shadow (level (T ∪ F) (j+1)) ∩ level F j ⊆ shadow (level F (j+1)) := by
    intro X hx
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    rw [level_union,level_same h] at ha
    obtain ⟨Y,hy,hi⟩ := mem_shadow_iff_insert_mem.mp ha
    rcases mem_union.mp hi with ht | hf
    · exact shared_shadow h hs (mem_inter.mpr ⟨mem_shadow_iff_insert_mem.mpr ⟨Y,hy,ht⟩,hb⟩)
    · exact mem_shadow_iff_insert_mem.mpr ⟨Y,hy,hf⟩
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add (card_le_card (union_subset (shadow_level _ _)
    (level_mono subset_union_right _))) (card_le_card sub)

end FacetCount
end

section
namespace FacetCount
open Finset Finset.Colex
variable {n : ℕ}

/-- The first t members of a uniform grade in colex order. -/
theorem initial_exists {t j : ℕ} (ht : t ≤ n.choose j) :
    ∃ D : Family n, IsInitSeg D j ∧ D.card = t := by
  induction t with
  | zero => exact ⟨∅,isInitSeg_empty,card_empty⟩
  | succ t ih =>
    obtain ⟨D,hD,he⟩ := ih (by omega)
    let L := fullGrade n j \ D
    have hn : L.Nonempty := by
      by_contra hh
      have hs : fullGrade n j ⊆ D := sdiff_eq_empty_iff_subset.mp
        (not_nonempty_iff_eq_empty.mp hh)
      have h := card_le_card hs
      rw [fullGrade,card_powersetCard,card_univ,Fintype.card_fin] at h
      omega
    obtain ⟨X,hx,hmin⟩ := exists_min_image L toColex hn
    obtain ⟨hc,hd⟩ := mem_sdiff.mp hx
    refine ⟨insert X D,⟨?_,?_⟩,by rw [card_insert_of_notMem hd,he]⟩
    · intro Y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact mem_fullGrade.mp hc
      · exact hD.1 hy
    · intro Y Z hy hz
      rcases mem_insert.mp hy with rfl | hy
      · apply mem_insert_of_mem
        by_contra h
        exact (not_lt.mpr (hmin Z (mem_sdiff.mpr ⟨mem_fullGrade.mpr hz.2,h⟩))) hz.1
      · exact mem_insert_of_mem (hD.2 hy hz)

def firstN (n v : ℕ) : Face n := univ.filter fun i => i.val < v

theorem firstN_card {v : ℕ} (hv : v ≤ n) : (firstN n v).card = v := by
  have eq : firstN n v = (range v).attachFin (fun x hx => lt_of_lt_of_le (mem_range.mp hx) hv) := by
    ext x
    simp [firstN]
  rw [eq,card_attachFin,card_range]

theorem firstN_init (n v j : ℕ) : IsInitSeg ((firstN n v).powersetCard j) j := by
  refine ⟨Set.sized_powersetCard _ _,?_⟩
  intro X Y hx hy
  refine mem_powersetCard.mpr ⟨?_,hy.2⟩
  intro i hi
  by_cases h : i ∈ X
  · exact (mem_powersetCard.mp hx).1 h
  obtain ⟨a,ha,_,hle⟩ := (toColex_le_toColex.mp hy.1.le) hi h
  exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (show i.val ≤ a.val from hle)
    (mem_filter.mp ((mem_powersetCard.mp hx).1 ha)).2⟩

theorem init_le {D E : Family n} {j : ℕ} (hd : IsInitSeg D j) (he : IsInitSeg E j)
    (h : D.card ≤ E.card) : D ⊆ E := by
  rcases hd.total he with h' | h'
  · exact h'
  · exact (eq_of_subset_of_card_le h' h).symm.subset

theorem firstN_succ {v : ℕ} (hv : v < n) :
    firstN n (v+1) = insert (⟨v,hv⟩ : Fin n) (firstN n v) := by
  ext a
  simp only [firstN,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
  omega

theorem block_shadow {j v : ℕ} (hj : 1 ≤ j) (hjv : j ≤ v) (hv : v < n)
    {D : Family n} (hu : Uniform D j)
    (hlo : v.choose j ≤ D.card) (hhi : D.card ≤ (v+1).choose j) :
    ∃ L : Family n, Uniform L (j-1) ∧ (∀ X ∈ L, X ⊆ firstN n v) ∧
      v.choose j + L.card = D.card ∧
      v.choose (j-1) + (shadow L).card ≤ (shadow D).card := by
  have hc : D.card ≤ n.choose j := hhi.trans (Nat.choose_le_choose j hv)
  obtain ⟨B,hb,hbc⟩ := initial_exists hc
  have kk := kruskal_katona (𝒜 := D) (fun X hx => hu X hx) hbc.le hb
  let S := firstN n v
  let a : Fin n := ⟨v,hv⟩
  let C := S.powersetCard j
  have hS : S.card = v := firstN_card hv.le
  have ha : a ∉ S := by simp [S,firstN,a]
  have cc : C.card = v.choose j := by rw [show C = S.powersetCard j from rfl,card_powersetCard,hS]
  have low : C ⊆ B := init_le (firstN_init n v j) hb (by rw [cc,hbc];exact hlo)
  have high : B ⊆ (insert a S).powersetCard j := by
    rw [show insert a S = firstN n (v+1) from (firstN_succ hv).symm]
    exact init_le hb (firstN_init n (v+1) j) (by
      rw [card_powersetCard,firstN_card hv,hbc]; exact hhi)
  let L := (B \ C).image fun X => X.erase a
  have aux : ∀ X ∈ B \ C, a ∈ X ∧ X.erase a ⊆ S ∧ X.card = j := by
    intro X hx
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hs,hc'⟩ := mem_powersetCard.mp (high hm)
    refine ⟨?_,?_,hc'⟩
    · by_contra h
      exact hn (mem_powersetCard.mpr ⟨fun x hx' => (mem_insert.mp (hs hx')).resolve_left
        (fun e => h (e ▸ hx')),hc'⟩)
    · intro x hx'
      exact (mem_insert.mp (hs (mem_of_mem_erase hx'))).resolve_left (mem_erase.mp hx').1
  have subL : ∀ X ∈ L, X ⊆ S := by
    intro X hx
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
    exact (aux Y hy).2.1
  refine ⟨L,?_,subL,?_,?_⟩
  · intro X hx
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
    rw [card_erase_of_mem (aux Y hy).1,(aux Y hy).2.2]
  · have inj : Set.InjOn (fun X : Face n => X.erase a) ↑(B \ C) := by
      intro X hx Y hy he
      calc
        X = insert a (X.erase a) := (insert_erase (aux X hx).1).symm
        _ = insert a (Y.erase a) := congrArg (insert a) he
        _ = Y := insert_erase (aux Y hy).1
    unfold L
    rw [card_image_of_injOn inj, ← cc,add_comm,card_sdiff_add_card_eq_card low,hbc]
  · let R := (shadow L).image (insert a)
    have av : ∀ X ∈ shadow L, a ∉ X := by
      intro X hx
      obtain ⟨Y,hy,hxy,_⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hx
      exact fun h => ha (subL Y hy (hxy h))
    have rc : R.card = (shadow L).card := by
      apply card_image_of_injOn
      intro X hx Y hy e
      simpa [av X hx,av Y hy] using congrArg (fun Z : Face n => Z.erase a) e
    have dis : Disjoint (shadow C) R := by
      apply disjoint_left.mpr
      intro X hx h
      obtain ⟨Y,hy,hs,_⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hx
      obtain ⟨Z,_,rfl⟩ := mem_image.mp h
      exact ha ((mem_powersetCard.mp hy).1 (hs (mem_insert_self _ _)))
    have rb : R ⊆ shadow B := by
      intro X hx
      obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨Z,hz,i,hi,rfl⟩ := mem_shadow_iff.mp hy
      obtain ⟨M,hm,rfl⟩ := mem_image.mp hz
      apply mem_shadow_iff.mpr
      refine ⟨M,(mem_sdiff.mp hm).1,i,mem_of_mem_erase hi,?_⟩
      have he := (mem_erase.mp hi).1
      rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨Ne.symm he,(aux M hm).1⟩)]
    have cb := card_le_card (union_subset (shadow_mono low) rb)
    rw [card_union_of_disjoint dis,rc] at cb
    have lo := kruskal_katona_lovasz_form (𝒜 := C) hj hjv hv.le
      (Set.sized_powersetCard _ _) cc.ge
    rw [Function.iterate_one] at lo
    exact (Nat.add_le_add_right lo _).trans (cb.trans kk)

end FacetCount
end

section
namespace FacetCount
open Finset
variable {n j v : ℕ}

theorem on_support {S : Face n} {L : Family n} (hu : Uniform L j)
    (hs : ∀ X ∈ L, X ⊆ S) :
    L.card * j ≤ (shadow L).card * (S.card - (j-1)) := by
  refine card_mul_le_card_mul' (fun X Y : Face n => X ⊆ Y) (fun X hx => ?_) (fun X hx => ?_)
  · rw [← hu X hx, ← card_image_of_injOn X.erase_injOn]
    apply card_le_card
    intro Y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨erase_mem_shadow hx hi,erase_subset _ _⟩
  · obtain ⟨Z,hz,hxz,he⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hx
    have eq : (S \ X).card = S.card - (j-1) := by
      rw [card_sdiff_of_subset (hxz.trans (hs Z hz)),uniform_shadow hu X hx]
    rw [← eq]
    refine le_trans (card_le_card (t := (S \ X).image fun i => insert i X) ?_) card_image_le
    intro Y hy
    obtain ⟨hm,hsub⟩ := mem_filter.mp hy
    obtain ⟨a,ha,rfl⟩ := exists_eq_insert_iff.mpr
      ⟨hsub,by rw [hu Y hm, ← he, hu Z hz]⟩
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hs _ hm (mem_insert_self _ _),ha⟩)

theorem chord {D : Family n} (hu : Uniform D j) (hj : 2 ≤ j) (hjv : j ≤ v) (hv : v < n)
    (hlo : v.choose j ≤ D.card) (hhi : D.card ≤ (v+1).choose j) :
    ∃ a b : ℕ, v.choose j + a = D.card ∧ v.choose (j-1) + b ≤ (shadow D).card ∧
      a * (j-1) ≤ b * (v-(j-2)) := by
  obtain ⟨L,hL,hs,hc,he⟩ := block_shadow (by omega) hjv hv hu hlo hhi
  have h := on_support hL hs
  rw [firstN_card hv.le, Nat.sub_sub] at h
  exact ⟨_,_,hc,he,h⟩

theorem bin_interval {t m : ℕ} (h : j+1 < m)
    (hlo : j+1 ≤ t) (hhi : t ≤ m.choose j) :
    ∃ w, j+1 ≤ w ∧ w < m ∧ w.choose j ≤ t ∧ t ≤ (w+1).choose j := by
  by_cases hs : t ≤ (j+2).choose j
  · exact ⟨j+1,le_rfl,h,by rw [Nat.choose_succ_self_right]; exact hlo,hs⟩
  by_cases hh : t ≤ (m-1).choose j
  · have hm : j+1 < m-1 := by
      by_contra! e
      exact hs (hh.trans (Nat.choose_le_choose j (by omega)))
    obtain ⟨w,hw,hw',ha,hb⟩ := bin_interval hm hlo hh
    exact ⟨w,hw,by omega,ha,hb⟩
  · exact ⟨m-1,by omega,by omega,le_of_not_ge hh,by rwa [Nat.sub_add_cancel (by omega)]⟩
termination_by m
decreasing_by omega

/-- Inside the first 2j−2 vertices each successive block has nondecreasing surplus. -/
theorem choose_surplus (hj : 5 ≤ j) (hl : j+1 ≤ v) (hh : v ≤ 2*j-2) :
    v.choose j + (j+1).choose (j-1) ≤ v.choose (j-1) + (j+1) := by
  induction v, hl using Nat.le_induction with
  | base => rw [Nat.choose_succ_self_right,add_comm]
  | succ w hw ih =>
    have h := ih (by omega)
    have hmul := Nat.choose_succ_right_eq w (j-2)
    rw [show j-2+1 = j-1 by omega] at hmul
    have hp : w.choose (j-1) ≤ w.choose (j-2) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < j-1 by omega)
      rw [hmul]
      exact Nat.mul_le_mul_left _ (by omega)
    have c₁ := Nat.choose_succ_succ' w (j-1)
    have c₂ := Nat.choose_succ_succ' w (j-2)
    rw [Nat.sub_add_cancel (by omega)] at c₁
    rw [show j-2+1 = j-1 by omega] at c₂
    omega

theorem first_surplus (hj : 5 ≤ j) :
    (j+1) + (2*j-1) ≤ (j+1).choose (j-1) ∧
    ((j+1).choose (j-1) ≤ (j+1) + (2*j-1) → j=5) := by
  rw [Nat.choose_symm_of_eq_add (show j+1 = (j-1)+2 by omega), Nat.choose_two_right,
    Nat.add_sub_cancel]
  have h : (j+1)*j ≥ 6*j := Nat.mul_le_mul_right j (by omega)
  have h' : 6 ≤ j → (j+1)*j ≥ 7*j := fun hh => Nat.mul_le_mul_right j (by omega)
  omega

theorem top_bin (hj : 5 ≤ j) : 4*j*j ≤ (2*j-1).choose j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    have h₁ := Nat.choose_le_choose j (show 2*j-1 ≤ 2*j by omega)
    have h₂ := Nat.choose_succ_succ' (2*j-1) j
    rw [Nat.sub_add_cancel (by omega)] at h₂
    have h₃ := Nat.choose_succ_succ' (2*j) j
    rw [show 2*(j+1)-1 = 2*j+1 by omega, h₃]
    nlinarith

theorem last_chord {D : Family n} (hu : Uniform D j) (hj : 5 ≤ j)
    (hm : n = 2*j) (hl : (2*j-2).choose j ≤ D.card)
    (hh : 2*D.card ≤ (n-1).choose j) :
    D.card + (n-1) < (shadow D).card := by
  subst n
  let w := 2*j-2
  have hw : w+1=2*j-1 := by unfold w; omega
  obtain ⟨a,b,ha,hb,hmul⟩ := chord hu (by omega) (v := w)
    (by unfold w; omega) (by unfold w; omega) hl (by rw [hw];omega)
  rw [show w-(j-2)=j by unfold w;omega] at hmul
  have he := Nat.choose_succ_right_eq w (j-1)
  rw [Nat.sub_add_cancel (by omega),show w-(j-1)=j-1 by unfold w;omega] at he
  have hp := Nat.choose_succ_succ' w (j-1)
  rw [Nat.sub_add_cancel (by omega),hw] at hp
  have ht := top_bin hj
  have hj' : j-1+1=j := by omega
  have ha' : a*(j-1)+a = a*j := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,hj']
  have hc' : w.choose (j-1)*(j-1)+w.choose (j-1) = w.choose (j-1)*j := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,hj']
  have hs : D.card*j + 2*j*j ≤ (shadow D).card*j := by
    have h₁ := Nat.mul_le_mul_right j hb
    have h₂ := congrArg (· * j) ha
    simp only [Nat.add_mul] at h₁ h₂
    rw [show 4*j*j=2*(2*j*j) by ring] at ht
    omega
  rw [← Nat.add_mul] at hs
  have := Nat.le_of_mul_le_mul_right hs (show 0 < j by omega)
  omega

end FacetCount
end

section
namespace FacetCount
open Finset
variable {n j : ℕ}

/-- A central uniform family with small shadow surplus is small.
The only borderline block is size six in grade five. -/
theorem small_outer {D : Family n} (o : Fin n) (hu : Uniform D j)
    (hav : ∀ X ∈ D, o ∉ X) (hj : 5 ≤ j) (hn : n ≤ 2*j)
    (half : n = 2*j → 2*D.card ≤ (n-1).choose j)
    (hs : (shadow D).card ≤ D.card + (n-1)) :
    D.card ≤ j ∨ (n = 10 ∧ j = 5 ∧ D.card = 6 ∧ (shadow D).card = 15) := by
  by_cases ht : D.card ≤ j
  · exact Or.inl ht
  right
  have top : D.card ≤ (n-1).choose j := by
    have sub : D ⊆ (univ.erase o).powersetCard j := by
      intro X hx
      exact mem_powersetCard.mpr ⟨fun i hi => mem_erase.mpr
        ⟨fun e => hav X hx (e ▸ hi),mem_univ _⟩,hu X hx⟩
    have h := card_le_card sub
    rwa [card_powersetCard,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h
  have hjn : j+1 < n := by
    by_contra! he
    have hb := top.trans (Nat.choose_le_choose j (show n-1 ≤ j by omega))
    rw [Nat.choose_self] at hb
    omega
  have hi : D.card ≤ (2*j-2).choose j := by
    by_cases h : n = 2*j
    · by_contra! hb
      exact (not_lt.mpr hs) (last_chord hu hj h hb.le (half h))
    · exact top.trans (Nat.choose_le_choose j (by omega))
  obtain ⟨w,hw,hw',hwlo,hwhi⟩ := bin_interval
    (m := min (2*j-2) n) (j := j) (t := D.card)
    (by omega) (by omega) (by
      rcases le_total (2*j-2) n with h | h
      · rwa [min_eq_left h]
      · rw [min_eq_right h]
        exact top.trans (Nat.choose_le_choose j (by omega)))
  obtain ⟨a,b,ha,hb,hm⟩ := chord hu (by omega) (v := w) (by omega) (by omega) hwlo hwhi
  have hab : a ≤ b := Nat.le_of_mul_le_mul_right
    (hm.trans (Nat.mul_le_mul_left b (show w-(j-2) ≤ j-1 by omega))) (by omega)
  have hg := choose_surplus hj hw (by omega)
  obtain ⟨h₁,h₂⟩ := first_surplus hj
  have ej : j = 5 := h₂ (by omega)
  subst j
  have e : (5+1).choose (5-1) = 15 := by decide
  have wn : w = 6 ∨ w = 7 := by omega
  rcases wn with rfl | rfl
  · norm_num [Nat.choose] at ha hb hm
    omega
  · norm_num [Nat.choose] at ha hb
    omega

end FacetCount
end

section
namespace FacetCount
open Finset
variable {n j : ℕ} {T F P : Family n}

theorem twice_pairs (m : ℕ) : 2*m.choose 2 + m = m*m := by
  have h := Nat.choose_succ_right_eq m 1
  rw [Nat.choose_one_right,show 1+1=2 by rfl,mul_comm _ 2] at h
  by_cases hm : m=0
  · simp [hm]
  rw [h,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]

theorem small_nullity (o : Fin n) {D : Family n} (hu : Uniform D j)
    (hj : 5 ≤ j) (hr : boundaryRank D ≤ 3*j-1) :
    D.card < boundaryRank D + j := by
  by_contra! h
  have hh := nullity_test o hu h
  have he := twice_pairs j
  have hb : 5*j ≤ j*j := Nat.mul_le_mul_right j hj
  omega

theorem grade_size (o : Fin n) (hj : 5 ≤ j)
    (hr : boundaryRank (level P j) ≤ 3*j-1) :
    (level P (j+1)).card < j := by
  have h := small_nullity o (uniform_level P j) hj hr
  have hh := two_levels P j
  rw [nullity_below o (uniform_level P (j+1)) (by omega)]
  omega

theorem payment_arith {t m f R r u v x y : ℕ}
    (ht : 1 ≤ t) (hm : m < j) (he : t+f=m)
    (h₁ : x + m*(j+1) + f.choose 2 ≤ y + f*(j+1) + m.choose 2)
    (h₂ : y + v ≤ u + x) (h₃ : u < R+j) (h₄ : r+f ≤ v) :
    r+t < R := by
  have hh := twice_pairs m
  have hf := twice_pairs f
  have hp : 1*(j-m) ≤ t*(j-m) := Nat.mul_le_mul_right _ ht
  rw [one_mul,Nat.mul_sub] at hp
  have hm' : m ≤ j := by omega
  have he' : j-m+m=j := Nat.sub_add_cancel hm'
  have ht' : t*m ≤ t*j := Nat.mul_le_mul_left _ hm'
  have he'' : t*j-t*m+t*m=t*j := Nat.sub_add_cancel ht'
  have heq : j + t*m ≤ t*j + m := by omega
  have hpos : 1*t ≤ t*t := Nat.mul_le_mul_right t ht
  rw [one_mul] at hpos
  subst m
  nlinarith

theorem top_disjoint (_h : Uniform T (j+1)) (hs : ∀ X ∈ T, ∀ Y ∈ F, ¬ X ⊆ Y) :
    Disjoint T (level F (j+1)) := by
  apply disjoint_left.mpr
  intro X hx hy
  obtain ⟨Y,hy,hxy,_⟩ := mem_level.mp hy
  exact hs X hx Y hy hxy

theorem pay_normal (o : Fin n) (hj : 5 ≤ j) (ht : T.Nonempty)
    (hh : ∀ X ∈ T, j < X.card)
    (hs : ∀ X ∈ T, ∀ Y ∈ F, ¬ Y ⊆ X) (hs' : ∀ X ∈ T, ∀ Y ∈ F, ¬ X ⊆ Y)
    (hr : boundaryRank (level (T ∪ F) j) ≤ 3*j-1) :
    boundaryRank (level F j) + T.card < boundaryRank (level (T ∪ F) j) := by
  have hm := grade_size o hj hr
  have hu : Uniform T (j+1) := by
    intro X hx
    have a := no_larger (j := j+1) (P := T ∪ F) (by omega) X (mem_union_left _ hx)
    exact le_antisymm a (hh X hx)
  have he : T.card + (level F (j+1)).card = (level (T ∪ F) (j+1)).card := by
    rw [level_union,level_same hu,card_union_of_disjoint (top_disjoint hu hs')]
  have hinc := shadow_increment (level_mono (subset_union_right (s₁ := T) (s₂ := F)) (j+1))
    (uniform_level (T ∪ F) (j+1))
  have hsmall := small_nullity o (uniform_level (T ∪ F) j) hj hr
  have hf := two_levels F j
  rw [← nullity_below o (uniform_level F (j+1))
    (by have := rank_nullity (level F (j+1)); omega)] at hf
  exact payment_arith (card_pos.mpr ht) hm he hinc (shadow_gain hu hs) hsmall hf

end FacetCount
end

section
namespace FacetCount
open Finset
variable {n j : ℕ} {P T F : Family n}

theorem ten_nullity (o : Fin 10) {D : Family 10} (hu : Uniform D 5)
    (hr : boundaryRank D ≤ 15) : D.card ≤ boundaryRank D + 6 := by
  obtain ⟨B,hb,_,he,hs⟩ := nullity_shadow o D
  by_contra! h
  obtain ⟨C,hc,hC⟩ := exists_subset_card_eq (show 7 ≤ B.card by omega)
  have uc : Uniform C 5 := fun X hx => hu X (hb (hc hx))
  obtain ⟨L,hL,_,hl,hl'⟩ := block_shadow (v := 6) (by decide) (by decide) (by decide) uc
    (by rw [hC];decide) (by rw [hC];decide)
  have hlower := card_le_card (shadow_mono hc)
  have h₁ := overlap_bound hL
  norm_num [Nat.choose] at hl hl'
  have ee : L.card = 1 := by omega
  rw [ee] at h₁
  norm_num at h₁
  omega

/-- A rank budget tight at the next grade forces every selected entry into that grade. -/
theorem concentrated (o : Fin n) (h : EntryList P T j) (hn : n < 2*(j+1))
    (hr : boundaryRank (level P (j+1)) ≤ T.card) :
    Uniform T (j+1) := by
  let H := T.filter fun X => j+2 ≤ X.card
  have desc := descend o h.sub h.privateRows (j+2) (by omega) (by omega)
  have hu := pivots_uniform o (uniform_level P (j+2))
  have inc := incidence o hu (pivots_avoid o _)
  rw [col_pivots,show j+2-1=j+1 by omega] at inc
  have hc := card_le_card (col_shadow o (level P (j+2)))
  rw [col_pivots] at hc
  have hh := active_level_bound (j := j+1) h.sub h.privateRows
  rw [show j+1+1=j+2 by omega] at hh
  have hsplit := card_filter_add_card_filter_not (s := T) (fun X => j+2 ≤ X.card)
  have he : (T.filter fun X => ¬ j+2 ≤ X.card) = T.filter fun X => X.card = j+1 := by
    ext X
    simp only [mem_filter]
    apply and_congr_right
    intro hx
    have := h.high X hx
    omega
  rw [he] at hsplit
  have he' : (shadow (pivots o (colSpace (level P (j+2))))).card ≤ H.card := by
    unfold H
    omega
  have hz : H.card = 0 := by
    have hm := (Nat.mul_le_mul_right (j+1) desc).trans
      (inc.trans (Nat.mul_le_mul_right _ he'))
    by_contra! heq
    exact (Nat.not_lt_of_ge hm) (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  intro X hx
  have hl := h.high X hx
  have hn' : ¬ j+2 ≤ X.card := fun ha =>
    (notMem_empty X) ((card_eq_zero.mp hz) ▸ (show X ∈ H from mem_filter.mpr ⟨hx,ha⟩))
  omega

theorem rank_lower_free (h : EntryList (T ∪ F) T j)
    (hu : Uniform T (j+1)) (hs : ∀ X ∈ T, ∀ Y ∈ F, ¬ X ⊆ Y) :
    boundaryRank (level F (j+1)) + T.card ≤ boundaryRank (level (T ∪ F) (j+1)) := by
  rw [level_union,level_same hu,union_comm T]
  apply private_rank
  intro X hx
  obtain ⟨i,hi,hp⟩ := h.privateRows X hx
  refine ⟨i,hi,?_,fun Y hy => hp Y (mem_union_left _ hy)⟩
  intro Y hy hs'
  obtain ⟨N,hn,hyn,_⟩ := mem_level.mp hy
  have he := hp N (mem_union_right _ hn) (hs'.trans hyn)
  exact hs X hx N hn (by rw [he])

theorem pay_ten (o : Fin 10) {T F : Family 10} (h : EntryList (T ∪ F) T 5)
    (ht : T.card = 6) (hs : ∀ X ∈ T, ∀ Y ∈ F, ¬ Y ⊆ X)
    (hs' : ∀ X ∈ T, ∀ Y ∈ F, ¬ X ⊆ Y)
    (hr : boundaryRank (level (T ∪ F) 5) ≤ 15) :
    boundaryRank (level F 5) + T.card < boundaryRank (level (T ∪ F) 5) := by
  have hnull := ten_nullity o (uniform_level _ 5) hr
  have hpair := two_levels (T ∪ F) 5
  have u := concentrated o h (by decide) (by omega)
  have hfree := rank_lower_free h u hs'
  norm_num at hfree hpair
  have hem := nullity_below o (uniform_level F 6) (by omega)
  have he : level F 6 = ∅ := card_eq_zero.mp (by omega)
  have hg := shadow_gain u hs
  rw [level_union T F 6,level_same u,he,union_empty,shadow_empty,card_empty] at hg
  have hv := overlap_bound u
  rw [ht] at hv
  norm_num [Nat.choose] at hv
  have := rank_nullity (level F 5)
  omega

end FacetCount
end

section
namespace FacetCount
open Finset
variable {n k l : ℕ} {P A F D : Family n} {s : Face n} {i : Face n → Fin n}

theorem nullity_two (o : Fin n) (hu : Uniform D k) (hk : 3 ≤ k) (hn : n ≤ 2*k)
    (hr : boundaryRank D ≤ n-1) : D.card ≤ boundaryRank D + 2 := by
  by_contra! h
  have hh := nullity_test o hu (m := 3) (by omega)
  norm_num [Nat.choose] at hh
  omega

/-- A central equality certificate independent of list orientation. -/
structure Rigid (P A F : Family n) (s : Face n) (i : Face n → Fin n) (k l : ℕ) : Prop where
  hyp : Hypotheses P A F s
  tags : Tags P A s i
  bal : Balanced A k l
  act : Uniform A k
  big : Uniform (large F k) k
  little : Uniform (smallCompl F k) l
  pay : q F = boundaryRank (large F k) + boundaryRank (smallCompl F k)
  tight : A.card + q F = width (n-1)

theorem rank_up (h : Rigid P A F s i k l) :
    boundaryRank (large F k) + A.card ≤ boundaryRank (large F k ∪ A) := by
  apply private_rank
  intro X hx
  obtain ⟨hi,hp⟩ := h.tags.priv X hx
  refine ⟨i X,hi,?_,fun Y hy => hp Y (h.hyp.active_sub hy)⟩
  intro Y hy hs
  have hf : Y ∈ F := (mem_filter.mp hy).1
  exact disjoint_left.mp h.hyp.separate hx (hp Y (h.hyp.free_sub hf) hs ▸ hf)

theorem dualTag_erase {M : Face n} (hm : i M ∈ M) :
    (dualTag i M).erase (i M) = Mᶜ := by
  ext j
  by_cases hj : j = i M
  · subst j; simp [hm]
  · simp [dualTag,hj]

theorem rank_down (h : Rigid P A F s i k l) :
    boundaryRank (smallCompl F k) + A.card ≤
      boundaryRank (smallCompl F k ∪ A.image (dualTag i)) := by
  have hc : (A.image (dualTag i)).card = A.card := by
    apply card_image_of_injOn
    intro M hm N hn he
    have eq : M.erase (i M) = N.erase (i N) := compl_injective he
    exact ((h.tags.priv M hm).2 N (h.hyp.active_sub hn) (eq ▸ erase_subset _ _)).symm
  rw [← hc]
  apply private_rank
  intro X hx
  obtain ⟨M,hm,rfl⟩ := mem_image.mp hx
  have he := dualTag_erase (h.tags.priv M hm).1
  refine ⟨i M,by simp [dualTag],?_,?_⟩
  · intro Y hy hs
    obtain ⟨N,hn,rfl⟩ := mem_image.mp hy
    rw [he,← compl_eq_univ_sdiff] at hs
    have hf : N ∈ F := (mem_filter.mp hn).1
    have eq := h.hyp.antichain N (h.hyp.free_sub hf) M (h.hyp.active_sub hm)
      (compl_subset_compl.mp hs)
    exact disjoint_left.mp h.hyp.separate hm (eq ▸ hf)
  · intro Y hy hs
    obtain ⟨N,hn,rfl⟩ := mem_image.mp hy
    rw [he] at hs
    have eq := (h.tags.priv N hn).2 M (h.hyp.active_sub hm) (compl_subset_compl.mp hs)
    rw [eq]

theorem uniform_dual (h : Rigid P A F s i k l) :
    Uniform (A.image (dualTag i)) l := by
  intro X hx
  obtain ⟨M,hm,rfl⟩ := mem_image.mp hx
  rw [dualTag,card_compl,Fintype.card_fin,card_erase_of_mem (h.tags.priv M hm).1,h.act M hm]
  have := h.bal.sum
  have := h.bal.kp
  omega

def missing (P : Family n) (s : Face n) (k : ℕ) : Family n :=
  (fullGrade n (k-1)).filter fun X => s ⊆ X ∧ ∀ M ∈ P, X ⊆ M → M.card < k

theorem missing_rank (o : Fin n) (h : Rigid P A F s i k l) :
    boundaryRank (smallCompl F k ∪ (missing P s k).image (·ᶜ)) ≤
      boundaryRank (smallCompl F k) := by
  have h1 := h.bal.sum
  have h2 := h.bal.kp
  have h3 := h.bal.lp
  have hu : Uniform ((missing P s k).image (·ᶜ)) l := by
    intro X hx
    obtain ⟨M,hm,rfl⟩ := mem_image.mp hx
    rw [card_compl,Fintype.card_fin,mem_fullGrade.mp (mem_filter.mp hm).1]
    omega
  have ho : Orth (large F k ∪ A) (smallCompl F k ∪ (missing P s k).image (·ᶜ)) := by
    intro X hx Y hy hs
    have hxp : X ∈ P := (mem_union.mp hx).elim
      (fun hx => h.hyp.free_sub (mem_filter.mp hx).1) (fun hx => h.hyp.active_sub hx)
    have hc := uniform_union h.big h.act X hx
    rcases mem_union.mp hy with hy | hy
    · obtain ⟨M,hm,rfl⟩ := mem_image.mp hy
      rw [← compl_eq_univ_sdiff,compl_compl] at hs
      obtain ⟨hf,hl⟩ := mem_filter.mp hm
      rw [h.hyp.antichain M (h.hyp.free_sub hf) X hxp hs] at hl
      omega
    · obtain ⟨M,hm,rfl⟩ := mem_image.mp hy
      rw [compl_compl] at hs
      have ht := (mem_filter.mp hm).2.2 X hxp hs
      omega
  have hh := pair_bound o h1 (uniform_union h.big h.act) (uniform_union h.little hu) ho
  rw [balanced_width h.bal,← h.tight,h.pay] at hh
  have := rank_up h
  omega

theorem missing_size (o : Fin n) (h : Rigid P A F s i k l) :
    (missing P s k).card + boundaryRank (smallCompl F k) ≤
      boundaryRank (smallCompl F k) + 2 ∧
    (2 ≤ (missing P s k).card → 2*l ≤ boundaryRank (smallCompl F k) + 1) := by
  let B := (missing P s k).image (·ᶜ)
  let C := smallCompl F k
  have hc : B.card = (missing P s k).card := card_image_of_injective _ compl_injective
  have hd : Disjoint C B := by
    apply disjoint_left.mpr
    intro X hx hy
    obtain ⟨M,hm,rfl⟩ := mem_image.mp hx
    obtain ⟨N,hn,he⟩ := mem_image.mp hy
    rw [← compl_eq_univ_sdiff] at he
    exact h.hyp.no_free M (mem_filter.mp hm).1 ((compl_injective he) ▸ (mem_filter.mp hn).2.1)
  have hb : Uniform B l := by
    intro X hx
    obtain ⟨M,hm,rfl⟩ := mem_image.mp hx
    rw [card_compl,Fintype.card_fin,mem_fullGrade.mp (mem_filter.mp hm).1]
    have := h.bal.sum
    have := h.bal.kp
    omega
  have hu : Uniform (C ∪ B) l := uniform_union h.little hb
  have hr : boundaryRank (C ∪ B) ≤ boundaryRank C := missing_rank o h
  have hp : boundaryRank C ≤ n-1 := by
    have he : q F = boundaryRank (large F k) + boundaryRank C := h.pay
    have := q_dim F
    omega
  have hz := nullity_two o hu h.bal.lp h.bal.ll (hr.trans hp)
  have hu' := card_union_of_disjoint hd
  have := rank_nullity C
  constructor
  · omega
  · intro h2
    have h' := nullity_test o hu (m := 2) (by omega)
    norm_num [Nat.choose] at h'
    change 2*l ≤ boundaryRank C + 1
    omega

end FacetCount
end

section
namespace FacetCount
open Finset
variable {n k l j : ℕ} {P A T F : Family n} {s : Face n} {i : Face n → Fin n}

def CrossIncomp (T F : Family n) : Prop :=
  (∀ X ∈ T, ∀ Y ∈ F, ¬ Y ⊆ X) ∧ (∀ X ∈ T, ∀ Y ∈ F, ¬ X ⊆ Y)

theorem plus_cross (h : Hypotheses P A F s) (k : ℕ) :
    CrossIncomp (above A k) (large F k) := by
  constructor <;> intro X hx Y hy hs
  · have ha := (mem_filter.mp hx).1
    have hf := (mem_filter.mp hy).1
    have e := h.antichain Y (h.free_sub hf) X (h.active_sub ha) hs
    exact disjoint_left.mp h.separate ha (e ▸ hf)
  · have ha := (mem_filter.mp hx).1
    have hf := (mem_filter.mp hy).1
    have e := h.antichain X (h.active_sub ha) Y (h.free_sub hf) hs
    exact disjoint_left.mp h.separate (e ▸ ha) hf

theorem minus_cross (h : Hypotheses P A F s) (t : Tags P A s i) (k : ℕ) :
    CrossIncomp (negActive A i k) (smallCompl F k) := by
  constructor <;> intro X hx Y hy hs <;>
    obtain ⟨M,hm,rfl⟩ := mem_image.mp hx <;>
    obtain ⟨N,hn,rfl⟩ := mem_image.mp hy <;>
    rw [dualTag,← compl_eq_univ_sdiff,compl_subset_compl] at hs
  · have ha := (mem_filter.mp hm).1
    have hf := (mem_filter.mp hn).1
    have e := (t.priv M ha).2 N (h.free_sub hf) hs
    exact disjoint_left.mp h.separate ha (e ▸ hf)
  · have ha := (mem_filter.mp hm).1
    have hf := (mem_filter.mp hn).1
    have e := h.antichain N (h.free_sub hf) M (h.active_sub ha) (hs.trans (erase_subset _ _))
    exact disjoint_left.mp h.separate ha (e ▸ hf)

theorem entry_sample (o : Fin n) (h : EntryList P T j) (hj : 0 < j) (hn : n ≤ 2*j) :
    ∃ D : Family n, Uniform D j ∧ (∀ X ∈ D, o ∉ X) ∧ D.card = T.card ∧
      (shadow D).card ≤ boundaryRank (level P j) := by
  obtain ⟨B,hu,ho,ht,hb⟩ := entry_shadow o h hn hj
  obtain ⟨D,hd,hc⟩ := exists_subset_card_eq ht
  exact ⟨D,fun X hx => hu X (hd hx),fun X hx => ho X (hd hx),hc,
    (card_le_card (shadow_mono hd)).trans hb⟩

theorem large_payment (o : Fin n) (hj : 5 ≤ j) (hn : n ≤ 2*j) (h : EntryList (T ∪ F) T j)
    (hs : CrossIncomp T F) (half : n = 2*j → 2*T.card ≤ (n-1).choose j)
    (hr : boundaryRank (level (T ∪ F) j) ≤ T.card + (n-1)) (ht : T.Nonempty) :
    boundaryRank (level F j) + T.card < boundaryRank (level (T ∪ F) j) := by
  obtain ⟨D,hu,ho,hc,hd⟩ := entry_sample o h (by omega) hn
  rcases small_outer o hu ho hj hn (by rw [hc];exact half) (by omega) with hle | he
  · exact pay_normal o hj ht h.high hs.1 hs.2 (by omega)
  · obtain ⟨rfl,rfl,he,_⟩ := he
    exact pay_ten o h (by omega) hs.1 hs.2 (by omega)

theorem nonstrict_payment (o : Fin n) (hj : 5 ≤ j) (hn : n ≤ 2*j)
    (h : EntryList (T ∪ F) T j) (hs : CrossIncomp T F)
    (half : n = 2*j → 2*T.card ≤ (n-1).choose j)
    (hr : boundaryRank (level (T ∪ F) j) ≤ T.card + (n-1)) :
    boundaryRank (level F j) + T.card ≤ boundaryRank (level (T ∪ F) j) ∧
    (boundaryRank (level (T ∪ F) j) ≤ boundaryRank (level F j) + T.card → T = ∅) := by
  by_cases ht : T.Nonempty
  · have hh := large_payment o hj hn h hs half hr ht
    exact ⟨hh.le,fun h' => (hh.not_ge h').elim⟩
  · simp [not_nonempty_iff_eq_empty.mp ht]

theorem at_middle (hn : 9 ≤ n) (o : Fin n) (h : Hypotheses P A F s) (t : Tags P A s i)
    (b : Balanced A k l) (bad : width (n-1) ≤ A.card + q F) :
    Uniform A k ∧ A.card + q F = width (n-1) ∧ q F = splitPrice F k := by
  obtain ⟨hw,hp,hm,hc⟩ := budget o h t b
  have hq := q_dim F
  have hk := b.kp
  have hl := b.lp
  have hb := b.sum
  have hk' := b.kl
  have hl' := b.ll
  have hp' : n = 2*k → 2*(above A k).card ≤ (n-1).choose k := by
    intro he
    rw [Nat.choose_symm_of_eq_add (show n-1 = k+(k-1) by omega),balanced_width b]
    exact (b.kb he).trans hw
  have hm' : n = 2*l → 2*(negActive A i k).card ≤ (n-1).choose l := by
    intro he
    rw [neg_card h t k,show l=k-1 by omega,balanced_width b]
    exact (b.lb he).trans hw
  have hdp : boundaryRank (level (plus A F k) k) ≤ (above A k).card + (n-1) := by omega
  have hdm : boundaryRank (level (minus A F i k) l) ≤ (negActive A i k).card + (n-1) := by omega
  obtain ⟨ap,ep⟩ := nonstrict_payment o (by omega : 5 ≤ k) hk'
    (plus_list h t k) (plus_cross h k) hp' hdp
  obtain ⟨am,em⟩ := nonstrict_payment o (by omega : 5 ≤ l) hl'
    (minus_list h t hb) (minus_cross h t k) hm' hdm
  have hs := q_split F (k := k) (by omega) (by omega)
  unfold splitPrice splitWith at hs ⊢
  rw [show n-k+1=l by omega] at hs ⊢
  unfold plus minus at hc
  have ea := ep (by omega)
  have eb := em (by omega)
  have eb' := neg_card h t k
  rw [eb,card_empty] at eb'
  refine ⟨?_,by omega,by omega⟩
  intro X hx
  have ha : ¬k < X.card := fun ht =>
    notMem_empty X (ea ▸ (show X ∈ above A k from mem_filter.mpr ⟨hx,ht⟩))
  have hb' : ¬ X.card < k := fun ht =>
    notMem_empty X ((card_eq_zero.mp eb'.symm) ▸ (show X ∈ below A k from mem_filter.mpr ⟨hx,ht⟩))
  omega

end FacetCount
end

section
namespace FacetCount
open Finset
variable {n k l j : ℕ} {P A F T : Family n} {s : Face n} {i : Face n → Fin n}

structure FreeOK (F : Family n) (j : ℕ) : Prop where
  low : ∀ X ∈ F, j ≤ X.card
  anti : ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y → X = Y

theorem big_ok (h : Hypotheses P A F s) (k : ℕ) : FreeOK (large F k) k := by
  refine ⟨fun X hx => (mem_filter.mp hx).2,?_⟩
  intro X hx Y hy
  exact h.antichain X (h.free_sub (mem_filter.mp hx).1) Y (h.free_sub (mem_filter.mp hy).1)

theorem little_ok (h : Hypotheses P A F s) (hs : k+l=n+1) : FreeOK (smallCompl F k) l := by
  constructor
  · intro X hx
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hx
    have ht := (mem_filter.mp hy).2
    rw [← compl_eq_univ_sdiff,card_compl,Fintype.card_fin]
    omega
  · intro X hx Y hy he
    obtain ⟨M,hm,rfl⟩ := mem_image.mp hx
    obtain ⟨N,hn,rfl⟩ := mem_image.mp hy
    rw [← compl_eq_univ_sdiff,← compl_eq_univ_sdiff,compl_subset_compl] at he
    rw [h.antichain N (h.free_sub (mem_filter.mp hn).1) M
      (h.free_sub (mem_filter.mp hm).1) he]

theorem free_count (F : Family n) (k : ℕ) :
    (large F k).card + (smallCompl F k).card = F.card := by
  have he : smallCompl F k = (F.filter fun X => ¬ k ≤ X.card).image (·ᶜ) := by
    simp [smallCompl,compl_eq_univ_sdiff]
  rw [he,card_image_of_injective _ compl_injective]
  exact card_filter_add_card_filter_not _

theorem list_account (f : FreeOK F j) (_h : EntryList (T ∪ F) T j)
    (hs : CrossIncomp T F) (hu : Uniform T (j+1))
    (hf : ∀ X ∈ F, X.card ≤ j+1) :
    let m := (level (T ∪ F) (j+1)).card
    let v := (level (T ∪ F) j).card
    T.card ≤ m ∧ (shadow (level (T ∪ F) (j+1))).card + F.card + T.card ≤ v + m := by
  let G := F.filter fun X => X.card = j
  let H := level F (j+1)
  have he : F.filter (fun X => ¬ X.card = j) = H := by
    ext X
    rw [mem_filter,show H = level F (j+1) from rfl,mem_level]
    constructor
    · rintro ⟨hx,hn⟩
      have := hf X hx
      have := f.low X hx
      exact ⟨X,hx,Subset.rfl,by omega⟩
    · rintro ⟨M,hm,hxm,hc⟩
      have eq := eq_of_subset_of_card_le hxm ((hf M hm).trans hc.ge)
      exact ⟨eq.symm ▸ hm,by omega⟩
  have hh := card_filter_add_card_filter_not (s := F) (fun X => X.card = j)
  rw [he] at hh
  have em : (level (T ∪ F) (j+1)).card = T.card + H.card := by
    rw [level_union,level_same hu,card_union_of_disjoint (top_disjoint hu hs.2)]
  have hd : Disjoint G (shadow (level (T ∪ F) (j+1))) := by
    apply disjoint_left.mpr
    intro X hx hy
    obtain ⟨hx,hc⟩ := mem_filter.mp hx
    obtain ⟨Y,hy,hxy,_⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hy
    obtain ⟨M,hm,hym,hcy⟩ := mem_level.mp hy
    rcases mem_union.mp hm with ha | hb
    · exact hs.1 M ha X hx (hxy.trans hym)
    · have heq := f.anti X hx M hb (hxy.trans hym)
      have hle := card_le_card hym
      rw [← heq] at hle
      omega
  have sub : G ∪ shadow (level (T ∪ F) (j+1)) ⊆ level (T ∪ F) j := by
    apply union_subset _ (shadow_level _ _)
    intro X hx
    obtain ⟨hm,hc⟩ := mem_filter.mp hx
    exact mem_level.mpr ⟨X,mem_union_right _ hm,Subset.rfl,hc⟩
  have hc := card_le_card sub
  rw [card_union_of_disjoint hd] at hc
  change G.card + H.card = F.card at hh
  dsimp only
  omega

theorem free_only (f : FreeOK F j) (hm : (level F (j+1)).card = 0) : Uniform F j := by
  intro X hx
  refine le_antisymm ?_ (f.low X hx)
  by_contra! hgt
  have hp : 0 < X.card.choose (j+1) := Nat.choose_pos hgt
  have hc := full_subset (j := j+1) hx
  omega

theorem pure_deficit (o : Fin n) (f : FreeOK F j) (hj : 5 ≤ j) (hn : n ≤ 2*j)
    (hr : boundaryRank (level F j) ≤ n-1) :
    F.card ≤ boundaryRank (level F j) + 2 ∧
    (boundaryRank (level F j) ≤ F.card + 2 → Uniform F j) := by
  have hnull := nullity_two o (uniform_level F j) (by omega) hn hr
  have ht := two_levels F j
  have hnext := nullity_below o (uniform_level F (j+1)) (by omega)
  have hm : (level F (j+1)).card ≤ 2 := by omega
  by_cases hzero : (level F (j+1)).card = 0
  · have u := free_only f hzero
    rw [level_same u] at hnull ⊢
    exact ⟨hnull,fun _ => u⟩
  have hf : ∀ X ∈ F, X.card ≤ j+1 := no_larger (by omega)
  have hc := list_account (T := ∅) f
    ⟨empty_subset _,by simp,by simp⟩ ⟨by simp,by simp⟩ (by intro X hx; simp at hx) hf
  simp only [empty_union,card_empty,Nat.add_zero] at hc
  have ho := overlap_bound (uniform_level F (j+1))
  have ha : (level F (j+1)).card = 1 ∨ (level F (j+1)).card = 2 := by omega
  have hcost : F.card + 2 < boundaryRank (level F j) := by
    rcases ha with ha | ha <;> rw [ha] at ho <;> norm_num [Nat.choose] at ho <;> omega
  exact ⟨by omega,fun h => (hcost.not_ge h).elim⟩

theorem rigid_large (hn : 9 ≤ n) (o : Fin n) (h : Hypotheses P A F s)
    (t : Tags P A s i) (b : Balanced A k l) (bad : width (n-1) ≤ A.card + q F) :
    Rigid P A F s i k l := by
  obtain ⟨ua,ht,hq⟩ := at_middle hn o h t b bad
  have hk := b.kl
  have hl := b.ll
  have hs := b.sum
  unfold splitPrice splitWith at hq
  rw [show n-k+1=l by omega] at hq
  have hd := q_dim F
  have hf := q_count F
  have hc := free_count F k
  obtain ⟨hlp,hub⟩ := pure_deficit o (big_ok h k) (by omega) hk (by omega)
  obtain ⟨hlm,hul⟩ := pure_deficit o (little_ok h hs) (by omega) hl (by omega)
  have ub := hub (by omega)
  have ul := hul (by omega)
  rw [level_same ub,level_same ul] at hq
  exact ⟨h,t,b,ua,ub,ul,hq,ht⟩

end FacetCount
end

section
namespace FacetCount
open Finset
variable {n j : ℕ}

/-- Integer lower shadow bound with a bounded search for each full block. -/
def kk (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, t =>
    if t = 0 then 0 else
    let v := Nat.findGreatest (fun w => w.choose (j+1) ≤ t) n
    v.choose j + kk n j (t - v.choose (j+1))

theorem kk_zero (n j : ℕ) : kk n j 0 = 0 := by
  cases j <;> simp [kk]

theorem uniform_card {D : Family n} (h : Uniform D j) : D.card ≤ n.choose j := by
  have h' : D ⊆ fullGrade n j := fun X hx => mem_fullGrade.mpr (h X hx)
  simpa [fullGrade] using card_le_card h'

theorem kk_exact {D : Family n} (h : Uniform D j) :
    kk n j D.card ≤ (shadow D).card := by
  induction j generalizing D with
  | zero => simp [kk]
  | succ j ih =>
    by_cases ht : D.card = 0
    · simp [ht,kk_zero]
    have hu := uniform_card h
    have hj : j+1 ≤ n := by
      by_contra! hn
      rw [Nat.choose_eq_zero_of_lt hn] at hu
      omega
    let p := fun w : ℕ => w.choose (j+1) ≤ D.card
    let v := Nat.findGreatest p n
    have pp : p (j+1) := by unfold p; rw [Nat.choose_self]; omega
    have hvj : j+1 ≤ v := Nat.le_findGreatest hj pp
    have hvn : v ≤ n := Nat.findGreatest_le n
    have hlo : v.choose (j+1) ≤ D.card := Nat.findGreatest_spec hj pp
    rw [kk,if_neg ht]
    change v.choose j + kk n j (D.card - v.choose (j+1)) ≤ _
    by_cases he : v=n
    · rw [he,Nat.sub_eq_zero_of_le hu,kk_zero,add_zero]
      rw [he] at hlo
      have h' := kruskal_katona_lovasz_form (𝒜 := D) (i := 1)
        (by omega : 1 ≤ j+1) hj le_rfl (fun X hx => h X hx) hlo
      simpa using h'
    have hhi : D.card ≤ (v+1).choose (j+1) := by
      by_contra! hgt
      have hle : v+1 ≤ v := Nat.le_findGreatest (P := p) (by omega : v+1 ≤ n) hgt.le
      omega
    obtain ⟨L,hL,_,hc,hs⟩ := block_shadow (by omega) hvj (by omega) h hlo hhi
    rw [show D.card - v.choose (j+1) = L.card by omega]
    exact (Nat.add_le_add_left (ih hL) _).trans hs

theorem kk_lower {D : Family n} (h : Uniform D j) {t : ℕ} (ht : t ≤ D.card) :
    kk n j t ≤ (shadow D).card := by
  obtain ⟨E,he,hc⟩ := exists_subset_card_eq ht
  rw [← hc]
  exact (kk_exact (D := E) (j := j) (fun X hx => h X (he hx))).trans
    (card_le_card (shadow_mono he))

end FacetCount
end

section
namespace FacetCount

/-- Proposed nullity upper bounds. Each use is certified by a strict shadow test. -/
def cap (j r : ℕ) : ℕ :=
  if j = 3 then
    if r < 3 then 0 else if r < 5 then 1 else if r < 6 then 2 else 4
  else if j = 4 then
    if r < 4 then 0 else if r < 7 then 1 else if r < 9 then 2 else if r < 10 then 3
    else if r < 13 then 5 else if r < 15 then 6 else if r < 16 then 7
    else if r < 18 then 9 else if r < 19 then 10 else if r < 20 then 12 else 15
  else if r < 5 then 0 else if r < 9 then 1 else 2

def exception6 (n j t s : ℕ) : Bool :=
  n == 6 && j == 3 && t == 1 && s == 5

def checkM (n j t s m : ℕ) : Bool :=
  let z := cap j (t+s)
  let w := kk n (j+1) m
  decide (m = 0 ∨ m < t ∨ t+s+z < w ∨
    m+z+(if s+2 ≤ j then 2 else 0) < w ∨ (exception6 n j t s = true ∧ m = 1))

def checkU (n j t s u : ℕ) : Bool :=
  decide (u = 0 ∨ cap j (t+s) + u < kk n (j+1) u + t ∨ exception6 n j t s = true)

def checkT (n j t s : ℕ) : Bool :=
  let r := t+s
  let z := cap j r
  if decide (width (n-1) < t+s) || (2*j == n && decide (width (n-1) < 2*t+s)) || decide (r < kk n j t) then true
  else decide (r < kk n j (z+1) ∧ z < t+(j+1)) &&
    (List.range (t+1)).all (checkU n j t s) &&
    (List.range (z+1)).all (checkM n j t s)

def checkSide (n j : ℕ) : Bool :=
  (List.range n).all fun s => (List.range ((n-1).choose j + 1)).all fun t => checkT n j t s



set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem cert53 : checkSide 5 3 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem cert63 : checkSide 6 3 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem cert64 : checkSide 6 4 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem cert74 : checkSide 7 4 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem cert84 : checkSide 8 4 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem cert85 : checkSide 8 5 = true := by decide +kernel

end FacetCount
end

section
namespace FacetCount
open Finset
variable {n j t s m u : ℕ}

def Tiny (n j : ℕ) : Prop := 5 ≤ n ∧ n ≤ 8 ∧ n ≤ 2*j ∧ 2*j ≤ n+2

theorem cert_valid (h : Tiny n j) : checkSide n j = true := by
  unfold Tiny at h
  have hh : (n=5 ∧ j=3) ∨ (n=6 ∧ j=3) ∨ (n=6 ∧ j=4) ∨
      (n=7 ∧ j=4) ∨ (n=8 ∧ j=4) ∨ (n=8 ∧ j=5) := by omega
  rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact cert53
  · exact cert63
  · exact cert64
  · exact cert74
  · exact cert84
  · exact cert85

structure Row (n j t s : ℕ) : Prop where
  tiny : Tiny n j
  slack : s < n
  bound : t ≤ (n-1).choose j
  total : t+s ≤ width (n-1)
  half : 2*j=n → 2*t+s ≤ width (n-1)
  shadow : kk n j t ≤ t+s

theorem Row.valid (r : Row n j t s) : checkT n j t s = true := by
  have h := cert_valid r.tiny
  unfold checkSide at h
  exact List.all_eq_true.mp (List.all_eq_true.mp h s (List.mem_range.mpr r.slack))
    t (List.mem_range.mpr (Nat.lt_succ_of_le r.bound))

theorem Row.unpack (r : Row n j t s) :
    (t+s < kk n j (cap j (t+s)+1) ∧ cap j (t+s) < t+(j+1)) ∧
    (∀ u ≤ t, checkU n j t s u = true) ∧
    (∀ m ≤ cap j (t+s), checkM n j t s m = true) := by
  have hh := r.valid
  have hs := r.shadow
  have hb := r.half
  have ht := r.total
  unfold checkT at hh
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hh
  split at hh
  · omega
  · simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,Nat.lt_succ_iff] at hh
    exact ⟨hh.1.1,hh.1.2,hh.2⟩

theorem Row.nullity (r : Row n j t s) (o : Fin n)
    {D : Family n} (hu : Uniform D j) (hr : boundaryRank D = t+s) :
    D.card ≤ t+s+cap j (t+s) := by
  obtain ⟨B,hb,_,he,hs⟩ := nullity_shadow o D
  by_contra! h
  have hd := kk_lower (D := B) (j := j) (fun X hx => hu X (hb hx))
    (show cap j (t+s)+1 ≤ B.card by omega)
  have := r.unpack.1.1
  omega

theorem Row.high (r : Row n j t s) (hu : u ≤ t)
    (hh : kk n (j+1) u + t ≤ cap j (t+s) + u) :
    u = 0 ∨ (n = 6 ∧ j = 3 ∧ t = 1 ∧ s = 5) := by
  have hc := r.unpack.2.1 u hu
  simp only [checkU,decide_eq_true_eq,exception6,Bool.and_eq_true,beq_iff_eq] at hc
  omega

theorem Row.mass (r : Row n j t s) (hm : m ≤ cap j (t+s)) (ht : t ≤ m)
    (hw : kk n (j+1) m ≤ t+s+cap j (t+s)) :
    m = 0 ∨ m + cap j (t+s) + (if s+2 ≤ j then 2 else 0) < kk n (j+1) m ∨
      (n = 6 ∧ j = 3 ∧ t = 1 ∧ s = 5 ∧ m = 1) := by
  have hh := r.unpack.2.2 m hm
  simp only [checkM,decide_eq_true_eq,exception6,Bool.and_eq_true,beq_iff_eq] at hh
  omega

end FacetCount
end

section
namespace FacetCount
open Finset Module
variable {n j : ℕ} {D : Family n}

def avoid (D : Family n) (a : Fin n) := D.filter fun X => a ∉ X
def through (D : Family n) (a : Fin n) := D.filter fun X => a ∈ X
def atVertex (D : Family n) (a : Fin n) := (through D a).image fun X => X.erase a

def contractLin (a : Fin n) : Chain n →ₗ[ZMod 2] Chain n where
  toFun := cutAt a
  map_add' x y := by ext X; by_cases h : a ∈ X <;> simp [cutAt,h]
  map_smul' x y := by ext X; by_cases h : a ∈ X <;> simp [cutAt,h]

theorem contract_column {a : Fin n} {X : Face n} (ha : a ∈ X) :
    contractLin a (column X) = column (X.erase a) := by
  funext Y
  change cutAt a (column X) Y = _
  by_cases hy : a ∈ Y
  · have h : ¬ Y ⊆ X.erase a := fun e => notMem_erase a X (e hy)
    simp [cutAt,hy,column,h]
  · have h₁ : insert a Y ⊆ X ↔ Y ⊆ X.erase a := by
      rw [insert_subset_iff,subset_erase]
      simp [ha,hy]
    have h₂ : (insert a Y).card + 1 = X.card ↔ Y.card + 1 = (X.erase a).card := by
      rw [card_insert_of_notMem hy]
      have := card_erase_add_one ha
      omega
    simp only [cutAt,hy,if_false,column,h₁,h₂]

theorem vertex_split (D : Family n) (a : Fin n) :
    boundaryRank (avoid D a) + boundaryRank (atVertex D a) ≤ boundaryRank D := by
  let f := (contractLin a).comp (colSpace D).subtype
  have h₁ : colSpace (avoid D a) ≤ (LinearMap.ker f).map (colSpace D).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨X,hx,rfl⟩
    obtain ⟨hX,hn⟩ := mem_filter.mp hx
    refine ⟨⟨_,column_mem hX⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
    ext Y
    change cutAt a (column X) Y = 0
    have he : ¬ insert a Y ⊆ X := fun h => hn (h (mem_insert_self _ _))
    simp [cutAt,column,he]
  have h₂ : colSpace (atVertex D a) ≤ LinearMap.range f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨Y,hy,rfl⟩
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hm,ha⟩ := mem_filter.mp hx
    exact ⟨⟨_,column_mem hm⟩,contract_column ha⟩
  have h₃ := Submodule.finrank_mono h₁
  rw [Submodule.finrank_map_subtype_eq] at h₃
  have h₄ := Submodule.finrank_mono h₂
  have h₅ := f.finrank_range_add_finrank_ker
  rw [rank_colSpace,rank_colSpace,rank_colSpace]
  omega

theorem degree_sum (hu : Uniform D j) :
    ∑ a : Fin n, (through D a).card = D.card * j := by
  simp only [through,card_filter]
  rw [sum_comm]
  have he (X : Face n) (hx : X ∈ D) : (∑ i : Fin n, if i ∈ X then 1 else 0 : ℕ) = j := by
    rw [← card_filter]
    simpa using hu X hx
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,Nat.cast_id]

theorem low_degree (o : Fin n) (hu : Uniform D j) :
    ∃ a : Fin n, n * (through D a).card ≤ D.card * j := by
  obtain ⟨a,_,hh⟩ := exists_min_image (univ : Finset (Fin n)) (fun i => (through D i).card)
    ⟨o,mem_univ _⟩
  refine ⟨a,?_⟩
  have he := sum_le_sum hh
  simpa [degree_sum hu] using he

theorem vertex_counts (a : Fin n) (D : Family n) :
    (avoid D a).card + (atVertex D a).card = D.card ∧
    (atVertex D a).card = (through D a).card := by
  have he : (atVertex D a).card = (through D a).card := by
    apply card_image_of_injOn
    intro X hx Y hy e
    exact (insert_erase (mem_filter.mp hx).2).symm.trans
      ((congrArg (insert a) e).trans (insert_erase (mem_filter.mp hy).2))
  refine ⟨?_,he⟩
  rw [he,add_comm]
  exact card_filter_add_card_filter_not _

theorem kk_test (o : Fin n) (h : Uniform D j) {m : ℕ}
    (hm : boundaryRank D + m ≤ D.card) : kk n j m ≤ boundaryRank D := by
  obtain ⟨B,hb,_,he,hs⟩ := nullity_shadow o D
  exact (kk_lower (D := B) (j := j) (fun X hx => h X (hb hx)) (by omega)).trans hs

theorem six_omit {D : Family 6} (h : Uniform D 3) (hl : 9 ≤ D.card) (hu : D.card ≤ 10)
    (hr : boundaryRank D ≤ 6) : ∃ a : Fin 6, ∀ X ∈ D, a ∉ X := by
  obtain ⟨a,hd⟩ := low_degree 0 h
  refine ⟨a,?_⟩
  have hs := vertex_split D a
  obtain ⟨he,he'⟩ := vertex_counts a D
  have hv : Uniform (atVertex D a) 2 := by
    intro Y hy
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hm,ha⟩ := mem_filter.mp hx
    rw [card_erase_of_mem ha,h X hm]
  have ha : Uniform (avoid D a) 3 := fun X hx => h X (mem_filter.mp hx).1
  intro X hx ham
  have hp := card_pos.mpr (show (through D a).Nonempty from ⟨X,mem_filter.mpr ⟨hx,ham⟩⟩)
  have h₁ : 1 ≤ boundaryRank (atVertex D a) := by
    by_contra! hh
    have := kk_test 0 hv (m := 1) (by omega)
    have hk : kk 6 2 1 = 2 := by decide +kernel
    omega
  have h₂ : 2 ≤ (atVertex D a).card → 2 ≤ boundaryRank (atVertex D a) := by
    intro h'
    by_contra! hh
    have := kk_test 0 hv (m := 1) (by omega)
    have hk : kk 6 2 1 = 2 := by decide +kernel
    omega
  have h₃ : 4 ≤ (atVertex D a).card → 3 ≤ boundaryRank (atVertex D a) := by
    intro h'
    by_contra! hh
    have := kk_test 0 hv (m := 2) (by omega)
    have hk : kk 6 2 2 = 3 := by decide +kernel
    omega
  have ha₁ := fun ht : boundaryRank (avoid D a) + 3 ≤ (avoid D a).card =>
    kk_test 0 ha ht
  have ha₂ := fun ht : boundaryRank (avoid D a) + 2 ≤ (avoid D a).card =>
    kk_test 0 ha ht
  have hk₁ : kk 6 3 3 = 6 := by decide +kernel
  have hk₂ : kk 6 3 2 = 5 := by decide +kernel
  omega

end FacetCount
end

section
namespace FacetCount
open Finset
variable {n j s : ℕ} {T F : Family n}

noncomputable def sideRank (T F : Family n) (j : ℕ) := boundaryRank (level (T ∪ F) j)

structure SmallSide (T F : Family n) (j s : ℕ) : Prop where
  entries : EntryList (T ∪ F) T j
  freeOK : FreeOK F j
  cross : CrossIncomp T F
  row : Row n j T.card s
  rank : sideRank T F j = T.card + s

theorem build_side (o : Fin n) (e : EntryList (T ∪ F) T j) (f : FreeOK F j)
    (c : CrossIncomp T F) (ht : Tiny n j) (hs : s < n)
    (hr : sideRank T F j = T.card + s)
    (hw : T.card+s ≤ width (n-1)) (hh : 2*j=n → 2*T.card+s ≤ width (n-1)) :
    SmallSide T F j s := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ht
  obtain ⟨B,hu,ho,hc,hb⟩ := entry_sample o e (by omega) h₃
  have sub : B ⊆ (univ.erase o).powersetCard j := by
    intro X hx
    exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨subset_univ _,ho X hx⟩,hu X hx⟩
  have hbound := card_le_card sub
  rw [hc,card_powersetCard,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hbound
  have hkk := kk_exact hu
  rw [hc] at hkk
  unfold sideRank at hr
  exact ⟨e,f,c,⟨⟨h₁,h₂,h₃,h₄⟩,hs,hbound,hw,hh,by omega⟩,hr⟩

theorem small_next (o : Fin n) (h : SmallSide T F j s) :
    (level (T ∪ F) j).card ≤ T.card+s+cap j (T.card+s) ∧
    boundaryRank (level (T ∪ F) (j+1)) ≤ cap j (T.card+s) := by
  have hl := h.row.nullity o (uniform_level (T ∪ F) j) h.rank
  have hr := h.rank
  unfold sideRank at hr
  have := two_levels (T ∪ F) j
  omega

theorem uniform_or_six (o : Fin n) (h : SmallSide T F j s) :
    Uniform T (j+1) ∨ (n=6 ∧ j=3 ∧ T.card=1 ∧ s=5) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.row.tiny
  let U := T.filter fun X => j+2 ≤ X.card
  have he : EntryList (T ∪ F) U (j+1) := by
    refine ⟨fun _ hx => h.entries.sub (mem_filter.mp hx).1,
      fun _ hx => (mem_filter.mp hx).2,fun _ hx => h.entries.privateRows _ (mem_filter.mp hx).1⟩
  have desc := descend o h.entries.sub h.entries.privateRows (j+2) (by omega) (by omega)
  let B := pivots o (colSpace (level (T ∪ F) (j+2)))
  have hu : Uniform B (j+1) := pivots_uniform o (uniform_level _ _)
  have hsize : U.card ≤ B.card := by unfold B; rw [col_pivots];exact desc
  have hkk := kk_lower hu hsize
  have hinc := card_le_card (col_shadow o (level (T ∪ F) (j+2)))
  rw [col_pivots] at hinc
  have hm := active_level_bound (j := j+1) h.entries.sub h.entries.privateRows
  rw [show j+1+1=j+2 by omega] at hm
  have hnext := (small_next o h).2
  have hh := card_filter_add_card_filter_not (s := T) (fun X => j+2 ≤ X.card)
  have eq : (T.filter fun X => ¬ j+2 ≤ X.card) = T.filter fun X => X.card = j+1 := by
    ext X
    simp only [mem_filter]
    apply and_congr_right
    intro hx
    have := h.entries.high X hx
    omega
  rw [eq] at hh
  change U.card + _ = T.card at hh
  unfold B at hkk
  rcases h.row.high (show U.card ≤ T.card by omega) (by omega) with hz | hex
  · left
    intro X hx
    have hne : ¬ j+2 ≤ X.card := fun he =>
      notMem_empty X ((card_eq_zero.mp hz) ▸ (show X ∈ U from mem_filter.mpr ⟨hx,he⟩))
    have := h.entries.high X hx
    omega
  · exact Or.inr hex

theorem six_oversize {T F : Family 6} (h : SmallSide T F 3 5) (hc : T.card=1)
    (hnu : ¬ Uniform T 4) : F = ∅ := by
  obtain ⟨M,hm⟩ := card_eq_one.mp hc
  have hx : M ∈ T := by simp [hm]
  have hmc : 5 ≤ M.card := by
    have := h.entries.high M hx
    by_contra! he
    apply hnu
    intro Y hy
    rw [hm,mem_singleton] at hy
    rw [hy]
    omega
  have hmax := (small_next 0 h).1
  rw [hc] at hmax
  change (level (T ∪ F) 3).card ≤ 10 at hmax
  have sub : M.powersetCard 3 ⊆ level (T ∪ F) 3 :=
    fun X hX => mem_level.mpr ⟨M,mem_union_left _ hx,mem_powersetCard.mp hX⟩
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_powersetCard]
    exact hmax.trans (Nat.choose_le_choose 3 hmc))
  apply eq_empty_iff_forall_notMem.mpr
  intro Y hy
  apply h.cross.1 M hx Y hy
  intro a ha
  obtain ⟨Z,hz,hs,hc'⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr ha)
    (show ({a} : Face 6).card ≤ 3 by simp) (h.freeOK.low Y hy)
  have hz' : Z ∈ level (T ∪ F) 3 := mem_level.mpr ⟨Y,mem_union_right _ hy,hs,hc'⟩
  rw [← eq] at hz'
  exact (mem_powersetCard.mp hz').1 (singleton_subset_iff.mp hz)

theorem small_account (o : Fin n) (h : SmallSide T F j s) (hu : Uniform T (j+1)) :
    let m := (level (T ∪ F) (j+1)).card
    T.card ≤ m ∧ m ≤ cap j (T.card+s) ∧
      kk n (j+1) m ≤ T.card+s+cap j (T.card+s) ∧
      kk n (j+1) m + F.card ≤ s+cap j (T.card+s)+m := by
  have he := h.row.unpack.1.2
  have hr := rank_lower_free h.entries hu h.cross.2
  obtain ⟨h₁,h₂⟩ := small_next o h
  have hc := nullity_below o (uniform_level F (j+1)) (by omega)
  have hf := no_larger (P := F) (j := j+1) (by omega)
  have hs := list_account h.freeOK h.entries h.cross hu hf
  dsimp only at hs ⊢
  have hm : (level (T ∪ F) (j+1)).card = T.card + (level F (j+1)).card := by
    rw [level_union,level_same hu,card_union_of_disjoint (top_disjoint hu h.cross.2)]
  have hk := kk_exact (uniform_level (T ∪ F) (j+1))
  have hl := card_le_card (shadow_level (T ∪ F) j)
  omega

end FacetCount
end

section
namespace FacetCount
open Finset
variable {n j k l : ℕ} {P A F D : Family n} {s : Face n} {i : Face n → Fin n}

theorem rank_two_omit (a o : Fin n) (hne : o ≠ a) (h : ∀ X ∈ D, a ∉ X) :
    boundaryRank (level D 2) ≤ n-2 := by
  let B := level D 2
  have sub : pivots o (colSpace B) ⊆ ((univ.erase o).erase a).powersetCard 1 := by
    intro X hx
    have hc := pivots_uniform o (uniform_level D 2) X hx
    obtain ⟨z,hz,ho,hn,_⟩ := mem_pivots.mp hx
    obtain ⟨Y,hy,hxy,_⟩ := mem_shadow_iff_exists_mem_card_add_one.mp (span_support hz X hn)
    obtain ⟨M,hm,hym,_⟩ := mem_level.mp hy
    have ha : a ∉ X := fun e => h M hm (hym (hxy e))
    exact mem_powersetCard.mpr ⟨subset_erase.mpr
      ⟨subset_erase.mpr ⟨subset_univ _,ho⟩,ha⟩,hc⟩
  have hle := card_le_card sub
  rw [col_pivots,card_powersetCard,card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hne,mem_univ _⟩),
    card_erase_of_mem (mem_univ o),card_univ,Fintype.card_fin,Nat.choose_one_right] at hle
  exact hle

theorem q_omit (hn : 3 ≤ n) (a : Fin n) (h : ∀ X ∈ F, a ∉ X)
    (hbig : ∀ X ∈ F, 2 ≤ X.card) : q F ≤ n-2 := by
  have he : (univ.erase a).Nonempty := by
    rw [← card_pos,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨o,ho⟩ := he
  have hr := rank_two_omit a o (mem_erase.mp ho).1 h
  have hq := q_split F (k := 2) le_rfl (by omega)
  have sml : smallCompl F 2 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro X hx
    obtain ⟨Y,hy,_⟩ := mem_image.mp hx
    exact Nat.not_lt_of_ge (hbig Y (mem_filter.mp hy).1) (mem_filter.mp hy).2
  have lrg : large F 2 = F := filter_true_of_mem hbig
  unfold splitPrice splitWith at hq
  rw [sml,lrg] at hq
  have hzero := rank_nullity (level (∅ : Family n) (n-2+1))
  have eq : level (∅ : Family n) (n-2+1) = ∅ := by simp [level]
  rw [eq,card_empty] at hzero
  rw [eq] at hq
  omega

theorem large_min (h : Rigid P A F s i k l) : ∀ X ∈ F, 2 ≤ X.card := by
  intro X hx
  have hk := h.bal.kp
  by_cases hh : k ≤ X.card
  · omega
  have he := h.little Xᶜ (mem_image.mpr ⟨X,mem_filter.mpr ⟨hx,not_le.mp hh⟩,rfl⟩)
  rw [card_compl,Fintype.card_fin] at he
  have := h.bal.sum
  omega

theorem spare_count (o : Fin n) (h : Rigid P A F s i k l)
    (hmiss : 2 ≤ (missing P s k).card) (hsize : s.card+3 ≤ k) : k+2 < n := by
  have hk := h.bal.kp
  have hl := h.bal.lp
  have hn := h.bal.sum
  have ht := h.bal.ll
  have hq := q_dim F
  have he := h.pay
  have hm := (missing_size o h).2 hmiss
  by_contra! hc
  have hp := card_pos.mpr h.hyp.nonempty
  obtain ⟨a,ha⟩ := card_eq_one.mp (show s.card = 1 by omega)
  have hav : ∀ M ∈ F, a ∉ M := by
    intro M hM had
    exact h.hyp.no_free M hM (by rw [ha];exact singleton_subset_iff.mpr had)
  have := q_omit (by omega) a hav (large_min h)
  omega

end FacetCount
end

section
namespace FacetCount
open Finset
variable {n j s : ℕ} {T F : Family n}

/-- Normal case, strict count loss or a six-letter support restriction. -/
def Outcome (T F : Family n) (j s : ℕ) : Prop :=
  (T = ∅ ∧ Uniform F j ∧ F.card ≤ s+2 ∧ (s < j → F.card ≤ s)) ∨
  F.card + (if s+2 ≤ j then 2 else 0) < s ∨
  (n=6 ∧ j=3 ∧ s=5 ∧ Uniform F 3 ∧ ∃ a : Fin n, ∀ X ∈ F, a ∉ X)

theorem normal_side (o : Fin n) (h : SmallSide T F j s)
    (hm : (level (T ∪ F) (j+1)).card = 0) : Outcome T F j s := by
  have he : T = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro X hx
    have hh := full_subset (j := j+1) (mem_union_left F hx)
    have hp : 0 < X.card.choose (j+1) := Nat.choose_pos (h.entries.high X hx)
    omega
  subst T
  have hu : Uniform F j := free_only h.freeOK (by simpa using hm)
  have hr := h.rank
  simp only [sideRank,empty_union,card_empty,zero_add,level_same hu] at hr
  obtain ⟨hn,_,hl,_⟩ := h.row.tiny
  have hs := h.row.slack
  have hc := nullity_two o hu (by omega) hl (by omega)
  refine Or.inl ⟨rfl,hu,by omega,?_⟩
  intro hsj
  rw [nullity_below o hu (by omega),hr]

theorem six_side {T F : Family 6} (h : SmallSide T F 3 5)
    (ht : T.card = 1) (hm : (level (T ∪ F) 4).card = 1) (hf : 5 ≤ F.card) :
    Uniform F 3 ∧ ∃ a : Fin 6, ∀ X ∈ F, a ∉ X := by
  have hu : Uniform T 4 := by
    by_contra hnu
    have := six_oversize h ht hnu
    simp [this] at hf
  have eq : (level (T ∪ F) 4).card = T.card + (level F 4).card := by
    rw [level_union,level_same hu,card_union_of_disjoint (top_disjoint hu h.cross.2)]
  have uf : Uniform F 3 := free_only h.freeOK (by change (level F 4).card = 0; omega)
  have hr := h.rank
  unfold sideRank at hr
  have hh := list_account h.freeOK h.entries h.cross hu (fun X hx => by rw [uf X hx];decide)
  dsimp only at hh
  have hv := overlap_bound (uniform_level (T ∪ F) 4)
  rw [hm] at hv
  norm_num [Nat.choose] at hv
  have hc := (small_next 0 h).1
  rw [ht] at hc
  change (level (T ∪ F) 3).card ≤ 10 at hc
  have hh' : (shadow (level (T ∪ F) 4)).card + F.card + T.card ≤
      (level (T ∪ F) 3).card + (level (T ∪ F) 4).card := hh.2
  obtain ⟨a,ha⟩ := six_omit (uniform_level (T ∪ F) 3) (by omega) hc (by omega)
  refine ⟨uf,a,fun X hx => ha X ?_⟩
  exact mem_level.mpr ⟨X,mem_union_right _ hx,Subset.rfl,uf X hx⟩

theorem outcome (o : Fin n) (h : SmallSide T F j s) : Outcome T F j s := by
  by_cases hu : Uniform T (j+1)
  · obtain ⟨hm,hz,hw,hg⟩ := small_account o h hu
    rcases h.row.mass hz hm hw with he | hc | ⟨rfl,rfl,ht,rfl,he⟩
    · exact normal_side o h he
    · exact Or.inr (Or.inl (by omega))
    · by_cases hf : F.card < 5
      · exact Or.inr (Or.inl (by simpa using hf))
      exact Or.inr (Or.inr ⟨rfl,rfl,rfl,six_side h ht he (by omega)⟩)
  · obtain ⟨rfl,rfl,ht,rfl⟩ := (uniform_or_six o h).resolve_left hu
    have hf := six_oversize h ht hu
    exact Or.inr (Or.inl (by simp [hf]))

/-- Extract the price savings from the exceptional support restriction without
assuming anything about which of the two lists has threshold three. -/
theorem six_big {G : Family 6} (he : smallCompl G 3 = ∅)
    (_hu : Uniform (large G 3) 3) (ha : ∃ a : Fin 6, ∀ X ∈ large G 3, a ∉ X) :
    q G ≤ 4 := by
  have hb : ∀ X ∈ G, 3 ≤ X.card := by
    intro X hx
    by_contra! hh
    have hm : Xᶜ ∈ smallCompl G 3 := mem_image.mpr ⟨X,mem_filter.mpr ⟨hx,hh⟩,rfl⟩
    simp [he] at hm
  obtain ⟨a,h⟩ := ha
  exact q_omit (by decide) a (fun X hx => h X (mem_filter.mpr ⟨hx,hb X hx⟩))
    (fun X hx => by have := hb X hx; omega)

theorem six_small {G : Family 6} (he : large G 4 = ∅)
    (ha : ∃ a : Fin 6, ∀ X ∈ smallCompl G 4, a ∉ X) :
    q G ≤ 4 := by
  have hb : ∀ X ∈ G, X.card < 4 := by
    intro X hx
    by_contra! hh
    have hm : X ∈ large G 4 := mem_filter.mpr ⟨hx,hh⟩
    simp [he] at hm
  obtain ⟨a,h⟩ := ha
  have hs : smallCompl G 5 = smallCompl G 4 := by
    unfold smallCompl
    rw [filter_true_of_mem hb,filter_true_of_mem (show ∀ X ∈ G, X.card < 5 from
      fun X hx => (hb X hx).trans (by decide))]
  have hl : large G 5 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro X hx
    obtain ⟨hg,hc⟩ := mem_filter.mp hx
    have := hb X hg
    omega
  have hne : (univ.erase a).Nonempty := by
    rw [← card_pos,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    decide
  obtain ⟨o,ho⟩ := hne
  have hq := q_split G (k := 5) (by decide) (by decide)
  unfold splitPrice splitWith at hq
  rw [hl,hs,show 6-5+1=2 by decide] at hq
  have hr := rank_two_omit a o (mem_erase.mp ho).1 h
  have hz := rank_nullity (level (∅ : Family 6) 5)
  have hzero : (level (∅ : Family 6) 5).card = 0 := by simp [level]
  omega

end FacetCount
end

section
namespace FacetCount
open Finset
variable {n k l : ℕ} {P A F : Family n} {s : Face n} {i : Face n → Fin n}

theorem small_outcomes (hn : 5 ≤ n) (hn' : n ≤ 8) (o : Fin n) (h : Hypotheses P A F s)
    (t : Tags P A s i) (b : Balanced A k l) (bad : width (n-1) ≤ A.card + q F) :
    ∃ u v : ℕ, u+v ≤ q F ∧
      Outcome (above A k) (large F k) k u ∧ Outcome (negActive A i k) (smallCompl F k) l v := by
  have hk := b.kp
  have hl := b.lp
  have hkl := b.sum
  have hk' := b.kl
  have hl' := b.ll
  have bound := q_dim F
  obtain ⟨hw,hp,hm,hc⟩ := budget o h t b
  have hpa := entry_rank o (plus_list h t k) hk' (by omega)
  have hma := entry_rank o (minus_list h t hkl) hl' (by omega)
  let u := boundaryRank (level (plus A F k) k) - (above A k).card
  let v := boundaryRank (level (minus A F i k) l) - (negActive A i k).card
  have hu : boundaryRank (level (plus A F k) k) = (above A k).card + u := by unfold u;omega
  have hv : boundaryRank (level (minus A F i k) l) = (negActive A i k).card + v := by unfold v;omega
  have he := neg_card h t k
  have hsum := count_split A k
  refine ⟨u,v,by omega,outcome o (build_side o (plus_list h t k) (big_ok h k) (plus_cross h k)
    (by unfold Tiny;omega) (by omega) hu (by omega) ?_),
    outcome o (build_side o (minus_list h t hkl) (little_ok h hkl) (minus_cross h t k)
    (by unfold Tiny;omega) (by omega) hv (by omega) ?_)⟩
  · intro heq
    have := b.kb heq.symm
    omega
  · intro heq
    have := b.lb heq.symm
    omega

theorem outcome_zero {T G : Family n} {j : ℕ} (hj : 0 < j) (h : Outcome T G j 0) : G = ∅ := by
  rcases h with ⟨_,_,_,h⟩ | h | ⟨_,_,h,_⟩
  · exact card_eq_zero.mp (Nat.eq_zero_of_le_zero (h hj))
  · omega
  · omega

theorem rigid_small (hn : 5 ≤ n) (hn' : n ≤ 8) (o : Fin n) (h : Hypotheses P A F s)
    (t : Tags P A s i) (b : Balanced A k l) (bad : width (n-1) ≤ A.card + q F) :
    Rigid P A F s i k l := by
  obtain ⟨u,v,huv,ha,hm⟩ := small_outcomes hn hn' o h t b bad
  have hd := q_dim F
  have hc := q_count F
  have hcount := free_count F k
  have hk := b.kp
  have hl := b.lp
  have hkl := b.sum
  have hn1 : ¬ (n=6 ∧ k=3 ∧ u=5 ∧ Uniform (large F k) 3 ∧
      ∃ a : Fin n, ∀ X ∈ large F k, a ∉ X) := by
    rintro ⟨rfl,rfl,rfl,hf,he⟩
    have hv : v = 0 := by omega
    subst v
    have := six_big (outcome_zero (by omega) hm) hf he
    omega
  have hn2 : ¬ (n=6 ∧ l=3 ∧ v=5 ∧ Uniform (smallCompl F k) 3 ∧
      ∃ a : Fin n, ∀ X ∈ smallCompl F k, a ∉ X) := by
    rintro ⟨rfl,rfl,rfl,_,he⟩
    have hu : u = 0 := by omega
    have hk' : k = 4 := by omega
    subst u k
    have := six_small (outcome_zero (by omega) ha) he
    omega
  have both : (above A k = ∅ ∧ Uniform (large F k) k) ∧
      (negActive A i k = ∅ ∧ Uniform (smallCompl F k) l) := by
    rcases ha with ⟨h₁,h₂,h₃,h₄⟩ | ha | ha
    · rcases hm with ⟨g₁,g₂,_,_⟩ | hm | hm
      · exact ⟨⟨h₁,h₂⟩,g₁,g₂⟩
      · split at hm <;> omega
      · exact (hn2 hm).elim
    · rcases hm with ⟨_,_,g₃,g₄⟩ | hm | hm
      · split at ha <;> omega
      · omega
      · exact (hn2 hm).elim
    · exact (hn1 ha).elim
  obtain ⟨⟨hab,hb⟩,hem,hs⟩ := both
  have hlow := neg_card h t k
  rw [hem,card_empty] at hlow
  have hu : Uniform A k := by
    intro X hx
    have ha' : ¬k < X.card := fun ht =>
      notMem_empty X (hab ▸ (show X ∈ above A k from mem_filter.mpr ⟨hx,ht⟩))
    have hb' : ¬ X.card < k := fun ht =>
      notMem_empty X ((card_eq_zero.mp hlow.symm) ▸
        (show X ∈ below A k from mem_filter.mpr ⟨hx,ht⟩))
    omega
  have hbud := (budget o h t b).2.2.2
  unfold plus minus at hbud
  simp only [hab,hem,empty_union,level_same hb,level_same hs,card_empty] at hbud
  have hq := q_split F (k := k) (by omega) (by omega)
  unfold splitPrice splitWith at hq
  rw [show n-k+1=l by omega,level_same hb,level_same hs] at hq
  exact ⟨h,t,b,hu,hb,hs,by omega,by omega⟩

end FacetCount
end

section
namespace FacetCount
open Finset
variable {n : ℕ} {P A F L : Family n} {s M X : Face n} {a : Fin n}

theorem mem_link : X ∈ link P s ↔ ∃ N ∈ P, s ⊆ N ∧ X ⊆ N \ s := by
  simp [link,and_assoc]

theorem link_down (h : M ∈ link P s) (hs : X ⊆ M) : X ∈ link P s := by
  obtain ⟨N,hn,he,hM⟩ := mem_link.mp h
  exact mem_link.mpr ⟨N,hn,he,hs.trans hM⟩

theorem ridge_fill (h : Acyclic L)
    (hr : ∀ j ∈ X, X.erase j ∈ L) :
    ∃ b : Chain n, Supported L b ∧ ∀ r, boundary b r = column X r := by
  apply h _ _ (boundary_column X)
  intro Y hy
  by_cases hg : Y ⊆ X ∧ Y.card + 1 = X.card
  · obtain ⟨j,hj,rfl⟩ := exists_eq_insert_iff.mpr hg
    simpa [hj] using hr j (mem_insert_self _ _)
  · exact False.elim (hy (if_neg hg))

theorem edge_one (ha : a ∉ X) : column (insert a X) X = 1 :=
  if_pos ⟨subset_insert _ _,(card_insert_of_notMem ha).symm⟩

theorem fill_uses {b : Chain n} (h : Supported L b) (he : boundary b X ≠ 0) :
    ∃ a ∉ X, insert a X ∈ L ∧ b (insert a X) ≠ 0 := by
  obtain ⟨i,hi,hb⟩ := exists_ne_zero_of_sum_ne_zero he
  exact ⟨i,(mem_filter.mp hi).2,h _ hb,hb⟩

theorem impossible_ridges (h : Hypotheses P A F s) (hm : M ∈ P) (hs : s ⊆ M)
    (ha : a ∉ M) (hr : ∀ j ∈ insert a (M \ s), (insert a (M \ s)).erase j ∈ link P s) :
    False := by
  obtain ⟨b,hb,he⟩ := ridge_fill h.exact_link hr
  have hne : boundary b (M \ s) ≠ 0 := by
    rw [he,edge_one (fun e => ha (mem_sdiff.mp e).1)]
    exact one_ne_zero
  obtain ⟨i,hi,hx,_⟩ := fill_uses hb hne
  obtain ⟨N,hn,hsn,hsub⟩ := mem_link.mp hx
  have sub : M ⊆ N := by
    intro x hx
    by_cases hxs : x ∈ s
    · exact hsn hxs
    · exact (mem_sdiff.mp (hsub (mem_insert_of_mem (mem_sdiff.mpr ⟨hx,hxs⟩)))).1
  have eq := h.antichain M hm N hn sub
  exact hi (eq.symm ▸ hsub (mem_insert_self _ _))

theorem nonempty_host_diff (h : Hypotheses P A F s) (hm : M ∈ P) (hs : s ⊆ M) :
    (M \ s).Nonempty := by
  by_contra hn
  have he : M = s := Subset.antisymm
    (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hn)) hs
  subst M
  obtain ⟨b,hb,hc⟩ := h.exact_link (atom ∅) (by
    intro X hx
    by_cases he : X = ∅
    · subst X; exact mem_link.mpr ⟨s,hm,Subset.rfl,empty_subset _⟩
    · exact False.elim (hx (by simp [atom,he]))) (by
      intro X
      rw [boundary_atom]
      simp [column])
  have hn' : boundary b ∅ ≠ 0 := by rw [hc];simp [atom]
  obtain ⟨i,_,hx,_⟩ := fill_uses hb hn'
  obtain ⟨N,hn,hsn,hsub⟩ := mem_link.mp hx
  have he := h.antichain s hm N hn hsn
  have e := hsub (mem_insert_self _ _)
  rw [← he,sdiff_self] at e
  exact notMem_empty _ e

theorem host_extra (h : Hypotheses P A F s) (hm : M ∈ P) (hs : s ⊆ M) :
    2 ≤ (M \ s).card := by
  by_contra! hle
  have hp := card_pos.mpr (nonempty_host_diff h hm hs)
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (M \ s).card = 1 by omega)
  have his := (mem_sdiff.mp (show i ∈ M \ s by rw [hi];simp)).2
  obtain ⟨N,hn,hsn,hni⟩ := h.omit_letter i his
  obtain ⟨a,ha⟩ := nonempty_host_diff h hn hsn
  have hne : a ≠ i := fun e => hni (e ▸ (mem_sdiff.mp ha).1)
  have ham : a ∉ M := by
    intro hh
    have e := mem_sdiff.mpr ⟨hh,(mem_sdiff.mp ha).2⟩
    rw [hi] at e
    exact hne (mem_singleton.mp e)
  apply impossible_ridges h hm hs ham
  rw [hi]
  intro j hj
  rcases mem_insert.mp hj with e | e
  · subst j
    rw [erase_insert (by simp [hne])]
    exact mem_link.mpr ⟨M,hm,hs,hi.symm.subset⟩
  · have e' := mem_singleton.mp e
    subst j
    rw [erase_insert_of_ne hne,erase_singleton]
    exact mem_link.mpr ⟨N,hn,hsn,singleton_subset_iff.mpr ha⟩

end FacetCount
end

section
namespace FacetCount
open Finset
variable {n k l : ℕ} {P A F : Family n} {s M : Face n} {i : Face n → Fin n}

/-- Extend a saturated pair by every k-subset of an inactive host. -/
theorem inactive_rank (o : Fin n) (h : Rigid P A F s i k l)
    (hm : M ∈ P) (hna : M ∉ A) (hsm : s ⊆ M) :
    boundaryRank (large F k ∪ M.powersetCard k) ≤ boundaryRank (large F k) := by
  have ho : Orth (large F k ∪ M.powersetCard k) (smallCompl F k ∪ A.image (dualTag i)) := by
    intro X hx Y hy hs
    have aux : ∃ B ∈ P, X ⊆ B ∧ B ∉ A ∧ (B = M ∨ B.card = k) := by
      rcases mem_union.mp hx with ha | hb
      · have hf := (mem_filter.mp ha).1
        exact ⟨X,h.hyp.free_sub hf,Subset.rfl,fun hn => disjoint_left.mp h.hyp.separate hn hf,
          Or.inr (h.big X ha)⟩
      · exact ⟨M,hm,(mem_powersetCard.mp hb).1,hna,Or.inl rfl⟩
    obtain ⟨B,hb,hxb,hba,hc⟩ := aux
    have hsub := hs.trans hxb
    rcases mem_union.mp hy with hy | hy
    · obtain ⟨N,hn,rfl⟩ := mem_image.mp hy
      rw [← compl_eq_univ_sdiff,compl_compl] at hsub
      obtain ⟨hf,hl⟩ := mem_filter.mp hn
      have eq := h.hyp.antichain N (h.hyp.free_sub hf) B hb hsub
      subst N
      rcases hc with he | he
      · exact h.hyp.no_free B hf (he.symm ▸ hsm)
      · omega
    · obtain ⟨N,hn,rfl⟩ := mem_image.mp hy
      rw [dualTag,compl_compl] at hsub
      exact hba (((h.tags.priv N hn).2 B hb hsub).symm ▸ hn)
  have hu : Uniform (M.powersetCard k) k := fun _ hx => (mem_powersetCard.mp hx).2
  have hh := pair_bound o h.bal.sum (uniform_union h.big hu)
    (uniform_union h.little (uniform_dual h)) ho
  rw [balanced_width h.bal,← h.tight,h.pay] at hh
  have := rank_down h
  omega

theorem inactive_short (o : Fin n) (h : Rigid P A F s i k l)
    (hm : M ∈ P) (hna : M ∉ A) (hsm : s ⊆ M) : M.card < k := by
  have he := inactive_rank o h hm hna hsm
  have hu : Uniform (M.powersetCard k) k := fun _ hx => (mem_powersetCard.mp hx).2
  have hd : Disjoint (large F k) (M.powersetCard k) := by
    apply disjoint_left.mpr
    intro X hx hxm
    have hf := (mem_filter.mp hx).1
    have eq := h.hyp.antichain X (h.hyp.free_sub hf) M hm (mem_powersetCard.mp hxm).1
    exact h.hyp.no_free X hf (eq.symm ▸ hsm)
  have hr := q_dim F
  rw [h.pay] at hr
  have hz := nullity_two o (uniform_union h.big hu) h.bal.kp h.bal.kl (by omega)
  rw [card_union_of_disjoint hd,card_powersetCard] at hz
  have := rank_nullity (large F k)
  have hk := h.bal.kp
  by_contra! ht
  have hc : M.card = k := by
    by_contra hn
    have h' := Nat.choose_le_choose k (show k+1 ≤ M.card by omega)
    rw [Nat.choose_succ_self_right] at h'
    omega
  have hc' : column M ∈ colSpace (large F k) := by
    rw [rank_eq_span subset_union_left he]
    exact column_mem (mem_union_right _ (mem_powersetCard.mpr ⟨Subset.rfl,hc⟩))
  obtain ⟨a,ha⟩ := nonempty_host_diff h.hyp hm hsm
  obtain ⟨ham,has⟩ := mem_sdiff.mp ha
  have hn : column M (M.erase a) ≠ 0 := by
    rw [column,if_pos ⟨erase_subset _ _,card_erase_add_one ham⟩]
    exact one_ne_zero
  obtain ⟨N,hn,hsub,_⟩ := mem_shadow_iff_exists_mem_card_add_one.mp
    (span_support hc' _ hn)
  exact h.hyp.no_free N (mem_filter.mp hn).1 ((subset_erase.mpr ⟨hsm,has⟩).trans hsub)

theorem all_missing_above (h : Hypotheses P A F s) (hm : M ∈ P)
    (hsm : s ⊆ M) (hc : M.card < k) {X : Face n} (hs : M ⊆ X)
    (hx : X.card = k-1) : X ∈ missing P s k := by
  refine mem_filter.mpr ⟨mem_fullGrade.mpr hx,hsm.trans hs,?_⟩
  intro N hn hxn
  rwa [← h.antichain M hm N hn (hs.trans hxn)]

theorem inactive_almost (o : Fin n) (h : Rigid P A F s i k l)
    (hm : M ∈ P) (hna : M ∉ A) (hsm : s ⊆ M) : M.card = k-1 := by
  have hc := inactive_short o h hm hna hsm
  have hb := (missing_size o h).1
  have hk := h.bal.kp
  have hl := h.bal.lp
  have hn := h.bal.sum
  by_contra he
  obtain ⟨X,hmx,_,hx⟩ := exists_subsuperset_card_eq (subset_univ M)
    (show M.card ≤ k-2 by omega) (by rw [card_univ,Fintype.card_fin];omega)
  have sub : Xᶜ.image (fun a => insert a X) ⊆ missing P s k := by
    intro Y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact all_missing_above h.hyp hm hsm hc (hmx.trans (subset_insert _ _))
      (by rw [card_insert_of_notMem (mem_compl.mp ha),hx];omega)
  have hcard := card_le_card sub
  rw [card_image_of_injOn (insert_inj_on' _),card_compl,Fintype.card_fin,hx] at hcard
  omega

/-- Each further missing ridge can block at most one extension of M. -/
theorem spare_extension (o : Fin n) (h : Rigid P A F s i k l)
    (hm : M ∈ P) (hna : M ∉ A) (hsm : s ⊆ M) :
    ∃ a ∉ M, ∀ X ∈ missing P s k, a ∉ X ∨ ¬ X ⊆ insert a M := by
  have he := inactive_almost o h hm hna hsm
  have hb := (missing_size o h).1
  have hk := h.bal.kp
  have hl := h.bal.lp
  have hn := h.bal.sum
  by_contra! hn'
  have hh : ∀ a : ↥(Mᶜ), ∃ X ∈ missing P s k, a.val ∈ X ∧ X ⊆ insert a.val M :=
    fun a => hn' _ (mem_compl.mp a.property)
  choose f hf hfa hfs using hh
  have inj : Function.Injective f := by
    intro a b heq
    have hs := hfs b (heq ▸ hfa a)
    exact Subtype.ext ((mem_insert.mp hs).resolve_right (mem_compl.mp a.property))
  have sub : (Mᶜ.attach.image f) ⊆ missing P s k := by
    intro X hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact hf a
  have hh' := card_le_card sub
  rw [card_image_of_injective _ inj,card_attach,card_compl,Fintype.card_fin,he] at hh'
  omega

theorem hosts_active (o : Fin n) (h : Rigid P A F s i k l)
    (hm : M ∈ P) (hsm : s ⊆ M) : M ∈ A := by
  by_contra hna
  have he := inactive_almost o h hm hna hsm
  obtain ⟨a,ha,hgood⟩ := spare_extension o h hm hna hsm
  apply impossible_ridges h.hyp hm hsm ha
  intro x hx
  rcases mem_insert.mp hx with e | hx
  · subst x
    rw [erase_insert (fun h' => ha (mem_sdiff.mp h').1)]
    exact mem_link.mpr ⟨M,hm,hsm,Subset.rfl⟩
  obtain ⟨hxm,hxs⟩ := mem_sdiff.mp hx
  have hax : a ≠ x := fun e => ha (e.symm ▸ hxm)
  let X := (insert a M).erase x
  have hs : s ⊆ X := subset_erase.mpr ⟨hsm.trans (subset_insert _ _),hxs⟩
  have hc : X.card = k-1 := by
    rw [show X = (insert a M).erase x from rfl,card_erase_of_mem
      (mem_insert_of_mem hxm),card_insert_of_notMem ha,he,Nat.add_sub_cancel]
  have hn : X ∉ missing P s k := by
    intro hb
    exact (hgood X hb).elim (fun h' => h' (mem_erase.mpr ⟨hax,mem_insert_self _ _⟩))
      (fun h' => h' (erase_subset _ _))
  have hhost : ∃ N ∈ P, X ⊆ N := by
    by_contra! ht
    exact hn (mem_filter.mpr ⟨mem_fullGrade.mpr hc,hs,
      fun N hN hsub => (ht N hN hsub).elim⟩)
  obtain ⟨N,hN,hsub⟩ := hhost
  refine mem_link.mpr ⟨N,hN,hs.trans hsub,?_⟩
  intro y hy
  obtain ⟨hne,hym⟩ := mem_erase.mp hy
  rcases mem_insert.mp hym with heq | hy'
  · subst y
    exact mem_sdiff.mpr ⟨hsub (mem_erase.mpr ⟨hax,mem_insert_self _ _⟩),fun h' => ha (hsm h')⟩
  · exact mem_sdiff.mpr ⟨hsub (mem_erase.mpr ⟨hne,mem_insert_of_mem (mem_sdiff.mp hy').1⟩),
      (mem_sdiff.mp hy').2⟩

end FacetCount
end

section
namespace FacetCount
open Finset
variable {n k l : ℕ} {P A F : Family n} {s M X : Face n} {i : Face n → Fin n}
  {a x : Fin n} {b : Chain n}

theorem link_host {Y : Face n} (hs : s ⊆ Y) (h : Y \ s ∈ link P s) :
    ∃ N ∈ P, Y ⊆ N := by
  obtain ⟨N,hn,hns,hsub⟩ := mem_link.mp h
  refine ⟨N,hn,?_⟩
  intro y hy
  by_cases he : y ∈ s
  · exact hns he
  · exact (mem_sdiff.mp (hsub (mem_sdiff.mpr ⟨hy,he⟩))).1

theorem private_read (h : Hypotheses P A F s) (t : Tags P A s i)
    (hm : M ∈ A) (hs : s ⊆ M) (hb : Supported (link P s) b) :
    boundary b ((M.erase (i M)) \ s) = b (M \ s) := by
  obtain ⟨hi,hp⟩ := t.priv M hm
  have hn := t.retain M hm hs
  unfold boundary
  rw [sum_eq_single_of_mem (i M) (by simp)]
  · congr 1
    ext y
    by_cases hy : y = i M
    · subst y; simp [hi,hn]
    · simp [hy]
  · intro a ha han
    by_contra hne
    obtain ⟨N,hN,hsN,hsub⟩ := mem_link.mp (hb _ hne)
    have he : N = M := hp N hN (by
      intro y hy
      by_cases he : y ∈ s
      · exact hsN he
      · exact (mem_sdiff.mp (hsub (mem_insert_of_mem (mem_sdiff.mpr ⟨hy,he⟩)))).1)
    subst N
    obtain ⟨ham,has⟩ := mem_sdiff.mp (hsub (mem_insert_self _ _))
    exact (mem_filter.mp ha).2 (mem_sdiff.mpr ⟨mem_erase.mpr ⟨han,ham⟩,has⟩)

theorem fill_at (h : Rigid P A F s i k l)
    (hx : X.card = k) (hs : s ⊆ X)
    (good : ∀ Y ∈ missing P s k, ¬ Y ⊆ X) :
    ∃ b : Chain n, Supported (link P s) b ∧ ∀ r, boundary b r = column (X \ s) r := by
  apply ridge_fill h.hyp.exact_link
  intro j hj
  obtain ⟨hjx,hjs⟩ := mem_sdiff.mp hj
  have hsub : s ⊆ X.erase j := subset_erase.mpr ⟨hs,hjs⟩
  have he : (X.erase j).card = k-1 := by rw [card_erase_of_mem hjx,hx]
  have host : ∃ N ∈ P, X.erase j ⊆ N := by
    by_contra! hn
    exact good _ (mem_filter.mpr ⟨mem_fullGrade.mpr he,hsub,
      fun N hN hh => (hn N hN hh).elim⟩) (erase_subset _ _)
  obtain ⟨N,hN,hsubN⟩ := host
  refine mem_link.mpr ⟨N,hN,hsub.trans hsubN,?_⟩
  intro y hy
  obtain ⟨hne,hys⟩ := mem_erase.mp hy
  exact mem_sdiff.mpr ⟨hsubN (mem_erase.mpr ⟨hne,(mem_sdiff.mp hys).1⟩),(mem_sdiff.mp hys).2⟩

theorem propagate (o : Fin n) (h : Rigid P A F s i k l)
    (hm : M ∈ A) (hs : s ⊆ M) (ha : a ∉ M)
    (good : ∀ Y ∈ missing P s k, ¬ Y ⊆ insert a (M.erase (i M)))
    (hx : x ∈ M) (hxs : x ∉ s) (hxi : x ≠ i M) :
    insert a (M.erase x) ∈ A ∧ i (insert a (M.erase x)) = i M := by
  have hi := (h.tags.priv M hm).1
  have his := h.tags.retain M hm hs
  have has : a ∉ s := fun e => ha (hs e)
  have hai : a ≠ i M := fun e => ha (e.symm ▸ hi)
  let X := insert a (M.erase (i M))
  have hax : a ∉ M.erase (i M) := fun e => ha (mem_of_mem_erase e)
  have hsX : s ⊆ X := (subset_erase.mpr ⟨hs,his⟩).trans (subset_insert _ _)
  have hX : X.card = k := by
    unfold X
    rw [card_insert_of_notMem hax,card_erase_add_one hi,h.act M hm]
  obtain ⟨b,hb,he⟩ := fill_at h hX hsX good
  have hbm : b (M \ s) ≠ 0 := by
    rw [← private_read h.hyp h.tags hm hs hb,he]
    have eq : X \ s = insert a ((M.erase (i M)) \ s) := by
      ext y
      simp only [X,mem_sdiff,mem_insert]
      by_cases e : y = a
      · subst y; simp [has]
      · simp [e]
    rw [eq,edge_one (fun e => hax (mem_sdiff.mp e).1)]
    exact one_ne_zero
  let R := M.erase x \ s
  have hir : i M ∈ R := mem_sdiff.mpr ⟨mem_erase.mpr ⟨Ne.symm hxi,hi⟩,his⟩
  have hzero : boundary b R = 0 := by
    rw [he,column]
    exact if_neg fun e => by simpa [X,Ne.symm hai] using (mem_sdiff.mp (e.1 hir)).1
  have second : ∃ u ∉ R, u ≠ x ∧ b (insert u R) ≠ 0 := by
    by_contra! hh
    unfold boundary at hzero
    rw [sum_eq_single_of_mem x (by simp [R]) (fun u hu hne => hh u (mem_filter.mp hu).2 hne)] at hzero
    have heq : insert x R = M \ s := by
      ext y
      by_cases e : y = x
      · subst y; simp [hx,hxs]
      · simp [R,e]
    rw [heq] at hzero
    exact hbm hzero
  obtain ⟨u,hu,hux,hbu⟩ := second
  have hlu := hb _ hbu
  have hus : u ∉ s := by
    obtain ⟨_,_,_,hz⟩ := mem_link.mp hlu
    exact (mem_sdiff.mp (hz (mem_insert_self _ _))).2
  have hum : u ∉ M := fun e => hu (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hux,e⟩,hus⟩)
  let N := insert u (M.erase x)
  have hsN : s ⊆ N := (subset_erase.mpr ⟨hs,hxs⟩).trans (subset_insert _ _)
  have eq : N \ s = insert u R := by
    ext y
    by_cases e : y = u
    · subst y; simp [N,hus]
    · simp [N,R,e]
  have hN : N ∈ A := by
    obtain ⟨Y,hy,hsY⟩ := link_host hsN (by rw [eq];exact hlu)
    have hy' := hosts_active o h hy (hsN.trans hsY)
    have hc : N.card = k := by
      unfold N
      rw [card_insert_of_notMem (fun e => hum (mem_of_mem_erase e)),card_erase_add_one hx,h.act M hm]
    rwa [eq_of_subset_of_card_le hsY (by rw [h.act Y hy',hc])]
  have hcol : column (X \ s) (N.erase (i N) \ s) ≠ 0 := by
    rw [← he,private_read h.hyp h.tags hN hsN hb,eq]
    exact hbu
  have hsub : N.erase (i N) \ s ⊆ X \ s := by
    by_contra hn
    exact hcol (if_neg fun e => hn e.1)
  have hiN : i N = i M := by
    by_contra hn
    have hin : i M ∈ N := mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm hxi,hi⟩)
    have he' := hsub (mem_sdiff.mpr ⟨mem_erase.mpr ⟨Ne.symm hn,hin⟩,his⟩)
    simpa [X,Ne.symm hai] using (mem_sdiff.mp he').1
  have hua : u = a := by
    have hne : u ≠ i N := by rw [hiN]; exact fun e => hum (e.symm ▸ hi)
    have e := hsub (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne,mem_insert_self _ _⟩,hus⟩)
    exact (mem_insert.mp (mem_sdiff.mp e).1).resolve_right (fun e => hum (mem_of_mem_erase e))
  rw [← hua]
  exact ⟨hN,hiN⟩

end FacetCount
end

section
namespace FacetCount
open Finset
variable {n k l : ℕ} {P A F : Family n} {s M D : Face n} {i : Face n → Fin n}

/-- A private ridge cannot be contained in a different host. -/
theorem other_letter (h : Rigid P A F s i k l) (hm : M ∈ A)
    (hd : D ∈ A) (hne : i M ∉ D) : ∃ p ∈ M, p ≠ i M ∧ p ∉ D := by
  by_contra! hn
  have hsub : M.erase (i M) ⊆ D := fun x hx =>
    hn x (mem_of_mem_erase hx) (mem_erase.mp hx).1
  have e := (h.tags.priv M hm).2 D (h.hyp.active_sub hd) hsub
  exact hne (e.symm ▸ (h.tags.priv M hm).1)

theorem blocked (o : Fin n) (h : Rigid P A F s i k l)
    (hm : M ∈ A) (hs : s ⊆ M) (hd : D ∈ A) (hsd : s ⊆ D) (hne : i M ∉ D)
    (mx : ∀ N ∈ A, s ⊆ N → i N = i M → (N ∩ D).card ≤ (M ∩ D).card)
    {a : Fin n} (ha : a ∈ D \ M) :
    ∃ Y ∈ missing P s k, a ∈ Y ∧ Y ⊆ insert a (M.erase (i M)) := by
  obtain ⟨had,ham⟩ := mem_sdiff.mp ha
  by_cases good : ∀ Y ∈ missing P s k, ¬ Y ⊆ insert a (M.erase (i M))
  · obtain ⟨p,hp,hpi,hpd⟩ := other_letter h hm hd hne
    have hps : p ∉ s := fun e => hpd (hsd e)
    obtain ⟨hn,hi⟩ := propagate o h hm hs ham good hp hps hpi
    have hc := mx _ hn ((subset_erase.mpr ⟨hs,hps⟩).trans (subset_insert _ _)) hi
    have sub : insert a (M ∩ D) ⊆ insert a (M.erase p) ∩ D := by
      intro x hx
      rcases mem_insert.mp hx with he | hj
      · subst x
        exact mem_inter.mpr ⟨mem_insert_self _ _,had⟩
      obtain ⟨hxm,hxd⟩ := mem_inter.mp hj
      exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr
        ⟨fun he => hpd (he ▸ hxd),hxm⟩),hxd⟩
    have hh := (card_le_card sub).trans hc
    rw [card_insert_of_notMem (fun e => ham (mem_inter.mp e).1)] at hh
    omega
  · push Not at good
    obtain ⟨Y,hy,he⟩ := good
    refine ⟨Y,hy,?_,he⟩
    by_contra hn
    have sub : Y ⊆ M := fun x hx => mem_of_mem_erase ((mem_insert.mp (he hx)).resolve_left
      (fun e => hn (e ▸ hx)))
    have hh := (mem_filter.mp hy).2.2 M (h.hyp.active_sub hm) sub
    exact (h.act M hm).not_lt hh

theorem all_blockers (o : Fin n) (h : Rigid P A F s i k l)
    (hm : M ∈ A) (hs : s ⊆ M) (hd : D ∈ A) (hsd : s ⊆ D) (hne : i M ∉ D)
    (mx : ∀ N ∈ A, s ⊆ N → i N = i M → (N ∩ D).card ≤ (M ∩ D).card) :
    (D \ M).card = 2 ∧ (missing P s k).card = 2 ∧
    ∀ Y ∈ missing P s k, Y ⊆ M ∪ D ∧ ¬ Y ⊆ M ∧ (¬ Y ⊆ D) ∧ i M ∉ Y := by
  obtain ⟨p,hp,hpi,hpd⟩ := other_letter h hm hd hne
  have pair : ({p,i M} : Face n) ⊆ M \ D := by
    exact insert_subset (mem_sdiff.mpr ⟨hp,hpd⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(h.tags.priv M hm).1,hne⟩))
  have ht := card_le_card pair
  rw [card_pair hpi] at ht
  have he : (M \ D).card = (D \ M).card := by
    have he₁ := card_sdiff_add_card_inter M D
    have he₂ := card_sdiff_add_card_inter D M
    rw [inter_comm D M] at he₂
    rw [h.act M hm] at he₁
    rw [h.act D hd] at he₂
    omega
  have hh := fun a : ↥(D \ M) => blocked o h hm hs hd hsd hne mx a.property
  choose f hf ha hsub using hh
  have inj : Function.Injective f := by
    intro a b heq
    have hb := hsub b (heq ▸ ha a)
    exact Subtype.ext ((mem_insert.mp hb).resolve_right (fun e =>
      (mem_sdiff.mp a.property).2 (mem_of_mem_erase e)))
  have sub : ((D \ M).attach.image f) ⊆ missing P s k := by
    intro X hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact hf a
  have hc := card_le_card sub
  have hb := (missing_size o h).1
  rw [card_image_of_injective _ inj,card_attach] at hc
  refine ⟨by omega,by omega,?_⟩
  intro Y hy
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ inj,card_attach]; omega)
  have no := (mem_filter.mp hy).2.2
  have noM := fun e => (h.act M hm).not_lt (no M (h.hyp.active_sub hm) e)
  have noD := fun e => (h.act D hd).not_lt (no D (h.hyp.active_sub hd) e)
  rw [← eq] at hy
  obtain ⟨a,_,rfl⟩ := mem_image.mp hy
  have haa : i M ≠ a.val := fun e => hne (e.symm ▸ (mem_sdiff.mp a.property).1)
  refine ⟨?_,noM,noD,fun e => (mem_insert.mp (hsub a e)).elim haa (notMem_erase _ _)⟩
  intro x hx
  rcases mem_insert.mp (hsub a hx) with he | he
  · subst x; exact mem_union_right _ (mem_sdiff.mp a.property).1
  · exact mem_union_left _ (mem_of_mem_erase he)

theorem no_rigid (o : Fin n) (h : Rigid P A F s i k l) : False := by
  obtain ⟨B,hb,hsb⟩ := h.hyp.host
  have hb' := hosts_active o h hb hsb
  obtain ⟨D,hd,hsd,hdi⟩ := h.hyp.omit_letter (i B) (h.tags.retain B hb' hsb)
  have hd' := hosts_active o h hd hsd
  let C := A.filter fun N => s ⊆ N ∧ i N = i B
  have ne : C.Nonempty := ⟨B,mem_filter.mpr ⟨hb',hsb,rfl⟩⟩
  obtain ⟨M,hm,mx⟩ := exists_max_image C (fun N => (N ∩ D).card) ne
  obtain ⟨hm',hs,hi⟩ := mem_filter.mp hm
  have hne : i M ∉ D := hi.symm ▸ hdi
  have hmmax : ∀ N ∈ A, s ⊆ N → i N = i M → (N ∩ D).card ≤ (M ∩ D).card :=
    fun N hn hs' he => mx N (mem_filter.mpr ⟨hn,hs',he.trans hi⟩)
  obtain ⟨hc,hc',block⟩ := all_blockers o h hm' hs hd' hsd hne hmmax
  have hcard := host_extra h.hyp (h.hyp.active_sub hm') hs
  have he := card_sdiff_add_card_eq_card hs
  have hk := h.act M hm'
  have hsize : s.card+3 ≤ k := by
    obtain ⟨Y,hy⟩ := card_pos.mp (show 0 < (missing P s k).card by omega)
    obtain ⟨hsub,hym,hyd,_⟩ := block Y hy
    obtain ⟨hyc,hsy,_⟩ := mem_filter.mp hy
    have hcy := mem_fullGrade.mp hyc
    obtain ⟨x,hx,hxm⟩ := Finset.not_subset.mp hym
    have hxs : x ∉ s := fun e => hxm (hs e)
    have hxd := (mem_union.mp (hsub hx)).resolve_left hxm
    have sub := insert_subset hx hsy
    have hlt : (insert x s).card < Y.card := by
      by_contra! hle
      exact hyd ((eq_of_subset_of_card_le sub hle) ▸ (insert_subset hxd hsd))
    rw [card_insert_of_notMem hxs] at hlt
    omega
  have hn := spare_count o h hc'.ge hsize
  have hcup : (M ∪ D).card = k+2 := by
    have h₁ := card_sdiff_add_card_inter D M
    have h₂ := card_union_add_card_inter M D
    rw [inter_comm D M] at h₁
    omega
  have hpos : (M ∪ D)ᶜ.Nonempty := by
    rw [← card_pos,card_compl,Fintype.card_fin,hcup]
    omega
  obtain ⟨u,hu⟩ := hpos
  have hout := mem_compl.mp hu
  have hum : u ∉ M := fun e => hout (mem_union_left _ e)
  have hud : u ∉ D := fun e => hout (mem_union_right _ e)
  have good : ∀ Y ∈ missing P s k, ¬ Y ⊆ insert u (M.erase (i M)) := by
    intro Y hy sub
    obtain ⟨hyu,hnm,_⟩ := block Y hy
    exact hnm (fun x hx => mem_of_mem_erase ((mem_insert.mp (sub hx)).resolve_left
      (fun e => hout (e ▸ hyu hx))))
  obtain ⟨p,hp,hpi,hpd⟩ := other_letter h hm' hd' hne
  have hps : p ∉ s := fun e => hpd (hsd e)
  let N := insert u (M.erase p)
  obtain ⟨hn',hi'⟩ := propagate o h hm' hs hum good hp hps hpi
  have hsN : s ⊆ N := (subset_erase.mpr ⟨hs,hps⟩).trans (subset_insert _ _)
  have heq : N ∩ D = M ∩ D := by
    ext x
    simp only [N,mem_inter,mem_insert,mem_erase]
    by_cases hx : x ∈ D
    · have h₁ : x ≠ p := fun e => hpd (e ▸ hx)
      have h₂ : x ≠ u := fun e => hud (e ▸ hx)
      simp [hx,h₁,h₂]
    · simp [hx]
  have hNmax : ∀ Z ∈ A, s ⊆ Z → i Z = i N → (Z ∩ D).card ≤ (N ∩ D).card := by
    intro Z hz hzs hzi
    rw [heq]
    exact hmmax Z hz hzs (hzi.trans hi')
  obtain ⟨_,_,block'⟩ := all_blockers o h hn' hsN hd' hsd (hi'.symm ▸ hne) hNmax
  obtain ⟨Y,hy⟩ := card_pos.mp (show 0 < (missing P s k).card by omega)
  have hym := (block Y hy).1
  have hyn := (block' Y hy).1
  have pair : ({p,i M} : Face n) ⊆ M \ D :=
    insert_subset (mem_sdiff.mpr ⟨hp,hpd⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(h.tags.priv M hm').1,hne⟩))
  have peq := eq_of_subset_of_card_le pair (by
    rw [card_pair hpi]
    have he' := card_sdiff_add_card_inter M D
    have he'' := card_union_add_card_inter M D
    have := h.act D hd'
    omega)
  have hiy := (block Y hy).2.2.2
  apply (block Y hy).2.2.1
  intro x hx
  by_contra hxd
  have hxm := (mem_union.mp (hym hx)).resolve_right hxd
  have hxn := (mem_union.mp (hyn hx)).resolve_right hxd
  have hp' : x ∈ ({p,i M} : Face n) := peq.symm ▸ mem_sdiff.mpr ⟨hxm,hxd⟩
  rcases mem_insert.mp hp' with e | e
  · subst x
    exact (mem_insert.mp hxn).elim (fun e => hum (e ▸ hxm)) (notMem_erase _ _)
  · exact hiy (mem_singleton.mp e ▸ hx)

end FacetCount
end

section
namespace FacetCount
variable {n : ℕ}

/-- Strict rank-price bound for a missing intersection of facets. -/
theorem strict_bound (hn : 5 ≤ n) {facets active free : Family n} {s : Face n}
    (h : Hypotheses facets active free s) :
    active.card + q free ≤ width (n - 1) - 1 := by
  by_contra! hh
  have bad : width (n-1) ≤ active.card + q free := by omega
  obtain ⟨o,_⟩ := h.nonempty
  obtain ⟨i,t⟩ := choose_tags h
  obtain ⟨k,l,b⟩ := balanced_exists hn active
  apply no_rigid o (P := facets) (A := active) (F := free) (s := s) (i := i) (k := k) (l := l)
  by_cases h9 : 9 ≤ n
  · exact rigid_large h9 o h t b bad
  · exact rigid_small hn (by omega) o h t b bad

end FacetCount
end

section
section
/-! Chains of finite sets over two elements. -/
open scoped Classical
namespace ClosedGrowth
variable {n : ℕ}

/-- The boundary of a chain of finite sets, including the empty face. -/
noncomputable def bd (z : Finset (Fin n) → ZMod 2) (r : Finset (Fin n)) : ZMod 2 :=
  ∑ i ∈ Finset.univ.filter (· ∉ r), z (insert i r)

lemma two_self (a : ZMod 2) : a + a = 0 := CharTwo.add_self_eq_zero a

lemma bd_add (a b : Finset (Fin n) → ZMod 2) (r) : bd (fun t => a t + b t) r = bd a r + bd b r :=
  Finset.sum_add_distrib

lemma bd_bd (z : Finset (Fin n) → ZMod 2) (r) : bd (bd z) r = 0 := by
  unfold bd
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun p _ => ⟨p.2,p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ _
    change z (insert j (insert i r)) + z (insert i (insert j r)) = 0
    rw [Finset.insert_comm]
    exact two_self _
  · rintro ⟨i,j⟩ h _ eq
    simp only [Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_insert,not_or] at h
    exact h.2.1 (congrArg Sigma.fst eq)
  · rintro ⟨i,j⟩ h
    simp only [Finset.mem_sigma,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_insert,not_or] at h ⊢
    exact ⟨h.2.2,fun e => h.2.1 e.symm,h.1⟩
  · rintro ⟨i,j⟩ _
    rfl

/-- A cone is exact. -/
lemma coneExact (i : Fin n) (z : Finset (Fin n) → ZMod 2) (cyc : ∀ r, bd z r = 0) (r) :
    bd (fun t => if i ∈ t then z (t.erase i) else 0) r = z r := by
  unfold bd
  by_cases h : i ∈ r
  · have c := cyc (r.erase i)
    unfold bd at c
    have split : Finset.univ.filter (· ∉ r.erase i) =
        insert i (Finset.univ.filter (· ∉ r)) := by
      ext j
      by_cases e : j = i <;> simp [e,h]
    rw [split,Finset.sum_insert (by simp [h]),Finset.insert_erase h] at c
    have eq : ∀ j ∈ Finset.univ.filter (· ∉ r),
        (if i ∈ insert j r then z ((insert j r).erase i) else 0) = z (insert j (r.erase i)) := by
      intro j hj
      have ne : j ≠ i := fun e => (Finset.mem_filter.mp hj).2 (e ▸ h)
      rw [if_pos (Finset.mem_insert_of_mem h),Finset.erase_insert_of_ne ne]
    rw [Finset.sum_congr rfl eq]
    exact (CharTwo.add_eq_zero.mp c).symm
  · rw [Finset.sum_eq_single_of_mem i (by simp [h])]
    · simp [Finset.erase_insert h]
    · intro j _ ne
      exact if_neg (by simp [h,ne.symm])

end ClosedGrowth
end
open FacetCount

section
/-! The rank of the boundary columns pays for grouping free facets.
A family of uniform sets splits into parts closed under sharing a ridge. Each part is either
independent, or has rank at least its number of letters less one. -/
open scoped Classical
namespace ClosedGrowth
variable {n : ℕ}

theorem boundary_bd (c : Chain n) : boundary c = bd c := rfl

lemma boundary_sum (c : Chain n) : boundary c = ∑ X : Face n, c X • column X := by
  symm
  funext Y
  unfold boundary
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,column,mul_ite,mul_one,mul_zero]
  rw [← Finset.sum_filter]
  have : (Finset.univ.filter fun X : Face n => Y ⊆ X ∧ Y.card + 1 = X.card) =
      (Finset.univ.filter (· ∉ Y)).image fun i => insert i Y := by
    ext X
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    exact Finset.exists_eq_insert_iff.symm
  rw [this,Finset.sum_image]
  intro i hi j _ eq
  have hi' := (Finset.mem_filter.mp hi).2
  have : i ∈ insert j Y := by
    have h : i ∈ insert i Y := Finset.mem_insert_self _ _
    simpa only [show insert i Y = insert j Y from eq] using h
  exact (Finset.mem_insert.mp this).resolve_right hi'

lemma column_cycle (T : Face n) : boundary (column T) = 0 := by
  have : column T = boundary (Pi.single T 1) := by
    rw [boundary_sum]
    rw [Finset.sum_eq_single_of_mem T (Finset.mem_univ _)]
    · simp
    · intro X _ ne
      simp [Pi.single_eq_of_ne ne]
  rw [this,boundary_bd,boundary_bd]
  exact funext (bd_bd _)

/-- The span of the boundary columns of a family. -/
noncomputable def cols (A : Family n) : Submodule (ZMod 2) (Chain n) :=
  Submodule.span (ZMod 2) (column '' (A : Set (Face n)))

noncomputable def rk (A : Family n) : ℕ := Module.finrank (ZMod 2) (cols A)

lemma rank_rk (A : Family n) : boundaryRank A = rk A := by
  unfold boundaryRank rk cols
  rw [Matrix.rank_eq_finrank_span_cols]
  have : Set.range (boundaryMatrix A).col = column '' (A : Set (Face n)) := by
    ext v
    constructor
    · rintro ⟨X,rfl⟩
      exact ⟨X.val,X.property,rfl⟩
    · rintro ⟨X,hX,rfl⟩
      exact ⟨⟨X,hX⟩,rfl⟩
  rw [this]

lemma column_mem {A : Family n} {X : Face n} (h : X ∈ A) : column X ∈ cols A :=
  Submodule.subset_span ⟨X,h,rfl⟩

lemma cols_mono {A B : Family n} (h : A ⊆ B) : cols A ≤ cols B :=
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr h))

lemma rk_mono {A B : Family n} (h : A ⊆ B) : rk A ≤ rk B :=
  Submodule.finrank_mono (cols_mono h)

lemma cols_support {A : Family n} {v : Chain n} (hv : v ∈ cols A) {Y : Face n} (h : v Y ≠ 0) :
    ∃ X ∈ A, column X Y ≠ 0 := by
  by_contra! no
  apply h
  refine Submodule.span_induction (p := fun v _ => v Y = 0) ?_ rfl ?_ ?_ hv
  · rintro _ ⟨X,hX,rfl⟩
    exact no X hX
  · intro a b _ _ ha hb
    rw [Pi.add_apply,ha,hb,add_zero]
  · intro t a _ ha
    rw [Pi.smul_apply,ha,smul_zero]

lemma column_ne {X Y : Face n} : column X Y ≠ 0 ↔ Y ⊆ X ∧ Y.card + 1 = X.card := by
  unfold column
  split <;> simp_all

lemma column_erase {X : Face n} {x : Fin n} (h : x ∈ X) : column X (X.erase x) ≠ 0 :=
  column_ne.mpr ⟨Finset.erase_subset _ _,Finset.card_erase_add_one h⟩

lemma rk_pos {A : Family n} {X : Face n} (h : X ∈ A) (ne : X.Nonempty) : 1 ≤ rk A := by
  obtain ⟨x,hx⟩ := ne
  have : Nontrivial (cols A) := by
    refine ⟨⟨⟨column X,column_mem h⟩,0,fun e => column_erase hx ?_⟩⟩
    have := congrArg Subtype.val e
    exact congrFun this _
  exact Module.finrank_pos

lemma rk_insert {A : Family n} {X : Face n} (h : column X ∉ cols A) :
    rk A + 1 ≤ rk (insert X A) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (cols_mono (Finset.subset_insert _ _)) fun e => h ?_
  rw [e]
  exact column_mem (Finset.mem_insert_self _ _)

/-- Two sets share a ridge. -/
def Touch (X Y : Face n) : Prop := ∃ R, column X R ≠ 0 ∧ column Y R ≠ 0

lemma rk_split {A B : Family n} (h : ∀ X ∈ A, ∀ Y ∈ B, ¬ Touch X Y) :
    rk A + rk B ≤ rk (A ∪ B) := by
  have bot : cols A ⊓ cols B = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨ha,hb⟩
    rw [Submodule.mem_bot]
    funext Y
    by_contra ne
    obtain ⟨X,hX,x⟩ := cols_support ha ne
    obtain ⟨Z,hZ,z⟩ := cols_support hb ne
    exact h X hX Z hZ ⟨Y,x,z⟩
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (cols A) (cols B)
  rw [bot,finrank_bot,add_zero] at eq
  unfold rk
  rw [← eq]
  exact Submodule.finrank_mono (sup_le (cols_mono Finset.subset_union_left)
    (cols_mono Finset.subset_union_right))

/-- No proper nonempty part is closed under sharing a ridge. -/
def Tight (K : Family n) : Prop :=
  ∀ L ⊆ K, L.Nonempty → (∀ X ∈ L, ∀ Y ∈ K, Touch X Y → Y ∈ L) → L = K

def letters (K : Family n) : Face n := K.biUnion id

lemma sub_letters {K : Family n} {X : Face n} (h : X ∈ K) : X ⊆ letters K :=
  Finset.subset_biUnion_of_mem id h

/-- Grow a part of a tight family one set at a time. Each new letter raises the rank. -/
theorem grow {K L : Family n} {k : ℕ} (hk : 2 ≤ k) (size : ∀ X ∈ K, X.card = k) (tight : Tight K)
    (sub : L ⊆ K) (ne : L.Nonempty) (good : (letters L).card ≤ rk L + 1) :
    (letters K).card ≤ rk K + 1 := by
  let S := K.powerset.filter fun L => L.Nonempty ∧ (letters L).card ≤ rk L + 1
  obtain ⟨M,hM,top⟩ := S.exists_max_image Finset.card
    ⟨L,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,ne,good⟩⟩
  obtain ⟨MK,Mn,Mg⟩ := Finset.mem_filter.mp hM
  rw [Finset.mem_powerset] at MK
  by_cases all : ∀ X ∈ M, ∀ Y ∈ K, Touch X Y → Y ∈ M
  · rwa [tight M MK Mn all] at Mg
  push Not at all
  obtain ⟨X,hX,Y,hY,⟨R,xr,yr⟩,no⟩ := all
  exfalso
  have inS : insert Y M ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.insert_subset hY MK),Finset.insert_nonempty _ _,?_⟩
    have lt : letters (insert Y M) = Y ∪ letters M := Finset.biUnion_insert
    obtain ⟨RX,_⟩ := column_ne.mp xr
    obtain ⟨y,yR,hy⟩ := Finset.exists_eq_insert_iff.mpr (column_ne.mp yr)
    have RM : R ⊆ letters M := RX.trans (sub_letters hX)
    by_cases old : y ∈ letters M
    · have : Y ∪ letters M = letters M := Finset.union_eq_right.mpr (by
        rw [← hy]; exact Finset.insert_subset old RM)
      rw [lt,this]
      exact Mg.trans (Nat.add_le_add_right (rk_mono (Finset.subset_insert _ _)) 1)
    · have eq : Y ∪ letters M = insert y (letters M) := by
        rw [← hy,Finset.insert_union,Finset.union_eq_right.mpr RM]
      have fresh : column Y ∉ cols M := by
        intro h
        have Rn : R.Nonempty := by
          rw [← Finset.card_pos]
          have := (column_ne.mp yr).2
          rw [size Y hY] at this
          omega
        obtain ⟨z,hz⟩ := Rn
        have zY : z ∈ Y := by rw [← hy]; exact Finset.mem_insert_of_mem hz
        obtain ⟨Z,hZ,cz⟩ := cols_support h (column_erase zY)
        refine old (sub_letters hZ ((column_ne.mp cz).1 (Finset.mem_erase.mpr ⟨?_,?_⟩)))
        · exact fun e => yR (e ▸ hz)
        · rw [← hy]; exact Finset.mem_insert_self _ _
      rw [lt,eq]
      have := rk_insert fresh
      have := Finset.card_insert_le y (letters M)
      omega
  have := top _ inS
  rw [Finset.card_insert_of_notMem no] at this
  omega

/-- The sets used by a chain. -/
noncomputable def supp (c : Chain n) : Family n := Finset.univ.filter fun X => c X ≠ 0

lemma mem_supp {c : Chain n} {X : Face n} : X ∈ supp c ↔ c X ≠ 0 := by simp [supp]

lemma boundary_mem (c : Chain n) (A : Family n) (h : supp c ⊆ A) : boundary c ∈ cols A := by
  rw [boundary_sum]
  refine Submodule.sum_mem _ fun X _ => ?_
  by_cases hX : c X = 0
  · rw [hX,zero_smul]; exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (column_mem (h (mem_supp.mpr hX)))

/-- Strip the letter a. -/
def strip (a : Fin n) : Chain n →ₗ[ZMod 2] Chain n where
  toFun c := fun Y => if a ∈ Y then 0 else c (insert a Y)
  map_add' c e := by funext Y; by_cases h : a ∈ Y <;> simp [h]
  map_smul' t c := by funext Y; by_cases h : a ∈ Y <;> simp [h]

lemma strip_column {a : Fin n} {Y : Face n} (h : a ∉ Y) : strip a (column (insert a Y)) = column Y := by
  funext Z
  change (if a ∈ Z then 0 else column (insert a Y) (insert a Z)) = _
  by_cases hz : a ∈ Z
  · rw [if_pos hz]
    symm
    by_contra ne
    exact h ((column_ne.mp ne).1 hz)
  · rw [if_neg hz]
    unfold column
    refine if_congr (and_congr (Finset.insert_subset_insert_iff hz) ?_) rfl rfl
    rw [Finset.card_insert_of_notMem h,Finset.card_insert_of_notMem hz]
    omega

lemma strip_cycle {a : Fin n} {c : Chain n} (h : boundary c = 0) : boundary (strip a c) = 0 := by
  have h' (Y) : bd c Y = 0 := by rw [← boundary_bd,h]; rfl
  rw [boundary_bd]
  funext Y
  by_cases ha : a ∈ Y
  · exact Finset.sum_eq_zero fun i _ => if_pos (Finset.mem_insert_of_mem ha)
  · have e := h' (insert a Y)
    unfold bd at e ⊢
    have split : Finset.univ.filter (· ∉ Y) =
        insert a (Finset.univ.filter (· ∉ insert a Y)) := by
      ext j
      by_cases q : j = a <;> simp [q,ha]
    rw [split,Finset.sum_insert (by simp)]
    rw [show strip a c (insert a Y) = 0 from if_pos (Finset.mem_insert_self _ _),zero_add,
      Pi.zero_apply,← e]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := (Finset.mem_filter.mp hj).2
    have ne : a ∉ insert j Y := by
      rw [Finset.mem_insert,not_or]
      exact ⟨fun e => hj' (e ▸ Finset.mem_insert_self _ _),ha⟩
    change (if a ∈ insert j Y then 0 else c (insert a (insert j Y))) = _
    rw [if_neg ne,Finset.insert_comm]

/-- Coning a dependent family over a new letter raises its rank. -/
lemma rk_lift {a : Fin n} {c : Chain n} (cyc : boundary c = 0) (ne : c ≠ 0)
    (out : ∀ X ∈ supp c, a ∉ X) :
    rk (supp c) + 1 ≤ rk ((supp c).image (insert a)) := by
  let L := (supp c).image (insert a)
  let T := (strip a).domRestrict (cols L)
  have rn := LinearMap.finrank_range_add_finrank_ker T
  have big : cols (supp c) ≤ LinearMap.range T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨X,hX,rfl⟩
    exact ⟨⟨column (insert a X),column_mem (Finset.mem_image_of_mem _ hX)⟩,strip_column (out X hX)⟩
  have le : rk (supp c) ≤ Module.finrank (ZMod 2) (LinearMap.range T) := Submodule.finrank_mono big
  let w : Chain n := ∑ X ∈ supp c, c X • column (insert a X)
  have wL : w ∈ cols L := Submodule.sum_mem _ fun X hX =>
    Submodule.smul_mem _ _ (column_mem (Finset.mem_image_of_mem _ hX))
  have wz : strip a w = 0 := by
    rw [map_sum,← cyc]
    rw [boundary_sum]
    rw [← Finset.sum_subset (Finset.subset_univ (supp c))]
    · refine Finset.sum_congr rfl fun X hX => ?_
      rw [map_smul,strip_column (out X hX)]
    · intro X _ hX
      rw [not_not.mp fun h => hX (mem_supp.mpr h),zero_smul]
  obtain ⟨X,hX⟩ := Function.ne_iff.mp ne
  have wn : w X ≠ 0 := by
    have hs : X ∈ supp c := mem_supp.mpr hX
    change (∑ Y ∈ supp c, c Y • column (insert a Y)) X ≠ 0
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem X hs]
    · have : column (insert a X) X = 1 := by
        unfold column
        rw [if_pos ⟨Finset.subset_insert _ _,(Finset.card_insert_of_notMem (out X hs)).symm⟩]
      rw [Pi.smul_apply,this,smul_eq_mul,mul_one]
      exact hX
    · intro Y hY ney
      rw [Pi.smul_apply,smul_eq_mul]
      refine mul_eq_zero_of_right _ (by_contra fun h => ney ?_)
      obtain ⟨sub,card⟩ := column_ne.mp h
      rw [Finset.card_insert_of_notMem (out Y hY)] at card
      refine (Finset.eq_of_subset_of_card_le (fun i hi => ?_) (by omega)).symm
      exact (Finset.mem_insert.mp (sub hi)).resolve_left fun e => out X hs (e ▸ hi)
  have kn : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker T) := by
    have : Nontrivial (LinearMap.ker T) := by
      refine ⟨⟨⟨⟨w,wL⟩,wz⟩,0,fun e => wn ?_⟩⟩
      have := congrArg (fun t => (t.val.val : Chain n) X) e
      exact this
    exact Module.finrank_pos
  change rk (supp c) + 1 ≤ Module.finrank (ZMod 2) (cols L)
  omega

/-- Cut a cycle down to a part closed under sharing a ridge. -/
lemma cut_cycle {c : Chain n} (cyc : boundary c = 0) (L : Family n)
    (closed : ∀ X ∈ L, ∀ Y ∈ supp c, Touch X Y → Y ∈ L) :
    boundary (fun X => if X ∈ L then c X else 0) = 0 := by
  funext R
  have h := congrFun cyc R
  rw [boundary_sum] at h ⊢
  rw [Finset.sum_apply] at h ⊢
  simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h ⊢
  by_cases hit : ∃ X ∈ L, column X R ≠ 0
  · obtain ⟨X,hX,xr⟩ := hit
    refine Eq.trans (Finset.sum_congr rfl fun Y _ => ?_) h
    by_cases hY : Y ∈ L
    · rw [if_pos hY]
    · rw [if_neg hY,zero_mul]
      symm
      by_contra ne
      exact hY (closed X hX Y (mem_supp.mpr (left_ne_zero_of_mul ne))
        ⟨R,xr,right_ne_zero_of_mul ne⟩)
  · push Not at hit
    refine Finset.sum_eq_zero fun Y _ => ?_
    by_cases hY : Y ∈ L
    · rw [hit Y hY,mul_zero]
    · rw [if_neg hY,zero_mul]

/-- Inside every nonzero cycle there is one whose rank pays for its letters. -/
theorem paidCycle (k : ℕ) (hk : 1 ≤ k) : ∀ c : Chain n, c ≠ 0 → boundary c = 0 →
    (∀ X ∈ supp c, X.card = k) →
    ∃ e : Chain n, e ≠ 0 ∧ boundary e = 0 ∧ supp e ⊆ supp c ∧
      (letters (supp e)).card ≤ rk (supp e) + 1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    intro c ne cyc size
    obtain ⟨X,hX⟩ := Function.ne_iff.mp ne
    have hs := mem_supp.mpr hX
    obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp (size X hs)
    obtain ⟨y,hy,yx⟩ : ∃ y, c {y} ≠ 0 ∧ y ≠ x := by
      by_contra! no
      have h : bd c ∅ = 0 := by rw [← boundary_bd,cyc]; rfl
      unfold bd at h
      rw [Finset.sum_eq_single_of_mem x (by simp)] at h
      · exact hX (by simpa using h)
      · intro y _ hne
        exact by_contra fun h => hne (no y (by simpa using h))
    let e : Chain n := fun X => if X = {x} ∨ X = {y} then 1 else 0
    have se : supp e = {{x},{y}} := by
      ext X
      rw [mem_supp,Finset.mem_insert,Finset.mem_singleton]
      change (if X = {x} ∨ X = {y} then (1 : ZMod 2) else 0) ≠ 0 ↔ _
      by_cases h : X = {x} ∨ X = {y}
      · rw [if_pos h]; exact iff_of_true one_ne_zero h
      · rw [if_neg h]; exact iff_of_false (fun h => h rfl) h
    have ce : boundary e = 0 := by
      rw [boundary_bd]
      funext R
      unfold bd
      rw [Pi.zero_apply]
      by_cases hR : R = ∅
      · subst hR
        have : ∀ i : Fin n, e (insert i ∅) = if i = x ∨ i = y then 1 else 0 := by
          intro i; simp [e]
        simp only [this,Finset.notMem_empty,not_false_eq_true,Finset.filter_true]
        rw [← Finset.sum_filter]
        have : Finset.univ.filter (fun i => i = x ∨ i = y) = {x,y} := by ext i; simp
        rw [this,Finset.sum_pair yx.symm]
        decide
      · refine Finset.sum_eq_zero fun i hi => if_neg ?_
        have hi' := (Finset.mem_filter.mp hi).2
        rintro (h | h) <;>
        · have := congrArg Finset.card h
          rw [Finset.card_insert_of_notMem hi',Finset.card_singleton] at this
          exact hR (Finset.card_eq_zero.mp (by omega))
    refine ⟨e,fun h => ?_,ce,?_,?_⟩
    · have := congrFun h {x}
      simp [e] at this
    · rw [se]
      intro X hX
      rcases Finset.mem_insert.mp hX with rfl | hX
      · exact hs
      · rw [Finset.mem_singleton.mp hX]; exact mem_supp.mpr hy
    · have h1 : 1 ≤ rk (supp e) := rk_pos (X := {x}) (by rw [se]; simp) (by simp)
      have h2 : letters (supp e) = {x,y} := by
        rw [se]; ext i; simp [letters]
      rw [h2,Finset.card_pair yx.symm]
      omega
  | succ k hk ih =>
    intro c ne cyc size
    let S := Finset.univ.filter fun e : Chain n => e ≠ 0 ∧ boundary e = 0 ∧ supp e ⊆ supp c
    obtain ⟨e,he,least⟩ := S.exists_min_image (fun e => (supp e).card)
      ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne,cyc,subset_rfl⟩⟩
    obtain ⟨_,en,ec,es⟩ := Finset.mem_filter.mp he
    have tight : Tight (supp e) := by
      intro L sub Ln closed
      let g : Chain n := fun X => if X ∈ L then e X else 0
      have sg : supp g = L := by
        ext X
        by_cases h : X ∈ L
        · simp [mem_supp,g,h,mem_supp.mp (sub h)]
        · simp [mem_supp,g,h]
      have gn : g ≠ 0 := by
        rintro h
        obtain ⟨X,hX⟩ := Ln
        rw [← sg,mem_supp,h] at hX
        exact hX rfl
      have := least g (Finset.mem_filter.mpr ⟨Finset.mem_univ _,gn,cut_cycle ec L closed,
        by rw [sg]; exact sub.trans es⟩)
      rw [sg] at this
      exact Finset.eq_of_subset_of_card_le sub this
    obtain ⟨X,hX⟩ := Function.ne_iff.mp en
    have hs := mem_supp.mpr hX
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < X.card by rw [size X (es hs)]; omega)
    have inside (Y) (hY : Y ∈ supp (strip a e)) : a ∉ Y ∧ insert a Y ∈ supp e := by
      rw [mem_supp] at hY
      change (if a ∈ Y then 0 else e (insert a Y)) ≠ 0 at hY
      by_cases h : a ∈ Y
      · simp [h] at hY
      · rw [if_neg h] at hY; exact ⟨h,mem_supp.mpr hY⟩
    obtain ⟨f,fn,fc,fs,fg⟩ := ih (strip a e) (fun h => by
        have := congrFun h (X.erase a)
        change (if a ∈ X.erase a then 0 else e (insert a (X.erase a))) = 0 at this
        rw [if_neg (Finset.notMem_erase _ _),Finset.insert_erase ha] at this
        exact hX this) (strip_cycle ec) (fun Y hY => by
        obtain ⟨h1,h2⟩ := inside Y hY
        have := size _ (es h2)
        rw [Finset.card_insert_of_notMem h1] at this
        omega)
    have lift := rk_lift fc fn fun Y hY => (inside Y (fs hY)).1
    refine ⟨e,en,ec,es,?_⟩
    refine grow (k := k+1) (by omega) (fun Y hY => size Y (es hY)) tight
      (L := (supp f).image (insert a)) ?_ ?_ ?_
    · intro Y hY
      obtain ⟨Z,hZ,rfl⟩ := Finset.mem_image.mp hY
      exact (inside Z (fs hZ)).2
    · obtain ⟨Z,hZ⟩ := Function.ne_iff.mp fn
      exact ⟨_,Finset.mem_image_of_mem _ (mem_supp.mpr hZ)⟩
    · have : letters ((supp f).image (insert a)) ⊆ insert a (letters (supp f)) := by
        intro i hi
        obtain ⟨Y,hY,iY⟩ := Finset.mem_biUnion.mp hi
        obtain ⟨Z,hZ,rfl⟩ := Finset.mem_image.mp hY
        rcases Finset.mem_insert.mp iY with rfl | h
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (sub_letters hZ h)
      have := Finset.card_le_card this
      have := Finset.card_insert_le a (letters (supp f))
      omega

end ClosedGrowth
end
open FacetCount

section
/-! Lemma 12 (rank price): every family is covered by single sets and letter groups
whose total cost is at most the boundary rank of its uniform subfaces. -/
open scoped Classical
namespace ClosedGrowth
variable {n : ℕ}

lemma mem_level {D : Family n} {k : ℕ} {X : Face n} :
    X ∈ level D k ↔ ∃ M ∈ D, X ⊆ M ∧ X.card = k := by
  simp [level,Finset.mem_powersetCard]

lemma touch_symm {X Y : Face n} : Touch X Y → Touch Y X := fun ⟨R,h,g⟩ => ⟨R,g,h⟩

/-- All uniform subsets of one set lie in the same closed part. -/
lemma level_same {A K : Family n} {k : ℕ} (closed : ∀ X ∈ K, ∀ Y ∈ A, Touch X Y → Y ∈ K)
    {M : Face n} (all : ∀ X ⊆ M, X.card = k → X ∈ A) {X : Face n} (hX : X ∈ K) (XM : X ⊆ M)
    (Xk : X.card = k) : ∀ Y ⊆ M, Y.card = k → Y ∈ K := by
  intro Y YM Yk
  generalize hm : (Y \ X).card = m
  induction m generalizing X with
  | zero =>
    have : Y ⊆ X := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hm)
    rwa [Finset.eq_of_subset_of_card_le this (by omega)]
  | succ m ih =>
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (Y \ X).card by omega)
    obtain ⟨yY,yX⟩ := Finset.mem_sdiff.mp hy
    have : ¬ X ⊆ Y := fun h =>
      yX (by rw [Finset.eq_of_subset_of_card_le h (by omega)]; exact yY)
    obtain ⟨x,xX,xY⟩ := Finset.not_subset.mp this
    have ye : y ∉ X.erase x := fun h => yX (Finset.mem_of_mem_erase h)
    have c1 := Finset.card_erase_add_one xX
    have c2 : (insert y (X.erase x)).card = k := by
      rw [Finset.card_insert_of_notMem ye]; omega
    have sub : insert y (X.erase x) ⊆ M :=
      Finset.insert_subset (YM yY) ((Finset.erase_subset _ _).trans XM)
    refine ih (X := insert y (X.erase x)) (closed X hX _ (all _ sub c2) ⟨X.erase x,
      column_erase xX,column_ne.mpr ⟨Finset.subset_insert _ _,
        (Finset.card_insert_of_notMem ye).symm⟩⟩) sub c2 ?_
    have : Y \ insert y (X.erase x) = (Y \ X).erase y := by
      ext i
      simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase,not_or,not_and]
      constructor
      · rintro ⟨h1,h2,h3⟩
        exact ⟨h2,h1,fun h => h3 (fun e => xY (e ▸ h1)) h⟩
      · rintro ⟨h1,h2,h3⟩
        exact ⟨h2,h1,fun _ => h3⟩
    rw [this,Finset.card_erase_of_mem hy]
    omega

/-- Independent columns. -/
lemma rk_free {K : Family n} (h : ∀ c : Chain n, supp c ⊆ K → boundary c = 0 → c = 0) :
    rk K = K.card := by
  have li : LinearIndependent (ZMod 2) fun X : K => column X.val := by
    rw [Fintype.linearIndependent_iff]
    intro g hg X
    let c : Chain n := fun Y => if h : Y ∈ K then g ⟨Y,h⟩ else 0
    have sc : supp c ⊆ K := by
      intro Y hY
      by_contra no
      exact mem_supp.mp hY (dif_neg no)
    have bc : boundary c = 0 := by
      rw [← hg]
      rw [boundary_sum]
      rw [← Finset.sum_subset (Finset.subset_univ K)]
      · rw [← Finset.sum_coe_sort K]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [show c Y.val = g Y from dif_pos Y.property]
      · intro Y _ hY
        rw [show c Y = 0 from dif_neg hY,zero_smul]
    have := congrFun (h c sc bc) X.val
    rwa [show c X.val = g X from dif_pos X.property] at this
  have := finrank_span_eq_card li
  rw [Fintype.card_coe] at this
  rw [← this]
  unfold rk cols
  have : column '' (K : Set (Face n)) = Set.range fun X : K => column X.val := by
    ext v
    constructor
    · rintro ⟨X,hX,rfl⟩
      exact ⟨⟨X,hX⟩,rfl⟩
    · rintro ⟨X,rfl⟩
      exact ⟨X.val,X.property,rfl⟩
  rw [this]

theorem payGroups {k : ℕ} (hk : 2 ≤ k) (D : Family n) (anti : ∀ M ∈ D, ∀ N ∈ D, M ⊆ N → M = N)
    (big : ∀ M ∈ D, k ≤ M.card) :
    ∃ Q G : Family n, (∀ M ∈ D, M ∈ Q ∨ ∃ P ∈ G, M ⊂ P) ∧ (∀ P ∈ G, P.Nonempty) ∧
      Q.card + ∑ P ∈ G, (P.card-1) ≤ rk (level D k) := by
  generalize hm : D.card = m
  induction m using Nat.strong_induction_on generalizing D with
  | _ m ih =>
  rcases D.eq_empty_or_nonempty with rfl | ⟨M0,hM0⟩
  · exact ⟨∅,∅,by simp,by simp,by simp⟩
  let A := level D k
  have inA (M) (hM : M ∈ D) (X) (XM : X ⊆ M) (Xk : X.card = k) : X ∈ A :=
    mem_level.mpr ⟨M,hM,XM,Xk⟩
  obtain ⟨X0,hX0,X0k⟩ := Finset.exists_subset_card_eq (big M0 hM0)
  let S := A.powerset.filter fun K => K.Nonempty ∧ ∀ X ∈ K, ∀ Y ∈ A, Touch X Y → Y ∈ K
  obtain ⟨K,hK,least⟩ := S.exists_min_image Finset.card
    ⟨A,Finset.mem_filter.mpr ⟨Finset.mem_powerset_self _,⟨X0,inA M0 hM0 X0 hX0 X0k⟩,
      fun _ _ _ hY _ => hY⟩⟩
  obtain ⟨KA,⟨X1,hX1⟩,closed⟩ := Finset.mem_filter.mp hK
  rw [Finset.mem_powerset] at KA
  have size (X) (hX : X ∈ K) : X.card = k := (mem_level.mp (KA hX)).choose_spec.2.2
  have tight : Tight K := by
    intro L sub Ln cl
    refine Finset.eq_of_subset_of_card_le sub (least L (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (sub.trans KA),Ln,fun X hX Y hY t => ?_⟩))
    exact cl X hX Y (closed X (sub hX) Y hY t) t
  have same (M) (hM : M ∈ D) {X} (hX : X ∈ K) (XM : X ⊆ M) :
      ∀ Y ⊆ M, Y.card = k → Y ∈ K := level_same closed (inA M hM) hX XM (size X hX)
  let D1 := D.filter fun M => ∃ X ∈ K, X ⊆ M
  let D2 := D.filter fun M => ¬ ∃ X ∈ K, X ⊆ M
  obtain ⟨M1,hM1,XM1,_⟩ := mem_level.mp (KA hX1)
  have less : D2.card < m := by
    rw [← hm]
    exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨M1,hM1,fun h => h ⟨X1,hX1,XM1⟩⟩)
  obtain ⟨Q2,G2,cov2,ne2,cost2⟩ := ih _ less D2
    (fun M hM N hN => anti M (Finset.mem_filter.mp hM).1 N (Finset.mem_filter.mp hN).1)
    (fun M hM => big M (Finset.mem_filter.mp hM).1) rfl
  have apart : rk K + rk (level D2 k) ≤ rk A := by
    refine (rk_split fun X hX Y hY t => ?_).trans (rk_mono (Finset.union_subset KA ?_))
    · obtain ⟨M,hM,YM,Yk⟩ := mem_level.mp hY
      obtain ⟨MD,no⟩ := Finset.mem_filter.mp hM
      exact no ⟨Y,closed X hX Y (inA M MD Y YM Yk) t,YM⟩
    · intro Y hY
      obtain ⟨M,hM,YM,Yk⟩ := mem_level.mp hY
      exact inA M (Finset.mem_filter.mp hM).1 Y YM Yk
  have within (M) (hM : M ∈ D1) : M ⊆ letters K := by
    obtain ⟨MD,X,hX,XM⟩ := Finset.mem_filter.mp hM
    intro i hi
    obtain ⟨Y,iY,YM,Yk⟩ := Finset.exists_subsuperset_card_eq
      (Finset.singleton_subset_iff.mpr hi) (by rw [Finset.card_singleton]; omega) (big M MD)
    exact sub_letters (same M MD hX XM Y YM Yk) (iY (Finset.mem_singleton_self i))
  have part : ∃ Q G : Family n, (∀ M ∈ D1, M ∈ Q ∨ ∃ P ∈ G, M ⊂ P) ∧ (∀ P ∈ G, P.Nonempty) ∧
      Q.card + ∑ P ∈ G, (P.card-1) ≤ rk K := by
    have X1n : X1.Nonempty := Finset.card_pos.mp (by rw [size X1 hX1]; omega)
    by_cases one : ∃ M ∈ D1, letters K ⊆ M
    · obtain ⟨M,hM,LM⟩ := one
      refine ⟨{M},∅,fun N hN => Or.inl (Finset.mem_singleton.mpr ?_),by simp,?_⟩
      · exact anti N (Finset.mem_filter.mp hN).1 M (Finset.mem_filter.mp hM).1
          ((within N hN).trans LM)
      · simpa using rk_pos hX1 X1n
    by_cases ind : ∀ c : Chain n, supp c ⊆ K → boundary c = 0 → c = 0
    · refine ⟨D1,∅,fun N hN => Or.inl hN,by simp,?_⟩
      rw [Finset.sum_empty,add_zero,rk_free ind]
      refine Finset.card_le_card fun M hM => ?_
      obtain ⟨MD,X,hX,XM⟩ := Finset.mem_filter.mp hM
      refine same M MD hX XM M subset_rfl (le_antisymm ?_ (big M MD))
      by_contra lt
      obtain ⟨T,TM,Tk⟩ := Finset.exists_subset_card_eq (show k+1 ≤ M.card by omega)
      have zero := ind (column T) (fun Y hY => by
        obtain ⟨YT,card⟩ := column_ne.mp (mem_supp.mp hY)
        exact same M MD hX XM Y (YT.trans TM) (by omega)) (column_cycle T)
      obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
      exact column_erase ht (congrFun zero _)
    · push Not at ind
      obtain ⟨c,sc,bc,cn⟩ := ind
      obtain ⟨e,en,_,es,good⟩ := paidCycle k (by omega) c cn bc fun X hX => size X (sc hX)
      obtain ⟨Z,hZ⟩ := Function.ne_iff.mp en
      have := grow hk size tight (es.trans sc) ⟨Z,mem_supp.mpr hZ⟩ good
      refine ⟨∅,{letters K},fun N hN => Or.inr ⟨_,Finset.mem_singleton_self _,within N hN,
        fun h => one ⟨N,hN,h⟩⟩,fun P hP => ?_,?_⟩
      · rw [Finset.mem_singleton.mp hP]
        exact X1n.mono (sub_letters hX1)
      · rw [Finset.card_empty,zero_add,Finset.sum_singleton]
        omega
  obtain ⟨Q1,G1,cov1,ne1,cost1⟩ := part
  refine ⟨Q1 ∪ Q2,G1 ∪ G2,fun M hM => ?_,fun P hP => ?_,?_⟩
  · by_cases h : ∃ X ∈ K, X ⊆ M
    · rcases cov1 M (Finset.mem_filter.mpr ⟨hM,h⟩) with h | ⟨P,hP,h⟩
      · exact Or.inl (Finset.mem_union_left _ h)
      · exact Or.inr ⟨P,Finset.mem_union_left _ hP,h⟩
    · rcases cov2 M (Finset.mem_filter.mpr ⟨hM,h⟩) with h | ⟨P,hP,h⟩
      · exact Or.inl (Finset.mem_union_right _ h)
      · exact Or.inr ⟨P,Finset.mem_union_right _ hP,h⟩
  · rcases Finset.mem_union.mp hP with h | h
    · exact ne1 P h
    · exact ne2 P h
  · have h1 := Finset.card_union_le Q1 Q2
    have h2 := Finset.sum_union_inter (s₁ := G1) (s₂ := G2) (f := fun P => P.card-1)
    have : rk A = rk (level D k) := rfl
    omega

end ClosedGrowth
end
end

section
open OMA.S_neural_code_max_closed_dimension_grows

section
/-! Exactness over two elements of the nerve of a convex cover of a compact convex set.
The hyperplane induction follows coverSum above, with chains in place of signed counts. -/
open Set
open scoped Classical
namespace ClosedGrowth
variable {n d : ℕ}

/-- The index set is a face over D. -/
def Hit {E : Type} (U : Fin n → Set E) (D : Set E) (t : Finset (Fin n)) : Prop :=
  ∃ x ∈ D, ∀ j ∈ t, x ∈ U j

lemma bdHit {E : Type} {U : Fin n → Set E} {D : Set E} {z : Finset (Fin n) → ZMod 2}
    (h : ∀ t, z t ≠ 0 → Hit U D t) (r) (hr : bd z r ≠ 0) : Hit U D r := by
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
  obtain ⟨x,hx,ux⟩ := h _ hi
  exact ⟨x,hx,fun j hj => ux j (Finset.mem_insert_of_mem hj)⟩

/-- Every cycle on the nerve of a closed convex cover of a compact convex set bounds there. -/
theorem exactCover {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Fin n → Set E) (g : ∀ i, IsClosed (U i) ∧ Convex ℝ (U i))
    (P : Set E) (pc : IsCompact P) (pv : Convex ℝ P) (cov : ∀ x ∈ P, ∃ i, x ∈ U i)
    (z : Finset (Fin n) → ZMod 2) (supp : ∀ t, z t ≠ 0 → Hit U P t) (cyc : ∀ r, bd z r = 0) :
    ∃ c : Finset (Fin n) → ZMod 2, (∀ t, c t ≠ 0 → Hit U P t) ∧ ∀ r, bd c r = z r := by
  suffices main : ∀ k : ℕ, ∀ D : Set E, (Finset.univ.filter (Hit U D)).card ≤ k → D ⊆ P →
      IsCompact D → Convex ℝ D → ∀ z : Finset (Fin n) → ZMod 2, (∀ t, z t ≠ 0 → Hit U D t) →
      (∀ r, bd z r = 0) →
      ∃ c : Finset (Fin n) → ZMod 2, (∀ t, c t ≠ 0 → Hit U D t) ∧ ∀ r, bd c r = z r from
    main _ P le_rfl subset_rfl pc pv z supp cyc
  clear z supp cyc
  intro k
  induction k with
  | zero =>
    intro D num _ _ _ z supp _
    have no (t) : ¬ Hit U D t := by
      have := Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero num))
      exact this (Finset.mem_univ t)
    have zero (t) : z t = 0 := by_contra fun h => no t (supp t h)
    exact ⟨z,supp,fun r => by simp [bd,zero]⟩
  | succ k ih =>
    intro D num dp dc dv z supp cyc
    by_cases de : D.Nonempty
    swap
    · have zero (t) : z t = 0 := by_contra fun h => by
        obtain ⟨x,hx,_⟩ := supp t h
        exact de ⟨x,hx⟩
      exact ⟨z,supp,fun r => by simp [bd,zero]⟩
    obtain ⟨x,dx⟩ := de
    obtain ⟨i,xi⟩ := cov x (dp dx)
    by_cases up : ∀ t, Hit U D t → Hit U D (insert i t)
    · refine ⟨_,?_,coneExact i z cyc⟩
      intro t ht
      by_cases it : i ∈ t
      · simp only [if_pos it] at ht
        simpa [Finset.insert_erase it] using up _ (supp _ ht)
      · simp [it] at ht
    push Not at up
    obtain ⟨t,ht,miss⟩ := up
    obtain ⟨y,dy,uy⟩ := ht
    let A := D ∩ ⋂ j ∈ t, U j
    have dis : Disjoint A (U i) := by
      apply Set.disjoint_left.mpr
      rintro w ⟨dw,uw⟩ wi
      apply miss
      refine ⟨w,dw,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact wi
      · exact mem_iInter₂.mp uw _ hj
    have ac : IsCompact A := dc.inter_right
      (isClosed_iInter fun j => isClosed_iInter fun _ => (g j).1)
    have av : Convex ℝ A := dv.inter (convex_iInter fun j => convex_iInter fun _ => (g j).2)
    obtain ⟨f,u,u',lo,lt,hi⟩ := geometric_hahn_banach_compact_closed av ac (g i).2 (g i).1 dis
    let L := D ∩ {w | f w ≤ u}
    let R := D ∩ {w | u ≤ f w}
    let Q := D ∩ {w | f w = u}
    have mono {W V : Set E} (h : W ⊆ V) (t) : Hit U W t → Hit U V t :=
      fun ⟨x,hx,ux⟩ => ⟨x,h hx,ux⟩
    have lesser {W : Set E} (wd : W ⊆ D) {a} (da : Hit U D a) (wa : ¬ Hit U W a) :
        (Finset.univ.filter (Hit U W)).card ≤ k := by
      have hlt : (Finset.univ.filter (Hit U W)).card < (Finset.univ.filter (Hit U D)).card := by
        apply Finset.card_lt_card
        refine (Finset.ssubset_iff_of_subset fun t ht => ?_).mpr ⟨a,?_,?_⟩
        · simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ht ⊢
          exact mono wd t ht
        · simpa using da
        · simpa using wa
      omega
    have lm := lesser (W := L) inter_subset_left (a := {i})
      ⟨x,dx,fun j hj => by rw [Finset.mem_singleton.mp hj]; exact xi⟩ (by
        rintro ⟨w,⟨_,wl⟩,ww⟩
        exact (lt.trans (hi w (ww i (Finset.mem_singleton_self _)))).not_ge wl)
    have rm := lesser (W := R) inter_subset_left (a := t) ⟨y,dy,uy⟩ (by
        rintro ⟨w,⟨dw,wr⟩,ww⟩
        exact (lo w ⟨dw,mem_iInter₂.mpr ww⟩).not_ge wr)
    have ql : Q ⊆ L := fun _ h => ⟨h.1,le_of_eq h.2⟩
    have qr : Q ⊆ R := fun _ h => ⟨h.1,ge_of_eq h.2⟩
    have qm : (Finset.univ.filter (Hit U Q)).card ≤ k := le_trans (Finset.card_le_card
      (Finset.monotone_filter_right _ fun t _ => mono ql t)) lm
    have both (t) (hl : Hit U L t) (hr : Hit U R t) : Hit U Q t := by
      obtain ⟨x,⟨hx,lo⟩,ux⟩ := hl
      obtain ⟨y,⟨hy,hi⟩,uy⟩ := hr
      obtain ⟨w,hw,eq⟩ := (convex_segment x y).isPreconnected.intermediate_value
        (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
        f.continuous.continuousOn (show u ∈ Icc (f x) (f y) from ⟨lo,hi⟩)
      exact ⟨w,⟨dv.segment_subset hx hy hw,eq⟩,
        fun j hj => (g j).2.segment_subset (ux _ hj) (uy _ hj) hw⟩
    let a (t) := if Hit U L t then z t else 0
    let b (t) := if Hit U L t then 0 else z t
    have ab (t) : a t + b t = z t := by
      by_cases h : Hit U L t <;> simp [a,b,h]
    have sa (t) (h : a t ≠ 0) : Hit U L t := by
      by_contra no; simp [a,no] at h
    have sb (t) (h : b t ≠ 0) : Hit U R t := by
      have no : ¬ Hit U L t := fun hl => by simp [b,hl] at h
      have hz : z t ≠ 0 := by simpa [b,no] using h
      obtain ⟨w,hw,uw⟩ := supp t hz
      rcases le_total (f w) u with low | high
      · exact (no ⟨w,⟨hw,low⟩,uw⟩).elim
      · exact ⟨w,⟨hw,high⟩,uw⟩
    have same (r) : bd a r = bd b r := by
      apply CharTwo.add_eq_zero.mp
      rw [← bd_add]
      simpa only [ab] using cyc r
    obtain ⟨c,sc,hc⟩ := ih Q qm (inter_subset_left.trans dp)
      (dc.inter_right (isClosed_eq f.continuous continuous_const))
      (dv.inter (convex_hyperplane f.toLinearMap.isLinear _)) (bd a)
      (fun t h => both t (bdHit sa t h) (bdHit sb t (same t ▸ h))) (bd_bd a)
    have keep {W : Set E} {p : Finset (Fin n) → ZMod 2} (qw : Q ⊆ W)
        (hp : ∀ t, p t ≠ 0 → Hit U W t) (t) (h : p t + c t ≠ 0) : Hit U W t := by
      by_cases h0 : p t = 0
      · rw [h0,zero_add] at h
        exact mono qw t (sc t h)
      · exact hp t h0
    obtain ⟨e,se,he⟩ := ih L lm (inter_subset_left.trans dp)
      (dc.inter_right (isClosed_le f.continuous continuous_const))
      (dv.inter (convex_halfSpace_le f.toLinearMap.isLinear _)) (fun t => a t + c t)
      (keep ql sa) (fun r => by rw [bd_add,hc]; exact two_self _)
    obtain ⟨e',se',he'⟩ := ih R rm (inter_subset_left.trans dp)
      (dc.inter_right (isClosed_le continuous_const f.continuous))
      (dv.inter (convex_halfSpace_ge f.toLinearMap.isLinear _)) (fun t => b t + c t)
      (keep qr sb) (fun r => by rw [bd_add,hc,same]; exact two_self _)
    refine ⟨fun t => e t + e' t,fun t h => ?_,fun r => ?_⟩
    · beta_reduce at h
      by_cases h0 : e t = 0
      · rw [h0,zero_add] at h
        exact mono inter_subset_left t (se' t h)
      · exact mono inter_subset_left t (se t h0)
    · rw [bd_add,he,he']
      calc a r + c r + (b r + c r) = (a r + b r) + (c r + c r) := by ring
        _ = z r := by rw [ab,two_self,add_zero]

/-- The link of a missing word is exact: every cycle on it bounds in it. -/
theorem linkExact {C : Set (Finset (Fin n))} (he : ∅ ∈ C) (h : RealizableIn C d)
    {s : Finset (Fin n)} (miss : s ∉ C) (z : Finset (Fin n) → ZMod 2)
    (supp : ∀ t, z t ≠ 0 → Disjoint s t ∧ ∃ a ∈ C, s ∪ t ⊆ a) (cyc : ∀ r, bd z r = 0) :
    ∃ c : Finset (Fin n) → ZMod 2,
      (∀ t, c t ≠ 0 → Disjoint s t ∧ ∃ a ∈ C, s ∪ t ⊆ a) ∧ ∀ r, bd c r = z r := by
  obtain ⟨U,hu,g⟩ := compactModel he h
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr (show s ≠ ∅ from fun e => miss (e ▸ he))
  let P := ⋂ j ∈ s, U j
  have pc : IsCompact P :=
    (g i).1.of_isClosed_subset (isClosed_iInter fun j => isClosed_iInter fun _ => (g j).1.isClosed)
      (fun _ hx => mem_iInter₂.mp hx i hi)
  have pv : Convex ℝ P := convex_iInter fun j => convex_iInter fun _ => (g j).2
  let V (j : Fin n) := if j ∈ s then ∅ else U j
  have hv (x j) : x ∈ V j ↔ j ∉ s ∧ x ∈ U j := by
    by_cases h : j ∈ s <;> simp [V,h]
  have gv (j) : IsClosed (V j) ∧ Convex ℝ (V j) := by
    by_cases h : j ∈ s
    · simp only [V,if_pos h]; exact ⟨isClosed_empty,convex_empty⟩
    · simp only [V,if_neg h]; exact ⟨(g j).1.isClosed,(g j).2⟩
  have cover (x) (hx : x ∈ P) : ∃ j, x ∈ V j := by
    by_contra! out
    exact miss ((hu s).mpr ⟨x,fun j => ⟨fun h => Classical.byContradiction fun hj =>
      out j ((hv x j).mpr ⟨hj,h⟩),fun h => mem_iInter₂.mp hx j h⟩⟩)
  have eq (t) : Hit V P t ↔ Disjoint s t ∧ ∃ a ∈ C, s ∪ t ⊆ a := by
    constructor
    · rintro ⟨x,hx,ht⟩
      obtain ⟨a,ha⟩ := pattern U x
      refine ⟨Finset.disjoint_right.mpr fun j hj => ((hv x j).mp (ht j hj)).1,a,
        (hu a).mpr ⟨x,ha⟩,fun j hj => ?_⟩
      rcases Finset.mem_union.mp hj with hj | hj
      · exact (ha j).mp (mem_iInter₂.mp hx j hj)
      · exact (ha j).mp ((hv x j).mp (ht j hj)).2
    · rintro ⟨dis,a,ha,sub⟩
      obtain ⟨x,hx⟩ := (hu a).mp ha
      exact ⟨x,mem_iInter₂.mpr fun j hj => (hx j).mpr (sub (Finset.mem_union_left _ hj)),
        fun j hj => (hv x j).mpr ⟨Finset.disjoint_right.mp dis hj,
          (hx j).mpr (sub (Finset.mem_union_right _ hj))⟩⟩
  obtain ⟨c,sc,hc⟩ := exactCover V gv P pc pv cover z (fun t h => (eq t).mpr (supp t h)) cyc
  exact ⟨c,fun t h => (eq t).mp (sc t h),hc⟩

end ClosedGrowth
end
open OMA.S_neural_code_max_closed_dimension_grows

section
/-! Free facets are attached one axis at a time, or in groups on a common vertex set. -/
open Set Metric Filter
open scoped RealInnerProductSpace
namespace ClosedGrowth
variable {n d r m : ℕ} {C D : Set (Word n)}

/-- One more coordinate never hurts. -/
lemma realize_succ (h : RealizableIn D d) : RealizableIn D (d+1) := by
  obtain ⟨U,hu,geo⟩ := h
  let e : Space (d+1) ≃ₗ[ℝ] (Space d × ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Space,Module.finrank_prod])
  let L : Space (d+1) →ₗ[ℝ] Space d := (LinearMap.fst ℝ _ _).comp e.toLinearMap
  refine ⟨fun i => L ⁻¹' U i,fun a => (hu a).trans ⟨?_,?_⟩,fun i =>
    ⟨(geo i).1.preimage L.continuous_of_finiteDimensional,(geo i).2.linear_preimage L⟩⟩
  · rintro ⟨x,hx⟩
    refine ⟨e.symm (x,0),fun i => ?_⟩
    rw [mem_preimage,← hx i]
    change (e (e.symm (x,0))).1 ∈ U i ↔ _
    rw [e.apply_symm_apply]
  · rintro ⟨x,hx⟩
    exact ⟨L x,hx⟩

/-- One new axis restores a free facet with all its subsets and keeps every old word. -/
theorem attachOne (de : ∅ ∈ D) (dc : D ⊆ C) (h : RealizableIn D d) (hd : 2 ≤ d)
    (M : Word n) (free : ∀ s ⊆ M, s ∈ C) :
    ∃ D' : Set (Word n), D ⊆ D' ∧ D' ⊆ C ∧ (∀ s ⊆ M, s ∈ D') ∧ RealizableIn D' (d+1) := by
  classical
  obtain ⟨U,hu,geo⟩ := compactModel de h
  let J := {s : Word n // s ⊆ M}
  obtain ⟨p,inj,unit⟩ := selectDistinct (fun (_ : J) (x : Space d) => ‖x‖ = 1) (by
    intro _ T fin
    obtain ⟨x,⟨hx,_⟩,no⟩ := freshPoint hd isOpen_univ
      (EuclideanSpace.single ⟨0,by omega⟩ (1:ℝ)) (by simp) (mem_univ _) T fin
    exact ⟨x,hx,no⟩)
  have bound : ∃ R : ℝ, 0 ≤ R ∧ ∀ i, ∀ x ∈ U i, ‖x‖ ≤ R := by
    have cp : IsCompact (⋃ i, U i) := isCompact_iUnion fun i => (geo i).1
    obtain ⟨R,hR⟩ := cp.isBounded.subset_closedBall (0 : Space d)
    exact ⟨|R|,abs_nonneg _,fun i x hx =>
      (mem_closedBall_zero_iff.mp (hR (mem_iUnion.mpr ⟨i,hx⟩))).trans (le_abs_self R)⟩
  obtain ⟨R,R0,hR⟩ := bound
  have gap (s : J) : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ w, w ≠ s → ⟪p s,p w⟫ ≤ c := by
    let g : J → ℝ := fun w => if w = s then 0 else ⟪p s,p w⟫
    obtain ⟨w,_,hw⟩ := Finset.exists_max_image Finset.univ g ⟨s,Finset.mem_univ _⟩
    refine ⟨g w,by simpa [g] using hw s (Finset.mem_univ _),?_,fun t ne => by
      simpa [g,ne] using hw t (Finset.mem_univ _)⟩
    by_cases e : w = s
    · simp [g,e]
    · simp only [g,if_neg e]
      exact (inner_lt_one_iff_real_of_norm_eq_one (unit s) (unit w)).mpr
        (fun eq => e (inj eq).symm)
  choose c c0 c1 hc using gap
  let X := Space d × ℝ
  let f (s : J) : X →L[ℝ] ℝ :=
    (innerSL ℝ (p s)).comp (ContinuousLinearMap.fst ℝ (Space d) ℝ) +
      R • ContinuousLinearMap.snd ℝ (Space d) ℝ
  have fv (s : J) (z : X) : f s z = ⟪p s,z.1⟫ + R * z.2 := rfl
  let q (s : J) : X := (p s,1)
  let A (i : Fin n) : Set X := U i ×ˢ ({0} : Set ℝ)
  let V (i : Fin n) : Set X := if i ∈ M then convexHull ℝ (A i ∪ range q) else A i
  have ca (i) : IsCompact (A i) ∧ Convex ℝ (A i) :=
    ⟨(geo i).1.prod isCompact_singleton,(geo i).2.prod (convex_singleton _)⟩
  have cv (i) : IsCompact (V i) ∧ Convex ℝ (V i) := by
    by_cases hi : i ∈ M
    · simp only [V,if_pos hi]
      exact ⟨compactPlus (ca i).1 (ca i).2 (finite_range q),convex_convexHull ℝ _⟩
    · simp only [V,if_neg hi]; exact ca i
  have av (i) : A i ⊆ V i := by
    intro z hz
    by_cases hi : i ∈ M
    · simp only [V,if_pos hi]; exact subset_convexHull ℝ _ (Or.inl hz)
    · simp only [V,if_neg hi]; exact hz
  have control (i) : V i ⊆ {z | 0 ≤ z.2 ∧ (z.2 = 0 → z ∈ A i)} := by
    by_cases hi : i ∈ M
    · simp only [V,if_pos hi]
      apply convexHull_min
      · rintro z (hz | ⟨s,rfl⟩)
        · exact ⟨le_of_eq hz.2.symm,fun _ => hz⟩
        · exact ⟨zero_le_one,fun h => (one_ne_zero h).elim⟩
      · apply convex_iff_forall_pos.mpr
        rintro x ⟨x0,hx⟩ y ⟨y0,hy⟩ a b a0 b0 ab
        have v : (a • x + b • y).2 = a * x.2 + b * y.2 := rfl
        refine ⟨?_,fun e => ?_⟩
        · rw [v]; positivity
        · rw [v] at e
          have h1 : 0 ≤ a * x.2 := by positivity
          have h2 : 0 ≤ b * y.2 := by positivity
          have xe : x.2 = 0 := (mul_eq_zero.mp (by linarith : a * x.2 = 0)).resolve_left a0.ne'
          have ye : y.2 = 0 := (mul_eq_zero.mp (by linarith : b * y.2 = 0)).resolve_left b0.ne'
          exact (ca i).2 (hx xe) (hy ye) a0.le b0.le ab
    · simp only [V,if_neg hi]
      exact fun z hz => ⟨le_of_eq hz.2.symm,fun _ => hz⟩
  let F (i : Fin n) : Set X := V i ∩ ⋂ s : J, ⋂ (_ : i ∉ s.val), {z | f s z ≤ R + c s}
  have gf (i) : IsClosed (F i) ∧ Convex ℝ (F i) :=
    ⟨(cv i).1.isClosed.inter (isClosed_iInter fun s => isClosed_iInter fun _ =>
        isClosed_le (f s).continuous continuous_const),
      (cv i).2.inter (convex_iInter fun s => convex_iInter fun _ =>
        convex_halfSpace_le (f s).toLinearMap.isLinear _)⟩
  have old (x : Space d) (i) : ((x,0) : X) ∈ F i ↔ x ∈ U i := by
    constructor
    · exact fun hx => ((control i hx.1).2 rfl).1
    · intro hx
      refine ⟨av i ⟨hx,rfl⟩,mem_iInter₂.mpr fun s _ => ?_⟩
      change f s (x,0) ≤ _
      rw [fv]
      have := real_inner_le_norm (p s) x
      rw [unit s,one_mul] at this
      have := hR i x hx
      have := c0 s
      change ⟪p s,x⟫ + R * 0 ≤ _
      linarith
  have new (s : J) (i) : q s ∈ F i ↔ i ∈ s.val := by
    constructor
    · intro hx
      by_contra no
      have := mem_iInter₂.mp hx.2 s no
      change f s (q s) ≤ _ at this
      rw [fv] at this
      change ⟪p s,p s⟫ + R * 1 ≤ _ at this
      rw [real_inner_self_eq_norm_sq,unit s] at this
      have := c1 s
      linarith
    · intro hi
      refine ⟨?_,mem_iInter₂.mpr fun w hw => ?_⟩
      · simp only [V,if_pos (s.property hi)]
        exact subset_convexHull ℝ _ (Or.inr (mem_range_self s))
      · change f w (q s) ≤ _
        rw [fv]
        change ⟪p w,p s⟫ + R * 1 ≤ _
        have := hc w s (fun e => hw (e ▸ hi))
        linarith
  let e : Space (d+1) ≃ₗ[ℝ] X :=
    LinearEquiv.ofFinrankEq _ _ (by simp [X,Space,Module.finrank_prod])
  refine ⟨{a | ∃ x, ∀ i, x ∈ e ⁻¹' F i ↔ i ∈ a},?_,?_,?_,fun i => e ⁻¹' F i,
    fun _ => Iff.rfl,fun i => ⟨(gf i).1.preimage
      e.toLinearMap.continuous_of_finiteDimensional,(gf i).2.linear_preimage e.toLinearMap⟩⟩
  · intro a ha
    obtain ⟨x,hx⟩ := (hu a).mp ha
    exact ⟨e.symm (x,0),fun i => by rw [mem_preimage,e.apply_symm_apply,old,hx]⟩
  · rintro a ⟨x,hx⟩
    by_cases h0 : (e x).2 = 0
    · refine dc ((hu a).mpr ⟨(e x).1,fun i => ?_⟩)
      rw [← old,← hx i,mem_preimage,show (((e x).1,0) : X) = e x from Prod.ext rfl h0.symm]
    · apply free a
      intro i hi
      by_contra no
      have := ((hx i).mpr hi).1
      simp only [V,if_neg no] at this
      exact h0 this.2
  · intro s hs
    exact ⟨e.symm (q ⟨s,hs⟩),fun i => by
      rw [mem_preimage,e.apply_symm_apply]; exact new ⟨s,hs⟩ i⟩

/-- A group of free facets strictly inside P costs one less than the size of P. -/
theorem attachGroup (nf : Finset.univ ∉ C) (de : ∅ ∈ D) (dc : D ⊆ C) (h : RealizableIn D d)
    (P : Word n) (pn : P.Nonempty) :
    ∃ D' : Set (Word n), D ⊆ D' ∧ D' ⊆ C ∧
      (∀ M, (∀ s ⊆ M, s ∈ C) → M ⊂ P → ∀ s ⊆ M, s ∈ D') ∧
      RealizableIn D' (d+(P.card-1)) := by
  classical
  let D' := {a | a ∈ D ∨ ∃ M, (∀ s ⊆ M, s ∈ C) ∧ M ⊂ P ∧ a ⊆ M}
  have pos := pn.card_pos
  have pc : P.card = (P.card-1)+1 := by omega
  let e := P.orderEmbOfFin pc
  have re : range e = (P : Set (Fin n)) := Finset.range_orderEmbOfFin P pc
  have sub : D' ⊆ C := by
    rintro a (ha | ⟨M,free,_,aM⟩)
    · exact dc ha
    · exact free a aM
  refine ⟨D',fun a => Or.inl,sub,fun M free hM s hs => Or.inr ⟨M,free,hM,hs⟩,?_⟩
  refine addSupported de (fun h => nf (sub h)) (fun a => Or.inl) h ?_ e.toEmbedding ?_
  · rintro a ha no b ba
    obtain ⟨M,free,hM,aM⟩ := ha.resolve_left no
    exact Or.inr ⟨M,free,hM,ba.trans aM⟩
  · rintro a ha no
    obtain ⟨M,free,mP,aM⟩ := ha.resolve_left no
    constructor
    · intro i hi
      change i ∈ range e
      rw [re]
      exact mP.1 (aM hi)
    · obtain ⟨j,jP,jM⟩ := Finset.exists_of_ssubset mP
      have : j ∈ range e := by rw [re]; exact jP
      obtain ⟨k,hk⟩ := this
      exact ⟨k,fun h => jM (aM (by simpa [hk] using h))⟩

/-- Attach the facets of Q singly and the remaining free facets in groups. -/
theorem attachAll (nf : Finset.univ ∉ C) (de : ∅ ∈ D) (dc : D ⊆ C) (h : RealizableIn D d)
    (hd : 2 ≤ d) (Q G : Finset (Word n)) (gp : ∀ P ∈ G, P.Nonempty)
    (rest : ∀ a ∈ C, a ∉ D → ∃ M, a ⊆ M ∧ (∀ s ⊆ M, s ∈ C) ∧ (M ∈ Q ∨ ∃ P ∈ G, M ⊂ P)) :
    RealizableIn C (d + (Q.card + ∑ P ∈ G, (P.card-1))) := by
  classical
  have one : ∀ Q : Finset (Word n), ∃ D' : Set (Word n), D ⊆ D' ∧ D' ⊆ C ∧
      (∀ M ∈ Q, (∀ s ⊆ M, s ∈ C) → ∀ s ⊆ M, s ∈ D') ∧ RealizableIn D' (d+Q.card) := by
    intro Q
    induction Q using Finset.induction_on with
    | empty => exact ⟨D,subset_rfl,dc,by simp,by simpa using h⟩
    | @insert M Q no ih =>
      obtain ⟨E,de',ec,all,real⟩ := ih
      by_cases free : ∀ s ⊆ M, s ∈ C
      · obtain ⟨E',ee,ec',mm,real'⟩ := attachOne (de' de) ec real (by omega) M free
        refine ⟨E',de'.trans ee,ec',?_,by
          rw [Finset.card_insert_of_notMem no]; exact real'⟩
        intro N hN hf s hs
        rcases Finset.mem_insert.mp hN with rfl | hN
        · exact mm s hs
        · exact ee (all N hN hf s hs)
      · refine ⟨E,de',ec,?_,?_⟩
        · intro N hN hf s hs
          rcases Finset.mem_insert.mp hN with rfl | hN
          · exact (free hf).elim
          · exact all N hN hf s hs
        · rw [Finset.card_insert_of_notMem no]
          exact realize_succ real
  obtain ⟨E,de',ec,all,real⟩ := one Q
  have two : ∀ G : Finset (Word n), (∀ P ∈ G, P.Nonempty) → ∃ D' : Set (Word n),
      E ⊆ D' ∧ D' ⊆ C ∧
      (∀ P ∈ G, ∀ M, (∀ s ⊆ M, s ∈ C) → M ⊂ P → ∀ s ⊆ M, s ∈ D') ∧
      RealizableIn D' (d+Q.card+∑ P ∈ G, (P.card-1)) := by
    intro G
    induction G using Finset.induction_on with
    | empty => intro _; exact ⟨E,subset_rfl,ec,by simp,by simpa using real⟩
    | @insert P G no ih =>
      intro gp
      obtain ⟨H,eh,hc,allH,realH⟩ := ih fun P h => gp P (Finset.mem_insert_of_mem h)
      obtain ⟨H',hh,hc',mm,real'⟩ := attachGroup nf (eh (de' de)) hc realH P
        (gp P (Finset.mem_insert_self _ _))
      refine ⟨H',eh.trans hh,hc',?_,by
        rw [Finset.sum_insert no,add_comm (P.card-1),← add_assoc]; exact real'⟩
      intro N hN M hf hM s hs
      rcases Finset.mem_insert.mp hN with rfl | hN
      · exact mm M hf hM s hs
      · exact hh (allH N hN M hf hM s hs)
  obtain ⟨H,eh,hc,allH,realH⟩ := two G gp
  have eq : H = C := by
    apply subset_antisymm hc
    intro a ha
    by_cases aD : a ∈ D
    · exact eh (de' aD)
    obtain ⟨M,aM,free,hq | ⟨P,hP,mP⟩⟩ := rest a ha aD
    · exact eh (all M hq free a aM)
    · exact allH P hP M free mP a aM
  rw [← add_assoc,← eq]
  exact realH

end ClosedGrowth
end
open OMA.S_neural_code_max_closed_dimension_grows

section
/-! Attach many free facets at once, along vectors whose incidence cones are pointed. -/
open Set Metric Filter
open scoped RealInnerProductSpace
namespace ClosedGrowth
variable {n d r : ℕ} {C D : Set (Word n)}

theorem attachCone (de : ∅ ∈ D) (dc : D ⊆ C) (h : RealizableIn D d) (hd : 2 ≤ d)
    (F : Finset (Word n)) (free : ∀ M ∈ F, ∀ s ⊆ M, s ∈ C)
    (pos : Word n → Space r) (unit' : ∀ M ∈ F, ‖pos M‖ = 1)
    (point : ∀ i, ∃ g : Space r →ₗ[ℝ] ℝ, ∀ M ∈ F, i ∈ M → 0 < g (pos M))
    (sep : ∀ w : Word n, w.Nonempty → (∀ M ∈ F, ¬ w ⊆ M) → ∃ i ∈ w,
      ∃ hs : Fin n → (Space r →ₗ[ℝ] ℝ), (∀ j ∈ w, ∀ M ∈ F, j ∈ M → hs j (pos M) ≤ 0) ∧
        ∀ M ∈ F, i ∈ M → 0 < ∑ j ∈ w, hs j (pos M)) :
    ∃ D' : Set (Word n), D ⊆ D' ∧ D' ⊆ C ∧ (∀ M ∈ F, ∀ s ⊆ M, s ∈ D') ∧
      RealizableIn D' (d+r) := by
  classical
  obtain ⟨U,hu,geo⟩ := compactModel de h
  let J := {s : Word n // ∃ M ∈ F, s ⊆ M}
  choose b bF bs using fun s : J => s.property
  obtain ⟨p,inj,unit⟩ := selectDistinct (fun (_ : J) (x : Space d) => ‖x‖ = 1) (by
    intro _ T fin
    obtain ⟨x,⟨hx,_⟩,no⟩ := freshPoint hd isOpen_univ
      (EuclideanSpace.single ⟨0,by omega⟩ (1:ℝ)) (by simp) (mem_univ _) T fin
    exact ⟨x,hx,no⟩)
  have bound : ∃ R : ℝ, 0 ≤ R ∧ ∀ i, ∀ x ∈ U i, ‖x‖ ≤ R := by
    have cp : IsCompact (⋃ i, U i) := isCompact_iUnion fun i => (geo i).1
    obtain ⟨R,hR⟩ := cp.isBounded.subset_closedBall (0 : Space d)
    exact ⟨|R|,abs_nonneg _,fun i x hx =>
      (mem_closedBall_zero_iff.mp (hR (mem_iUnion.mpr ⟨i,hx⟩))).trans (le_abs_self R)⟩
  obtain ⟨R,R0,hR⟩ := bound
  have gap (s : J) : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ w, w ≠ s → ⟪p s,p w⟫ ≤ c := by
    let g : J → ℝ := fun w => if w = s then 0 else ⟪p s,p w⟫
    obtain ⟨w,_,hw⟩ := Finset.exists_max_image Finset.univ g ⟨s,Finset.mem_univ _⟩
    refine ⟨g w,by simpa [g] using hw s (Finset.mem_univ _),?_,fun t ne => by
      simpa [g,ne] using hw t (Finset.mem_univ _)⟩
    by_cases e : w = s
    · simp [g,e]
    · simp only [g,if_neg e]
      exact (inner_lt_one_iff_real_of_norm_eq_one (unit s) (unit w)).mpr
        (fun eq => e (inj eq).symm)
  choose c c0 c1 hc using gap
  let X := Space d × Space r
  let f (s : J) : X →L[ℝ] ℝ :=
    (innerSL ℝ (p s)).comp (ContinuousLinearMap.fst ℝ (Space d) (Space r)) +
      R • (innerSL ℝ (pos (b s))).comp (ContinuousLinearMap.snd ℝ (Space d) (Space r))
  have fv (s : J) (z : X) : f s z = ⟪p s,z.1⟫ + R * ⟪pos (b s),z.2⟫ := rfl
  let q (s : J) : X := (p s,pos (b s))
  let A (i : Fin n) : Set X := U i ×ˢ ({0} : Set (Space r))
  let V (i : Fin n) : Set X := convexHull ℝ (A i ∪ q '' {s | i ∈ b s})
  have ca (i) : IsCompact (A i) ∧ Convex ℝ (A i) :=
    ⟨(geo i).1.prod isCompact_singleton,(geo i).2.prod (convex_singleton _)⟩
  have cv (i) : IsCompact (V i) ∧ Convex ℝ (V i) :=
    ⟨compactPlus (ca i).1 (ca i).2 (Set.Finite.image q (Set.toFinite _)),convex_convexHull ℝ _⟩
  have av (i) : A i ⊆ V i := fun z hz => subset_convexHull ℝ _ (Or.inl hz)
  have low (i) (l : Space r →ₗ[ℝ] ℝ) (hl : ∀ M ∈ F, i ∈ M → l (pos M) ≤ 0) :
      ∀ z ∈ V i, l z.2 ≤ 0 := by
    apply convexHull_min (t := {z : X | l z.2 ≤ 0})
    · rintro z (hz | ⟨s,hs,rfl⟩)
      · change l z.2 ≤ 0
        rw [show z.2 = 0 from hz.2,map_zero]
      · exact hl _ (bF s) hs
    · exact convex_halfSpace_le (l.comp (LinearMap.snd ℝ (Space d) (Space r))).isLinear 0
  have high (i) (l : Space r →ₗ[ℝ] ℝ) (hl : ∀ M ∈ F, i ∈ M → 0 < l (pos M)) :
      ∀ z ∈ V i, 0 ≤ l z.2 ∧ (l z.2 = 0 → z ∈ A i) := by
    apply convexHull_min (t := {z : X | 0 ≤ l z.2 ∧ (l z.2 = 0 → z ∈ A i)})
    · rintro z (hz | ⟨s,hs,rfl⟩)
      · refine ⟨?_,fun _ => hz⟩
        rw [show z.2 = 0 from hz.2,map_zero]
      · have := hl _ (bF s) hs
        exact ⟨this.le,fun h => (this.ne' h).elim⟩
    · apply convex_iff_forall_pos.mpr
      rintro x ⟨x0,hx⟩ y ⟨y0,hy⟩ a b a0 b0 ab
      have v : l (a • x + b • y).2 = a * l x.2 + b * l y.2 := by
        change l (a • x.2 + b • y.2) = _
        rw [map_add,map_smul,map_smul]; rfl
      have h1 : 0 ≤ a * l x.2 := by positivity
      have h2 : 0 ≤ b * l y.2 := by positivity
      refine ⟨?_,fun e => ?_⟩
      · rw [v]; positivity
      · rw [v] at e
        have xe := (mul_eq_zero.mp (by linarith : a * l x.2 = 0)).resolve_left a0.ne'
        have ye := (mul_eq_zero.mp (by linarith : b * l y.2 = 0)).resolve_left b0.ne'
        exact (ca i).2 (hx xe) (hy ye) a0.le b0.le ab
  have ground (i) (z) (hz : z ∈ V i) (h0 : z.2 = 0) : z ∈ A i := by
    obtain ⟨g,hg⟩ := point i
    exact (high i g hg z hz).2 (by rw [h0,map_zero])
  let G (i : Fin n) : Set X := V i ∩ ⋂ s : J, ⋂ (_ : i ∉ s.val), {z | f s z ≤ R + c s}
  have gf (i) : IsClosed (G i) ∧ Convex ℝ (G i) :=
    ⟨(cv i).1.isClosed.inter (isClosed_iInter fun s => isClosed_iInter fun _ =>
        isClosed_le (f s).continuous continuous_const),
      (cv i).2.inter (convex_iInter fun s => convex_iInter fun _ =>
        convex_halfSpace_le (f s).toLinearMap.isLinear _)⟩
  have old (x : Space d) (i) : ((x,0) : X) ∈ G i ↔ x ∈ U i := by
    constructor
    · exact fun hx => (ground i _ hx.1 rfl).1
    · intro hx
      refine ⟨av i ⟨hx,rfl⟩,mem_iInter₂.mpr fun s _ => ?_⟩
      change f s (x,0) ≤ _
      rw [fv]
      have := real_inner_le_norm (p s) x
      rw [unit s,one_mul] at this
      have := hR i x hx
      have := c0 s
      change ⟪p s,x⟫ + R * ⟪pos (b s),(0 : Space r)⟫ ≤ _
      rw [inner_zero_right]
      linarith
  have new (s : J) (i) : q s ∈ G i ↔ i ∈ s.val := by
    constructor
    · intro hx
      by_contra no
      have := mem_iInter₂.mp hx.2 s no
      change f s (q s) ≤ _ at this
      rw [fv] at this
      change ⟪p s,p s⟫ + R * ⟪pos (b s),pos (b s)⟫ ≤ _ at this
      rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,unit s,unit' _ (bF s)] at this
      have := c1 s
      linarith
    · intro hi
      refine ⟨subset_convexHull ℝ _ (Or.inr ⟨s,bs s hi,rfl⟩),mem_iInter₂.mpr fun w hw => ?_⟩
      change f w (q s) ≤ _
      rw [fv]
      change ⟪p w,p s⟫ + R * ⟪pos (b w),pos (b s)⟫ ≤ _
      have h1 := hc w s (fun e => hw (e ▸ hi))
      have h2 := real_inner_le_norm (pos (b w)) (pos (b s))
      rw [unit' _ (bF w),unit' _ (bF s),one_mul] at h2
      have := mul_le_mul_of_nonneg_left h2 R0
      linarith
  let e : Space (d+r) ≃ₗ[ℝ] X :=
    LinearEquiv.ofFinrankEq _ _ (by simp [X,Space,Module.finrank_prod])
  refine ⟨{a | ∃ x, ∀ i, x ∈ e ⁻¹' G i ↔ i ∈ a},?_,?_,?_,fun i => e ⁻¹' G i,
    fun _ => Iff.rfl,fun i => ⟨(gf i).1.preimage
      e.toLinearMap.continuous_of_finiteDimensional,(gf i).2.linear_preimage e.toLinearMap⟩⟩
  · intro a ha
    obtain ⟨x,hx⟩ := (hu a).mp ha
    exact ⟨e.symm (x,0),fun i => by rw [mem_preimage,e.apply_symm_apply,old,hx]⟩
  · rintro a ⟨x,hx⟩
    by_cases h0 : (e x).2 = 0
    · refine dc ((hu a).mpr ⟨(e x).1,fun i => ?_⟩)
      rw [← old,← hx i,mem_preimage,show (((e x).1,0) : X) = e x from Prod.ext rfl h0.symm]
    · by_contra bad
      have ne : a.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => bad (h ▸ dc de)
      obtain ⟨i,ia,hs,hlow,hhigh⟩ := sep a ne fun M hM sub => bad (free M hM a sub)
      have inV (j) (hj : j ∈ a) : e x ∈ V j := ((hx j).mpr hj).1
      have le : (∑ j ∈ a, hs j) (e x).2 ≤ 0 := by
        rw [LinearMap.sum_apply]
        exact Finset.sum_nonpos fun j hj => low j _ (hlow j hj) _ (inV j hj)
      obtain ⟨ge,ground'⟩ := high i (∑ j ∈ a, hs j)
        (fun M hM iM => by rw [LinearMap.sum_apply]; exact hhigh M hM iM) _ (inV i ia)
      exact h0 (ground' (le_antisymm le ge)).2
  · intro M hM s hs
    exact ⟨e.symm (q ⟨s,M,hM,hs⟩),fun i => by
      rw [mem_preimage,e.apply_symm_apply]; exact new ⟨s,M,hM,hs⟩ i⟩

/-- Free facets that all contain the complement of V and omit two letters of V
cost one less than the size of V. -/
theorem attachCo (de : ∅ ∈ D) (dc : D ⊆ C) (h : RealizableIn D d) (hd : 2 ≤ d)
    (F : Finset (Word n)) (free : ∀ M ∈ F, ∀ s ⊆ M, s ∈ C) (V : Word n) (vn : V.Nonempty)
    (out : ∀ M ∈ F, ∀ i ∉ V, i ∈ M) (two : ∀ M ∈ F, 2 ≤ (V \ M).card) :
    ∃ D' : Set (Word n), D ⊆ D' ∧ D' ⊆ C ∧ (∀ M ∈ F, ∀ s ⊆ M, s ∈ D') ∧
      RealizableIn D' (d+(V.card-1)) := by
  classical
  obtain ⟨a,ha⟩ := vn
  have card : (V.erase a).card = V.card-1 := Finset.card_erase_of_mem ha
  let e := (V.erase a).orderEmbOfFin card
  have re (i) : i ∈ range e ↔ i ∈ V.erase a := by
    rw [show range e = ((V.erase a : Word n) : Set (Fin n)) from
      Finset.range_orderEmbOfFin _ card]
    rfl
  let Z := Space (V.card-1)
  let v (M : Word n) : Z :=
    (EuclideanSpace.equiv (Fin (V.card-1)) ℝ).symm fun k => if e k ∈ M then 0 else 1
  let P (k : Fin (V.card-1)) : Z →ₗ[ℝ] ℝ := (EuclideanSpace.proj k).toLinearMap
  have Pv (k M) : P k (v M) = if e k ∈ M then 0 else 1 := rfl
  have nn (k M) : 0 ≤ P k (v M) := by rw [Pv]; split <;> norm_num
  have some' (M) (hM : M ∈ F) : 0 < (∑ k, P k) (v M) := by
    rw [LinearMap.sum_apply]
    obtain ⟨j,hj,ne⟩ := Finset.exists_mem_ne (show 1 < (V \ M).card by have := two M hM; omega) a
    obtain ⟨jV,jM⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨k,rfl⟩ := (re j).mpr (Finset.mem_erase.mpr ⟨ne,jV⟩)
    exact Finset.sum_pos' (fun k _ => nn k M) ⟨k,Finset.mem_univ _,by rw [Pv,if_neg jM]; norm_num⟩
  have norm (M) (hM : M ∈ F) : 0 < ‖v M‖ := by
    rw [norm_pos_iff]
    intro h
    have := some' M hM
    rw [h,map_zero] at this
    exact this.false
  let u (M : Word n) : Z := ‖v M‖⁻¹ • v M
  have uv (l : Z →ₗ[ℝ] ℝ) (M) : l (u M) = ‖v M‖⁻¹ * l (v M) := by
    simp only [u,map_smul,smul_eq_mul]
  refine attachCone de dc h hd F free u (fun M hM => ?_) (fun i => ⟨∑ k, P k,fun M hM _ => ?_⟩) ?_
  · simp only [u]
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm M hM).ne']
  · rw [uv]
    exact mul_pos (inv_pos.mpr (norm M hM)) (some' M hM)
  · intro w ⟨i0,hi0⟩ no
    let H (j : Fin n) : Z →ₗ[ℝ] ℝ := ∑ k, if e k = j then P k else 0
    have Hv (j M) : H j (v M) = ∑ k, if e k = j then P k (v M) else 0 := by
      simp only [H,LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun k _ => by split <;> simp
    have Hn (j M) : 0 ≤ H j (v M) := by
      rw [Hv]
      exact Finset.sum_nonneg fun k _ => by split; exacts [nn k M,le_rfl]
    obtain ⟨i,iw,hi⟩ : ∃ i ∈ w, a ∈ w → i = a := by
      by_cases h : a ∈ w
      · exact ⟨a,h,fun _ => rfl⟩
      · exact ⟨i0,hi0,fun h' => (h h').elim⟩
    refine ⟨i,iw,H,fun j _ M hM jM => ?_,fun M hM iM => ?_⟩
    · rw [uv,Hv]
      refine le_of_eq (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_))
      split
      · rename_i eq
        rw [Pv,if_pos (eq ▸ jM)]
      · rfl
    · simp only [uv]
      rw [← Finset.mul_sum]
      refine mul_pos (inv_pos.mpr (norm M hM)) ?_
      obtain ⟨j,jw,jM⟩ := Finset.not_subset.mp (no M hM)
      refine Finset.sum_pos' (fun j _ => Hn j M) ⟨j,jw,?_⟩
      have jV : j ∈ V := Classical.byContradiction fun h => jM (out M hM j h)
      have ja : j ≠ a := fun h => jM (by rw [h,← hi (h ▸ jw)]; exact iM)
      obtain ⟨k,rfl⟩ := (re j).mpr (Finset.mem_erase.mpr ⟨ja,jV⟩)
      rw [Hv]
      refine Finset.sum_pos' (fun t _ => by split; exacts [nn t M,le_rfl])
        ⟨k,Finset.mem_univ _,?_⟩
      rw [if_pos rfl,Pv,if_neg jM]
      norm_num

end ClosedGrowth
end
open OMA.S_neural_code_max_closed_dimension_grows

section
open Set Metric Filter
open scoped Classical Topology
namespace ClosedGrowth
variable {n d r : ℕ} {C A : Set (Word n)}

end ClosedGrowth
end
end

section
open OMA.S_neural_code_max_closed_dimension_grows FacetCount

section
/-! Every thick code with a missing intersection of maxima meets the bound. -/
open Set
open scoped Classical
namespace ClosedGrowth
variable {n d m : ℕ} {C D : Set (Word n)}

lemma realize_mono {k : ℕ} (h : RealizableIn D d) (le : d ≤ k) : RealizableIn D k := by
  induction k, le using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact realize_succ ih

/-- Attach a family of free facets in groups of complements. -/
theorem attachCompl (de : ∅ ∈ D) (dc : D ⊆ C) (h : RealizableIn D d) (hd : 2 ≤ d)
    (F : Family n) (free : ∀ M ∈ F, ∀ s ⊆ M, s ∈ C) (two : ∀ M ∈ F, 2 ≤ (Finset.univ \ M).card)
    (G : Family n) (gn : ∀ P ∈ G, P.Nonempty) :
    ∃ D' : Set (Word n), D ⊆ D' ∧ D' ⊆ C ∧
      (∀ P ∈ G, ∀ M ∈ F, Finset.univ \ M ⊂ P → ∀ s ⊆ M, s ∈ D') ∧
      RealizableIn D' (d+∑ P ∈ G, (P.card-1)) := by
  induction G using Finset.induction_on with
  | empty => exact ⟨D,subset_rfl,dc,by simp,by simpa using h⟩
  | @insert P G no ih =>
    obtain ⟨E,eh,ec,all,real⟩ := ih fun P h => gn P (Finset.mem_insert_of_mem h)
    obtain ⟨H,hh,hc,mm,real'⟩ := attachCo (eh de) ec real (by omega)
      (F.filter fun M => Finset.univ \ M ⊂ P) (fun M hM => free M (Finset.mem_filter.mp hM).1) P
      (gn P (Finset.mem_insert_self _ _)) (fun M hM i hi => by
        by_contra iM
        exact hi ((Finset.mem_filter.mp hM).2.1
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,iM⟩))) (fun M hM => by
        obtain ⟨MF,sub⟩ := Finset.mem_filter.mp hM
        have : P \ M = Finset.univ \ M := by
          ext i
          simp only [Finset.mem_sdiff,Finset.mem_univ,true_and]
          exact ⟨fun h => h.2,fun h => ⟨sub.1 (by simp [h]),h⟩⟩
        rw [this]
        exact two M MF)
    refine ⟨H,eh.trans hh,hc,?_,by
      rw [Finset.sum_insert no,add_comm (P.card-1),← add_assoc]; exact real'⟩
    intro N hN M hM hs s sM
    rcases Finset.mem_insert.mp hN with rfl | hN
    · exact mm M (Finset.mem_filter.mpr ⟨hM,hs⟩) s sM
    · exact hh (all N hN M hM hs s sM)

/-- Free facets attach for the price q of the counting interface. -/
theorem attachPrice (hn : 1 ≤ n) (nf : Finset.univ ∉ C) (de : ∅ ∈ D) (dc : D ⊆ C)
    (h : RealizableIn D d) (hd : 2 ≤ d) (F : Family n)
    (anti : ∀ M ∈ F, ∀ N ∈ F, M ⊆ N → M = N) (free : ∀ M ∈ F, ∀ s ⊆ M, s ∈ C)
    (rest : ∀ a ∈ C, a ∉ D → ∃ M ∈ F, a ⊆ M) :
    ∃ k ≤ d + q F, RealizableIn C k := by
  rcases q_cases F with e | e | ⟨k,k2,kn,e⟩
  · refine ⟨_,?_,attachAll nf de dc h hd F ∅ (by simp) fun a ha no => ?_⟩
    · rw [e]; simp
    · obtain ⟨M,hM,aM⟩ := rest a ha no
      exact ⟨M,aM,free M hM,Or.inl hM⟩
  · have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    refine ⟨_,?_,attachAll nf de dc h hd ∅ {Finset.univ} (by simp) fun a ha no => ?_⟩
    · rw [e]; simp
    · obtain ⟨M,hM,aM⟩ := rest a ha no
      exact ⟨M,aM,free M hM,Or.inr ⟨_,Finset.mem_singleton_self _,
        Finset.ssubset_univ_iff.mpr fun h => nf (h ▸ free M hM M subset_rfl)⟩⟩
  obtain ⟨Q1,G1,cov1,ne1,cost1⟩ := payGroups k2 (large F k)
    (fun M hM N hN => anti M (Finset.mem_filter.mp hM).1 N (Finset.mem_filter.mp hN).1)
    (fun M hM => (Finset.mem_filter.mp hM).2)
  have back (M : Face n) : Finset.univ \ (Finset.univ \ M) = M := by ext; simp
  have small (N) (hN : N ∈ smallCompl F k) : Finset.univ \ N ∈ F ∧ (Finset.univ \ N).card < k ∧
      n-k+1 ≤ N.card := by
    obtain ⟨M,hM,rfl⟩ := Finset.mem_image.mp hN
    obtain ⟨MF,lt⟩ := Finset.mem_filter.mp hM
    rw [back]
    refine ⟨MF,lt,?_⟩
    rw [Finset.card_univ_diff,Fintype.card_fin]
    omega
  obtain ⟨Q2,G2,cov2,ne2,cost2⟩ := payGroups (k := n-k+1) (by omega) (smallCompl F k)
    (fun M hM N hN sub => by
      have := anti _ (small N hN).1 _ (small M hM).1 (Finset.sdiff_subset_sdiff subset_rfl sub)
      rw [← back M,← back N,this])
    (fun M hM => (small M hM).2.2)
  let C1 : Set (Word n) := {a | a ∈ D ∨ ∃ M ∈ large F k, a ⊆ M}
  have c1 : C1 ⊆ C := by
    rintro a (ha | ⟨M,hM,aM⟩)
    · exact dc ha
    · exact free M (Finset.mem_filter.mp hM).1 a aM
  have r1 := attachAll (C := C1) (fun h => nf (c1 h)) de (fun a => Or.inl) h hd Q1 G1 ne1
    (fun a ha no => by
      obtain ⟨M,hM,aM⟩ := ha.resolve_left no
      exact ⟨M,aM,fun s hs => Or.inr ⟨M,hM,hs⟩,cov1 M hM⟩)
  let Fs := F.filter fun M => M.card < k
  let R := Q2.image fun N => Finset.univ \ N
  let C2 : Set (Word n) := {a | a ∈ C1 ∨ ∃ M ∈ Fs, M ∈ R ∧ a ⊆ M}
  have c2 : C2 ⊆ C := by
    rintro a (ha | ⟨M,hM,_,aM⟩)
    · exact c1 ha
    · exact free M (Finset.mem_filter.mp hM).1 a aM
  have r2 := attachAll (C := C2) (fun h => nf (c2 h)) (Or.inl de) (fun a => Or.inl) r1 (by omega)
    R ∅ (by simp) (fun a ha no => by
      obtain ⟨M,hM,hR,aM⟩ := ha.resolve_left no
      exact ⟨M,aM,fun s hs => Or.inr ⟨M,hM,hR,hs⟩,Or.inl hR⟩)
  obtain ⟨H,hh,hc,all,r3⟩ := attachCompl (Or.inl (Or.inl de)) c2 r2 (by omega) Fs
    (fun M hM => free M (Finset.mem_filter.mp hM).1) (fun M hM => by
      have := (Finset.mem_filter.mp hM).2
      rw [Finset.card_univ_diff,Fintype.card_fin]
      omega) G2 ne2
  have eq : H = C := by
    apply subset_antisymm hc
    intro a ha
    by_cases aD : a ∈ D
    · exact hh (Or.inl (Or.inl aD))
    obtain ⟨M,hM,aM⟩ := rest a ha aD
    by_cases big : k ≤ M.card
    · exact hh (Or.inl (Or.inr ⟨M,Finset.mem_filter.mpr ⟨hM,big⟩,aM⟩))
    have ms : M ∈ Fs := Finset.mem_filter.mpr ⟨hM,by omega⟩
    rcases cov2 _ (Finset.mem_image_of_mem _ ms) with hq | ⟨P,hP,sub⟩
    · exact hh (Or.inr ⟨M,ms,Finset.mem_image.mpr ⟨_,hq,back M⟩,aM⟩)
    · exact all P hP M ms sub a aM
  refine ⟨_,?_,eq ▸ r3⟩
  have hR : R.card ≤ Q2.card := Finset.card_image_le
  rw [e]
  unfold splitPrice splitWith
  rw [rank_rk,rank_rk]
  have e0 : ∑ P ∈ (∅ : Family n), (P.card-1) = 0 := rfl
  have h1 : Q1.card + ∑ P ∈ G1, (P.card-1) + (R.card + ∑ P ∈ (∅ : Family n), (P.card-1)) +
      ∑ P ∈ G2, (P.card-1) ≤ rk (level (large F k) k) + rk (level (smallCompl F k) (n-k+1)) := by
    rw [e0]; omega
  calc _ = d + (Q1.card + ∑ P ∈ G1, (P.card-1) +
      (R.card + ∑ P ∈ (∅ : Family n), (P.card-1)) + ∑ P ∈ G2, (P.card-1)) := by ring
    _ ≤ _ := Nat.add_le_add_left h1 d

/-- The section through thick seeds with one extra axis, before free facets return. -/
theorem thickCore (ce : ∅ ∈ C)
    (thick : ∃ d, ∃ V : Fin n → Set (Space d), (∀ i, IsClosed (V i) ∧ Convex ℝ (V i)) ∧
      Legal C V ∧ ∀ a ∈ C, (Inner V a).Nonempty)
    (S : Set (Word n)) (sub : S ⊆ C) (hm : 2 ≤ m) (size : Nat.card S ≤ m)
    (active : ∀ M, Critical C M → M ∈ S ∨ ∃ s ⊆ M, s ∉ C ∧ ∀ i ∈ M, i ∉ s →
      ¬ ∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M) :
    ∃ D : Set (Word n), ∅ ∈ D ∧ D ⊆ C ∧ RealizableIn D m ∧
      ∀ a ∈ C, (∃ M, Critical C M ∧ a ⊆ M) → a ∈ D := by
  obtain ⟨d,V,geo,legal,hosts⟩ := thick
  obtain ⟨V,geo,legal,hosts,out⟩ := compactThick ce V geo legal hosts
  obtain ⟨r,rfl⟩ : ∃ r, m = r+1 := ⟨m-1,by omega⟩
  obtain ⟨W,gw,lw,⟨o,ho⟩,inn⟩ := thickSection (r := r) ce V geo legal hosts out S sub
    (by omega) size active
  let D := {a ∈ C | (∃ x, ∀ i, x ∈ W i ↔ i ∈ a) ∨ ∃ M, (Critical C M ∨ M ∈ S) ∧ a ⊆ M}
  have de : ∅ ∈ D := ⟨ce,Or.inl ⟨o,fun i => iff_of_false (ho i) (Finset.notMem_empty _)⟩⟩
  refine ⟨D,de,fun _ h => h.1,?_,fun a ha ⟨M,hM,aM⟩ => ⟨ha,Or.inr ⟨M,Or.inl hM,aM⟩⟩⟩
  refine restoreMixed de (by omega) W (fun i => ⟨(gw i).1.isClosed,(gw i).2⟩)
    (fun x w hw => ⟨lw x w hw,Or.inl ⟨x,hw⟩⟩) ?_
  rintro a ⟨_,h | ⟨M,hM,aM⟩⟩
  · exact Or.inr h
  · obtain ⟨x,hx⟩ := inn M hM
    exact Or.inl ⟨x,mem_inner.mpr fun i hi => mem_inner.mp hx i (aM hi)⟩

/-- The bound for every thick code with a missing intersection of maximal words. -/
theorem fatBound (hn : 6 ≤ n) (ce : ∅ ∈ C) (nf : Finset.univ ∉ C) (real : RealizableIn C d)
    (s : Word n) (miss : s ∉ C) (small : s.card < n)
    (omit' : ∀ i ∉ s, ∃ M, Maximal (· ∈ C) M ∧ s ⊆ M ∧ i ∉ M)
    (thick : ∃ d, ∃ V : Fin n → Set (Space d), (∀ i, IsClosed (V i) ∧ Convex ℝ (V i)) ∧
      Legal C V ∧ ∀ a ∈ C, (Inner V a).Nonempty) :
    ∃ k < (n-1).choose ((n-1)/2), RealizableIn C k := by
  let facets : Family n := Finset.univ.filter fun M => Maximal (· ∈ C) M
  let active : Family n := facets.filter fun M => Critical C M ∧ ∀ t ⊆ M, t ∉ C →
    ∃ i ∈ M, i ∉ t ∧ ∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M
  let free : Family n := facets.filter fun M => ∀ t ⊆ M, t ∈ C
  have inF {M} : M ∈ facets ↔ Maximal (· ∈ C) M := by simp [facets]
  have hyp : Hypotheses facets active free s := by
    refine ⟨fun M hM N hN sub => (inF.mp hM).eq_of_le (inF.mp hN).1 sub,
      Finset.filter_subset _ _,Finset.filter_subset _ _,?_,?_,?_,?_,?_,?_,?_⟩
    · refine Finset.disjoint_left.mpr fun M hM hN => ?_
      obtain ⟨t,tM,no⟩ := (Finset.mem_filter.mp hM).2.1.2
      exact no ((Finset.mem_filter.mp hN).2 t tM)
    · exact Finset.nonempty_iff_ne_empty.mpr fun h => miss (h ▸ ce)
    · obtain ⟨i,hi⟩ : ∃ i, i ∉ s := by
        by_contra! all
        rw [Finset.eq_univ_iff_forall.mpr all,Finset.card_univ,Fintype.card_fin] at small
        omega
      obtain ⟨M,hM,sM,_⟩ := omit' i hi
      exact ⟨M,inF.mpr hM,sM⟩
    · intro i hi
      obtain ⟨M,hM,sM,iM⟩ := omit' i hi
      exact ⟨M,inF.mpr hM,sM,iM⟩
    · exact fun M hM sM => miss ((Finset.mem_filter.mp hM).2 s sM)
    · intro M hM
      obtain ⟨_,crit,priv⟩ := Finset.mem_filter.mp hM
      by_cases sM : s ⊆ M
      · obtain ⟨i,iM,is',hi⟩ := priv s sM miss
        exact ⟨i,⟨iM,fun N hN => hi N (inF.mp hN)⟩,fun _ => is'⟩
      · obtain ⟨t,tM,no⟩ := crit.2
        obtain ⟨i,iM,_,hi⟩ := priv t tM no
        exact ⟨i,⟨iM,fun N hN => hi N (inF.mp hN)⟩,fun h => (sM h).elim⟩
    · intro c sc bc
      have inL (t) : t ∈ link facets s ↔ Disjoint s t ∧ ∃ a ∈ C, s ∪ t ⊆ a := by
        simp only [link,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_powerset]
        constructor
        · rintro ⟨M,⟨hM,sM⟩,tM⟩
          exact ⟨Finset.disjoint_right.mpr fun i hi => (Finset.mem_sdiff.mp (tM hi)).2,M,
            (inF.mp hM).1,Finset.union_subset sM (tM.trans Finset.sdiff_subset)⟩
        · rintro ⟨dis,a,ha,sub⟩
          obtain ⟨M,aM,hM⟩ := (Set.toFinite C).exists_le_maximal ha
          have sM := (Finset.subset_union_left.trans sub).trans aM
          exact ⟨M,⟨inF.mpr hM,sM⟩,Finset.subset_sdiff.mpr
            ⟨(Finset.subset_union_right.trans sub).trans aM,dis.symm⟩⟩
      obtain ⟨b,sb,hb⟩ := linkExact ce real miss c
        (fun t ht => (inL t).mp (sc t ht)) bc
      exact ⟨b,fun t ht => (inL t).mpr (sb t ht),hb⟩
  have bound := strict_bound (by omega) hyp
  have big := wide (n-1) (by omega)
  have qn : q free ≤ n-1 := Finset.min'_le _ _ (by simp [pricesWith])
  change active.card + q free ≤ (n-1).choose ((n-1)/2) - 1 at bound
  have size : Nat.card (active : Set (Word n)) ≤ max 2 active.card := by
    rw [Nat.card_coe_set_eq,Set.ncard_coe_finset]
    exact le_max_right _ _
  obtain ⟨D,de,dc,base,below⟩ := thickCore ce thick (active : Set (Word n))
    (fun M hM => (inF.mp (Finset.mem_filter.mp hM).1).1) (le_max_left _ _) size (by
      intro M hM
      by_cases h : ∀ t ⊆ M, t ∉ C →
          ∃ i ∈ M, i ∉ t ∧ ∀ N, Maximal (· ∈ C) N → M.erase i ⊆ N → N = M
      · exact Or.inl (Finset.mem_filter.mpr ⟨inF.mpr hM.1,hM,h⟩)
      · push Not at h
        obtain ⟨t,tM,no,priv⟩ := h
        refine Or.inr ⟨t,tM,no,fun i iM it all => ?_⟩
        obtain ⟨N,hN,sub,ne⟩ := priv i iM it
        exact ne (all N hN sub))
  obtain ⟨k,hk,hr⟩ := attachPrice (by omega) nf de dc base (le_max_left _ _) free
    (fun M hM N hN sub => (inF.mp (Finset.mem_filter.mp hM).1).eq_of_le
      (inF.mp (Finset.mem_filter.mp hN).1).1 sub)
    (fun M hM => (Finset.mem_filter.mp hM).2) (fun a ha no => by
      obtain ⟨M,aM,hM⟩ := (Set.toFinite C).exists_le_maximal ha
      refine ⟨M,Finset.mem_filter.mpr ⟨inF.mpr hM,fun t tM => ?_⟩,aM⟩
      by_contra ht
      exact no (below a ha ⟨M,⟨hM,t,tM,ht⟩,aM⟩))
  exact ⟨k,by omega,hr⟩

end ClosedGrowth
end
end

section
open OMA.S_neural_code_max_closed_dimension_grows ClosedGrowth

theorem OMA.solution : OMA.R_neural_code_max_closed_dimension_grows_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
  rintro n hn C ce nf ⟨s,small,miss,out⟩ ⟨d,real⟩ ⟨e,V,geo,legal,hosts⟩
  refine fatBound hn ce nf real s miss small out ⟨e,V,geo,legal,fun a ha => ?_⟩
  obtain ⟨M,aM,hM⟩ := (Set.toFinite C).exists_le_maximal ha
  obtain ⟨x,hx⟩ := hosts M hM
  exact ⟨x,mem_inner.mpr fun i hi => hx i (aM hi)⟩
end

