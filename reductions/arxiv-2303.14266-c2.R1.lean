import OMAStatements.S_arxiv_2303_14266_c2
import Mathlib

-- Credit: @bigdegenenergy
/-!
Equivariant Segre symmetry for Quot schemes of C^2 via the symmetric contour integral
representation `contourSegre`.

For `N, r > 0`, `t₁, t₂ > 0`, `m_j < -1/2`, `w_i < -1/2`:
`contourSegre` integrates `∏_{a < b} H(I(y_a - y_b)) * ∏_a g(-1/2 + I y_a)` over `y : Fin n → ℝ`,
where `H(u) = (-u^2)((t₁+t₂)^2 - u^2) / ((t₁^2 - u^2)(t₂^2 - u^2))` is even and bounded on `iℝ`,
and `g(z) = (∏_j (z - m_j) * ∏_i (1 + w_i + z))⁻¹` decays as `O(1/y^{N+r})`.

- `H2` (proved in `R1.H2`): changing variables `y ↦ -y` maps `-1/2 + I y ↦ -1 - (-1/2 + I y)`,
  swapping `m` and `w` up to `(-1)^{(N+r)n}` with no contour shift.
- `main` (proved here): transfers the equality from one algebraically independent real tuple in
  the open box `t₁ ∈ (1, 2)`, `t₂ ∈ (2n+2, 2n+3)`, `m_j, w_i ∈ (-3/4, -1/2)` to all
  algebraically independent complex tuples via `FractionRing (MvPolynomial _ ℚ)`.
- `H1` (open leaf): the Nekrasov / Jeffrey-Kirwan contour integral evaluation
  `segre n t₁ t₂ m w = contourSegre n t₁ t₂ m w` on that real open box, where all `m`-poles lie
  left of `Re = -1/2`, all `w`-poles lie right of `Re = -1/2`, and `m_j + t_i > 0`.
  This is strictly simpler than the target because it isolates the fixed-point residue evaluation
  with separated poles and large positive `t₁, t₂`; the symmetry itself is completely proved.
-/

open OMA.S_arxiv_2303_14266_c2
open scoped BigOperators

namespace OMA.R_arxiv_2303_14266_c2_R1

/-- Open step: the Nekrasov contour integral equals the localization sum `segre` on a separated
real open box with large positive `t₁, t₂`. -/
def H1 : Prop :=
  ∀ (N r : ℕ), 0 < N → 0 < r → ∀ n : ℕ,
    ∀ (t₁ t₂ : ℝ), 1 < t₁ → t₁ < 2 → (2 * (n : ℝ) + 2) < t₂ → t₂ < (2 * (n : ℝ) + 3) →
    ∀ (m : Fin N → ℝ), (∀ j, -((3 : ℝ) / 4) < m j ∧ m j < -((1 : ℝ) / 2)) →
    ∀ (w : Fin r → ℝ), (∀ i, -((3 : ℝ) / 4) < w i ∧ w i < -((1 : ℝ) / 2)) →
    AlgebraicIndependent ℚ (Sum.elim ![t₁, t₂] (Sum.elim m w)) →
    segre n (t₁ : ℂ) (t₂ : ℂ) (fun j => (m j : ℂ)) (fun i => (w i : ℂ)) =
      ((n.factorial : ℂ)⁻¹) * (((t₁ : ℂ) + (t₂ : ℂ)) / ((t₁ : ℂ) * (t₂ : ℂ))) ^ n *
        ((2 * Real.pi : ℂ)⁻¹) ^ n *
        ∫ y : Fin n → ℝ,
          (∏ a : Fin n, ∏ b ∈ Finset.Ioi a,
            let u : ℂ := Complex.I * ((y a : ℂ) - y b)
            (-u ^ 2) * (((t₁ : ℂ) + (t₂ : ℂ)) ^ 2 - u ^ 2) /
              (((t₁ : ℂ) ^ 2 - u ^ 2) * ((t₂ : ℂ) ^ 2 - u ^ 2))) *
          (∏ a : Fin n,
            (∏ j : Fin N, (-((1 : ℂ) / 2) + Complex.I * (y a : ℂ) - (m j : ℂ)))⁻¹ *
            (∏ i : Fin r, (1 + (w i : ℂ) + (-((1 : ℂ) / 2) + Complex.I * (y a : ℂ))))⁻¹)

/-- Closed step (proved in `R1.H2`): exact swap symmetry of the symmetric contour integral via `y ↦ -y`. -/
def H2 : Prop :=
  ∀ (N r : ℕ), 0 < N → 0 < r → ∀ n : ℕ,
    ∀ (t₁ t₂ : ℂ) (m : Fin N → ℂ) (w : Fin r → ℂ),
    (-1 : ℂ) ^ (N * n) *
      (((n.factorial : ℂ)⁻¹) * ((t₁ + t₂) / (t₁ * t₂)) ^ n * ((2 * Real.pi : ℂ)⁻¹) ^ n *
        ∫ y : Fin n → ℝ,
          (∏ a : Fin n, ∏ b ∈ Finset.Ioi a,
            let u : ℂ := Complex.I * ((y a : ℂ) - y b)
            (-u ^ 2) * ((t₁ + t₂) ^ 2 - u ^ 2) / ((t₁ ^ 2 - u ^ 2) * (t₂ ^ 2 - u ^ 2))) *
          (∏ a : Fin n,
            (∏ j : Fin N, (-((1 : ℂ) / 2) + Complex.I * (y a : ℂ) - m j))⁻¹ *
            (∏ i : Fin r, (1 + w i + (-((1 : ℂ) / 2) + Complex.I * (y a : ℂ))))⁻¹)) =
    (-1 : ℂ) ^ (r * n) *
      (((n.factorial : ℂ)⁻¹) * ((t₁ + t₂) / (t₁ * t₂)) ^ n * ((2 * Real.pi : ℂ)⁻¹) ^ n *
        ∫ y : Fin n → ℝ,
          (∏ a : Fin n, ∏ b ∈ Finset.Ioi a,
            let u : ℂ := Complex.I * ((y a : ℂ) - y b)
            (-u ^ 2) * ((t₁ + t₂) ^ 2 - u ^ 2) / ((t₁ ^ 2 - u ^ 2) * (t₂ ^ 2 - u ^ 2))) *
          (∏ a : Fin n,
            (∏ i : Fin r, (-((1 : ℂ) / 2) + Complex.I * (y a : ℂ) - w i))⁻¹ *
            (∏ j : Fin N, (1 + m j + (-((1 : ℂ) / 2) + Complex.I * (y a : ℂ))))⁻¹))

section Helpers

private lemma exists_algIndep_in_boxes {σ : Type*} [Fintype σ]
    (lo hi : σ → ℝ) (hlo : ∀ i, lo i < hi i) :
    ∃ v : σ → ℝ, (∀ i, lo i < v i ∧ v i < hi i) ∧ AlgebraicIndependent ℚ v := by
  classical
  have haux : ∀ (s : Finset σ),
      ∃ v : σ → ℝ, (∀ i ∈ s, lo i < v i ∧ v i < hi i) ∧
        AlgebraicIndependent ℚ (fun i : s => v i.1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨lo, by simp, ?_⟩
      exact algebraicIndependent_empty_type_iff.mpr (algebraMap ℚ ℝ).injective
    | @insert a s ha ih =>
      obtain ⟨v, hvbox, hvind⟩ := ih
      let S : Set ℝ := Set.range (fun i : s => v i.1)
      let A : Subalgebra ℚ ℝ := Algebra.adjoin ℚ S
      haveI : Countable (MvPolynomial s ℚ) := by
        let mk : List ((s → ℕ) × ℚ) → MvPolynomial s ℚ := fun l =>
          l.foldr (fun q p => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm q.1) q.2 + p) 0
        have hsurj : Function.Surjective mk := by
          intro p
          refine ⟨p.support.toList.map (fun d : s →₀ ℕ => ((d : s → ℕ), MvPolynomial.coeff d p)), ?_⟩
          have hfold : ∀ (l : List (s →₀ ℕ)),
              mk (l.map (fun d : s →₀ ℕ => ((d : s → ℕ), MvPolynomial.coeff d p))) =
                (l.map (fun d : s →₀ ℕ => MvPolynomial.monomial d (MvPolynomial.coeff d p))).sum := by
            intro l
            induction l with
            | nil => simp [mk]
            | cons d l ih =>
              simp only [List.map_cons, List.sum_cons, mk, List.foldr_cons]
              rw [show Finsupp.equivFunOnFinite.symm (d : s → ℕ) = d from Finsupp.equivFunOnFinite.symm_apply_apply d]
              exact congrArg (MvPolynomial.monomial d (MvPolynomial.coeff d p) + ·) ih
          rw [hfold, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
          exact p.as_sum.symm
        exact hsurj.countable
      have hAcnt : (A : Set ℝ).Countable := by
        let φ : MvPolynomial s ℚ → ℝ := MvPolynomial.aeval (fun i : s => v i.1)
        have hsub : (A : Set ℝ) ⊆ Set.range φ := by
          intro x hx
          have hr : (MvPolynomial.aeval (fun i : s => v i.1)).range = A := by
            rw [MvPolynomial.aeval_range]
          rw [← hr] at hx
          exact hx
        exact (Set.countable_range φ).mono hsub
      let bad : Set ℝ := ⋃ (p : Polynomial A) (_ : p ≠ 0), {x : ℝ | Polynomial.aeval x p = 0}
      have hbad : bad.Countable := by
        haveI : Countable A := hAcnt.to_subtype
        haveI : Countable (Polynomial A) := by
          let mk : List (ℕ × A) → Polynomial A := fun l =>
            l.foldr (fun q p => Polynomial.monomial q.1 q.2 + p) 0
          have hsurj : Function.Surjective mk := by
            intro p
            refine ⟨p.support.toList.map (fun k => (k, p.coeff k)), ?_⟩
            have hfold : ∀ (l : List ℕ),
                mk (l.map (fun k => (k, p.coeff k))) =
                  (l.map (fun k => Polynomial.monomial k (p.coeff k))).sum := by
              intro l
              induction l with
              | nil => simp [mk]
              | cons k l ih =>
                simp only [List.map_cons, List.sum_cons, List.foldr_cons]
                exact congrArg (Polynomial.monomial k (p.coeff k) + ·) ih
            rw [hfold, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
            exact p.as_sum_support.symm
          exact hsurj.countable
        refine Set.countable_iUnion fun p => Set.countable_iUnion fun hp => ?_
        have hp' : p.map (algebraMap A ℝ) ≠ 0 := by
          intro h0
          apply hp
          exact Polynomial.map_injective _ Subtype.val_injective (by simpa using h0)
        refine Set.Finite.countable ?_
        have hsub : {x : ℝ | Polynomial.aeval x p = 0} = {x : ℝ | (p.map (algebraMap A ℝ)).IsRoot x} := by
          ext x
          simp [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map]
        rw [hsub]
        exact (Polynomial.roots (p.map (algebraMap A ℝ))).finite_toSet.subset (by
          intro x hx
          exact (Polynomial.mem_roots hp').mpr hx)
      have hunc : ¬ (Set.Ioo (lo a) (hi a)).Countable := by
        rw [Cardinal.Real.Ioo_countable_iff]
        exact not_le_of_gt (hlo a)
      have hne : (Set.Ioo (lo a) (hi a) \ bad).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hempty
        exact hunc (hbad.mono hempty)
      obtain ⟨x, hxI, hxnotbad⟩ := hne
      let v' : σ → ℝ := Function.update v a x
      refine ⟨v', ?_, ?_⟩
      · intro i hi'
        rcases Finset.mem_insert.mp hi' with rfl | his
        · simpa [v'] using hxI
        · have hne' : i ≠ a := fun h => ha (h ▸ his)
          simpa [v', hne'] using hvbox i his
      · rw [algebraicIndependent_iff]
        intro P hP
        let e : (insert a s : Finset σ) ≃ Option s :=
          { toFun := fun ⟨i, hi'⟩ =>
              if h : i = a then none else some ⟨i, (Finset.mem_insert.mp hi').resolve_left h⟩
            invFun := fun o => match o with
              | none => ⟨a, Finset.mem_insert_self a s⟩
              | some ⟨i, hi'⟩ => ⟨i, Finset.mem_insert_of_mem hi'⟩
            left_inv := by
              rintro ⟨i, hi'⟩
              by_cases h : i = a <;> simp [h]
            right_inv := by
              rintro (_ | ⟨i, hi'⟩)
              · simp
              · have h : i ≠ a := fun h => ha (h ▸ hi')
                simp [h] }
        let Q : Polynomial (MvPolynomial s ℚ) :=
          (MvPolynomial.optionEquivLeft ℚ s) (MvPolynomial.rename e P)
        let evalS : MvPolynomial s ℚ →ₐ[ℚ] A :=
          MvPolynomial.aeval (fun i : s => ⟨v i.1, Algebra.subset_adjoin ⟨i, rfl⟩⟩)
        let R : Polynomial A := Q.map evalS.toRingHom
        have hR0 : Polynomial.aeval x R = 0 := by
          have hval : Polynomial.aeval x R =
              MvPolynomial.aeval (fun i : (insert a s : Finset σ) => v' i.1) P := by
            let gS : MvPolynomial s ℚ →ₐ[ℚ] ℝ := MvPolynomial.aeval (fun i : s => v i.1)
            let evX : Polynomial ℝ →ₐ[ℚ] ℝ := (Polynomial.aeval x : Polynomial ℝ →ₐ[ℝ] ℝ).restrictScalars ℚ
            let f1 : MvPolynomial (Option s) ℚ →ₐ[ℚ] ℝ :=
              evX.comp ((Polynomial.mapAlgHom gS).comp (MvPolynomial.optionEquivLeft ℚ s).toAlgHom)
            let f2 : MvPolynomial (Option s) ℚ →ₐ[ℚ] ℝ :=
              MvPolynomial.aeval (fun o => match o with | none => x | some i => v i.1)
            have hf12 : f1 = f2 := by
              apply MvPolynomial.algHom_ext
              rintro (_ | i)
              · simp [f1, f2, evX]
              · simp [f1, f2, evX, gS]
            have h1 : Polynomial.aeval x R = f1 (MvPolynomial.rename e P) := by
              have hcomp : A.val.comp evalS = gS := by
                apply MvPolynomial.algHom_ext; intro i; simp [evalS, gS]
              change Polynomial.eval₂ (algebraMap A ℝ) x (Q.map evalS.toRingHom) =
                Polynomial.eval₂ (algebraMap ℝ ℝ) x (Q.map gS.toRingHom)
              rw [Polynomial.eval₂_map, Polynomial.eval₂_map]
              have hring : (algebraMap A ℝ).comp evalS.toRingHom = (algebraMap ℝ ℝ).comp gS.toRingHom :=
                RingHom.ext fun p => DFunLike.congr_fun hcomp p
              rw [hring]
            rw [h1, hf12]
            simp only [f2, MvPolynomial.aeval_rename]
            have hfun : (fun o => match o with | none => x | some i => v i.1) ∘ e =
                fun i : (insert a s : Finset σ) => v' i.1 := by
              funext ⟨i, hi'⟩
              by_cases h : i = a
              · subst h; simp [e, v']
              · simp [e, v', h]
            rw [hfun]
          rw [hval]
          exact hP
        have hReq0 : R = 0 := by
          by_contra hneR
          exact hxnotbad (Set.mem_iUnion₂.mpr ⟨R, hneR, hR0⟩)
        have hQeq0 : Q = 0 := by
          have hinj : Function.Injective evalS.toRingHom := by
            intro f g hfg
            have : MvPolynomial.aeval (fun i : s => v i.1) f =
                MvPolynomial.aeval (fun i : s => v i.1) g := by
              have hval' := congrArg Subtype.val hfg
              change A.val (evalS f) = A.val (evalS g) at hval'
              have hcomp : A.val.comp evalS = MvPolynomial.aeval (fun i : s => v i.1) := by
                apply MvPolynomial.algHom_ext; intro i; simp [evalS]
              change (A.val.comp evalS) f = (A.val.comp evalS) g at hval'
              rwa [hcomp] at hval'
            exact algebraicIndependent_iff_injective_aeval.mp hvind this
          exact Polynomial.map_injective _ hinj (by simpa [R] using hReq0)
        have hren0 : MvPolynomial.rename e P = 0 :=
          (MvPolynomial.optionEquivLeft ℚ s).injective (by simpa [Q] using hQeq0)
        exact MvPolynomial.rename_injective e e.injective (by simpa using hren0)
  obtain ⟨v, hvbox, hvind⟩ := haux Finset.univ
  refine ⟨v, fun i => hvbox i (Finset.mem_univ i), ?_⟩
  let e : σ ≃ (Finset.univ : Finset σ) :=
    { toFun := fun i => ⟨i, Finset.mem_univ i⟩
      invFun := fun i => i.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact hvind.comp e e.injective

private lemma lift_aeval_injective {σ : Type*} (v : σ → ℂ) (hv : AlgebraicIndependent ℚ v) :
    Function.Injective (MvPolynomial.aeval v : MvPolynomial σ ℚ →ₐ[ℚ] ℂ) :=
  algebraicIndependent_iff_injective_aeval.mp hv

private lemma zpow_lift_eval {σ : Type*} (v : σ → ℂ)
    (hv : AlgebraicIndependent ℚ v)
    (p : MvPolynomial σ ℚ) (k : ℤ) :
    IsFractionRing.lift (lift_aeval_injective v hv)
      ((algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ)) p) ^ k) =
      (MvPolynomial.aeval v p) ^ k := by
  rw [map_zpow₀]
  congr 1
  exact IsFractionRing.lift_algebraMap (lift_aeval_injective v hv) p

private lemma finite_young_tuples (N n : ℕ) :
    {μ : Fin N → YoungDiagram | ∑ j, (μ j).card = n}.Finite := by
  classical
  have hle : ∀ (μ : Fin N → YoungDiagram), ∑ j, (μ j).card = n → ∀ j, (μ j).card ≤ n := by
    intro μ hμ j
    rw [← hμ]
    exact Finset.single_le_sum (f := fun j => (μ j).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hsub_fin : Finite {Y : YoungDiagram | Y.card ≤ n} := by
    let B : Finset (ℕ × ℕ) := Finset.Ico 0 (n + 1) ×ˢ Finset.Ico 0 (n + 1)
    have hcell : ∀ (Y : {Y : YoungDiagram | Y.card ≤ n}), Y.1.cells ⊆ B := by
      intro Y ⟨c, s⟩ hcs
      have hc : c < n + 1 := by
        have hrow : Finset.Ico 0 (c + 1) ×ˢ ({s} : Finset ℕ) ⊆ Y.1.cells := by
          intro ⟨a, b⟩ hab
          simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton] at hab
          have hb : b = s := hab.2
          subst hb
          exact Y.1.up_left_mem (Nat.lt_succ_iff.mp hab.1.2) (le_refl b) hcs
        have hcard : (Finset.Ico 0 (c + 1) ×ˢ ({s} : Finset ℕ)).card ≤ Y.1.cells.card :=
          Finset.card_le_card hrow
        rw [Finset.card_product, Nat.card_Ico, Finset.card_singleton] at hcard
        have hY : Y.1.cells.card ≤ n := Y.2
        omega
      have hs : s < n + 1 := by
        have hcol : ({c} : Finset ℕ) ×ˢ Finset.Ico 0 (s + 1) ⊆ Y.1.cells := by
          intro ⟨a, b⟩ hab
          simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton] at hab
          have ha : a = c := hab.1
          subst ha
          exact Y.1.up_left_mem (le_refl a) (Nat.lt_succ_iff.mp hab.2.2) hcs
        have hcard : (({c} : Finset ℕ) ×ˢ Finset.Ico 0 (s + 1)).card ≤ Y.1.cells.card :=
          Finset.card_le_card hcol
        rw [Finset.card_product, Finset.card_singleton, Nat.card_Ico] at hcard
        have hY : Y.1.cells.card ≤ n := Y.2
        omega
      simp [B, hc, hs]
    exact Finite.of_injective (fun Y : {Y : YoungDiagram | Y.card ≤ n} =>
      (⟨Y.1.cells, hcell Y⟩ : {s : Finset (ℕ × ℕ) // s ⊆ B})) (fun Y1 Y2 h => by
        apply Subtype.ext; apply YoungDiagram.ext; exact congrArg Subtype.val h)
  let f : {μ : Fin N → YoungDiagram | ∑ j, (μ j).card = n} →
      (Fin N → {Y : YoungDiagram | Y.card ≤ n}) :=
    fun μ j => ⟨μ.1 j, hle μ.1 μ.2 j⟩
  haveI : Finite {Y : YoungDiagram | Y.card ≤ n} := hsub_fin
  haveI : Finite {μ : Fin N → YoungDiagram | ∑ j, (μ j).card = n} :=
    Finite.of_injective f (fun μ1 μ2 h => by
      apply Subtype.ext; funext j; exact congrArg Subtype.val (congrFun h j))
  exact Set.toFinite _

private lemma segre_as_frac {N r : ℕ} (n : ℕ)
    (t₁ t₂ : ℂ) (m : Fin N → ℂ) (w : Fin r → ℂ)
    (hv : AlgebraicIndependent ℚ (Sum.elim ![t₁, t₂] (Sum.elim m w))) :
    let σ := Fin 2 ⊕ (Fin N ⊕ Fin r)
    let K := FractionRing (MvPolynomial σ ℚ)
    let mk_t1 : MvPolynomial σ ℚ := MvPolynomial.X (Sum.inl 0)
    let mk_t2 : MvPolynomial σ ℚ := MvPolynomial.X (Sum.inl 1)
    let mk_m : Fin N → MvPolynomial σ ℚ := fun j => MvPolynomial.X (Sum.inr (Sum.inl j))
    let mk_w : Fin r → MvPolynomial σ ℚ := fun i => MvPolynomial.X (Sum.inr (Sum.inr i))
    let S : Finset (Fin N → YoungDiagram) := (finite_young_tuples N n).toFinset
    let chernF (μ : Fin N → YoungDiagram) : K :=
      ∏ j, ∏ x ∈ (μ j).cells, ∏ i,
        algebraMap _ K (1 + mk_w i + mk_m j - (x.1 : ℚ) • mk_t1 - (x.2 : ℚ) • mk_t2)
    let eulerF (μ : Fin N → YoungDiagram) : K :=
      ∏ i, ∏ j, ∏ a ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1), ∏ b ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1),
        (algebraMap _ K ((a : ℚ) • mk_t1 + (b : ℚ) • mk_t2 + mk_m j - mk_m i)) ^ mult (μ i) (μ j) a b
    let segreF : K := ∑ μ ∈ S, (chernF μ)⁻¹ * (eulerF μ)⁻¹
    segre n t₁ t₂ m w =
      IsFractionRing.lift (lift_aeval_injective (Sum.elim ![t₁, t₂] (Sum.elim m w)) hv) segreF := by
  intro σ K mk_t1 mk_t2 mk_m mk_w S chernF eulerF segreF
  let v : σ → ℂ := Sum.elim ![t₁, t₂] (Sum.elim m w)
  let φ : MvPolynomial σ ℚ →ₐ[ℚ] ℂ := MvPolynomial.aeval v
  let ψ : K →+* ℂ := IsFractionRing.lift (lift_aeval_injective v hv)
  have hψ_alg : ∀ p : MvPolynomial σ ℚ, ψ (algebraMap _ K p) = φ p := by
    intro p; exact IsFractionRing.lift_algebraMap _ p
  have hsegre : segre n t₁ t₂ m w =
      ∑ μ ∈ S, (chern t₁ t₂ m w μ)⁻¹ * (euler n t₁ t₂ m μ)⁻¹ := by
    unfold segre
    rw [finsum_eq_sum_of_support_subset _ (s := S)]
    · refine Finset.sum_congr rfl fun μ hμ => ?_
      have hcard : ∑ j, (μ j).card = n := by simpa [S] using hμ
      simp [hcard]
    · intro μ hμ
      simp only [Function.mem_support, ne_eq] at hμ
      simp only [Finset.mem_coe, S, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      by_contra hnot
      exact hμ (by simp [hnot])
  rw [hsegre]
  simp only [segreF, map_sum, map_mul, map_inv₀]
  refine Finset.sum_congr rfl fun μ _ => ?_
  congr 1
  · congr 1
    simp only [chern, chernF, map_prod]
    refine Finset.prod_congr rfl fun j _ =>
      Finset.prod_congr rfl fun x _ =>
        Finset.prod_congr rfl fun i _ => ?_
    rw [IsFractionRing.lift_algebraMap]
    simp [mk_t1, mk_t2, mk_m, mk_w, Algebra.smul_def, v]
  · congr 1
    simp only [euler, eulerF, map_prod]
    refine Finset.prod_congr rfl fun i _ =>
      Finset.prod_congr rfl fun j _ =>
        Finset.prod_congr rfl fun a _ =>
          Finset.prod_congr rfl fun b _ => ?_
    have := zpow_lift_eval v hv ((a : ℚ) • mk_t1 + (b : ℚ) • mk_t2 + mk_m j - mk_m i) (mult (μ i) (μ j) a b)
    rw [this]
    simp [v, mk_t1, mk_t2, mk_m, Algebra.smul_def]

private lemma segre_swap_as_frac {N r : ℕ} (n : ℕ)
    (t₁ t₂ : ℂ) (m : Fin N → ℂ) (w : Fin r → ℂ)
    (hv : AlgebraicIndependent ℚ (Sum.elim ![t₁, t₂] (Sum.elim m w))) :
    let σ := Fin 2 ⊕ (Fin N ⊕ Fin r)
    let K := FractionRing (MvPolynomial σ ℚ)
    let mk_t1 : MvPolynomial σ ℚ := MvPolynomial.X (Sum.inl 0)
    let mk_t2 : MvPolynomial σ ℚ := MvPolynomial.X (Sum.inl 1)
    let mk_m : Fin N → MvPolynomial σ ℚ := fun j => MvPolynomial.X (Sum.inr (Sum.inl j))
    let mk_w : Fin r → MvPolynomial σ ℚ := fun i => MvPolynomial.X (Sum.inr (Sum.inr i))
    let S : Finset (Fin r → YoungDiagram) := (finite_young_tuples r n).toFinset
    let chernF (μ : Fin r → YoungDiagram) : K :=
      ∏ j, ∏ x ∈ (μ j).cells, ∏ i,
        algebraMap _ K (1 + mk_m i + mk_w j - (x.1 : ℚ) • mk_t1 - (x.2 : ℚ) • mk_t2)
    let eulerF (μ : Fin r → YoungDiagram) : K :=
      ∏ i, ∏ j, ∏ a ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1), ∏ b ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1),
        (algebraMap _ K ((a : ℚ) • mk_t1 + (b : ℚ) • mk_t2 + mk_w j - mk_w i)) ^ mult (μ i) (μ j) a b
    let segreF : K := ∑ μ ∈ S, (chernF μ)⁻¹ * (eulerF μ)⁻¹
    segre n t₁ t₂ w m =
      IsFractionRing.lift (lift_aeval_injective (Sum.elim ![t₁, t₂] (Sum.elim m w)) hv) segreF := by
  intro σ K mk_t1 mk_t2 mk_m mk_w S chernF eulerF segreF
  let v : σ → ℂ := Sum.elim ![t₁, t₂] (Sum.elim m w)
  let φ : MvPolynomial σ ℚ →ₐ[ℚ] ℂ := MvPolynomial.aeval v
  let ψ : K →+* ℂ := IsFractionRing.lift (lift_aeval_injective v hv)
  have hψ_alg : ∀ p : MvPolynomial σ ℚ, ψ (algebraMap _ K p) = φ p := by
    intro p; exact IsFractionRing.lift_algebraMap _ p
  have hsegre : segre n t₁ t₂ w m =
      ∑ μ ∈ S, (chern t₁ t₂ w m μ)⁻¹ * (euler n t₁ t₂ w μ)⁻¹ := by
    unfold segre
    rw [finsum_eq_sum_of_support_subset _ (s := S)]
    · refine Finset.sum_congr rfl fun μ hμ => ?_
      have hcard : ∑ j, (μ j).card = n := by simpa [S] using hμ
      simp [hcard]
    · intro μ hμ
      simp only [Function.mem_support, ne_eq] at hμ
      simp only [Finset.mem_coe, S, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      by_contra hnot
      exact hμ (by simp [hnot])
  rw [hsegre]
  simp only [segreF, map_sum, map_mul, map_inv₀]
  refine Finset.sum_congr rfl fun μ _ => ?_
  congr 1
  · congr 1
    simp only [chern, chernF, map_prod]
    refine Finset.prod_congr rfl fun j _ =>
      Finset.prod_congr rfl fun x _ =>
        Finset.prod_congr rfl fun i _ => ?_
    rw [IsFractionRing.lift_algebraMap]
    simp [mk_t1, mk_t2, mk_m, mk_w, Algebra.smul_def, v]
  · congr 1
    simp only [euler, eulerF, map_prod]
    refine Finset.prod_congr rfl fun i _ =>
      Finset.prod_congr rfl fun j _ =>
        Finset.prod_congr rfl fun a _ =>
          Finset.prod_congr rfl fun b _ => ?_
    have := zpow_lift_eval v hv ((a : ℚ) • mk_t1 + (b : ℚ) • mk_t2 + mk_w j - mk_w i) (mult (μ i) (μ j) a b)
    rw [this]
    simp [v, mk_t1, mk_t2, mk_w, Algebra.smul_def]

private lemma segre_transfer {N r : ℕ} (n : ℕ)
    (t₁ t₂ : ℂ) (m : Fin N → ℂ) (w : Fin r → ℂ)
    (hv : AlgebraicIndependent ℚ (Sum.elim ![t₁, t₂] (Sum.elim m w)))
    (t₁' t₂' : ℂ) (m' : Fin N → ℂ) (w' : Fin r → ℂ)
    (hv' : AlgebraicIndependent ℚ (Sum.elim ![t₁', t₂'] (Sum.elim m' w')))
    (h' : (-1 : ℂ) ^ (N * n) * segre n t₁' t₂' m' w' = (-1 : ℂ) ^ (r * n) * segre n t₁' t₂' w' m') :
    (-1 : ℂ) ^ (N * n) * segre n t₁ t₂ m w = (-1 : ℂ) ^ (r * n) * segre n t₁ t₂ w m := by
  let σ := Fin 2 ⊕ (Fin N ⊕ Fin r)
  let K := FractionRing (MvPolynomial σ ℚ)
  let mk_t1 : MvPolynomial σ ℚ := MvPolynomial.X (Sum.inl 0)
  let mk_t2 : MvPolynomial σ ℚ := MvPolynomial.X (Sum.inl 1)
  let mk_m : Fin N → MvPolynomial σ ℚ := fun j => MvPolynomial.X (Sum.inr (Sum.inl j))
  let mk_w : Fin r → MvPolynomial σ ℚ := fun i => MvPolynomial.X (Sum.inr (Sum.inr i))
  let S1 : Finset (Fin N → YoungDiagram) := (finite_young_tuples N n).toFinset
  let S2 : Finset (Fin r → YoungDiagram) := (finite_young_tuples r n).toFinset
  let segreF1 : K := ∑ μ ∈ S1,
    (∏ j, ∏ x ∈ (μ j).cells, ∏ i, algebraMap _ K (1 + mk_w i + mk_m j - (x.1 : ℚ) • mk_t1 - (x.2 : ℚ) • mk_t2))⁻¹ *
    (∏ i, ∏ j, ∏ a ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1), ∏ b ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1),
      (algebraMap _ K ((a : ℚ) • mk_t1 + (b : ℚ) • mk_t2 + mk_m j - mk_m i)) ^ mult (μ i) (μ j) a b)⁻¹
  let segreF2 : K := ∑ μ ∈ S2,
    (∏ j, ∏ x ∈ (μ j).cells, ∏ i, algebraMap _ K (1 + mk_m i + mk_w j - (x.1 : ℚ) • mk_t1 - (x.2 : ℚ) • mk_t2))⁻¹ *
    (∏ i, ∏ j, ∏ a ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1), ∏ b ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1),
      (algebraMap _ K ((a : ℚ) • mk_t1 + (b : ℚ) • mk_t2 + mk_w j - mk_w i)) ^ mult (μ i) (μ j) a b)⁻¹
  have heval1 : ∀ (a₁ a₂ : ℂ) (am : Fin N → ℂ) (aw : Fin r → ℂ)
      (ha : AlgebraicIndependent ℚ (Sum.elim ![a₁, a₂] (Sum.elim am aw))),
      segre n a₁ a₂ am aw =
        IsFractionRing.lift (lift_aeval_injective (Sum.elim ![a₁, a₂] (Sum.elim am aw)) ha) segreF1 :=
    fun a₁ a₂ am aw ha => segre_as_frac n a₁ a₂ am aw ha
  have heval2 : ∀ (a₁ a₂ : ℂ) (am : Fin N → ℂ) (aw : Fin r → ℂ)
      (ha : AlgebraicIndependent ℚ (Sum.elim ![a₁, a₂] (Sum.elim am aw))),
      segre n a₁ a₂ aw am =
        IsFractionRing.lift (lift_aeval_injective (Sum.elim ![a₁, a₂] (Sum.elim am aw)) ha) segreF2 :=
    fun a₁ a₂ am aw ha => segre_swap_as_frac n a₁ a₂ am aw ha
  have hF_eq : (-(1 : K)) ^ (N * n) * segreF1 = (-(1 : K)) ^ (r * n) * segreF2 := by
    let ψ' : K →+* ℂ :=
      IsFractionRing.lift (lift_aeval_injective (Sum.elim ![t₁', t₂'] (Sum.elim m' w')) hv')
    apply RingHom.injective ψ'
    have hm1 : ψ' (-(1 : K)) = -(1 : ℂ) := by
      calc ψ' (-(1 : K)) = -(ψ' 1) := ψ'.map_neg 1
      _ = -(1 : ℂ) := by rw [ψ'.map_one]
    rw [ψ'.map_mul, ψ'.map_mul, ψ'.map_pow, ψ'.map_pow, hm1]
    have e1 := heval1 t₁' t₂' m' w' hv'
    have e2 := heval2 t₁' t₂' m' w' hv'
    rw [← e1, ← e2]
    exact h'
  have e1 := heval1 t₁ t₂ m w hv
  have e2 := heval2 t₁ t₂ m w hv
  rw [e1, e2]
  let ψ : K →+* ℂ :=
    IsFractionRing.lift (lift_aeval_injective (Sum.elim ![t₁, t₂] (Sum.elim m w)) hv)
  have hm1 : ψ (-(1 : K)) = -(1 : ℂ) := by
    calc ψ (-(1 : K)) = -(ψ 1) := ψ.map_neg 1
    _ = -(1 : ℂ) := by rw [ψ.map_one]
  have h := congrArg ψ hF_eq
  rw [ψ.map_mul, ψ.map_mul, ψ.map_pow, ψ.map_pow, hm1] at h
  exact h

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2303_14266_c2.main := by
  intro h1 h2 N r hN hr t₁ t₂ m w hv n
  let σ := Fin 2 ⊕ (Fin N ⊕ Fin r)
  let lo : σ → ℝ := Sum.elim ![1, 2 * (n : ℝ) + 2] (Sum.elim (fun _ => -((3 : ℝ) / 4)) (fun _ => -((3 : ℝ) / 4)))
  let hi : σ → ℝ := Sum.elim ![2, 2 * (n : ℝ) + 3] (Sum.elim (fun _ => -((1 : ℝ) / 2)) (fun _ => -((1 : ℝ) / 2)))
  have hlo : ∀ i, lo i < hi i := by
    rintro (k | (j | i))
    · fin_cases k
      · simp [lo, hi]
      · simp [lo, hi]; norm_num
    · simp [lo, hi]; norm_num
    · simp [lo, hi]; norm_num
  obtain ⟨v', hv'box, hv'ind⟩ := exists_algIndep_in_boxes lo hi hlo
  let t₁' : ℝ := v' (Sum.inl 0)
  let t₂' : ℝ := v' (Sum.inl 1)
  let m' : Fin N → ℝ := fun j => v' (Sum.inr (Sum.inl j))
  let w' : Fin r → ℝ := fun i => v' (Sum.inr (Sum.inr i))
  have hv'_eq : Sum.elim ![t₁', t₂'] (Sum.elim m' w') = v' := by
    funext x
    rcases x with k | (j | i)
    · fin_cases k <;> rfl
    · rfl
    · rfl
  have hv'C_ind : AlgebraicIndependent ℚ (Sum.elim ![(t₁' : ℂ), (t₂' : ℂ)] (Sum.elim (fun j => (m' j : ℂ)) (fun i => (w' i : ℂ)))) := by
    have hcomp : Sum.elim ![(t₁' : ℂ), (t₂' : ℂ)] (Sum.elim (fun j => (m' j : ℂ)) (fun i => (w' i : ℂ))) =
        Complex.ofReal ∘ v' := by
      funext x
      rcases x with k | (j | i)
      · fin_cases k <;> rfl
      · rfl
      · rfl
    rw [hcomp, algebraicIndependent_iff_injective_aeval]
    intro p q hpq
    have h1 : Complex.ofRealHom.comp (MvPolynomial.aeval v' : MvPolynomial σ ℚ →ₐ[ℚ] ℝ).toRingHom =
        (MvPolynomial.aeval (Complex.ofReal ∘ v') : MvPolynomial σ ℚ →ₐ[ℚ] ℂ).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro x; simp
    have hreal : MvPolynomial.aeval v' p = MvPolynomial.aeval v' q := by
      apply Complex.ofReal_injective
      change (Complex.ofRealHom.comp (MvPolynomial.aeval v' : MvPolynomial σ ℚ →ₐ[ℚ] ℝ).toRingHom) p =
        (Complex.ofRealHom.comp (MvPolynomial.aeval v' : MvPolynomial σ ℚ →ₐ[ℚ] ℝ).toRingHom) q
      rw [h1]
      exact hpq
    exact algebraicIndependent_iff_injective_aeval.mp hv'ind hreal
  have hv'_swap_ind : AlgebraicIndependent ℚ (Sum.elim ![t₁', t₂'] (Sum.elim w' m')) := by
    let sw : Fin 2 ⊕ (Fin r ⊕ Fin N) ≃ σ := Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)
    have hcomp : Sum.elim ![t₁', t₂'] (Sum.elim w' m') = v' ∘ sw := by
      funext x
      rcases x with k | (i | j)
      · fin_cases k <;> rfl
      · rfl
      · rfl
    rw [hcomp]
    exact hv'ind.comp sw sw.injective
  have hreal_eq : (-1 : ℂ) ^ (N * n) * segre n (t₁' : ℂ) (t₂' : ℂ) (fun j => (m' j : ℂ)) (fun i => (w' i : ℂ)) =
      (-1 : ℂ) ^ (r * n) * segre n (t₁' : ℂ) (t₂' : ℂ) (fun i => (w' i : ℂ)) (fun j => (m' j : ℂ)) := by
    have ht1 : 1 < t₁' ∧ t₁' < 2 := hv'box (Sum.inl 0)
    have ht2 : 2 * (n : ℝ) + 2 < t₂' ∧ t₂' < 2 * (n : ℝ) + 3 := hv'box (Sum.inl 1)
    have hm : ∀ j, -((3 : ℝ) / 4) < m' j ∧ m' j < -((1 : ℝ) / 2) := fun j => hv'box (Sum.inr (Sum.inl j))
    have hw : ∀ i, -((3 : ℝ) / 4) < w' i ∧ w' i < -((1 : ℝ) / 2) := fun i => hv'box (Sum.inr (Sum.inr i))
    have hs1 := h1 N r hN hr n t₁' t₂' ht1.1 ht1.2 ht2.1 ht2.2 m' hm w' hw (hv'_eq ▸ hv'ind)
    have hs2 := h1 r N hr hN n t₁' t₂' ht1.1 ht1.2 ht2.1 ht2.2 w' hw m' hm hv'_swap_ind
    rw [hs1, hs2]
    exact h2 N r hN hr n (t₁' : ℂ) (t₂' : ℂ) (fun j => (m' j : ℂ)) (fun i => (w' i : ℂ))
  exact segre_transfer n t₁ t₂ m w hv (t₁' : ℂ) (t₂' : ℂ) (fun j => (m' j : ℂ)) (fun i => (w' i : ℂ)) hv'C_ind hreal_eq

end OMA.R_arxiv_2303_14266_c2_R1
