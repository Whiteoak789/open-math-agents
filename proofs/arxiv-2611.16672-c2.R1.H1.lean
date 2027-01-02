import OMAReductions.R_arxiv_2611_16672_c2_R1
import Mathlib

/-!
# One-variable o-minimality of the real field with restricted analytic functions

Target: `arxiv-2611.16672-c2.R1.H1`, a step of the reduction `reductions/arxiv-2611.16672-c2.R1.lean`.
Source of the question: https://arxiv.org/abs/2611.16672

Every compact subset of the line that is definable, with real parameters, in the ordered real field with all restricted
analytic functions is a finite union of closed intervals (points included).

**The result is known.** It follows from Gabrielov's theorem of the complement (A. Gabrielov, Projections of semi-analytic
sets, 1968). The proof here follows the strategy of J. Denef and L. van den Dries, p-adic and real subanalytic sets,
Annals of Mathematics 128 (1988): quantifier elimination after adding division to the language. No novelty is claimed.
The file proves more than the step needs: `QS.ex` says that the sets described by sign conditions on terms in the field
operations (with inverse), absolute value and restricted analytic functions are closed under projection, in any dimension.

1. Part Tar: the projection theorem for semialgebraic sets, copied; see the source line there.
2. Parts Hat, Gdv, Wei: a convergent power series is evaluated on a companion matrix. The matrix has the row of powers of `t` as
   a left eigenvector, which gives division by the generic monic polynomial with analytic quotient and remainder. The analytic
   inverse function theorem then gives Weierstrass preparation and division.
3. Part Ger: the ring of germs of analytic functions is local and Noetherian.
4. Part Exn: `F(u, y)` is a finite sum of `a_i(u) G_i(u, y)` with the germs `G_i(0, y)` linearly independent. The `a_i`
   generate the ideal of all values of linear functionals on `F`, and Krull's intersection theorem puts `F` in its extension.
5. Parts Tfn, Loc, Cor: local elimination of `y`, by induction on its dimension. Divide the vector `a(u)` by its l1 norm, use
   compactness for the new parameters, change coordinates linearly, apply preparation, and eliminate the last variable by
   part Tar.
6. Part Flt: every set given by sign conditions on terms is a projection of a basic set. Inverting the large coordinates
   moves the problem to a compact cube, where part Cor applies.
7. Parts Odm, Fml: induction on formulas, and the one-variable case. There a term is, on each side of each point, equal to a
   meromorphic function, so its sign is constant near the point on that side. Compactness gives finitely many intervals.
-/

/-! ### Part: Tar -/
section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/wpc-smale-6-central-configurations.R2.H1.lean (via LTS Wiki)
-- This section (semialgebraic sets over a coefficient ring and their projections) is copied from Part 1 of that file,
-- which in turn credits proofs/mo-249414.lean for the projection engine.
namespace OMA.Per

open Filter Topology Set Polynomial

/- ### Part 1: Semialgebraic sets over a coefficient ring and Tarski-Seidenberg projection -/

def SAK {K : Type} [CommRing K] {V : Type} (f : K →+* ℝ) (S : Set (V → ℝ)) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (p : κ → MvPolynomial V K) (W : Set (κ → SignType)),
    S = {y | (fun j => SignType.sign (MvPolynomial.eval₂ f y (p j))) ∈ W}

lemma SAK.of_signs {K : Type} [CommRing K] {V : Type} {f : K →+* ℝ}
    {κ : Type} [Fintype κ] (p : κ → MvPolynomial V K) (W : Set (κ → SignType)) :
    SAK f {y | (fun j => SignType.sign (MvPolynomial.eval₂ f y (p j))) ∈ W} :=
  ⟨κ, inferInstance, p, W, rfl⟩

lemma SAK.compl {K : Type} [CommRing K] {V : Type} {f : K →+* ℝ}
    {S : Set (V → ℝ)} (h : SAK f S) : SAK f Sᶜ := by
  obtain ⟨κ, _, p, W, rfl⟩ := h
  exact ⟨κ, inferInstance, p, Wᶜ, by ext y; simp⟩

lemma SAK.inter {K : Type} [CommRing K] {V : Type} {f : K →+* ℝ}
    {S T : Set (V → ℝ)} (hS : SAK f S) (hT : SAK f T) : SAK f (S ∩ T) := by
  obtain ⟨κ, _, p, W, rfl⟩ := hS
  obtain ⟨κ', _, p', W', rfl⟩ := hT
  refine ⟨κ ⊕ κ', inferInstance, Sum.elim p p',
    {v | (fun j => v (Sum.inl j)) ∈ W ∧ (fun j => v (Sum.inr j)) ∈ W'}, ?_⟩
  ext y; simp

lemma SAK.union {K : Type} [CommRing K] {V : Type} {f : K →+* ℝ}
    {S T : Set (V → ℝ)} (hS : SAK f S) (hT : SAK f T) : SAK f (S ∪ T) := by
  obtain ⟨κ, _, p, W, rfl⟩ := hS
  obtain ⟨κ', _, p', W', rfl⟩ := hT
  refine ⟨κ ⊕ κ', inferInstance, Sum.elim p p',
    {v | (fun j => v (Sum.inl j)) ∈ W ∨ (fun j => v (Sum.inr j)) ∈ W'}, ?_⟩
  ext y; simp

lemma SAK.empty {K : Type} [CommRing K] {V : Type} {f : K →+* ℝ} :
    SAK f (∅ : Set (V → ℝ)) :=
  ⟨Empty, inferInstance, Empty.elim, ∅, by ext; simp⟩

lemma SAK.iUnion {K : Type} [CommRing K] {V : Type} {f : K →+* ℝ}
    {ι : Type} [Finite ι] {S : ι → Set (V → ℝ)} (h : ∀ i, SAK f (S i)) :
    SAK f (⋃ i, S i) := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, SAK f (⋃ i ∈ s, S i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using SAK.empty
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert]
      exact (h a).union ih
  simpa using key Finset.univ

lemma SAK.iInter {K : Type} [CommRing K] {V : Type} {f : K →+* ℝ}
    {ι : Type} [Finite ι] {S : ι → Set (V → ℝ)} (h : ∀ i, SAK f (S i)) :
    SAK f (⋂ i, S i) := by
  have : (⋂ i, S i) = (⋃ i, (S i)ᶜ)ᶜ := by simp
  rw [this]
  exact (SAK.iUnion fun i => (h i).compl).compl

lemma SAK.of_fibers {K : Type} [CommRing K] {V : Type} {f : K →+* ℝ}
    {β : Type} [Finite β] (g : (V → ℝ) → β) (hg : ∀ b, SAK f {y | g y = b})
    (S : Set (V → ℝ)) (hS : ∀ y₁ y₂, g y₁ = g y₂ → y₁ ∈ S → y₂ ∈ S) : SAK f S := by
  classical
  have key : S = ⋃ b : β, (if ∃ y ∈ S, g y = b then {y | g y = b} else ∅) := by
    ext y
    simp only [mem_iUnion]
    constructor
    · intro hy
      exact ⟨g y, by rw [if_pos ⟨y, hy, rfl⟩]; rfl⟩
    · rintro ⟨b, hb⟩
      split_ifs at hb with h
      · obtain ⟨y', hy', rfl⟩ := h
        exact hS y' y hb.symm hy'
      · simp at hb
  rw [key]
  exact SAK.iUnion fun b => by split_ifs; exacts [hg b, SAK.empty]

lemma ev_nhds_sign {Q : ℝ[X]} {c : ℝ} (h : Q.eval c ≠ 0) :
    ∀ᶠ t in 𝓝 c, SignType.sign (Q.eval t) = SignType.sign (Q.eval c) := by
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [(Q.continuous.tendsto c).eventually_lt_const h] with t ht
    rw [sign_neg ht, sign_neg h]
  · filter_upwards [(Q.continuous.tendsto c).eventually_const_lt h] with t ht
    rw [sign_pos ht, sign_pos h]

lemma rs_deriv {Q : ℝ[X]} {c : ℝ} {s : SignType} (h0 : Q.eval c = 0)
    (h : ∀ᶠ t in 𝓝[>] c, SignType.sign (Q.derivative.eval t) = s) :
    ∀ᶠ t in 𝓝[>] c, SignType.sign (Q.eval t) = s := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsGT hu] with t ht
  obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_slope (fun x => Q.eval x) ht.1
    Q.continuous.continuousOn Q.differentiable.differentiableOn
  rw [Polynomial.deriv, h0, sub_zero] at hd
  have hξs : SignType.sign (Q.derivative.eval ξ) = s := hsub ⟨hξ.1, hξ.2.trans ht.2⟩
  have htc : 0 < t - c := sub_pos.mpr ht.1
  have : Q.eval t = Q.derivative.eval ξ * (t - c) := by rw [hd, div_mul_cancel₀ _ htc.ne']
  rw [this, sign_mul, hξs, sign_pos htc, mul_one]

lemma ls_deriv {Q : ℝ[X]} {c : ℝ} {s : SignType} (h0 : Q.eval c = 0)
    (h : ∀ᶠ t in 𝓝[<] c, SignType.sign (Q.derivative.eval t) = s) :
    ∀ᶠ t in 𝓝[<] c, SignType.sign (Q.eval t) = -s := by
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsLT hl] with t ht
  obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_slope (fun x => Q.eval x) ht.2
    Q.continuous.continuousOn Q.differentiable.differentiableOn
  rw [Polynomial.deriv, h0, zero_sub] at hd
  have hξs : SignType.sign (Q.derivative.eval ξ) = s := hsub ⟨ht.1.trans hξ.1, hξ.2⟩
  have htc : 0 < c - t := sub_pos.mpr ht.2
  have : Q.eval t = -(Q.derivative.eval ξ * (c - t)) := by
    rw [hd, neg_div, neg_mul, div_mul_cancel₀ _ htc.ne', neg_neg]
  rw [this, Left.sign_neg, sign_mul, hξs, sign_pos htc, mul_one]

lemma rs_transfer {ι : Type} (G₁ G₂ : ι → ℝ[X]) (d : ι → ι)
    (hd₁ : ∀ i, G₁ (d i) = derivative (G₁ i)) (hd₂ : ∀ i, G₂ (d i) = derivative (G₂ i))
    (hz : ∀ i, G₁ i = 0 → G₂ i = 0) {c₁ c₂ : ℝ}
    (hc : ∀ i, SignType.sign ((G₁ i).eval c₁) = SignType.sign ((G₂ i).eval c₂)) (i : ι) :
    ∃ s, (∀ᶠ t in 𝓝[>] c₁, SignType.sign ((G₁ i).eval t) = s) ∧
      (∀ᶠ t in 𝓝[>] c₂, SignType.sign ((G₂ i).eval t) = s) := by
  induction' hN : (G₁ i).natDegree using Nat.strong_induction_on with N ih generalizing i
  by_cases h1 : (G₁ i).eval c₁ = 0
  · by_cases hG : G₁ i = 0
    · refine ⟨0, Eventually.of_forall fun t => by simp [hG],
        Eventually.of_forall fun t => by simp [hz i hG]⟩
    · have hN0 : N ≠ 0 := by
        rintro rfl
        apply hG
        rw [eq_C_of_natDegree_eq_zero hN] at h1 ⊢
        simp only [eval_C] at h1
        simp [h1]
      have hlt : (G₁ (d i)).natDegree < N := by
        rw [hd₁, ← hN]; exact natDegree_derivative_lt (by rw [hN]; exact hN0)
      obtain ⟨s, hs₁, hs₂⟩ := ih _ hlt (d i) rfl
      have h2 : (G₂ i).eval c₂ = 0 := by
        have := hc i
        rw [h1, sign_zero] at this
        exact sign_eq_zero_iff.mp this.symm
      exact ⟨s, rs_deriv h1 (by rw [← hd₁]; exact hs₁), rs_deriv h2 (by rw [← hd₂]; exact hs₂)⟩
  · have h2 : (G₂ i).eval c₂ ≠ 0 := fun h => h1 (sign_eq_zero_iff.mp (by rw [hc i, h, sign_zero]))
    refine ⟨_, (ev_nhds_sign h1).filter_mono nhdsWithin_le_nhds, ?_⟩
    rw [hc i]
    exact (ev_nhds_sign h2).filter_mono nhdsWithin_le_nhds

lemma ls_transfer {ι : Type} (G₁ G₂ : ι → ℝ[X]) (d : ι → ι)
    (hd₁ : ∀ i, G₁ (d i) = derivative (G₁ i)) (hd₂ : ∀ i, G₂ (d i) = derivative (G₂ i))
    (hz : ∀ i, G₁ i = 0 → G₂ i = 0) {c₁ c₂ : ℝ}
    (hc : ∀ i, SignType.sign ((G₁ i).eval c₁) = SignType.sign ((G₂ i).eval c₂)) (i : ι) :
    ∃ s, (∀ᶠ t in 𝓝[<] c₁, SignType.sign ((G₁ i).eval t) = s) ∧
      (∀ᶠ t in 𝓝[<] c₂, SignType.sign ((G₂ i).eval t) = s) := by
  induction' hN : (G₁ i).natDegree using Nat.strong_induction_on with N ih generalizing i
  by_cases h1 : (G₁ i).eval c₁ = 0
  · by_cases hG : G₁ i = 0
    · refine ⟨0, Eventually.of_forall fun t => by simp [hG],
        Eventually.of_forall fun t => by simp [hz i hG]⟩
    · have hN0 : N ≠ 0 := by
        rintro rfl
        apply hG
        rw [eq_C_of_natDegree_eq_zero hN] at h1 ⊢
        simp only [eval_C] at h1
        simp [h1]
      have hlt : (G₁ (d i)).natDegree < N := by
        rw [hd₁, ← hN]; exact natDegree_derivative_lt (by rw [hN]; exact hN0)
      obtain ⟨s, hs₁, hs₂⟩ := ih _ hlt (d i) rfl
      have h2 : (G₂ i).eval c₂ = 0 := by
        have := hc i
        rw [h1, sign_zero] at this
        exact sign_eq_zero_iff.mp this.symm
      exact ⟨-s, ls_deriv h1 (by rw [← hd₁]; exact hs₁), ls_deriv h2 (by rw [← hd₂]; exact hs₂)⟩
  · have h2 : (G₂ i).eval c₂ ≠ 0 := fun h => h1 (sign_eq_zero_iff.mp (by rw [hc i, h, sign_zero]))
    refine ⟨_, (ev_nhds_sign h1).filter_mono nhdsWithin_le_nhds, ?_⟩
    rw [hc i]
    exact (ev_nhds_sign h2).filter_mono nhdsWithin_le_nhds

lemma deriv_zero_of_Icc {Q : ℝ[X]} {a b : ℝ} (hab : a < b) (h : ∀ x ∈ Icc a b, Q.eval x = 0) :
    Q = 0 := by
  apply eq_zero_of_infinite_isRoot
  exact (Set.Icc_infinite hab).mono fun x hx => h x hx

lemma strictMonoOn_of_sign {Q : ℝ[X]} {a b : ℝ}
    (h : ∀ x ∈ Icc a b, SignType.sign (Q.derivative.eval x) = 1) :
    StrictMonoOn (fun x => Q.eval x) (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) Q.continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [Polynomial.deriv]
  exact sign_eq_one_iff.mp (h x (Ioo_subset_Icc_self hx))

lemma strictAntiOn_of_sign {Q : ℝ[X]} {a b : ℝ}
    (h : ∀ x ∈ Icc a b, SignType.sign (Q.derivative.eval x) = -1) :
    StrictAntiOn (fun x => Q.eval x) (Icc a b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc a b) Q.continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [Polynomial.deriv]
  exact sign_eq_neg_one_iff.mp (h x (Ioo_subset_Icc_self hx))

lemma signType_cases (e : SignType) : e = 0 ∨ e = 1 ∨ e = -1 := by
  cases e <;> simp

lemma cell_convex {ι : Type} (G : ι → ℝ[X]) (d : ι → ι) (hd : ∀ i, G (d i) = derivative (G i))
    {a b : ℝ} (hab : ∀ i, SignType.sign ((G i).eval a) = SignType.sign ((G i).eval b)) (i : ι) :
    ∀ t ∈ Icc a b, SignType.sign ((G i).eval t) = SignType.sign ((G i).eval a) := by
  induction' hN : (G i).natDegree using Nat.strong_induction_on with N ih generalizing i
  intro t ht
  rcases eq_or_ne N 0 with rfl | hN0
  · rw [eq_C_of_natDegree_eq_zero hN]; simp
  have hlt : (G (d i)).natDegree < N := by
    rw [hd, ← hN]; exact natDegree_derivative_lt (by rw [hN]; exact hN0)
  have hD : ∀ x ∈ Icc a b, SignType.sign ((derivative (G i)).eval x) =
      SignType.sign ((derivative (G i)).eval a) := by
    rw [← hd]; exact ih _ hlt (d i) rfl
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with hab' | hab'
  · have : t = a := le_antisymm (hab' ▸ ht.2) ht.1
    rw [this]
  have ha : a ∈ Icc a b := ⟨le_rfl, hab'.le⟩
  have hb : b ∈ Icc a b := ⟨hab'.le, le_rfl⟩
  have hs := hab i
  rcases signType_cases (SignType.sign ((derivative (G i)).eval a)) with he | he | he
  · exfalso
    have h0 : derivative (G i) = 0 := deriv_zero_of_Icc hab' fun x hx => by
      have := hD x hx; rw [he, sign_eq_zero_iff] at this; exact this
    rw [derivative_eq_zero] at h0
    exact hN0 (hN ▸ h0)
  · have hmono := strictMonoOn_of_sign (Q := G i) fun x hx => (hD x hx).trans he
    have h1 : (G i).eval a ≤ (G i).eval t := hmono.monotoneOn ha ht ht.1
    have h2 : (G i).eval t ≤ (G i).eval b := hmono.monotoneOn ht hb ht.2
    have h3 : (G i).eval a < (G i).eval b := hmono ha hb hab'
    rcases lt_trichotomy ((G i).eval a) 0 with h | h | h
    · rw [sign_neg h] at hs ⊢
      exact sign_neg (h2.trans_lt (sign_eq_neg_one_iff.mp hs.symm))
    · rw [h, sign_zero] at hs
      have := sign_eq_zero_iff.mp hs.symm
      linarith
    · rw [sign_pos h]; exact sign_pos (h.trans_le h1)
  · have hanti := strictAntiOn_of_sign (Q := G i) fun x hx => (hD x hx).trans he
    have h1 : (G i).eval t ≤ (G i).eval a := hanti.antitoneOn ha ht ht.1
    have h2 : (G i).eval b ≤ (G i).eval t := hanti.antitoneOn ht hb ht.2
    have h3 : (G i).eval b < (G i).eval a := hanti ha hb hab'
    rcases lt_trichotomy ((G i).eval a) 0 with h | h | h
    · rw [sign_neg h]; exact sign_neg (h1.trans_lt h)
    · rw [h, sign_zero] at hs
      have := sign_eq_zero_iff.mp hs.symm
      linarith
    · rw [sign_pos h] at hs ⊢
      exact sign_pos ((sign_eq_one_iff.mp hs.symm).trans_le h2)

def Cell {ι : Type} (G : ι → ℝ[X]) (τ : ι → SignType) : Set ℝ :=
  {t | ∀ i, SignType.sign ((G i).eval t) = τ i}

lemma cell_conn {ι : Type} (G : ι → ℝ[X]) (d : ι → ι) (hd : ∀ i, G (d i) = derivative (G i))
    (τ : ι → SignType) :
    ∀ s ∈ Cell G τ, ∀ u ∈ Cell G τ, ∀ t, s ≤ t → t ≤ u → t ∈ Cell G τ := by
  intro s hs u hu t hst htu i
  rw [cell_convex G d hd (fun j => by rw [hs j, hu j]) i t ⟨hst, htu⟩]
  exact hs i

lemma ev_atTop (Q : ℝ[X]) :
    ∀ᶠ t in atTop, SignType.sign (Q.eval t) = SignType.sign Q.leadingCoeff := by
  rcases eq_or_ne Q.natDegree 0 with h | h
  · rw [eq_C_of_natDegree_eq_zero h]; simp
  have hQ : Q ≠ 0 := by rintro rfl; simp at h
  have hdeg : 0 < Q.degree := by
    rw [degree_eq_natDegree hQ]; exact_mod_cast Nat.pos_of_ne_zero h
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hQ) with hl | hl
  · filter_upwards [(Q.tendsto_atBot_of_leadingCoeff_nonpos hdeg hl.le).eventually_lt_atBot 0]
      with t ht
    rw [sign_neg ht, sign_neg hl]
  · filter_upwards [(Q.tendsto_atTop_of_leadingCoeff_nonneg hdeg hl.le).eventually_gt_atTop 0]
      with t ht
    rw [sign_pos ht, sign_pos hl]

lemma ev_atBot (Q : ℝ[X]) :
    ∀ᶠ t in atBot, SignType.sign (Q.eval t) = SignType.sign (Q.comp (-X)).leadingCoeff := by
  filter_upwards [tendsto_neg_atBot_atTop.eventually (ev_atTop (Q.comp (-X)))] with t ht
  simpa using ht

lemma lc_comp_negX (Q : ℝ[X]) :
    (Q.comp (-X)).leadingCoeff = Q.leadingCoeff * (-1) ^ Q.natDegree := by
  rw [leadingCoeff_comp (by simp)]
  simp

lemma atTop_transfer {Q₁ Q₂ : ℝ[X]}
    (h : SignType.sign Q₁.leadingCoeff = SignType.sign Q₂.leadingCoeff) :
    ∃ s, (∀ᶠ t in atTop, SignType.sign (Q₁.eval t) = s) ∧
      (∀ᶠ t in atTop, SignType.sign (Q₂.eval t) = s) :=
  ⟨_, ev_atTop Q₁, h ▸ ev_atTop Q₂⟩

lemma atBot_transfer {Q₁ Q₂ : ℝ[X]} (hd : Q₁.natDegree = Q₂.natDegree)
    (h : SignType.sign Q₁.leadingCoeff = SignType.sign Q₂.leadingCoeff) :
    ∃ s, (∀ᶠ t in atBot, SignType.sign (Q₁.eval t) = s) ∧
      (∀ᶠ t in atBot, SignType.sign (Q₂.eval t) = s) := by
  refine ⟨_, ev_atBot Q₁, ?_⟩
  rw [lc_comp_negX, sign_mul, h, hd, ← sign_mul, ← lc_comp_negX]
  exact ev_atBot Q₂

def LeftEnd (J : Set ℝ) (P : ℝ[X]) (a : SignType) : Prop :=
  ∃ s₀ ∈ J, ∀ s ∈ J, s ≤ s₀ → SignType.sign (P.eval s) = a

def RightEnd (J : Set ℝ) (P : ℝ[X]) (b : SignType) : Prop :=
  ∃ u₀ ∈ J, ∀ u ∈ J, u₀ ≤ u → SignType.sign (P.eval u) = b

lemma mono_analysis {J : Set ℝ} (hJ : ∀ s ∈ J, ∀ u ∈ J, ∀ t, s ≤ t → t ≤ u → t ∈ J)
    {P : ℝ[X]} {e : SignType} (hP' : ∀ t ∈ J, SignType.sign (P.derivative.eval t) = e)
    {a b : SignType} (ha : LeftEnd J P a) (hb : RightEnd J P b) {t : ℝ} (ht : t ∈ J) :
    SignType.sign (P.eval t) = a ∨ SignType.sign (P.eval t) = b ∨
      (SignType.sign (P.eval t) = 0 ∧ a = -1 ∧ b = 1) ∨
      (SignType.sign (P.eval t) = 0 ∧ a = 1 ∧ b = -1) := by
  obtain ⟨s₀, hs₀, hs⟩ := ha
  obtain ⟨u₀, hu₀, hu⟩ := hb
  by_cases h1 : t ≤ s₀
  · exact Or.inl (hs t ht h1)
  by_cases h2 : u₀ ≤ t
  · exact Or.inr (Or.inl (hu t ht h2))
  push Not at h1 h2
  have hsu : s₀ < u₀ := h1.trans h2
  have hIcc : ∀ x ∈ Icc s₀ u₀, SignType.sign (P.derivative.eval x) = e :=
    fun x hx => hP' x (hJ s₀ hs₀ u₀ hu₀ x hx.1 hx.2)
  have hsa := hs s₀ hs₀ le_rfl
  have hub := hu u₀ hu₀ le_rfl
  have hsm : s₀ ∈ Icc s₀ u₀ := ⟨le_rfl, hsu.le⟩
  have hum : u₀ ∈ Icc s₀ u₀ := ⟨hsu.le, le_rfl⟩
  have htm : t ∈ Icc s₀ u₀ := ⟨h1.le, h2.le⟩
  rcases signType_cases e with he | he | he
  · have h0 : derivative P = 0 := deriv_zero_of_Icc hsu fun x hx => by
      have := hIcc x hx; rw [he, sign_eq_zero_iff] at this; exact this
    rw [eq_C_of_derivative_eq_zero h0] at hsa ⊢
    left
    simpa using hsa
  · have hmono := strictMonoOn_of_sign (Q := P) fun x hx => (hIcc x hx).trans he
    have hst : P.eval s₀ < P.eval t := hmono hsm htm h1
    have htu : P.eval t < P.eval u₀ := hmono htm hum h2
    rcases lt_trichotomy (P.eval t) 0 with h | h | h
    · left; rw [← hsa, sign_neg h, sign_neg (hst.trans h)]
    · right; right; left
      refine ⟨by rw [h, sign_zero], ?_, ?_⟩
      · rw [← hsa, sign_neg (h ▸ hst)]
      · rw [← hub, sign_pos (h ▸ htu)]
    · right; left; rw [← hub, sign_pos h, sign_pos (h.trans htu)]
  · have hanti := strictAntiOn_of_sign (Q := P) fun x hx => (hIcc x hx).trans he
    have hst : P.eval t < P.eval s₀ := hanti hsm htm h1
    have htu : P.eval u₀ < P.eval t := hanti htm hum h2
    rcases lt_trichotomy (P.eval t) 0 with h | h | h
    · right; left; rw [← hub, sign_neg h, sign_neg (htu.trans h)]
    · right; right; right
      refine ⟨by rw [h, sign_zero], ?_, ?_⟩
      · rw [← hsa, sign_pos (h ▸ hst)]
      · rw [← hub, sign_neg (h ▸ htu)]
    · left; rw [← hsa, sign_pos h, sign_pos (h.trans hst)]

lemma realize {J : Set ℝ} (hJ : ∀ s ∈ J, ∀ u ∈ J, ∀ t, s ≤ t → t ≤ u → t ∈ J)
    {P : ℝ[X]} {a b σ : SignType} (ha : LeftEnd J P a) (hb : RightEnd J P b)
    (h : σ = a ∨ σ = b ∨ (σ = 0 ∧ a = -1 ∧ b = 1) ∨ (σ = 0 ∧ a = 1 ∧ b = -1)) :
    ∃ t ∈ J, SignType.sign (P.eval t) = σ := by
  obtain ⟨s₀, hs₀, hs⟩ := ha
  obtain ⟨u₀, hu₀, hu⟩ := hb
  have hsa := hs s₀ hs₀ le_rfl
  have hub := hu u₀ hu₀ le_rfl
  rcases h with rfl | rfl | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨s₀, hs₀, hsa⟩
  · exact ⟨u₀, hu₀, hub⟩
  · have hle : s₀ ≤ u₀ := by
      by_contra hc
      push Not at hc
      have := hs u₀ hu₀ hc.le
      rw [hub] at this
      exact absurd this (by decide)
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hle P.continuous.continuousOn
      (show (0 : ℝ) ∈ Icc (P.eval s₀) (P.eval u₀) from
        ⟨(sign_eq_neg_one_iff.mp hsa).le, (sign_eq_one_iff.mp hub).le⟩)
    exact ⟨t, hJ s₀ hs₀ u₀ hu₀ t ht.1 ht.2, by simp only at ht0; rw [ht0, sign_zero]⟩
  · have hle : s₀ ≤ u₀ := by
      by_contra hc
      push Not at hc
      have := hs u₀ hu₀ hc.le
      rw [hub] at this
      exact absurd this (by decide)
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hle P.continuous.continuousOn
      (show (0 : ℝ) ∈ Icc (P.eval u₀) (P.eval s₀) from
        ⟨(sign_eq_neg_one_iff.mp hub).le, (sign_eq_one_iff.mp hsa).le⟩)
    exact ⟨t, hJ s₀ hs₀ u₀ hu₀ t ht.1 ht.2, by simp only at ht0; rw [ht0, sign_zero]⟩

structure Good {ι κ : Type} (G₁ G₂ : ι → ℝ[X]) (P₁ P₂ : ℝ[X]) (H₁ H₂ : ι ⊕ κ → ℝ[X])
    (d : ι → ι) (j₀ : ι) (r : ι → ι ⊕ κ) : Prop where
  hG₁ : ∀ i, H₁ (Sum.inl i) = G₁ i
  hG₂ : ∀ i, H₂ (Sum.inl i) = G₂ i
  hd₁ : ∀ i, G₁ (d i) = derivative (G₁ i)
  hd₂ : ∀ i, G₂ (d i) = derivative (G₂ i)
  hP₁ : G₁ j₀ = derivative P₁
  hP₂ : G₂ j₀ = derivative P₂
  hz : ∀ i, G₁ i = 0 ↔ G₂ i = 0
  hdeg : ∀ i, (G₁ i).natDegree = (G₂ i).natDegree
  hlc : ∀ i, SignType.sign (G₁ i).leadingCoeff = SignType.sign (G₂ i).leadingCoeff
  hPdeg : P₁.natDegree = P₂.natDegree
  hPlc : SignType.sign P₁.leadingCoeff = SignType.sign P₂.leadingCoeff
  hr₁ : ∀ q t, G₁ q ≠ 0 → (G₁ q).eval t = 0 →
    SignType.sign (P₁.eval t) = SignType.sign ((H₁ (r q)).eval t)
  hr₂ : ∀ q t, G₂ q ≠ 0 → (G₂ q).eval t = 0 →
    SignType.sign (P₂.eval t) = SignType.sign ((H₂ (r q)).eval t)
  hreal : ∀ t₁, ∃ t₂, ∀ h, SignType.sign ((H₁ h).eval t₁) = SignType.sign ((H₂ h).eval t₂)

lemma Good.signs_at {ι κ : Type} {G₁ G₂ : ι → ℝ[X]} {P₁ P₂ : ℝ[X]} {H₁ H₂ : ι ⊕ κ → ℝ[X]}
    {d : ι → ι} {j₀ : ι} {r : ι → ι ⊕ κ}
    (hg : Good G₁ G₂ P₁ P₂ H₁ H₂ d j₀ r) (c₁ : ℝ) :
    ∃ c₂, (∀ i, SignType.sign ((G₁ i).eval c₁) = SignType.sign ((G₂ i).eval c₂)) ∧
      ((∃ q, G₁ q ≠ 0 ∧ (G₁ q).eval c₁ = 0) →
        SignType.sign (P₁.eval c₁) = SignType.sign (P₂.eval c₂)) := by
  obtain ⟨c₂, hc⟩ := hg.hreal c₁
  have hG : ∀ i, SignType.sign ((G₁ i).eval c₁) = SignType.sign ((G₂ i).eval c₂) := fun i => by
    rw [← hg.hG₁, ← hg.hG₂]; exact hc (Sum.inl i)
  refine ⟨c₂, hG, fun ⟨q, hq, hq0⟩ => ?_⟩
  have hq2 : (G₂ q).eval c₂ = 0 := sign_eq_zero_iff.mp (by rw [← hG q, hq0, sign_zero])
  rw [hg.hr₁ q c₁ hq hq0, hg.hr₂ q c₂ ((hg.hz q).not.mp hq) hq2, hc]

lemma Good.left_end {ι κ : Type} [Finite ι] {G₁ G₂ : ι → ℝ[X]} {P₁ P₂ : ℝ[X]}
    {H₁ H₂ : ι ⊕ κ → ℝ[X]} {d : ι → ι} {j₀ : ι} {r : ι → ι ⊕ κ}
    (hg : Good G₁ G₂ P₁ P₂ H₁ H₂ d j₀ r) {t₁ : ℝ}
    (hB : ∀ q, G₁ q ≠ 0 → (G₁ q).eval t₁ ≠ 0) :
    ∃ a, LeftEnd (Cell G₁ (fun i => SignType.sign ((G₁ i).eval t₁))) P₁ a ∧
      LeftEnd (Cell G₂ (fun i => SignType.sign ((G₁ i).eval t₁))) P₂ a := by
  set τ := fun i => SignType.sign ((G₁ i).eval t₁)
  have conv₁ := cell_conn G₁ d hg.hd₁ τ
  have conv₂ := cell_conn G₂ d hg.hd₂ τ
  have ht₁ : t₁ ∈ Cell G₁ τ := fun i => rfl
  by_cases hbdd : BddBelow (Cell G₁ τ)
  · set α := sInf (Cell G₁ τ)
    have hne : (Cell G₁ τ).Nonempty := ⟨t₁, ht₁⟩
    have hαle : ∀ s ∈ Cell G₁ τ, α ≤ s := fun s hs => csInf_le hbdd hs
    have hIoc : ∀ t, α < t → t ≤ t₁ → t ∈ Cell G₁ τ := by
      intro t hαt' htt
      obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt hne hαt'
      exact conv₁ s hs t₁ ht₁ t hst.le htt
    have hαJ : α ∉ Cell G₁ τ := by
      intro hα
      have hev : ∀ᶠ t in 𝓝 α, t ∈ Cell G₁ τ := by
        refine eventually_all.mpr fun i => ?_
        by_cases hG : G₁ i = 0
        · exact Eventually.of_forall fun t => by simp [τ, hG]
        · have hne0 : (G₁ i).eval α ≠ 0 := by
            intro h0
            have := hα i
            rw [h0, sign_zero] at this
            exact hB i hG (sign_eq_zero_iff.mp this.symm)
          have := ev_nhds_sign hne0
          rw [hα i] at this
          exact this
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
      have hm : α - ε / 2 ∈ Cell G₁ τ := hball (by
        rw [Real.dist_eq, show α - ε / 2 - α = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
        linarith)
      have := hαle _ hm
      linarith
    have hαlt : α < t₁ := lt_of_le_of_ne (hαle _ ht₁) (fun h => hαJ (h ▸ ht₁))
    have hright : ∀ᶠ t in 𝓝[>] α, t ∈ Cell G₁ τ := by
      filter_upwards [Ioo_mem_nhdsGT hαlt] with t ht using hIoc t ht.1 ht.2.le
    obtain ⟨q, hq, hq0⟩ : ∃ q, G₁ q ≠ 0 ∧ (G₁ q).eval α = 0 := by
      by_contra hcon
      push Not at hcon
      apply hαJ
      intro i
      by_cases hG : G₁ i = 0
      · simp [τ, hG]
      · have h1 := (ev_nhds_sign (hcon i hG)).filter_mono (nhdsWithin_le_nhds (s := Ioi α))
        obtain ⟨t, h2, h3⟩ := (h1.and hright).exists
        rw [← h2, h3 i]
    obtain ⟨α₂, hGα, hPα⟩ := hg.signs_at α
    have hPα := hPα ⟨q, hq, hq0⟩
    have hrs := rs_transfer G₁ G₂ d hg.hd₁ hg.hd₂ (fun i => (hg.hz i).mp) hGα
    have hright₂ : ∀ᶠ t in 𝓝[>] α₂, t ∈ Cell G₂ τ := by
      refine eventually_all.mpr fun i => ?_
      obtain ⟨s, hs₁, hs₂⟩ := hrs i
      have : s = τ i := by
        obtain ⟨t, h1, h2⟩ := (hs₁.and hright).exists
        rw [← h1, h2 i]
      rw [← this]
      exact hs₂
    have hα₂J : α₂ ∉ Cell G₂ τ := fun h => hαJ (fun i => by rw [hGα i]; exact h i)
    obtain ⟨a, ha₁, ha₂⟩ : ∃ a, (∀ᶠ t in 𝓝[>] α, SignType.sign (P₁.eval t) = a) ∧
        (∀ᶠ t in 𝓝[>] α₂, SignType.sign (P₂.eval t) = a) := by
      by_cases h0 : P₁.eval α = 0
      · have h0' : P₂.eval α₂ = 0 := sign_eq_zero_iff.mp (by rw [← hPα, h0, sign_zero])
        obtain ⟨s, hs₁, hs₂⟩ := hrs j₀
        exact ⟨s, rs_deriv h0 (by rw [← hg.hP₁]; exact hs₁),
          rs_deriv h0' (by rw [← hg.hP₂]; exact hs₂)⟩
      · have h0' : P₂.eval α₂ ≠ 0 := fun h => h0 (sign_eq_zero_iff.mp (by rw [hPα, h, sign_zero]))
        refine ⟨_, (ev_nhds_sign h0).filter_mono nhdsWithin_le_nhds, ?_⟩
        rw [hPα]
        exact (ev_nhds_sign h0').filter_mono nhdsWithin_le_nhds
    refine ⟨a, ?_, ?_⟩
    · obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ha₁.and hright)
      have hu' : α < u := hu
      have hm : α < min u t₁ := lt_min hu' hαlt
      refine ⟨(α + min u t₁) / 2, (hsub ⟨by linarith, by linarith [min_le_left u t₁]⟩).2,
        fun s hs hss => ?_⟩
      have hαs : α < s := lt_of_le_of_ne (hαle s hs) (fun h => hαJ (h ▸ hs))
      exact (hsub ⟨hαs, by linarith [min_le_left u t₁]⟩).1
    · obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ha₂.and hright₂)
      have hu' : α₂ < u := hu
      have hs₀ : (α₂ + u) / 2 ∈ Cell G₂ τ := (hsub ⟨by linarith, by linarith⟩).2
      refine ⟨(α₂ + u) / 2, hs₀, fun s hs hss => ?_⟩
      have hαs : α₂ < s := by
        by_contra hcon
        push Not at hcon
        exact hα₂J (conv₂ s hs _ hs₀ α₂ hcon (by linarith))
      exact (hsub ⟨hαs, by linarith⟩).1
  · have hall : ∀ t ≤ t₁, t ∈ Cell G₁ τ := by
      intro t ht
      rw [not_bddBelow_iff] at hbdd
      obtain ⟨s, hs, hst⟩ := hbdd t
      exact conv₁ s hs t₁ ht₁ t hst.le ht
    have hbot₁ : ∀ᶠ t in atBot, t ∈ Cell G₁ τ := eventually_atBot.mpr ⟨t₁, hall⟩
    have hbot₂ : ∀ᶠ t in atBot, t ∈ Cell G₂ τ := by
      refine eventually_all.mpr fun i => ?_
      obtain ⟨s, hs₁, hs₂⟩ := atBot_transfer (hg.hdeg i) (hg.hlc i)
      have : s = τ i := by
        obtain ⟨t, h1, h2⟩ := (hs₁.and hbot₁).exists
        rw [← h1, h2 i]
      rw [← this]
      exact hs₂
    obtain ⟨a, ha₁, ha₂⟩ := atBot_transfer hg.hPdeg hg.hPlc
    refine ⟨a, ?_, ?_⟩
    · obtain ⟨T, hT⟩ := eventually_atBot.mp (ha₁.and hbot₁)
      exact ⟨min T t₁, hall _ (min_le_right _ _),
        fun s hs hss => (hT s (hss.trans (min_le_left _ _))).1⟩
    · obtain ⟨T, hT⟩ := eventually_atBot.mp (ha₂.and hbot₂)
      exact ⟨T, (hT T le_rfl).2, fun s hs hss => (hT s hss).1⟩

lemma Good.right_end {ι κ : Type} [Finite ι] {G₁ G₂ : ι → ℝ[X]} {P₁ P₂ : ℝ[X]}
    {H₁ H₂ : ι ⊕ κ → ℝ[X]} {d : ι → ι} {j₀ : ι} {r : ι → ι ⊕ κ}
    (hg : Good G₁ G₂ P₁ P₂ H₁ H₂ d j₀ r) {t₁ : ℝ}
    (hB : ∀ q, G₁ q ≠ 0 → (G₁ q).eval t₁ ≠ 0) :
    ∃ b, RightEnd (Cell G₁ (fun i => SignType.sign ((G₁ i).eval t₁))) P₁ b ∧
      RightEnd (Cell G₂ (fun i => SignType.sign ((G₁ i).eval t₁))) P₂ b := by
  set τ := fun i => SignType.sign ((G₁ i).eval t₁)
  have conv₁ := cell_conn G₁ d hg.hd₁ τ
  have conv₂ := cell_conn G₂ d hg.hd₂ τ
  have ht₁ : t₁ ∈ Cell G₁ τ := fun i => rfl
  by_cases hbdd : BddAbove (Cell G₁ τ)
  · set β := sSup (Cell G₁ τ)
    have hne : (Cell G₁ τ).Nonempty := ⟨t₁, ht₁⟩
    have hβle : ∀ s ∈ Cell G₁ τ, s ≤ β := fun s hs => le_csSup hbdd hs
    have hIco : ∀ t, t < β → t₁ ≤ t → t ∈ Cell G₁ τ := by
      intro t htβ htt
      obtain ⟨s, hs, hst⟩ := exists_lt_of_lt_csSup hne htβ
      exact conv₁ t₁ ht₁ s hs t htt hst.le
    have hβJ : β ∉ Cell G₁ τ := by
      intro hβ
      have hev : ∀ᶠ t in 𝓝 β, t ∈ Cell G₁ τ := by
        refine eventually_all.mpr fun i => ?_
        by_cases hG : G₁ i = 0
        · exact Eventually.of_forall fun t => by simp [τ, hG]
        · have hne0 : (G₁ i).eval β ≠ 0 := by
            intro h0
            have := hβ i
            rw [h0, sign_zero] at this
            exact hB i hG (sign_eq_zero_iff.mp this.symm)
          have := ev_nhds_sign hne0
          rw [hβ i] at this
          exact this
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
      have hm : β + ε / 2 ∈ Cell G₁ τ := hball (by
        rw [Real.dist_eq, show β + ε / 2 - β = ε / 2 by ring, abs_of_pos (by linarith)]
        linarith)
      have := hβle _ hm
      linarith
    have hβlt : t₁ < β := lt_of_le_of_ne (hβle _ ht₁) (fun h => hβJ (h ▸ ht₁))
    have hleft : ∀ᶠ t in 𝓝[<] β, t ∈ Cell G₁ τ := by
      filter_upwards [Ioo_mem_nhdsLT hβlt] with t ht using hIco t ht.2 ht.1.le
    obtain ⟨q, hq, hq0⟩ : ∃ q, G₁ q ≠ 0 ∧ (G₁ q).eval β = 0 := by
      by_contra hcon
      push Not at hcon
      apply hβJ
      intro i
      by_cases hG : G₁ i = 0
      · simp [τ, hG]
      · have h1 := (ev_nhds_sign (hcon i hG)).filter_mono (nhdsWithin_le_nhds (s := Iio β))
        obtain ⟨t, h2, h3⟩ := (h1.and hleft).exists
        rw [← h2, h3 i]
    obtain ⟨β₂, hGβ, hPβ⟩ := hg.signs_at β
    have hPβ := hPβ ⟨q, hq, hq0⟩
    have hls := ls_transfer G₁ G₂ d hg.hd₁ hg.hd₂ (fun i => (hg.hz i).mp) hGβ
    have hleft₂ : ∀ᶠ t in 𝓝[<] β₂, t ∈ Cell G₂ τ := by
      refine eventually_all.mpr fun i => ?_
      obtain ⟨s, hs₁, hs₂⟩ := hls i
      have : s = τ i := by
        obtain ⟨t, h1, h2⟩ := (hs₁.and hleft).exists
        rw [← h1, h2 i]
      rw [← this]
      exact hs₂
    have hβ₂J : β₂ ∉ Cell G₂ τ := fun h => hβJ (fun i => by rw [hGβ i]; exact h i)
    obtain ⟨b, hb₁, hb₂⟩ : ∃ b, (∀ᶠ t in 𝓝[<] β, SignType.sign (P₁.eval t) = b) ∧
        (∀ᶠ t in 𝓝[<] β₂, SignType.sign (P₂.eval t) = b) := by
      by_cases h0 : P₁.eval β = 0
      · have h0' : P₂.eval β₂ = 0 := sign_eq_zero_iff.mp (by rw [← hPβ, h0, sign_zero])
        obtain ⟨s, hs₁, hs₂⟩ := hls j₀
        exact ⟨-s, ls_deriv h0 (by rw [← hg.hP₁]; exact hs₁),
          ls_deriv h0' (by rw [← hg.hP₂]; exact hs₂)⟩
      · have h0' : P₂.eval β₂ ≠ 0 := fun h => h0 (sign_eq_zero_iff.mp (by rw [hPβ, h, sign_zero]))
        refine ⟨_, (ev_nhds_sign h0).filter_mono nhdsWithin_le_nhds, ?_⟩
        rw [hPβ]
        exact (ev_nhds_sign h0').filter_mono nhdsWithin_le_nhds
    refine ⟨b, ?_, ?_⟩
    · obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hb₁.and hleft)
      have hl' : l < β := hl
      have hm : max l t₁ < β := max_lt hl' hβlt
      refine ⟨(β + max l t₁) / 2, (hsub ⟨by linarith [le_max_left l t₁], by linarith⟩).2,
        fun s hs hss => ?_⟩
      have hsβ : s < β := lt_of_le_of_ne (hβle s hs) (fun h => hβJ (h ▸ hs))
      exact (hsub ⟨by linarith [le_max_left l t₁], hsβ⟩).1
    · obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hb₂.and hleft₂)
      have hl' : l < β₂ := hl
      have hs₀ : (β₂ + l) / 2 ∈ Cell G₂ τ := (hsub ⟨by linarith, by linarith⟩).2
      refine ⟨(β₂ + l) / 2, hs₀, fun s hs hss => ?_⟩
      have hsβ : s < β₂ := by
        by_contra hcon
        push Not at hcon
        exact hβ₂J (conv₂ _ hs₀ s hs β₂ (by linarith) hcon)
      exact (hsub ⟨by linarith, hsβ⟩).1
  · have hall : ∀ t ≥ t₁, t ∈ Cell G₁ τ := by
      intro t ht
      rw [not_bddAbove_iff] at hbdd
      obtain ⟨s, hs, hst⟩ := hbdd t
      exact conv₁ t₁ ht₁ s hs t ht hst.le
    have htop₁ : ∀ᶠ t in atTop, t ∈ Cell G₁ τ := eventually_atTop.mpr ⟨t₁, hall⟩
    have htop₂ : ∀ᶠ t in atTop, t ∈ Cell G₂ τ := by
      refine eventually_all.mpr fun i => ?_
      obtain ⟨s, hs₁, hs₂⟩ := atTop_transfer (hg.hlc i)
      have : s = τ i := by
        obtain ⟨t, h1, h2⟩ := (hs₁.and htop₁).exists
        rw [← h1, h2 i]
      rw [← this]
      exact hs₂
    obtain ⟨b, hb₁, hb₂⟩ := atTop_transfer hg.hPlc
    refine ⟨b, ?_, ?_⟩
    · obtain ⟨T, hT⟩ := eventually_atTop.mp (hb₁.and htop₁)
      exact ⟨max T t₁, hall _ (le_max_right _ _),
        fun s hs hss => (hT s ((le_max_left _ _).trans hss)).1⟩
    · obtain ⟨T, hT⟩ := eventually_atTop.mp (hb₂.and htop₂)
      exact ⟨T, (hT T le_rfl).2, fun s hs hss => (hT s hss).1⟩

lemma Good.transfer {ι κ : Type} [Finite ι] {G₁ G₂ : ι → ℝ[X]} {P₁ P₂ : ℝ[X]}
    {H₁ H₂ : ι ⊕ κ → ℝ[X]} {d : ι → ι} {j₀ : ι} {r : ι → ι ⊕ κ}
    (hg : Good G₁ G₂ P₁ P₂ H₁ H₂ d j₀ r) (t₁ : ℝ) :
    ∃ t₂, (∀ i, SignType.sign ((G₂ i).eval t₂) = SignType.sign ((G₁ i).eval t₁)) ∧
      SignType.sign (P₂.eval t₂) = SignType.sign (P₁.eval t₁) := by
  by_cases hA : ∃ q, G₁ q ≠ 0 ∧ (G₁ q).eval t₁ = 0
  · obtain ⟨t₂, hG, hP⟩ := hg.signs_at t₁
    exact ⟨t₂, fun i => (hG i).symm, (hP hA).symm⟩
  · push Not at hA
    set τ := fun i => SignType.sign ((G₁ i).eval t₁)
    obtain ⟨a, ha₁, ha₂⟩ := hg.left_end hA
    obtain ⟨b, hb₁, hb₂⟩ := hg.right_end hA
    have hP' : ∀ t ∈ Cell G₁ τ, SignType.sign (P₁.derivative.eval t) = τ j₀ :=
      fun t ht => by rw [← hg.hP₁]; exact ht j₀
    have key := mono_analysis (cell_conn G₁ d hg.hd₁ τ) hP' ha₁ hb₁
      (show t₁ ∈ Cell G₁ τ from fun i => rfl)
    obtain ⟨t₂, ht₂, hs⟩ := realize (cell_conn G₂ d hg.hd₂ τ) ha₂ hb₂ key
    exact ⟨t₂, ht₂, hs⟩

lemma coeff_data {Q₁ Q₂ : ℝ[X]}
    (h : ∀ j, SignType.sign (Q₁.coeff j) = SignType.sign (Q₂.coeff j)) :
    (Q₁ = 0 ↔ Q₂ = 0) ∧ Q₁.natDegree = Q₂.natDegree ∧
      SignType.sign Q₁.leadingCoeff = SignType.sign Q₂.leadingCoeff := by
  have hz : ∀ j, Q₁.coeff j = 0 ↔ Q₂.coeff j = 0 := fun j => by
    rw [← sign_eq_zero_iff, h j, sign_eq_zero_iff]
  have hdeg : Q₁.natDegree = Q₂.natDegree := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hz]
      exact coeff_eq_zero_of_natDegree_lt hN
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [← hz]
      exact coeff_eq_zero_of_natDegree_lt hN
  refine ⟨⟨fun h0 => ?_, fun h0 => ?_⟩, hdeg, ?_⟩
  · ext j; rw [coeff_zero, ← hz, h0, coeff_zero]
  · ext j; rw [coeff_zero, hz, h0, coeff_zero]
  · rw [leadingCoeff, leadingCoeff, hdeg, h]

noncomputable def truncP {R : Type} [Semiring R] (Q : R[X]) (k : ℕ) : R[X] :=
  ∑ j ∈ Finset.range (k + 1), monomial j (Q.coeff j)

lemma coeff_truncP {R : Type} [Semiring R] (Q : R[X]) (k j : ℕ) :
    (truncP Q k).coeff j = if j ≤ k then Q.coeff j else 0 := by
  simp only [truncP, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp

noncomputable def remP {R : Type} [CommRing R] (P Q : R[X]) (k : ℕ) : R[X] :=
  C (Q.coeff k ^ 2) * P - C (Q.coeff k * P.leadingCoeff) * (X ^ (P.natDegree - k) * truncP Q k)

lemma natDegree_remP {R : Type} [CommRing R] (P Q : R[X]) (k : ℕ) (hk : k ≤ P.natDegree)
    (hP : P.natDegree ≠ 0) : (remP P Q k).natDegree < P.natDegree := by
  have : (remP P Q k).natDegree ≤ P.natDegree - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    simp only [remP, coeff_sub, coeff_C_mul, coeff_X_pow_mul', coeff_truncP]
    by_cases hNd : N = P.natDegree
    · rw [if_pos (by omega), if_pos (by omega), show N - (P.natDegree - k) = k by omega, hNd]
      rw [leadingCoeff]
      ring
    · rw [coeff_eq_zero_of_natDegree_lt (p := P) (show P.natDegree < N by omega), if_pos (by omega),
        if_neg (by omega)]
      ring
  omega

lemma map_truncP {R : Type} [CommRing R] (φ : R →+* ℝ) (Q : R[X]) :
    (truncP Q (Q.map φ).natDegree).map φ = Q.map φ := by
  ext j
  rw [coeff_map, coeff_truncP]
  split_ifs with h
  · rw [coeff_map]
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

lemma sign_remP {R : Type} [CommRing R] (φ : R →+* ℝ) (P Q : R[X]) (hQ : Q.map φ ≠ 0) (t : ℝ)
    (ht : (Q.map φ).eval t = 0) :
    SignType.sign ((P.map φ).eval t) =
      SignType.sign (((remP P Q (Q.map φ).natDegree).map φ).eval t) := by
  have hc : φ (Q.coeff (Q.map φ).natDegree) ≠ 0 := by
    rw [← coeff_map]
    exact leadingCoeff_ne_zero.mpr hQ
  have hmt := map_truncP φ Q
  simp only [remP, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, hmt, eval_sub, eval_mul, eval_C, eval_pow, eval_X, ht, mul_zero, sub_zero,
    map_pow]
  rw [sign_mul, sign_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hc))), one_mul]

noncomputable def spec {K : Type} [CommRing K] {V : Type} (f : K →+* ℝ) (y : V → ℝ) :
    MvPolynomial V K →+* ℝ := MvPolynomial.eval₂Hom f y

lemma spec_apply {K : Type} [CommRing K] {V : Type} (f : K →+* ℝ) (y : V → ℝ)
    (p : MvPolynomial V K) : spec f y p = MvPolynomial.eval₂ f y p := rfl

def RealSet {K : Type} [CommRing K] {V : Type} (f : K →+* ℝ)
    {ι : Type} (F : ι → Polynomial (MvPolynomial V K)) (σ : ι → SignType) :
    Set (V → ℝ) :=
  {y | ∃ t : ℝ, ∀ i, SignType.sign (((F i).map (spec f y)).eval t) = σ i}

lemma map_coeff_signs {K : Type} [CommRing K] {V : Type} (f : K →+* ℝ)
    {Q : Polynomial (MvPolynomial V K)} {D : ℕ} (hQ : Q.natDegree ≤ D)
    {y₁ y₂ : V → ℝ}
    (h : ∀ j : Fin (D + 1), SignType.sign (spec f y₁ (Q.coeff j)) =
      SignType.sign (spec f y₂ (Q.coeff j))) (j : ℕ) :
    SignType.sign ((Q.map (spec f y₁)).coeff j) = SignType.sign ((Q.map (spec f y₂)).coeff j) := by
  rw [coeff_map, coeff_map]
  by_cases hj : j ≤ D
  · exact h ⟨j, by omega⟩
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), (spec f y₁).map_zero, (spec f y₂).map_zero]

noncomputable def Gfam {K : Type} [CommRing K] {V ι : Type} [DecidableEq ι]
    (F : ι → Polynomial (MvPolynomial V K)) (i₀ : ι) : ι → Polynomial (MvPolynomial V K) :=
  fun i => if i = i₀ then 0 else F i

def dG {ι : Type} [DecidableEq ι] (dF : ι → ι) (i₀ : ι) : ι → ι :=
  fun i => if i = i₀ then i₀ else dF i

def dR (M : ℕ) (j : Fin (M + 2)) : Fin (M + 2) := ⟨min (j.val + 1) (M + 1), by omega⟩

noncomputable def Hfam {K : Type} [CommRing K] {V ι : Type} [DecidableEq ι]
    (F : ι → Polynomial (MvPolynomial V K)) (i₀ : ι) (M : ℕ) :
    ι ⊕ (ι × Fin (M + 1) × Fin (M + 2)) → Polynomial (MvPolynomial V K) :=
  Sum.elim (Gfam F i₀) (fun x => derivative^[x.2.2.val] (remP (F i₀) (Gfam F i₀ x.1) x.2.1.val))

def dH {ι : Type} [DecidableEq ι] (dF : ι → ι) (i₀ : ι) (M : ℕ) :
    ι ⊕ (ι × Fin (M + 1) × Fin (M + 2)) → ι ⊕ (ι × Fin (M + 1) × Fin (M + 2)) :=
  Sum.elim (fun i => Sum.inl (dG dF i₀ i)) (fun x => Sum.inr (x.1, x.2.1, dR M x.2.2))

lemma dF_ne {K : Type} [CommRing K] {V ι : Type}
    {F : ι → Polynomial (MvPolynomial V K)} {dF : ι → ι} {M : ℕ} {i₀ : ι}
    (hdF : ∀ i, F (dF i) = derivative (F i)) (hM : ∀ i, (F i).natDegree ≤ M)
    (hi₀ : (F i₀).natDegree = M) (hM0 : M ≠ 0) (i : ι) : dF i ≠ i₀ := by
  intro h
  have h1 := natDegree_derivative_le (F i)
  rw [← hdF i, h, hi₀] at h1
  have := hM i
  omega

lemma Gfam_closed {K : Type} [CommRing K] {V ι : Type} [DecidableEq ι]
    {F : ι → Polynomial (MvPolynomial V K)} {dF : ι → ι} {M : ℕ} {i₀ : ι}
    (hdF : ∀ i, F (dF i) = derivative (F i)) (hM : ∀ i, (F i).natDegree ≤ M)
    (hi₀ : (F i₀).natDegree = M) (hM0 : M ≠ 0) (i : ι) :
    Gfam F i₀ (dG dF i₀ i) = derivative (Gfam F i₀ i) := by
  unfold Gfam dG
  by_cases hi : i = i₀
  · simp [hi]
  · rw [if_neg hi, if_neg hi, if_neg (dF_ne hdF hM hi₀ hM0 i), hdF]

lemma Hfam_closed {K : Type} [CommRing K] {V ι : Type} [DecidableEq ι]
    {F : ι → Polynomial (MvPolynomial V K)} {dF : ι → ι} {M : ℕ} {i₀ : ι}
    (hdF : ∀ i, F (dF i) = derivative (F i)) (hM : ∀ i, (F i).natDegree ≤ M)
    (hi₀ : (F i₀).natDegree = M) (hM0 : M ≠ 0) (h : ι ⊕ (ι × Fin (M + 1) × Fin (M + 2))) :
    Hfam F i₀ M (dH dF i₀ M h) = derivative (Hfam F i₀ M h) := by
  rcases h with i | ⟨q, k, j⟩
  · exact Gfam_closed hdF hM hi₀ hM0 i
  · simp only [Hfam, dH, Sum.elim_inr, dR]
    have hR : (remP (F i₀) (Gfam F i₀ q) k.val).natDegree < M + 1 := by
      have := natDegree_remP (F i₀) (Gfam F i₀ q) k.val (by rw [hi₀]; omega) (by rw [hi₀]; exact hM0)
      omega
    by_cases hj : j.val + 1 ≤ M + 1
    · rw [min_eq_left hj, Function.iterate_succ_apply']
    · have hj' : j.val = M + 1 := by omega
      rw [min_eq_right (by omega), hj', iterate_derivative_eq_zero hR, derivative_zero]

lemma Hfam_deg {K : Type} [CommRing K] {V ι : Type} [DecidableEq ι]
    {F : ι → Polynomial (MvPolynomial V K)} {M : ℕ} {i₀ : ι}
    (hM : ∀ i, (F i).natDegree ≤ M) (hi₀ : (F i₀).natDegree = M) (hM0 : M ≠ 0)
    (h : ι ⊕ (ι × Fin (M + 1) × Fin (M + 2))) :
    (Hfam F i₀ M h).natDegree ≤ M ∧ (h.isRight → (Hfam F i₀ M h).natDegree < M) := by
  rcases h with i | ⟨q, k, j⟩
  · refine ⟨?_, by simp⟩
    simp only [Hfam, Sum.elim_inl, Gfam]
    split_ifs
    · simp
    · exact hM i
  · simp only [Hfam, Sum.elim_inr]
    have h1 := natDegree_iterate_derivative (remP (F i₀) (Gfam F i₀ q) k.val) j.val
    have h2 := natDegree_remP (F i₀) (Gfam F i₀ q) k.val (by rw [hi₀]; omega) (by rw [hi₀]; exact hM0)
    rw [hi₀] at h2
    constructor
    · omega
    · intro _; omega

lemma count_le_card {K : Type} [CommRing K] {V ι : Type} [Fintype ι]
    (F : ι → Polynomial (MvPolynomial V K)) (M : ℕ) :
    (∑ i, if (F i).natDegree = M then 1 else 0) ≤ Fintype.card ι := by
  calc (∑ i, if (F i).natDegree = M then 1 else 0) ≤ ∑ _i : ι, 1 :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ = Fintype.card ι := by simp

lemma Hfam_count {K : Type} [CommRing K] {V ι : Type} [Fintype ι] [DecidableEq ι]
    {F : ι → Polynomial (MvPolynomial V K)} {M : ℕ} {i₀ : ι}
    (hM : ∀ i, (F i).natDegree ≤ M) (hi₀ : (F i₀).natDegree = M) (hM0 : M ≠ 0) :
    (∑ h, if (Hfam F i₀ M h).natDegree = M then 1 else 0) + 1 =
      ∑ i, if (F i).natDegree = M then 1 else 0 := by
  rw [Fintype.sum_sum_type]
  have h2 : (∑ x : ι × Fin (M + 1) × Fin (M + 2),
      if (Hfam F i₀ M (Sum.inr x)).natDegree = M then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have hx := (Hfam_deg hM hi₀ hM0 (Sum.inr x)).2 rfl
    rw [if_neg hx.ne]
  rw [h2, add_zero,
    Fintype.sum_eq_add_sum_subtype_ne
      (fun i => if (Hfam F i₀ M (Sum.inl i)).natDegree = M then 1 else 0) i₀,
    Fintype.sum_eq_add_sum_subtype_ne (fun i => if (F i).natDegree = M then 1 else 0) i₀]
  have e1 : (if (Hfam F i₀ M (Sum.inl i₀)).natDegree = M then 1 else 0) = 0 := by
    simp [Hfam, Gfam, Ne.symm hM0]
  have e2 : ∀ i : {i // i ≠ i₀}, (if (Hfam F i₀ M (Sum.inl i.1)).natDegree = M then 1 else 0) =
      (if (F i.1).natDegree = M then 1 else 0) := by
    intro i
    simp [Hfam, Gfam, i.2]
  simp only [e1, e2, if_pos hi₀]
  omega

lemma base_case {K : Type} [CommRing K] {V ι : Type} [Fintype ι]
    (f : K →+* ℝ) (F : ι → Polynomial (MvPolynomial V K)) (hF : ∀ i, (F i).natDegree = 0)
    (σ : ι → SignType) : SAK f (RealSet f F σ) := by
  have : RealSet f F σ =
      {y | (fun i => SignType.sign (MvPolynomial.eval₂ f y ((F i).coeff 0))) ∈ ({σ} : Set _)} := by
    ext y
    simp only [RealSet, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨t, ht⟩
      funext i
      rw [← ht i, eq_C_of_natDegree_eq_zero (hF i)]
      simp [spec_apply]
    · intro h
      refine ⟨0, fun i => ?_⟩
      rw [← h, eq_C_of_natDegree_eq_zero (hF i)]
      simp [spec_apply]
  rw [this]
  exact SAK.of_signs _ _

lemma step {K : Type} [CommRing K] {V ι : Type} [Fintype ι] [DecidableEq ι]
    (f : K →+* ℝ) {F : ι → Polynomial (MvPolynomial V K)} {dF : ι → ι} {M : ℕ} {i₀ : ι}
    (hdF : ∀ i, F (dF i) = derivative (F i)) (hM : ∀ i, (F i).natDegree ≤ M)
    (hi₀ : (F i₀).natDegree = M) (hM0 : M ≠ 0)
    (ih : ∀ σ', SAK f (RealSet f (Hfam F i₀ M) σ')) (σ : ι → SignType) :
    SAK f (RealSet f F σ) := by
  classical
  set G := Gfam F i₀
  set P := F i₀
  set H := Hfam F i₀ M
  have hGdeg : ∀ q, (G q).natDegree ≤ M := fun q => by
    simp only [G, Gfam]; split_ifs
    · simp
    · exact hM q
  let g : (V → ℝ) → Set (ι ⊕ (ι × Fin (M + 1) × Fin (M + 2)) → SignType) ×
      (ι × Fin (M + 1) → SignType) × (Fin (M + 1) → SignType) :=
    fun y => ({τ | y ∈ RealSet f H τ},
      fun x => SignType.sign (MvPolynomial.eval₂ f y ((G x.1).coeff x.2)),
      fun j => SignType.sign (MvPolynomial.eval₂ f y (P.coeff j)))
  refine SAK.of_fibers g ?_ _ ?_
  · rintro ⟨W, v, w⟩
    have hfib : {y | g y = (W, v, w)} =
        ((⋂ τ, (if τ ∈ W then RealSet f H τ else (RealSet f H τ)ᶜ)) ∩
          {y | (fun x : ι × Fin (M + 1) =>
            SignType.sign (MvPolynomial.eval₂ f y ((G x.1).coeff x.2))) ∈ ({v} : Set _)}) ∩
          {y | (fun j : Fin (M + 1) =>
            SignType.sign (MvPolynomial.eval₂ f y (P.coeff j))) ∈ ({w} : Set _)} := by
      ext y
      simp only [g, mem_ofPred_eq, Prod.mk.injEq, mem_inter_iff, mem_iInter, mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨fun τ => ?_, h2⟩, h3⟩
        split_ifs with hτ
        · rw [← h1] at hτ; exact hτ
        · intro hy; rw [← h1] at hτ; exact hτ hy
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨?_, h2, h3⟩
        ext τ
        simp only [mem_ofPred_eq]
        have := h1 τ
        split_ifs at this with hτ
        · exact ⟨fun _ => hτ, fun _ => this⟩
        · exact ⟨fun hy => absurd hy this, fun h => absurd h hτ⟩
    rw [hfib]
    refine ((SAK.iInter fun τ => ?_).inter (SAK.of_signs _ _)).inter (SAK.of_signs _ _)
    split_ifs
    · exact ih τ
    · exact (ih τ).compl
  · intro y₁ y₂ hy hy₁
    obtain ⟨t₁, ht₁⟩ := hy₁
    simp only [g, Prod.mk.injEq] at hy
    obtain ⟨hW, hv, hw⟩ := hy
    have hGc : ∀ q j, SignType.sign (((G q).map (spec f y₁)).coeff j) =
        SignType.sign (((G q).map (spec f y₂)).coeff j) := fun q =>
      map_coeff_signs f (hGdeg q) fun j => by
        simpa [spec_apply] using congrFun hv (q, j)
    have hPc : ∀ j, SignType.sign ((P.map (spec f y₁)).coeff j) =
        SignType.sign ((P.map (spec f y₂)).coeff j) :=
      map_coeff_signs f (hM i₀) fun j => by
        simpa [spec_apply] using congrFun hw j
    have hk : ∀ q, ((G q).map (spec f y₁)).natDegree < M + 1 := fun q =>
      Nat.lt_succ_of_le ((natDegree_map_le).trans (hGdeg q))
    have hgood : Good (fun i => (G i).map (spec f y₁)) (fun i => (G i).map (spec f y₂))
        (P.map (spec f y₁)) (P.map (spec f y₂))
        (fun h => (H h).map (spec f y₁)) (fun h => (H h).map (spec f y₂))
        (dG dF i₀) (dF i₀)
        (fun q => Sum.inr (q, ⟨((G q).map (spec f y₁)).natDegree, hk q⟩, 0)) := by
      refine
        { hG₁ := fun i => rfl
          hG₂ := fun i => rfl
          hd₁ := fun i => by
            rw [derivative_map, ← Gfam_closed hdF hM hi₀ hM0 i]
          hd₂ := fun i => by
            rw [derivative_map, ← Gfam_closed hdF hM hi₀ hM0 i]
          hP₁ := by
            simp only [G, Gfam, if_neg (dF_ne hdF hM hi₀ hM0 i₀)]
            rw [derivative_map, hdF]
          hP₂ := by
            simp only [G, Gfam, if_neg (dF_ne hdF hM hi₀ hM0 i₀)]
            rw [derivative_map, hdF]
          hz := fun i => (coeff_data (hGc i)).1
          hdeg := fun i => (coeff_data (hGc i)).2.1
          hlc := fun i => (coeff_data (hGc i)).2.2
          hPdeg := (coeff_data hPc).2.1
          hPlc := (coeff_data hPc).2.2
          hr₁ := fun q t hq ht => ?_
          hr₂ := fun q t hq ht => ?_
          hreal := fun t => ?_ }
      · show SignType.sign ((P.map (spec f y₁)).eval t) = SignType.sign
          (((remP P (G q) ((G q).map (spec f y₁)).natDegree).map (spec f y₁)).eval t)
        exact sign_remP (spec f y₁) P (G q) hq t ht
      · show SignType.sign ((P.map (spec f y₂)).eval t) = SignType.sign
          (((remP P (G q) ((G q).map (spec f y₁)).natDegree).map (spec f y₂)).eval t)
        rw [(coeff_data (hGc q)).2.1]
        exact sign_remP (spec f y₂) P (G q) hq t ht
      · have hmem : y₁ ∈ RealSet f H (fun h => SignType.sign (((H h).map (spec f y₁)).eval t)) :=
          ⟨t, fun h => rfl⟩
        have hmem' : (fun h => SignType.sign (((H h).map (spec f y₁)).eval t)) ∈
            {τ | y₁ ∈ RealSet f H τ} := hmem
        rw [hW] at hmem'
        obtain ⟨t₂, ht₂⟩ := hmem'
        exact ⟨t₂, fun h => (ht₂ h).symm⟩
    obtain ⟨t₂, hG2, hP2⟩ := hgood.transfer t₁
    refine ⟨t₂, fun i => ?_⟩
    by_cases hi : i = i₀
    · subst hi
      rw [← ht₁]
      exact hP2
    · have h1 := hG2 i
      simp only [G, Gfam, if_neg hi] at h1
      rw [← ht₁ i]
      exact h1

theorem claim {K : Type} [CommRing K] {V : Type} (f : K →+* ℝ) (M : ℕ) :
    ∀ (c : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (F : ι → Polynomial (MvPolynomial V K)) (dF : ι → ι),
    (∀ i, F (dF i) = derivative (F i)) → (∀ i, (F i).natDegree ≤ M) →
    (∑ i, if (F i).natDegree = M then 1 else 0) ≤ c → ∀ σ, SAK f (RealSet f F σ) := by
  induction M using Nat.strong_induction_on with
  | _ M ihM =>
  intro c
  induction c with
  | zero =>
    intro ι _ _ F dF hdF hM hc σ
    rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · exact base_case f F (fun i => Nat.le_zero.mp (hM i)) σ
    · have hlow : ∀ i, (F i).natDegree ≤ M - 1 := by
        intro i
        have h0 := Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hc) i (Finset.mem_univ i)
        have := hM i
        by_cases h : (F i).natDegree = M
        · rw [if_pos h] at h0; exact absurd h0 one_ne_zero
        · omega
      exact ihM (M - 1) (by omega) (Fintype.card ι) ι F dF hdF hlow (count_le_card F _) σ
  | succ c ihc =>
    intro ι _ _ F dF hdF hM hc σ
    rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · exact base_case f F (fun i => Nat.le_zero.mp (hM i)) σ
    by_cases hex : ∃ i₀, (F i₀).natDegree = M
    · obtain ⟨i₀, hi₀⟩ := hex
      refine step f hdF hM hi₀ hMpos.ne' (fun σ' => ?_) σ
      refine ihc _ (Hfam F i₀ M) (dH dF i₀ M) (Hfam_closed hdF hM hi₀ hMpos.ne')
        (fun h => (Hfam_deg hM hi₀ hMpos.ne' h).1) ?_ σ'
      have := Hfam_count hM hi₀ hMpos.ne'
      omega
    · push Not at hex
      have hlow : ∀ i, (F i).natDegree ≤ M - 1 := fun i => by
        have := hM i; have := hex i; omega
      exact ihM (M - 1) (by omega) (Fintype.card ι) ι F dF hdF hlow (count_le_card F _) σ

lemma realset_SAK {K : Type} [CommRing K] {V : Type} (f : K →+* ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → Polynomial (MvPolynomial V K))
    (σ : ι → SignType) : SAK f (RealSet f F σ) := by
  classical
  set D := Finset.univ.sup (fun i => (F i).natDegree)
  have hD : ∀ i, (F i).natDegree ≤ D := fun i =>
    Finset.le_sup (f := fun i => (F i).natDegree) (Finset.mem_univ i)
  let F' : ι × Fin (D + 2) → Polynomial (MvPolynomial V K) := fun x => derivative^[x.2.val] (F x.1)
  let dF' : ι × Fin (D + 2) → ι × Fin (D + 2) := fun x => (x.1, dR D x.2)
  have hdF' : ∀ x, F' (dF' x) = derivative (F' x) := by
    rintro ⟨i, j⟩
    simp only [F', dF', dR]
    by_cases hj : j.val + 1 ≤ D + 1
    · rw [min_eq_left hj, Function.iterate_succ_apply']
    · have hj' : j.val = D + 1 := by omega
      rw [min_eq_right (by omega), hj', iterate_derivative_eq_zero (by have := hD i; omega),
        derivative_zero]
  have hdeg' : ∀ x, (F' x).natDegree ≤ D := fun x =>
    (natDegree_iterate_derivative _ _).trans (by have := hD x.1; omega)
  have hall := fun σ' => claim f D (Fintype.card _) _ F' dF' hdF' hdeg' (count_le_card F' D) σ'
  have key : RealSet f F σ =
      ⋃ σ' : {σ' : ι × Fin (D + 2) → SignType // ∀ i, σ' (i, 0) = σ i}, RealSet f F' σ'.1 := by
    ext y
    simp only [mem_iUnion, RealSet, mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨⟨fun x => SignType.sign (((F' x).map (spec f y)).eval t),
        fun i => by simpa [F'] using ht i⟩, t, fun x => rfl⟩
    · rintro ⟨⟨σ', hσ'⟩, t, ht⟩
      exact ⟨t, fun i => by rw [← hσ' i]; simpa [F'] using ht (i, 0)⟩
  rw [key]
  exact SAK.iUnion fun σ' => hall σ'.1

lemma exists_signs_SAK {K : Type} [CommRing K] {V : Type} (f : K →+* ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : ι → Polynomial (MvPolynomial V K)) (W : Set (ι → SignType)) :
    SAK f {y | ∃ t : ℝ, (fun i => SignType.sign (((F i).map (spec f y)).eval t)) ∈ W} := by
  have key : {y | ∃ t : ℝ, (fun i => SignType.sign (((F i).map (spec f y)).eval t)) ∈ W} =
      ⋃ σ : W, RealSet f F σ.1 := by
    ext y
    simp only [mem_iUnion, RealSet, mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨⟨_, ht⟩, t, fun i => rfl⟩
    · rintro ⟨⟨σ, hσ⟩, t, ht⟩
      refine ⟨t, ?_⟩
      have h1 : (fun i => SignType.sign (((F i).map (spec f y)).eval t)) = σ := funext ht
      rw [h1]
      exact hσ
  rw [key]
  exact SAK.iUnion fun σ => realset_SAK f F σ.1

lemma eval_map_aeval {K : Type} [CommRing K] {V U : Type} (f : K →+* ℝ)
    (g : U → Polynomial (MvPolynomial V K)) (p : MvPolynomial U K)
    (y : V → ℝ) (u : ℝ) :
    ((MvPolynomial.aeval g p).map (spec f y)).eval u =
      MvPolynomial.eval₂ f (fun v => ((g v).map (spec f y)).eval u) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [spec_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [hp]

lemma SAK_rename {K : Type} [CommRing K] (f : K →+* ℝ) {V V' : Type} (k : V' → V)
    {S : Set (V' → ℝ)} (h : SAK f S) :
    SAK f {y : V → ℝ | y ∘ k ∈ S} := by
  obtain ⟨κ, _, p, W, rfl⟩ := h
  refine ⟨κ, inferInstance, fun j => MvPolynomial.rename k (p j), W, ?_⟩
  ext y
  simp only [mem_ofPred_eq, MvPolynomial.eval₂_rename]

lemma proj_option {K : Type} [CommRing K] (f : K →+* ℝ) {V : Type} {S : Set (Option V → ℝ)}
    (h : SAK f S) :
    SAK f {y : V → ℝ | ∃ t : ℝ, (fun o => o.elim t y) ∈ S} := by
  classical
  obtain ⟨κ, _, p, W, rfl⟩ := h
  let g : Option V → Polynomial (MvPolynomial V K) := fun o =>
    o.elim Polynomial.X (fun v => Polynomial.C (MvPolynomial.X v))
  have hg : ∀ (y : V → ℝ) (t : ℝ),
      (fun o => ((g o).map (spec f y)).eval t) = (fun o => o.elim t y) := by
    intro y t
    funext o
    cases o <;> simp [g, spec_apply]
  have key : {y : V → ℝ | ∃ t : ℝ, (fun o => o.elim t y) ∈
      {u | (fun j => SignType.sign (MvPolynomial.eval₂ f u (p j))) ∈ W}} =
      {y | ∃ t : ℝ, (fun j => SignType.sign
        (((MvPolynomial.aeval g (p j)).map (spec f y)).eval t)) ∈ W} := by
    ext y
    simp only [mem_ofPred_eq, eval_map_aeval, hg]
  rw [key]
  exact exists_signs_SAK f _ W

lemma proj_fin {K : Type} [CommRing K] (f : K →+* ℝ) (k : ℕ) :
    ∀ {V : Type} {S : Set (V ⊕ Fin k → ℝ)}, SAK f S →
    SAK f {y : V → ℝ | ∃ z : Fin k → ℝ, Sum.elim y z ∈ S} := by
  induction k with
  | zero =>
    intro V S h
    have key : {y : V → ℝ | ∃ z : Fin 0 → ℝ, Sum.elim y z ∈ S} =
        {y : V → ℝ | y ∘ (Sum.elim id Fin.elim0) ∈ S} := by
      ext y
      simp only [mem_ofPred_eq]
      have he : ∀ z : Fin 0 → ℝ, Sum.elim y z = y ∘ (Sum.elim id Fin.elim0) := by
        intro z
        funext v
        cases v with
        | inl v => rfl
        | inr i => exact i.elim0
      constructor
      · rintro ⟨z, hz⟩
        rw [← he z]
        exact hz
      · intro hy
        exact ⟨Fin.elim0, by rw [he]; exact hy⟩
    rw [key]
    exact SAK_rename f (Sum.elim id Fin.elim0) h
  | succ k ih =>
    intro V S h
    let km : V ⊕ Fin (k + 1) → Option (V ⊕ Fin k) :=
      Sum.elim (fun v => some (Sum.inl v)) (fun i => Fin.cases none (fun j => some (Sum.inr j)) i)
    have hT := proj_option f (SAK_rename f km h)
    have hcomb : ∀ (y : V → ℝ) (z' : Fin k → ℝ) (t : ℝ),
        (fun o => o.elim t (Sum.elim y z')) ∘ km = Sum.elim y (Fin.cons t z') := by
      intro y z' t
      funext v
      cases v with
      | inl v => rfl
      | inr i =>
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [km]
        · simp [km]
    have key : {y : V → ℝ | ∃ z : Fin (k + 1) → ℝ, Sum.elim y z ∈ S} =
        {y | ∃ z' : Fin k → ℝ, Sum.elim y z' ∈
          {w : V ⊕ Fin k → ℝ | ∃ t : ℝ, (fun o => o.elim t w) ∈ {u | u ∘ km ∈ S}}} := by
      ext y
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨z, hz⟩
        refine ⟨Fin.tail z, z 0, ?_⟩
        rw [hcomb, Fin.cons_self_tail]
        exact hz
      · rintro ⟨z', t, hz⟩
        rw [hcomb] at hz
        exact ⟨_, hz⟩
    rw [key]
    exact ih hT

lemma proj {K : Type} [CommRing K] (f : K →+* ℝ) {V U : Type} [Fintype U]
    {S : Set (V ⊕ U → ℝ)} (h : SAK f S) :
    SAK f {y : V → ℝ | ∃ z : U → ℝ, Sum.elim y z ∈ S} := by
  let e := Fintype.equivFin U
  have h' := SAK_rename f (Sum.map id e) h
  have key : {y : V → ℝ | ∃ z : U → ℝ, Sum.elim y z ∈ S} =
      {y | ∃ z' : Fin (Fintype.card U) → ℝ, Sum.elim y z' ∈
        {w : V ⊕ Fin (Fintype.card U) → ℝ | w ∘ Sum.map id e ∈ S}} := by
    ext y
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z ∘ e.symm, ?_⟩
      convert hz using 1
      funext v
      cases v <;> simp
    · rintro ⟨z', hz'⟩
      refine ⟨z' ∘ e, ?_⟩
      convert hz' using 1
      funext v
      cases v <;> simp
  rw [key]
  exact proj_fin f _ h'

end OMA.Per
end

/-! ### Part: Hat -/
section
namespace OMA.Ran

open Filter Topology Set

section hat
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A]

/-- Evaluate a real power series in several variables on tuples from a Banach algebra. -/
noncomputable def hat (A : Type) [NormedRing A] [NormedAlgebra ℝ A]
    (p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) : FormalMultilinearSeries ℝ (ι → A) A :=
  fun n => ∑ i : Fin n → ι, p n (fun j => Pi.single (i j) 1) •
    (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n A).compContinuousLinearMap
      (fun j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => A) (i j))

lemma hat_apply (p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) (n : ℕ) (x : ι → A) :
    hat A p n (fun _ => x) = ∑ i : Fin n → ι, p n (fun j => Pi.single (i j) 1) •
      (List.ofFn fun j => x (i j)).prod := by
  simp [hat, ContinuousMultilinearMap.sum_apply]

lemma norm_hat (p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) (n : ℕ) :
    ‖hat A p n‖ ≤ (Fintype.card ι : ℝ) ^ n * ‖p n‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  have h1 : ∀ i : Fin n → ι, ‖p n (fun j => Pi.single (i j) 1) • (List.ofFn fun j => m j (i j)).prod‖ ≤
      ‖p n‖ * ∏ j, ‖m j‖ := by
    intro i
    have a : ‖p n (fun j => Pi.single (i j) (1:ℝ))‖ ≤ ‖p n‖ := by
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      have : ∏ j : Fin n, ‖(Pi.single (i j) (1:ℝ) : ι → ℝ)‖ ≤ 1 := by
        refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun j _ => ?_
        rw [Pi.norm_single]; simp
      nlinarith [norm_nonneg (p n)]
    have b : ‖(List.ofFn fun j => m j (i j)).prod‖ ≤ ∏ j, ‖m j‖ := by
      have := ContinuousMultilinearMap.le_opNorm (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n A) (fun j => m j (i j))
      rw [ContinuousMultilinearMap.norm_mkPiAlgebraFin, one_mul, ContinuousMultilinearMap.mkPiAlgebraFin_apply] at this
      exact this.trans (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => norm_le_pi_norm (m j) (i j))
    rw [norm_smul]
    exact mul_le_mul a b (norm_nonneg _) (norm_nonneg _)
  have e : hat A p n m = ∑ i : Fin n → ι, p n (fun j => Pi.single (i j) 1) • (List.ofFn fun j => m j (i j)).prod := by
    simp [hat, ContinuousMultilinearMap.sum_apply]
  rw [e]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h1 i).trans ?_)
  simp [mul_assoc]

lemma hat_radius {p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ} (hp : 0 < p.radius) : 0 < (hat A p).radius := by
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp
  have hr0' : 0 < r := by exact_mod_cast hr0
  obtain ⟨C, hC, h⟩ := p.norm_mul_pow_le_of_lt_radius hr
  let s : NNReal := r / (Fintype.card ι + 1)
  have hs : 0 < s := by positivity
  refine lt_of_lt_of_le (by exact_mod_cast hs) ((hat A p).le_radius_of_bound C (r := s) fun n => ?_)
  have e : ((Fintype.card ι : ℝ)) * s ≤ r := by
    simp only [s, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [r.coe_nonneg]
  calc ‖hat A p n‖ * (s:ℝ) ^ n ≤ ((Fintype.card ι : ℝ) ^ n * ‖p n‖) * (s:ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (norm_hat p n) (by positivity)
    _ = ‖p n‖ * ((Fintype.card ι : ℝ) * s) ^ n := by rw [mul_pow]; ring
    _ ≤ ‖p n‖ * (r:ℝ) ^ n := by gcongr
    _ ≤ C := h n

lemma prod_intertwine {T : A} {x y : ι → A} (h : ∀ i, T * x i = y i * T) : ∀ l : List ι,
    T * (l.map x).prod = (l.map y).prod * T := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mul_assoc, h, mul_assoc, ih, mul_assoc]

lemma hat_intertwine (p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) {T : A} {x y : ι → A}
    (h : ∀ i, T * x i = y i * T) (n : ℕ) :
    T * hat A p n (fun _ => x) = hat A p n (fun _ => y) * T := by
  rw [hat_apply, hat_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := prod_intertwine h (List.ofFn i)
  rw [List.map_ofFn, List.map_ofFn] at this
  rw [mul_smul_comm, smul_mul_assoc]; congr 1

lemma hat_scalar (p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) (s : ι → ℝ) (n : ℕ) :
    hat A p n (fun _ => fun i => s i • (1:A)) = p n (fun _ => s) • (1:A) := by
  rw [hat_apply]
  have e : p n (fun _ => s) = ∑ i : Fin n → ι, (∏ j, s (i j)) * p n (fun j => Pi.single (i j) 1) := by
    have : (fun _ : Fin n => s) = fun _ => ∑ i : ι, s i • (Pi.single i (1:ℝ) : ι → ℝ) := by
      funext _ k; simp [Finset.sum_apply, Pi.single_apply]
    rw [this, ContinuousMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
  rw [e, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∀ l : List ι, (l.map fun i => s i • (1:A)).prod = (l.map s).prod • (1:A) := by
    intro l; induction l with
    | nil => simp
    | cons a l ih => simp [ih, smul_smul, mul_comm]
  have h := this (List.ofFn i)
  rw [List.map_ofFn, List.map_ofFn, List.prod_ofFn (f := s ∘ i)] at h
  change _ • (List.ofFn ((fun i => s i • (1:A)) ∘ i)).prod = _
  rw [h, smul_smul, mul_comm]; rfl

/-- Functional calculus near 0 for a function analytic at 0. -/
theorem calculus [CompleteSpace A] {G : (ι → ℝ) → ℝ} (hG : AnalyticAt ℝ G 0) :
    ∃ (r : ℝ) (Ĝ : (ι → A) → A), 0 < r ∧ (∀ x, ‖x‖ < r → AnalyticAt ℝ Ĝ x) ∧
      (∀ x y T, ‖x‖ < r → ‖y‖ < r → (∀ i, T * x i = y i * T) → T * Ĝ x = Ĝ y * T) ∧
      (∀ s : ι → ℝ, ‖s‖ < r → Ĝ (fun i => s i • 1) = G s • 1) := by
  obtain ⟨p, R, hp⟩ := hG
  have hR := (hat A p).hasFPowerSeriesOnBall (hat_radius (A := A) (hp.r_pos.trans_le hp.r_le))
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1
    (lt_min (hat_radius (A := A) (hp.r_pos.trans_le hp.r_le)) hp.r_pos)
  have hr0' : 0 < r := by exact_mod_cast hr0
  have mem : ∀ {E : Type} [NormedAddCommGroup E] (x : E), ‖x‖ < r → ∀ ρ : ENNReal, (r : ENNReal) < ρ → x ∈ Metric.eball (0:E) ρ := by
    intro E _ x hx ρ hρ
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_trans ?_ hρ
    rw [enorm_eq_nnnorm]; exact_mod_cast hx
  have hs : ∀ x : ι → A, ‖x‖ < r → HasSum (fun n => hat A p n (fun _ => x)) ((hat A p).sum x) := by
    intro x hx
    have := hR.hasSum (mem x hx _ (hr.trans_le (min_le_left _ _)))
    simpa using this
  refine ⟨r, (hat A p).sum, by exact_mod_cast hr0', fun x hx => ?_, fun x y T hx hy h => ?_, fun s hs' => ?_⟩
  · exact hR.analyticAt_of_mem (mem x hx _ (hr.trans_le (min_le_left _ _)))
  · refine ((hs x hx).mul_left T).unique ?_
    convert (hs y hy).mul_right T using 2 with n
    exact hat_intertwine p h n
  · have h1 : ‖fun i => s i • (1:A)‖ < r := by
      refine lt_of_le_of_lt ?_ hs'
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
      rw [norm_smul, norm_one, mul_one]; exact norm_le_pi_norm s i
    refine (hs _ h1).unique ?_
    have h2 := (hp.hasSum (mem s hs' _ (hr.trans_le (min_le_right _ _)))).smul_const (1:A)
    rw [zero_add] at h2
    convert h2 using 2 with n
    exact hat_scalar p s n
end hat

end OMA.Ran
end

/-! ### Part: Gdv -/
section
namespace OMA.Ran

open Filter Topology Set

section gdv
variable {J : Type} [Fintype J] {k : ℕ}

/-- Matrix units as operators. -/
noncomputable def mu (i j : Fin (k+2)) : (Fin (k+2) → ℝ) →L[ℝ] (Fin (k+2) → ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k+2) => ℝ) j).smulRight (Pi.single i (1:ℝ))

lemma mu_apply (i j : Fin (k+2)) (y : Fin (k+2) → ℝ) : mu i j y = y j • Pi.single i (1:ℝ) := rfl

noncomputable def shf (k : ℕ) : (Fin (k+2) → ℝ) →L[ℝ] (Fin (k+2) → ℝ) := ∑ j : Fin (k+1), mu j.succ j.castSucc

/-- Scaled companion matrix without its last diagonal entry. -/
noncomputable def cmp (ε : ℝ) (l : Fin (k+1) → ℝ) : (Fin (k+2) → ℝ) →L[ℝ] (Fin (k+2) → ℝ) :=
  ε • shf k - ∑ i : Fin (k+1), (l i * (ε ^ ((i:ℕ)+1) / ε ^ (k+1))) • mu i.castSucc (Fin.last k).castSucc

noncomputable def lst (k : ℕ) : (Fin (k+2) → ℝ) →L[ℝ] (Fin (k+2) → ℝ) := mu (Fin.last _) (Fin.last _)

noncomputable def ell (ε t : ℝ) (l : Fin (k+1) → ℝ) : Fin (k+2) → ℝ :=
  Fin.lastCases ((t ^ (k+1) + ∑ i, l i * t ^ (i:ℕ)) / ε ^ (k+1)) (fun i : Fin (k+1) => (t / ε) ^ (i:ℕ))

lemma ell_cs (ε t : ℝ) (l : Fin (k+1) → ℝ) (i : Fin (k+1)) : ell ε t l i.castSucc = (t / ε) ^ (i:ℕ) := by
  simp [ell]
lemma ell_last (ε t : ℝ) (l : Fin (k+1) → ℝ) :
    ell ε t l (Fin.last _) = (t ^ (k+1) + ∑ i, l i * t ^ (i:ℕ)) / ε ^ (k+1) := by simp [ell]

noncomputable def Lf (v : Fin (k+2) → ℝ) : (Fin (k+2) → ℝ) →L[ℝ] ℝ :=
  ∑ i, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k+2) => ℝ) i

lemma Lf_apply (v y : Fin (k+2) → ℝ) : Lf v y = ∑ i, v i * y i := by simp [Lf]
lemma Lf_single (v : Fin (k+2) → ℝ) (i : Fin (k+2)) : Lf v (Pi.single i 1) = v i := by
  simp [Lf_apply, Pi.single_apply]
lemma Lf_mu (v : Fin (k+2) → ℝ) (i j : Fin (k+2)) (y : Fin (k+2) → ℝ) : Lf v (mu i j y) = v i * y j := by
  rw [mu_apply, map_smul, Lf_single, smul_eq_mul, mul_comm]

lemma eigen {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) (l : Fin (k+1) → ℝ) (y : Fin (k+2) → ℝ) :
    Lf (ell ε t l) ((cmp ε l + t • lst k) y) = t * Lf (ell ε t l) y := by
  have h1 : Lf (ell ε t l) ((cmp ε l + t • lst k) y) =
      ε * ∑ j : Fin (k+1), ell ε t l j.succ * y j.castSucc -
      (∑ i : Fin (k+1), (l i * (ε ^ ((i:ℕ)+1) / ε ^ (k+1))) * (ell ε t l i.castSucc * y (Fin.last k).castSucc)) +
      t * (ell ε t l (Fin.last _) * y (Fin.last _)) := by
    simp only [cmp, shf, lst, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply, map_add, map_sub, map_smul, map_sum, Lf_mu, smul_eq_mul]
  rw [h1, Lf_apply, Fin.sum_univ_castSucc (n := k+1), mul_add, Fin.sum_univ_castSucc (n := k),
    Fin.sum_univ_castSucc (n := k) (f := fun i : Fin (k+1) => ell ε t l i.castSucc * y i.castSucc)]
  have h2 : ∀ j : Fin k, ell ε t l j.castSucc.succ = (t / ε) * (t / ε) ^ (j:ℕ) := by
    intro j
    rw [Fin.succ_castSucc, ell_cs, Fin.val_succ, pow_succ']
  have h3 : ell ε t l (Fin.last k).succ = (t ^ (k+1) + ∑ i, l i * t ^ (i:ℕ)) / ε ^ (k+1) := by
    rw [Fin.succ_last]; exact ell_last ε t l
  have h4 : ∑ i : Fin (k+1), (l i * (ε ^ ((i:ℕ)+1) / ε ^ (k+1))) * (ell ε t l i.castSucc * y (Fin.last k).castSucc) =
      ε * ((∑ i, l i * t ^ (i:ℕ)) / ε ^ (k+1)) * y (Fin.last k).castSucc := by
    rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ell_cs, div_pow]; field_simp; ring
  rw [h4, h3]
  simp only [h2, ell_cs, Fin.val_castSucc, Fin.val_last]
  have h5 : ε * ∑ x : Fin k, t / ε * (t / ε) ^ (x:ℕ) * y x.castSucc.castSucc =
      t * ∑ x : Fin k, (t / ε) ^ (x:ℕ) * y x.castSucc.castSucc := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [mul_add, h5, mul_add, div_pow]
  have : ε * ((t ^ (k+1) + ∑ i, l i * t ^ (i:ℕ)) / ε ^ (k+1)) =
      t * (t ^ k / ε ^ k) + ε * ((∑ i, l i * t ^ (i:ℕ)) / ε ^ (k+1)) := by
    field_simp; ring
  linear_combination (y (Fin.last k).castSucc) * this

lemma cmp_last (ε : ℝ) (l : Fin (k+1) → ℝ) : cmp ε l * lst k = 0 := by
  ext1 y
  have a : ∀ i : Fin (k+1), (Pi.single (Fin.last (k+1)) (1:ℝ) : Fin (k+2) → ℝ) i.castSucc = 0 := fun i =>
    Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne _
  simp [cmp, shf, lst, mu_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.sum_apply, a]

lemma lst_sq (k : ℕ) : lst k * lst k = lst k := by
  ext1 y; simp [lst, mu_apply, ContinuousLinearMap.mul_apply]

/-- Generic division with a monic polynomial of positive degree. -/
theorem gen_div_pos {G : (J → ℝ) × ℝ → ℝ} (hG : AnalyticAt ℝ G 0) :
    ∃ (Q : ((J → ℝ) × ℝ) × (Fin (k+1) → ℝ) → ℝ) (R : Fin (k+1) → (J → ℝ) × (Fin (k+1) → ℝ) → ℝ),
      AnalyticAt ℝ Q 0 ∧ (∀ i, AnalyticAt ℝ (R i) 0) ∧ ∀ᶠ z in 𝓝 (0 : ((J → ℝ) × ℝ) × (Fin (k+1) → ℝ)),
        G z.1 = Q z * (z.1.2 ^ (k+1) + ∑ i, z.2 i * z.1.2 ^ (i:ℕ)) + ∑ i, R i (z.1.1, z.2) * z.1.2 ^ (i:ℕ) := by
  classical
  let A := (Fin (k+2) → ℝ) →L[ℝ] (Fin (k+2) → ℝ)
  have hG' : AnalyticAt ℝ (fun x : Option J → ℝ => G (fun j => x (some j), x none)) 0 := by
    have h : AnalyticAt ℝ (fun x : Option J → ℝ => ((fun j => x (some j), x none) : (J → ℝ) × ℝ)) 0 := by
      refine AnalyticAt.prod (analyticAt_pi_iff.2 fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option J => ℝ) (some j)).analyticAt _)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option J => ℝ) none).analyticAt _)
    exact AnalyticAt.comp' (g := G) hG h
  obtain ⟨r, H, hr, hHa, hHi, hHs⟩ := calculus (A := A) hG'
  let p : A := 1 - lst k
  obtain ⟨ε, hε, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * (‖shf k‖ + ‖p * shf k‖) < r := by
    refine ⟨r / (‖shf k‖ + ‖p * shf k‖ + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  let X : ((J → ℝ) × ℝ) × (Fin (k+1) → ℝ) → Option J → A := fun z i =>
    i.elim (cmp ε z.2 + z.1.2 • lst k) (fun j => z.1.1 j • 1)
  let Y : (J → ℝ) × (Fin (k+1) → ℝ) → Option J → A := fun z i =>
    i.elim (p * cmp ε z.2) (fun j => z.1 j • 1)
  have hc : AnalyticAt ℝ (fun l : Fin (k+1) → ℝ => (cmp ε l : A)) 0 := by
    unfold cmp
    refine analyticAt_const.sub (Finset.analyticAt_fun_sum _ fun i _ => ?_)
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k+1) => ℝ) i).analyticAt _).mul analyticAt_const).smul analyticAt_const
  have hX : AnalyticAt ℝ X 0 := by
    refine analyticAt_pi_iff.2 fun i => ?_
    cases i with
    | none =>
      have a : AnalyticAt ℝ (fun z : ((J → ℝ) × ℝ) × (Fin (k+1) → ℝ) => (cmp ε z.2 : A)) 0 :=
        AnalyticAt.comp' (g := fun l : Fin (k+1) → ℝ => (cmp ε l : A)) hc analyticAt_snd
      have b : AnalyticAt ℝ (fun z : ((J → ℝ) × ℝ) × (Fin (k+1) → ℝ) => z.1.2) 0 :=
        AnalyticAt.comp' (g := fun z : (J → ℝ) × ℝ => z.2) analyticAt_snd analyticAt_fst
      exact a.add (b.smul analyticAt_const)
    | some j =>
      have b : AnalyticAt ℝ (fun z : ((J → ℝ) × ℝ) × (Fin (k+1) → ℝ) => z.1.1 j) 0 :=
        AnalyticAt.comp' (g := fun z : J → ℝ => z j)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) j).analyticAt _)
          (AnalyticAt.comp' (g := fun z : (J → ℝ) × ℝ => z.1) analyticAt_fst analyticAt_fst)
      exact b.smul analyticAt_const
  have hY : AnalyticAt ℝ Y 0 := by
    refine analyticAt_pi_iff.2 fun i => ?_
    cases i with
    | none =>
      have a : AnalyticAt ℝ (fun z : (J → ℝ) × (Fin (k+1) → ℝ) => (cmp ε z.2 : A)) 0 :=
        AnalyticAt.comp' (g := fun l : Fin (k+1) → ℝ => (cmp ε l : A)) hc analyticAt_snd
      exact analyticAt_const.mul a
    | some j =>
      have b : AnalyticAt ℝ (fun z : (J → ℝ) × (Fin (k+1) → ℝ) => z.1 j) 0 :=
        AnalyticAt.comp' (g := fun z : J → ℝ => z j)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) j).analyticAt _) analyticAt_fst
      exact b.smul analyticAt_const
  have c0 : (cmp ε (0 : Fin (k+1) → ℝ) : A) = ε • shf k := by simp [cmp]
  have nX : ‖X 0‖ < r := by
    refine (pi_norm_lt_iff hr).2 fun i => ?_
    cases i with
    | none =>
      have : X 0 none = ε • shf k := by simp [X, c0]
      rw [this, norm_smul, Real.norm_of_nonneg hε.le]
      nlinarith [norm_nonneg (p * shf k)]
    | some j => simpa [X] using hr
  have nY : ‖Y 0‖ < r := by
    refine (pi_norm_lt_iff hr).2 fun i => ?_
    cases i with
    | none =>
      have : Y 0 none = ε • (p * shf k) := by simp [Y, c0]
      rw [this, norm_smul, Real.norm_of_nonneg hε.le]
      nlinarith [norm_nonneg (shf k)]
    | some j => simpa [Y] using hr
  let e0 : Fin (k+2) → ℝ := Pi.single 0 1
  let ev : Fin (k+2) → A →L[ℝ] ℝ := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k+2) => ℝ) i).comp (ContinuousLinearMap.apply ℝ _ e0)
  have hev : ∀ i (a : A), ev i a = a e0 i := fun i a => rfl
  refine ⟨fun z => ev (Fin.last _) (H (X z)) * (1 / ε ^ (k+1)), fun i z => ev i.castSucc (H (Y z)) * (1 / ε ^ (i:ℕ)), ?_, fun i => ?_, ?_⟩
  · exact (((ev _).analyticAt _).comp' (AnalyticAt.comp' (g := H) (hHa _ nX) hX)).mul analyticAt_const
  · exact (((ev _).analyticAt _).comp' (AnalyticAt.comp' (g := H) (hHa _ nY) hY)).mul analyticAt_const
  · have cX : ∀ᶠ z in 𝓝 (0 : ((J → ℝ) × ℝ) × (Fin (k+1) → ℝ)), ‖X z‖ < r :=
      hX.continuousAt.norm.eventually_lt continuousAt_const nX
    have cY : ∀ᶠ z in 𝓝 (0 : ((J → ℝ) × ℝ) × (Fin (k+1) → ℝ)), ‖Y (z.1.1, z.2)‖ < r := by
      have h1 : Tendsto (fun z : ((J → ℝ) × ℝ) × (Fin (k+1) → ℝ) => (z.1.1, z.2)) (𝓝 0) (𝓝 0) := by
        have : Continuous (fun z : ((J → ℝ) × ℝ) × (Fin (k+1) → ℝ) => (z.1.1, z.2)) := by fun_prop
        exact this.tendsto' _ _ rfl
      exact h1.eventually (hY.continuousAt.norm.eventually_lt continuousAt_const nY)
    have cs : ∀ᶠ z in 𝓝 (0 : ((J → ℝ) × ℝ) × (Fin (k+1) → ℝ)), ‖(fun i : Option J => i.elim z.1.2 z.1.1 : Option J → ℝ)‖ < r := by
      have h1 : Continuous (fun z : ((J → ℝ) × ℝ) × (Fin (k+1) → ℝ) => (fun i : Option J => i.elim z.1.2 z.1.1 : Option J → ℝ)) := by
        refine continuous_pi fun i => ?_
        cases i <;> simp <;> fun_prop
      refine h1.continuousAt.norm.eventually_lt continuousAt_const ?_
      refine (pi_norm_lt_iff hr).2 fun i => ?_
      cases i <;> simpa using hr
    filter_upwards [cX, cY, cs] with z h1 h2 h3
    obtain ⟨⟨w, t⟩, l⟩ := z
    let T : A := (Lf (ell ε t l)).smulRight e0
    have i1 := hHi (X ((w,t),l)) (fun i => (i.elim t w : ℝ) • 1) T h1
      (by
        refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_) h3
        rw [norm_smul, norm_one, mul_one]
        exact norm_le_pi_norm (fun i : Option J => i.elim t w) i)
      (by
        intro i
        cases i with
        | none =>
          ext1 y
          simp only [X, T, Option.elim, ContinuousLinearMap.mul_apply, ContinuousLinearMap.smulRight_apply,
            ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
          rw [eigen hε.ne', mul_smul]
        | some j => simp [X, Option.elim])
    have i2 := hHi (X ((w,t),l)) (Y (w,l)) p h1 h2
      (by
        intro i
        cases i with
        | none =>
          simp only [X, Y, Option.elim, p]
          have e1 := cmp_last ε l
          have e2 := lst_sq k
          simp only [sub_mul, mul_add, mul_sub, one_mul, mul_one, mul_assoc, e1, mul_zero, sub_zero, mul_smul_comm, e2, sub_self, smul_zero, add_zero]
        | some j => simp [X, Y, Option.elim])
    have h3' : ‖(fun i : Option J => i.elim t w : Option J → ℝ)‖ < r := h3
    rw [hHs _ h3'] at i1
    have j1 := congrArg (fun a : A => a e0 0) i1
    have j2 : ∀ i : Fin (k+1), (H (X ((w,t),l)) e0) i.castSucc = (H (Y (w,l)) e0) i.castSucc := by
      intro i
      have a := congrArg (fun a : A => a e0 i.castSucc) i2
      have b : p e0 = e0 := by
        have h : (Pi.single 0 (1:ℝ) : Fin (k+2) → ℝ) (Fin.last (k+1)) = 0 := Pi.single_eq_of_ne (Fin.last_pos.ne') _
        change e0 - (e0 (Fin.last (k+1))) • Pi.single (Fin.last (k+1)) (1:ℝ) = e0
        rw [show e0 (Fin.last (k+1)) = 0 from h]; simp
      have c : ∀ y : Fin (k+2) → ℝ, p y i.castSucc = y i.castSucc := by
        intro y
        change y i.castSucc - y (Fin.last (k+1)) • (Pi.single (Fin.last (k+1)) (1:ℝ) : Fin (k+2) → ℝ) i.castSucc = _
        rw [Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne]; simp
      simp only [ContinuousLinearMap.mul_apply] at a
      rw [b, c] at a
      exact a
    have l0 : Lf (ell ε t l) e0 = 1 := by
      have := ell_cs ε t l 0
      simp only [e0, Lf_single]; simpa using this
    have j3 : Lf (ell ε t l) (H (X ((w,t),l)) e0) = G (w,t) := by
      have u1 : (T * H (X ((w,t),l))) e0 0 = Lf (ell ε t l) (H (X ((w,t),l)) e0) * e0 0 := rfl
      have u2 : ∀ g : ℝ, ((g • (1:A)) * T) e0 0 = g * (Lf (ell ε t l) e0 * e0 0) := fun g => rfl
      have u3 : e0 0 = 1 := Pi.single_eq_same _ _
      have := j1
      simp only [u1, u2, u3, l0, mul_one] at this
      exact this
    rw [Lf_apply, Fin.sum_univ_castSucc, ell_last] at j3
    simp only [ell_cs, j2] at j3
    change G (w,t) = _
    rw [← j3, add_comm]
    simp only [hev]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_pow]; ring
end gdv

end OMA.Ran
end

/-! ### Part: Wei -/
section
namespace OMA.Ran

open Filter Topology Set

lemma poly_zero : ∀ (d : ℕ) (r : Fin d → ℝ) (h : ℝ → ℝ), ContinuousAt h 0 →
    (∀ᶠ t in 𝓝[≠] (0:ℝ), ∑ i, r i * t ^ (i:ℕ) = t ^ d * h t) → r = 0 ∧ h 0 = 0 := by
  intro d
  induction d with
  | zero =>
    intro r h hc he
    refine ⟨Subsingleton.elim _ _, ?_⟩
    have h1 : Tendsto h (𝓝[≠] 0) (𝓝 (h 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto h (𝓝[≠] 0) (𝓝 0) := tendsto_const_nhds.congr' (he.mono fun t ht => by simpa using ht)
    exact tendsto_nhds_unique h1 h2
  | succ d ih =>
    intro r h hc he
    have r0 : r 0 = 0 := by
      have c1 : Tendsto (fun t : ℝ => ∑ i, r i * t ^ (i:ℕ)) (𝓝[≠] 0) (𝓝 (∑ i, r i * (0:ℝ) ^ (i:ℕ))) := by
        have : Continuous fun t : ℝ => ∑ i, r i * t ^ (i:ℕ) := by fun_prop
        exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
      have c2 : Tendsto (fun t : ℝ => t ^ (d+1) * h t) (𝓝[≠] 0) (𝓝 ((0:ℝ) ^ (d+1) * h 0)) :=
        ((continuous_pow (d+1)).continuousAt.mul hc).tendsto.mono_left nhdsWithin_le_nhds
      have := tendsto_nhds_unique c1 (c2.congr' (he.mono fun t ht => ht.symm))
      rw [Fin.sum_univ_succ] at this
      simpa using this
    have := ih (fun i => r i.succ) h hc (by
      filter_upwards [he, self_mem_nhdsWithin] with t ht h0
      rw [Fin.sum_univ_succ, r0] at ht
      have h0' : t ≠ 0 := h0
      apply mul_left_cancel₀ h0'
      rw [Finset.mul_sum, ← mul_assoc, ← pow_succ', ← ht, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, pow_succ]; ring)
    refine ⟨?_, this.2⟩
    funext i
    refine Fin.cases r0 (fun i => ?_) i
    exact congrFun this.1 i

section
variable {J : Type} [Fintype J]

theorem gen_div (d : ℕ) {G : (J → ℝ) × ℝ → ℝ} (hG : AnalyticAt ℝ G 0) :
    ∃ (Q : ((J → ℝ) × ℝ) × (Fin d → ℝ) → ℝ) (R : Fin d → (J → ℝ) × (Fin d → ℝ) → ℝ),
      AnalyticAt ℝ Q 0 ∧ (∀ i, AnalyticAt ℝ (R i) 0) ∧ ∀ᶠ z in 𝓝 (0 : ((J → ℝ) × ℝ) × (Fin d → ℝ)),
        G z.1 = Q z * (z.1.2 ^ d + ∑ i, z.2 i * z.1.2 ^ (i:ℕ)) + ∑ i, R i (z.1.1, z.2) * z.1.2 ^ (i:ℕ) := by
  cases d with
  | zero =>
    exact ⟨fun z => G z.1, fun i => i.elim0, AnalyticAt.comp' (g := G) hG analyticAt_fst, fun i => i.elim0,
      Eventually.of_forall fun z => by simp⟩
  | succ k => exact gen_div_pos hG

/-- Weierstrass division by a fixed distinguished polynomial. -/
theorem wdiv {d : ℕ} {l : (J → ℝ) → Fin d → ℝ} (hl : AnalyticAt ℝ l 0) (l0 : l 0 = 0)
    {G : (J → ℝ) × ℝ → ℝ} (hG : AnalyticAt ℝ G 0) :
    ∃ (Q : (J → ℝ) × ℝ → ℝ) (R : Fin d → (J → ℝ) → ℝ), AnalyticAt ℝ Q 0 ∧ (∀ i, AnalyticAt ℝ (R i) 0) ∧
      ∀ᶠ z in 𝓝 (0 : (J → ℝ) × ℝ), G z = Q z * (z.2 ^ d + ∑ i, l z.1 i * z.2 ^ (i:ℕ)) + ∑ i, R i z.1 * z.2 ^ (i:ℕ) := by
  obtain ⟨Q, R, hQ, hR, h⟩ := gen_div d hG
  have a1 : AnalyticAt ℝ (fun z : (J → ℝ) × ℝ => (z, l z.1)) 0 :=
    analyticAt_id.prod (AnalyticAt.comp' (g := l) hl analyticAt_fst)
  have a2 : AnalyticAt ℝ (fun w : J → ℝ => (w, l w)) 0 := analyticAt_id.prod hl
  have e1 : ((0 : (J → ℝ) × ℝ), l (0 : (J → ℝ) × ℝ).1) = 0 := by simp [l0]
  have e2 : ((0 : J → ℝ), l 0) = 0 := by simp [l0]
  refine ⟨fun z => Q (z, l z.1), fun i w => R i (w, l w), ?_, fun i => ?_, ?_⟩
  · exact AnalyticAt.comp' (g := Q) (by rw [e1]; exact hQ) a1
  · exact AnalyticAt.comp' (g := R i) (by rw [e2]; exact hR i) a2
  · have : Tendsto (fun z : (J → ℝ) × ℝ => (z, l z.1)) (𝓝 0) (𝓝 0) := by
      have := a1.continuousAt.tendsto; rwa [e1] at this
    exact this.eventually h

/-- Weierstrass preparation. -/
theorem wprep {F : (J → ℝ) × ℝ → ℝ} (hF : AnalyticAt ℝ F 0) (h0 : ¬ ∀ᶠ t in 𝓝 (0:ℝ), F (0, t) = 0) :
    ∃ (d : ℕ) (l : (J → ℝ) → Fin d → ℝ) (U : (J → ℝ) × ℝ → ℝ), AnalyticAt ℝ l 0 ∧ l 0 = 0 ∧
      AnalyticAt ℝ U 0 ∧ U 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : (J → ℝ) × ℝ), F z = U z * (z.2 ^ d + ∑ i, l z.1 i * z.2 ^ (i:ℕ)) := by
  have at1 : AnalyticAt ℝ (fun t : ℝ => ((0 : J → ℝ), t)) 0 := analyticAt_const.prod analyticAt_id
  have hF1 : AnalyticAt ℝ (fun t : ℝ => F (0, t)) 0 := AnalyticAt.comp' (g := F) hF at1
  obtain ⟨d, g, hg, g0, hd⟩ := hF1.exists_eventuallyEq_pow_smul_nonzero_iff.2 h0
  obtain ⟨Q, R, hQ, hR, h⟩ := gen_div d hF
  let Rv : (J → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) := fun z i => R i z
  have hRv : AnalyticAt ℝ Rv 0 := analyticAt_pi_iff.2 hR
  let c : ℝ → ((J → ℝ) × ℝ) × (Fin d → ℝ) := fun t => ((0, t), 0)
  have cc : Continuous c := by fun_prop
  have c0 : c 0 = 0 := rfl
  have hct : Tendsto c (𝓝 0) (𝓝 0) := cc.tendsto' _ _ rfl
  have k1 := poly_zero d (fun i => Rv 0 i) (fun t => g t - Q (c t))
    (hg.continuousAt.sub (ContinuousAt.comp' (g := Q) (f := c) hQ.continuousAt cc.continuousAt))
    (by
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [hct.eventually h, hd] with t h1 h2
      simp only [sub_zero, smul_eq_mul] at h2
      simp only [c, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h1
      rw [h2] at h1
      change ∑ i, R i (0, 0) * t ^ (i:ℕ) = _
      rw [mul_sub, h1]; simp only [c]; ring)
  have Q0 : Q 0 ≠ 0 := by
    have := k1.2
    rw [c0, sub_eq_zero] at this
    rw [← this]; exact g0
  let D := fderiv ℝ Rv 0
  have hD : HasStrictFDerivAt Rv D 0 := hRv.hasStrictFDerivAt
  have inj : ∀ m : Fin d → ℝ, D (0, m) = 0 → m = 0 := by
    intro m hm
    have hQ' : AnalyticAt ℝ (fderiv ℝ Q) 0 := hQ.fderiv
    let q' : ℝ → ℝ := fun t => fderiv ℝ Q (c t) ((0, 0), m)
    have cq' : ContinuousAt q' 0 :=
      (ContinuousAt.comp' (g := fderiv ℝ Q) (f := c) hQ'.continuousAt cc.continuousAt).clm_apply continuousAt_const
    have cq : ContinuousAt (fun t => Q (c t)) 0 := ContinuousAt.comp' (g := Q) (f := c) hQ.continuousAt cc.continuousAt
    refine (poly_zero d m (fun t => - q' t / Q (c t)) (cq'.neg.div cq Q0) ?_).1
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [hct.eventually h.eventually_nhds, hct.eventually hQ.eventually_analyticAt, cq.eventually_ne Q0] with t h1 h2 h3
    let γ : ℝ → ((J → ℝ) × ℝ) × (Fin d → ℝ) := fun s => ((0, t), s • m)
    have gc : Continuous γ := by fun_prop
    have g00 : γ 0 = c t := by simp [γ, c]
    have h1' : ∀ᶠ s in 𝓝 (0:ℝ), F (0, t) = Q (γ s) * (t ^ d + s * ∑ i, m i * t ^ (i:ℕ)) + ∑ i, Rv (0, s • m) i * t ^ (i:ℕ) := by
      have : Tendsto γ (𝓝 0) (𝓝 (c t)) := gc.tendsto' _ _ g00
      filter_upwards [this.eventually h1] with s hs
      have e : ∑ i, (s • m) i * t ^ (i:ℕ) = s * ∑ i, m i * t ^ (i:ℕ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
      simp only [γ] at hs ⊢
      rw [e] at hs; exact hs
    have dγ : HasDerivAt γ ((0, 0), m) 0 := by
      have : HasDerivAt (fun s : ℝ => s • m) m 0 := by simpa using (hasDerivAt_id (0:ℝ)).smul_const m
      exact (hasDerivAt_const (0:ℝ) ((0 : J → ℝ), t)).prodMk this
    have d1 : HasDerivAt (fun s => Q (γ s)) (q' t) 0 := by
      have : HasFDerivAt Q (fderiv ℝ Q (c t)) (γ 0) := by rw [g00]; exact h2.differentiableAt.hasFDerivAt
      exact this.comp_hasDerivAt 0 dγ
    have d2 : HasDerivAt (fun s : ℝ => t ^ d + s * ∑ i, m i * t ^ (i:ℕ)) (∑ i, m i * t ^ (i:ℕ)) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (∑ i, m i * t ^ (i:ℕ))).const_add (t ^ d)
    have d3 : HasDerivAt (fun s : ℝ => Rv (0, s • m)) 0 0 := by
      have a : HasDerivAt (fun s : ℝ => ((0 : J → ℝ), s • m)) (0, m) 0 := by
        have : HasDerivAt (fun s : ℝ => s • m) m 0 := by simpa using (hasDerivAt_id (0:ℝ)).smul_const m
        exact (hasDerivAt_const (0:ℝ) (0 : J → ℝ)).prodMk this
      have b : HasFDerivAt Rv D ((0 : J → ℝ), (0:ℝ) • m) := by
        rw [zero_smul]; exact hD.hasFDerivAt
      have := b.comp_hasDerivAt (0:ℝ) a
      rwa [hm] at this
    have d4 : HasDerivAt (fun s : ℝ => ∑ i, Rv (0, s • m) i * t ^ (i:ℕ)) 0 0 := by
      have := HasDerivAt.fun_sum (u := Finset.univ) fun (i : Fin d) _ => ((hasDerivAt_pi.1 d3) i).mul_const (t ^ (i:ℕ))
      simpa using this
    have d5 := (d1.mul d2).add d4
    have d6 : HasDerivAt (fun _ : ℝ => F (0, t)) 0 0 := hasDerivAt_const _ _
    have := d6.unique (d5.congr_of_eventuallyEq h1')
    rw [g00] at this
    simp only [zero_mul, add_zero] at this
    have h3' : Q (c t) ≠ 0 := h3
    field_simp
    linarith
  -- the analytic implicit function theorem
  let Φ : (J → ℝ) × (Fin d → ℝ) → (J → ℝ) × (Fin d → ℝ) := fun z => (z.1, Rv z)
  have hΦ : AnalyticAt ℝ Φ 0 := analyticAt_fst.prod hRv
  let L : (J → ℝ) × (Fin d → ℝ) →L[ℝ] (J → ℝ) × (Fin d → ℝ) := (ContinuousLinearMap.fst ℝ _ _).prod D
  have hL : HasStrictFDerivAt Φ L 0 := hasStrictFDerivAt_fst.prodMk hD
  have Li : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    have h1 : a = 0 := congrArg Prod.fst hab
    subst h1
    have h2 : D (0, b) = 0 := congrArg Prod.snd hab
    rw [inj b h2]; rfl
  let Le : ((J → ℝ) × (Fin d → ℝ)) ≃L[ℝ] (J → ℝ) × (Fin d → ℝ) :=
    (LinearEquiv.ofInjectiveEndo L.toLinearMap Li).toContinuousLinearEquiv
  have Lee : (Le : (J → ℝ) × (Fin d → ℝ) →L[ℝ] (J → ℝ) × (Fin d → ℝ)) = L := ContinuousLinearMap.ext fun x => rfl
  have hL' : HasStrictFDerivAt Φ (Le : (J → ℝ) × (Fin d → ℝ) →L[ℝ] (J → ℝ) × (Fin d → ℝ)) 0 := by rw [Lee]; exact hL
  have Φ0 : Φ 0 = 0 := by
    have : Rv 0 = 0 := k1.1
    simp only [Φ, this]; rfl
  let Ψ := hL'.localInverse Φ Le 0
  have hΨ : AnalyticAt ℝ Ψ 0 := by
    have := OpenPartialHomeomorph.analyticAt_symm' (hL'.toOpenPartialHomeomorph Φ) (a := 0) (i := Le)
      hL'.mem_toOpenPartialHomeomorph_source hΦ hL'.hasFDerivAt.fderiv
    change AnalyticAt ℝ Ψ (Φ 0) at this
    rwa [Φ0] at this
  have Ψ0 : Ψ 0 = 0 := by
    have := hL'.localInverse_apply_image
    rwa [Φ0] at this
  have hr : ∀ᶠ y in 𝓝 0, Φ (Ψ y) = y := by
    have := hL'.eventually_right_inverse
    rwa [Φ0] at this
  have ai : AnalyticAt ℝ (fun w : J → ℝ => (w, (0 : Fin d → ℝ))) 0 := analyticAt_id.prod analyticAt_const
  let l : (J → ℝ) → Fin d → ℝ := fun w => (Ψ (w, 0)).2
  have hl : AnalyticAt ℝ l 0 :=
    AnalyticAt.comp' (g := Prod.snd) analyticAt_snd (AnalyticAt.comp' (g := Ψ) hΨ ai)
  have l0 : l 0 = 0 := by
    change (Ψ 0).2 = 0; rw [Ψ0]; rfl
  have Rl : ∀ᶠ w in 𝓝 (0 : J → ℝ), Rv (w, l w) = 0 := by
    have : Tendsto (fun w : J → ℝ => (w, (0 : Fin d → ℝ))) (𝓝 0) (𝓝 0) := ai.continuousAt.tendsto
    filter_upwards [this.eventually hr] with w hw
    have h1 : (Ψ (w, 0)).1 = w := congrArg Prod.fst hw
    have h2 : Rv (Ψ (w, 0)) = 0 := congrArg Prod.snd hw
    have : Ψ (w, 0) = (w, l w) := Prod.ext h1 rfl
    rwa [this] at h2
  have a1 : AnalyticAt ℝ (fun z : (J → ℝ) × ℝ => (z, l z.1)) 0 :=
    analyticAt_id.prod (AnalyticAt.comp' (g := l) hl analyticAt_fst)
  have e1 : ((0 : (J → ℝ) × ℝ), l (0 : (J → ℝ) × ℝ).1) = 0 := by simp [l0]
  refine ⟨d, l, fun z => Q (z, l z.1), hl, l0, AnalyticAt.comp' (g := Q) (by rw [e1]; exact hQ) a1, ?_, ?_⟩
  · change Q ((0 : (J → ℝ) × ℝ), l (0 : (J → ℝ) × ℝ).1) ≠ 0
    rw [e1]; exact Q0
  · have t1 : Tendsto (fun z : (J → ℝ) × ℝ => (z, l z.1)) (𝓝 0) (𝓝 0) := by
      have := a1.continuousAt.tendsto; rwa [e1] at this
    have t2 : Tendsto (fun z : (J → ℝ) × ℝ => z.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
    filter_upwards [t1.eventually h, t2.eventually Rl] with z hz h2
    rw [hz]
    have : ∑ i, R i (z.1, l z.1) * z.2 ^ (i:ℕ) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have : R i (z.1, l z.1) = 0 := congrFun h2 i
        rw [this, zero_mul]
    rw [this, add_zero]
end

end OMA.Ran
end

/-! ### Part: Ger -/
section
namespace OMA.Ran

open Filter Topology Set

section ring
variable {E E' E'' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup E''] [NormedSpace ℝ E'']

/-- The ring of germs at 0 of real analytic functions. -/
def OO (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Subring ((𝓝 (0:E)).Germ ℝ) where
  carrier := {g | ∃ f : E → ℝ, AnalyticAt ℝ f 0 ∧ (f : (𝓝 (0:E)).Germ ℝ) = g}
  mul_mem' := by rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩; exact ⟨f * g, hf.mul hg, rfl⟩
  add_mem' := by rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩; exact ⟨f + g, hf.add hg, rfl⟩
  neg_mem' := by rintro _ ⟨f, hf, rfl⟩; exact ⟨-f, hf.neg, rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩

def gm (f : E → ℝ) (hf : AnalyticAt ℝ f 0) : OO E := ⟨f, f, hf, rfl⟩

lemma gm_eq {f g : E → ℝ} {hf : AnalyticAt ℝ f 0} {hg : AnalyticAt ℝ g 0} : gm f hf = gm g hg ↔ ∀ᶠ x in 𝓝 0, f x = g x := by
  rw [Subtype.ext_iff]; exact Filter.Germ.coe_eq

lemma gm_surj (x : OO E) : ∃ f, ∃ hf : AnalyticAt ℝ f 0, x = gm f hf := by
  obtain ⟨_, f, hf, rfl⟩ := x; exact ⟨f, hf, rfl⟩

lemma gm_add {f g : E → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    gm f hf + gm g hg = gm (fun x => f x + g x) (hf.add hg) := rfl
lemma gm_mul {f g : E → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    gm f hf * gm g hg = gm (fun x => f x * g x) (hf.mul hg) := rfl
lemma gm_sub {f g : E → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    gm f hf - gm g hg = gm (fun x => f x - g x) (hf.sub hg) := rfl
lemma gm_zero : (0 : OO E) = gm (fun _ => 0) analyticAt_const := rfl
lemma gm_one : (1 : OO E) = gm (fun _ => 1) analyticAt_const := rfl
lemma gm_pow {f : E → ℝ} (hf : AnalyticAt ℝ f 0) (n : ℕ) : gm f hf ^ n = gm (fun x => f x ^ n) (hf.pow n) := rfl
lemma gm_sum {ι : Type} (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i, AnalyticAt ℝ (f i) 0) :
    ∑ i ∈ s, gm (f i) (hf i) = gm (fun x => ∑ i ∈ s, f i x) (Finset.analyticAt_fun_sum _ fun i _ => hf i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gm_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, ih, gm_add]; rw [gm_eq]; exact Eventually.of_forall fun x => by simp [Finset.sum_insert ha]

/-- Value at the origin. -/
noncomputable def ev0 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : OO E →+* ℝ :=
  (Filter.Germ.valueRingHom (X := E) (x := 0)).comp (OO E).subtype

lemma ev0_gm (f : E → ℝ) (hf : AnalyticAt ℝ f 0) : ev0 E (gm f hf) = f 0 := rfl

/-- Constants. -/
def cst (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) : OO E := gm (fun _ => c) analyticAt_const

lemma unit_iff (x : OO E) : IsUnit x ↔ ev0 E x ≠ 0 := by
  constructor
  · intro h; exact (h.map (ev0 E)).ne_zero
  · intro h
    obtain ⟨f, hf, rfl⟩ := gm_surj x
    rw [ev0_gm] at h
    refine IsUnit.of_mul_eq_one (gm (fun x => (f x)⁻¹) (hf.fun_inv h)) ?_
    rw [gm_mul, gm_one, gm_eq]
    filter_upwards [hf.continuousAt.eventually_ne h] with x hx
    exact mul_inv_cancel₀ hx

instance : Nontrivial (OO E) := (ev0 E).domain_nontrivial

instance : IsLocalRing (OO E) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rw [unit_iff, unit_iff, map_sub, map_one]
  by_contra h
  push Not at h
  rw [h.1] at h; norm_num at h

lemma mem_max (x : OO E) : x ∈ IsLocalRing.maximalIdeal (OO E) ↔ ev0 E x = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, unit_iff, not_not]

lemma comp_an {f : E' → ℝ} (hf : AnalyticAt ℝ f 0) (φ : E →L[ℝ] E') : AnalyticAt ℝ (fun x => f (φ x)) 0 :=
  AnalyticAt.comp' (g := f) (by rw [map_zero]; exact hf) (φ.analyticAt 0)

lemma clm_tendsto (φ : E →L[ℝ] E') : Tendsto φ (𝓝 0) (𝓝 0) := by simpa using φ.continuous.tendsto 0

/-- Pull back germs along a continuous linear map. -/
def pull (φ : E →L[ℝ] E') : OO E' →+* OO E where
  toFun x := ⟨x.1.compTendsto φ (clm_tendsto φ), by
    obtain ⟨_, f, hf, rfl⟩ := x; exact ⟨fun x => f (φ x), comp_an hf φ, rfl⟩⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' := by rintro ⟨_, f, hf, rfl⟩ ⟨_, g, hg, rfl⟩; rfl
  map_add' := by rintro ⟨_, f, hf, rfl⟩ ⟨_, g, hg, rfl⟩; rfl

lemma pull_gm (φ : E →L[ℝ] E') (f : E' → ℝ) (hf : AnalyticAt ℝ f 0) : pull φ (gm f hf) = gm (fun x => f (φ x)) (comp_an hf φ) := rfl

lemma pull_pull (φ : E →L[ℝ] E') (ψ : E' →L[ℝ] E'') (x : OO E'') : pull φ (pull ψ x) = pull (ψ.comp φ) x := by
  obtain ⟨f, hf, rfl⟩ := gm_surj x; rfl

lemma pull_id (x : OO E) : pull (ContinuousLinearMap.id ℝ E) x = x := by
  obtain ⟨f, hf, rfl⟩ := gm_surj x; rfl

lemma noeth_congr (e : E ≃L[ℝ] E') [IsNoetherianRing (OO E)] : IsNoetherianRing (OO E') := by
  refine isNoetherianRing_of_surjective (OO E) (OO E') (pull (e.symm : E' →L[ℝ] E)) fun x => ⟨pull (e : E →L[ℝ] E') x, ?_⟩
  rw [pull_pull]
  have : (e : E →L[ℝ] E').comp (e.symm : E' →L[ℝ] E) = ContinuousLinearMap.id ℝ E' := ContinuousLinearMap.ext fun x => by simp
  rw [this, pull_id]

/-- A common direction along which finitely many nonzero germs stay nonzero. -/
theorem direction [Nontrivial E] {ι : Type} (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) 0)
    (h0 : ∀ i ∈ s, ¬ ∀ᶠ x in 𝓝 0, f i x = 0) :
    ∃ e : E, e ≠ 0 ∧ ∀ i ∈ s, ¬ ∀ᶠ t in 𝓝 (0:ℝ), f i (t • e) = 0 := by
  classical
  have h1 : ∀ᶠ x in 𝓝 (0:E), ∀ i ∈ s, AnalyticAt ℝ (f i) x :=
    (Filter.eventually_all_finset s).2 fun i hi => (hf i hi).eventually_analyticAt
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have pc : IsPreconnected (Metric.ball (0:E) r) := (convex_ball 0 r).isPreconnected
  have dense : ∀ i ∈ s, ∀ U : Set E, IsOpen U → U.Nonempty → U ⊆ Metric.ball 0 r → ∃ x ∈ U, f i x ≠ 0 := by
    intro i hi U hU ⟨x, hx⟩ hUB
    by_contra hc
    push Not at hc
    have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℝ) (f := f i) (U := Metric.ball 0 r)
      (fun y hy => hB y hy i hi) pc (hUB hx) (by filter_upwards [hU.mem_nhds hx] with y hy using hc y hy)
    exact h0 i hi (by filter_upwards [Metric.ball_mem_nhds (0:E) hr] with y hy using this hy)
  have key : ∀ t ⊆ s, ∀ U : Set E, IsOpen U → U.Nonempty → U ⊆ Metric.ball 0 r → ∃ x ∈ U, ∀ i ∈ t, f i x ≠ 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _ U _ ⟨x, hx⟩ _; exact ⟨x, hx, by simp⟩
    | insert a t ha ih =>
      intro hts U hU hne hUB
      have has : a ∈ s := hts (Finset.mem_insert_self _ _)
      obtain ⟨x, hx, hxa⟩ := dense a has U hU hne hUB
      have hc : ContinuousOn (f a) U := fun y hy => (hB y (hUB hy) a has).continuousAt.continuousWithinAt
      have hV : IsOpen (U ∩ f a ⁻¹' {0}ᶜ) := hc.isOpen_inter_preimage hU isOpen_compl_singleton
      obtain ⟨y, hy, hyt⟩ := ih (fun i hi => hts (Finset.mem_insert_of_mem hi)) _ hV ⟨x, hx, hxa⟩ (inter_subset_left.trans hUB)
      refine ⟨y, hy.1, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hy.2
      · exact hyt i hi
  obtain ⟨v, hv⟩ := exists_ne (0:E)
  have hne : (Metric.ball (0:E) r ∩ {0}ᶜ).Nonempty := by
    refine ⟨(r / 2 / ‖v‖) • v, ?_, ?_⟩
    · have : 0 < ‖v‖ := norm_pos_iff.2 hv
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ this.ne']; linarith
    · have : 0 < ‖v‖ := norm_pos_iff.2 hv
      simp only [mem_compl_iff, mem_singleton_iff, smul_eq_zero, not_or]
      exact ⟨by positivity, hv⟩
  obtain ⟨e, he, hes⟩ := key s subset_rfl _ (Metric.isOpen_ball.inter isOpen_compl_singleton) hne inter_subset_left
  refine ⟨e, he.2, fun i hi hc => hes i hi ?_⟩
  have pcI : IsPreconnected (Icc (0:ℝ) 1) := isPreconnected_Icc
  have an : AnalyticOnNhd ℝ (fun t : ℝ => f i (t • e)) (Icc 0 1) := by
    intro t ht
    have a : AnalyticAt ℝ (fun t : ℝ => t • e) t := analyticAt_id.smul analyticAt_const
    refine AnalyticAt.comp' (g := f i) (hB _ ?_ i hi) a
    have he1 : ‖e‖ < r := by simpa using he.1
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg e]
  have := an.eqOn_zero_of_preconnected_of_eventuallyEq_zero pcI (left_mem_Icc.2 zero_le_one) hc (right_mem_Icc.2 zero_le_one)
  simpa using this

/-- Linear coordinates whose last axis is a given direction. -/
lemma coords {n : ℕ} [FiniteDimensional ℝ E] (hn : Module.finrank ℝ E = n + 1) {e : E} (he : e ≠ 0) :
    ∃ L : ((Fin n → ℝ) × ℝ) ≃L[ℝ] E, L (0, 1) = e := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (ℝ ∙ e)
  have hd : Module.finrank ℝ W = n := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hW
    rw [finrank_span_singleton he] at h1; omega
  let b : (Fin n → ℝ) ≃ₗ[ℝ] W := LinearEquiv.ofFinrankEq _ _ (by rw [hd]; simp)
  let c : ℝ ≃ₗ[ℝ] (ℝ ∙ e) := LinearEquiv.toSpanNonzeroSingleton ℝ E e he
  let L : ((Fin n → ℝ) × ℝ) ≃ₗ[ℝ] E := (b.prodCongr c).trans (Submodule.prodEquivOfIsCompl W (ℝ ∙ e) hW.symm)
  refine ⟨L.toContinuousLinearEquiv, ?_⟩
  change L (0, 1) = e
  simp [L, c]
end ring

lemma pprep {J : Type} [Fintype J] (F : OO ((J → ℝ) × ℝ)) (h : pull (ContinuousLinearMap.inr ℝ (J → ℝ) ℝ) F ≠ 0)
    [IsNoetherianRing (OO (J → ℝ))] (I : Ideal (OO ((J → ℝ) × ℝ))) (hF : F ∈ I) : I.FG := by
  classical
  obtain ⟨f, hf, rfl⟩ := gm_surj F
  obtain ⟨d, l, U, hl, l0, hU, U0, hfU⟩ := wprep hf (fun hc => h (by rw [pull_gm, gm_zero, gm_eq]; exact hc))
  let p := pull (ContinuousLinearMap.fst ℝ (J → ℝ) ℝ)
  let t : OO ((J → ℝ) × ℝ) := gm (fun z => z.2) analyticAt_snd
  let li : Fin d → OO (J → ℝ) := fun i => gm (fun w => l w i) (analyticAt_pi_iff.1 hl i)
  let P : OO ((J → ℝ) × ℝ) := t ^ d + ∑ i, p (li i) * t ^ (i:ℕ)
  have hP : gm f hf = gm U hU * P := by
    simp only [P, t, p, li, pull_gm, gm_pow, gm_mul, gm_sum, gm_add]
    exact gm_eq.2 hfU
  have uU : IsUnit (gm U hU) := (unit_iff _).2 U0
  have PI : P ∈ I := by
    obtain ⟨u, hu⟩ := uU
    have : P = ↑u⁻¹ * gm f hf := by rw [hP, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
    rw [this]; exact I.mul_mem_left _ hF
  letI : Algebra (OO (J → ℝ)) (OO ((J → ℝ) × ℝ)) := p.toAlgebra
  have smd : ∀ (r : OO (J → ℝ)) (s : OO ((J → ℝ) × ℝ)), r • s = p r * s := fun r s => Algebra.smul_def r s
  let ψ : (Fin d → OO (J → ℝ)) →ₗ[OO (J → ℝ)] OO ((J → ℝ) × ℝ) :=
    ∑ i : Fin d, (LinearMap.toSpanSingleton (OO (J → ℝ)) (OO ((J → ℝ) × ℝ)) (t ^ (i:ℕ))).comp (LinearMap.proj i)
  have hψ : ∀ r, ψ r = ∑ i, p (r i) * t ^ (i:ℕ) := by intro r; simp [ψ, smd]
  let N : Submodule (OO (J → ℝ)) (Fin d → OO (J → ℝ)) := (I.restrictScalars (OO (J → ℝ))).comap ψ
  obtain ⟨s, hs⟩ : N.FG := IsNoetherian.noetherian N
  have hI : I = Ideal.span ({P} ∪ (ψ '' s)) := by
    apply le_antisymm
    · intro G hG
      obtain ⟨g, hg, rfl⟩ := gm_surj G
      obtain ⟨Q, R, hQ, hR, hq⟩ := wdiv hl l0 hg
      have e : gm g hg = gm Q hQ * P + ψ (fun i => gm (R i) (hR i)) := by
        rw [hψ]
        simp only [P, t, p, li, pull_gm, gm_pow, gm_mul, gm_sum, gm_add]
        exact gm_eq.2 hq
      have m1 : ψ (fun i => gm (R i) (hR i)) ∈ I := by
        have : ψ (fun i => gm (R i) (hR i)) = gm g hg - gm Q hQ * P := by rw [e]; ring
        rw [this]; exact I.sub_mem hG (I.mul_mem_left _ PI)
      have m2 : (fun i => gm (R i) (hR i)) ∈ N := m1
      rw [← hs] at m2
      have m3 := Submodule.mem_map_of_mem (f := ψ) m2
      rw [Submodule.map_span] at m3
      have m4 : ψ (fun i => gm (R i) (hR i)) ∈ Ideal.span (ψ '' s) := Submodule.span_subset_span (OO (J → ℝ)) _ _ m3
      rw [e]
      refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl))) (Ideal.span_mono subset_union_right m4)
    · refine Ideal.span_le.2 ?_
      rintro x (rfl | ⟨r, hr, rfl⟩)
      · exact PI
      · have : r ∈ N := by rw [← hs]; exact Submodule.subset_span hr
        exact this
  rw [hI]
  exact Submodule.fg_span ((finite_singleton P).union (s.finite_toSet.image ψ))

theorem noeth_fin : ∀ n : ℕ, IsNoetherianRing (OO (Fin n → ℝ)) := by
  intro n
  induction n with
  | zero =>
    have b : Function.Bijective (ev0 (Fin 0 → ℝ)) := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro x hx
        obtain ⟨f, hf, rfl⟩ := gm_surj x
        rw [gm_zero, gm_eq]
        exact Eventually.of_forall fun y => by rw [Subsingleton.elim y 0]; exact hx
      · intro c; exact ⟨cst _ c, rfl⟩
    exact isNoetherianRing_of_ringEquiv ℝ (RingEquiv.ofBijective _ b).symm
  | succ n ih =>
    have : IsNoetherianRing (OO ((Fin n → ℝ) × ℝ)) := by
      refine (isNoetherianRing_iff_ideal_fg _).2 fun I => ?_
      by_cases hI : I = ⊥
      · rw [hI]; exact Submodule.fg_bot
      obtain ⟨F, hF, F0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      obtain ⟨f, hf, rfl⟩ := gm_surj F
      obtain ⟨e, he, hd⟩ := direction (Finset.univ : Finset Unit) (fun _ => f) (fun _ _ => hf)
        (fun _ _ hc => F0 (by rw [gm_zero, gm_eq]; exact hc))
      obtain ⟨L, hL⟩ := coords (n := n) (by simp) he
      let τ := pull L.toContinuousLinearMap
      let σ := pull L.symm.toContinuousLinearMap
      have h1 : (I.map τ).FG := by
        refine pprep (τ (gm f hf)) ?_ _ (Ideal.mem_map_of_mem _ hF)
        intro hc
        rw [pull_pull, pull_gm, gm_zero, gm_eq] at hc
        refine hd () (Finset.mem_univ _) ?_
        filter_upwards [hc] with t ht
        have : L (0, t) = t • e := by rw [← hL, ← map_smul]; simp
        simpa [this] using ht
      have h2 : (I.map τ).map σ = I := by
        rw [Ideal.map_map]
        have : σ.comp τ = RingHom.id _ := by
          refine RingHom.ext fun x => ?_
          change σ (τ x) = x
          rw [pull_pull]
          have : (L.toContinuousLinearMap).comp L.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ ((Fin n → ℝ) × ℝ) :=
            ContinuousLinearMap.ext fun x => by simp
          rw [this, pull_id]
        rw [this, Ideal.map_id]
      rw [← h2]; exact h1.map _
    have e : ((Fin n → ℝ) × ℝ) ≃L[ℝ] (Fin (n+1) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
    exact noeth_congr e

instance noeth {J : Type} [Fintype J] : IsNoetherianRing (OO (J → ℝ)) := by
  have := noeth_fin (Fintype.card J)
  exact noeth_congr (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := Fin (Fintype.card J) → ℝ) (F := J → ℝ) (by simp))

end OMA.Ran
end

/-! ### Part: Exn -/
section
namespace OMA.Ran

open Filter Topology Set

section had
variable {K : Type} [Fintype K] [DecidableEq K]

/-- Set the coordinates in `s` to zero. -/
noncomputable def zs (s : Finset K) : (K → ℝ) →L[ℝ] (K → ℝ) :=
  ContinuousLinearMap.pi fun k => if k ∈ s then 0 else ContinuousLinearMap.proj k

lemma zs_apply (s : Finset K) (x : K → ℝ) (k : K) : zs s x k = if k ∈ s then 0 else x k := by
  simp only [zs, ContinuousLinearMap.pi_apply]; split_ifs <;> simp

omit [DecidableEq K] in
lemma coord_an (k : K) : AnalyticAt ℝ (fun x : K → ℝ => x k) 0 :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) k).analyticAt 0

noncomputable def X (k : K) : OO (K → ℝ) := gm (fun x => x k) (coord_an k)

lemma had1 (j : K) (F : OO (K → ℝ)) : ∃ q, F - pull (zs {j}) F = X j * q := by
  obtain ⟨f, hf, rfl⟩ := gm_surj F
  let inv : ({i // i ≠ j} → ℝ) × ℝ →L[ℝ] (K → ℝ) :=
    ContinuousLinearMap.pi fun i => if h : i = j then ContinuousLinearMap.snd ℝ _ _ else
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {i // i ≠ j} => ℝ) ⟨i, h⟩).comp (ContinuousLinearMap.fst ℝ _ _)
  let fwd : (K → ℝ) →L[ℝ] ({i // i ≠ j} → ℝ) × ℝ :=
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.1).prod (ContinuousLinearMap.proj j)
  have hi : ∀ w, inv w = fun i => if h : i = j then w.2 else w.1 ⟨i, h⟩ := by
    intro w; funext i; simp only [inv, ContinuousLinearMap.pi_apply]; split_ifs <;> simp
  have hif : ∀ x, inv (fwd x) = x := by
    intro x; rw [hi]; funext i; by_cases h : i = j
    · subst h; simp [fwd]
    · simp [fwd, h]
  have hi0 : ∀ x, inv ((fwd x).1, 0) = zs {j} x := by
    intro x; rw [hi]; funext i; rw [zs_apply]; by_cases h : i = j <;> simp [fwd, h]
  have a0 : AnalyticAt ℝ (fun _ : {i // i ≠ j} → ℝ => (fun _ : Fin 1 => (0:ℝ))) 0 := analyticAt_const
  obtain ⟨Q, R, hQ, hR, h⟩ := wdiv (d := 1) a0 rfl (comp_an hf inv)
  refine ⟨gm (fun x => Q (fwd x)) (comp_an hQ fwd), ?_⟩
  rw [pull_gm, X, gm_mul, gm_sub, gm_eq]
  have t1 := (clm_tendsto fwd).eventually h
  have t2 : Tendsto (fun x : K → ℝ => ((fwd x).1, (0:ℝ))) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun x : K → ℝ => ((fwd x).1, (0:ℝ))) := by fun_prop
    exact this.tendsto' _ _ (by simp)
  filter_upwards [t1, t2.eventually h] with x h1 h2
  simp only [hif, hi0, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.val_zero, pow_zero, pow_one, zero_mul,
    mul_zero, add_zero, mul_one, zero_add] at h1 h2
  rw [h1, h2]
  have : (fwd x).2 = x j := rfl
  rw [this]; ring

lemma X_ne (j : K) {q : OO (K → ℝ)} (h : X j * q = 0) : q = 0 := by
  obtain ⟨g, hg, rfl⟩ := gm_surj q
  rw [X, gm_mul, gm_zero, gm_eq] at h
  rw [gm_zero, gm_eq]
  filter_upwards [h.eventually_nhds, hg.eventually_analyticAt] with x h1 h2
  let γ : ℝ → K → ℝ := fun s => x + s • Pi.single j 1
  have γc : Continuous γ := by fun_prop
  have γ0 : γ 0 = x := by simp [γ]
  have c1 : Tendsto (fun s => g (γ s)) (𝓝[≠] 0) (𝓝 (g x)) := by
    have : ContinuousAt (fun s => g (γ s)) 0 := ContinuousAt.comp' (g := g) (by rw [γ0]; exact h2.continuousAt) γc.continuousAt
    have := this.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    rwa [γ0] at this
  have t : Tendsto γ (𝓝[≠] 0) (𝓝 x) := (γc.tendsto' _ _ γ0).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique c1 (tendsto_const_nhds.congr' ?_)
  have ne : ∀ᶠ s in 𝓝[≠] (0:ℝ), x j + s ≠ 0 := by
    by_cases hx : x j = 0
    · filter_upwards [self_mem_nhdsWithin] with s hs; rw [hx, zero_add]; exact hs
    · have : ContinuousAt (fun s : ℝ => x j + s) 0 := by fun_prop
      exact (this.eventually_ne (by simpa using hx)).filter_mono nhdsWithin_le_nhds
  filter_upwards [t.eventually h1, ne] with s hs hn
  have : γ s j = x j + s := by simp [γ]
  rw [this] at hs
  exact ((mul_eq_zero.1 hs).resolve_left hn).symm

lemma zs_comp (s : Finset K) (a : K) : (zs s).comp (zs {a}) = zs (insert a s) := by
  ext1 x; funext k
  simp only [ContinuousLinearMap.comp_apply, zs_apply, Finset.mem_singleton, Finset.mem_insert]
  by_cases h1 : k ∈ s <;> by_cases h2 : k = a <;> simp [h1, h2]

lemma zs_comp' (s : Finset K) (a : K) : (zs {a}).comp (zs s) = zs (insert a s) := by
  ext1 x; funext k
  simp only [ContinuousLinearMap.comp_apply, zs_apply, Finset.mem_singleton, Finset.mem_insert]
  by_cases h1 : k ∈ s <;> by_cases h2 : k = a <;> simp [h1, h2]

lemma zs_empty : zs (∅ : Finset K) = ContinuousLinearMap.id ℝ _ := by
  ext1 x; funext k; simp [zs_apply]

lemma tel (s : Finset K) : ∀ F : OO (K → ℝ), F - pull (zs s) F ∈ Ideal.span (X '' (s : Set K)) := by
  induction s using Finset.induction_on with
  | empty => intro F; rw [zs_empty, pull_id, sub_self]; exact Ideal.zero_mem _
  | insert a s ha ih =>
    intro F
    have e : F - pull (zs (insert a s)) F = (F - pull (zs s) F) + (pull (zs s) F - pull (zs {a}) (pull (zs s) F)) := by
      have : pull (zs (insert a s)) F = pull (zs {a}) (pull (zs s) F) := by
        rw [pull_pull, zs_comp]
      rw [this]; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.span_mono (image_mono (by simp)) (ih F)) ?_
    obtain ⟨q, hq⟩ := had1 a (pull (zs s) F)
    rw [hq]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨a, by simp, rfl⟩)
end had

section trace
variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

noncomputable abbrev RR (V : Type) [Fintype V] := OO (V → ℝ)

noncomputable def inlp (V W : Type) [Fintype V] [Fintype W] : (V ⊕ W → ℝ) →L[ℝ] (V → ℝ) :=
  ContinuousLinearMap.pi fun v => ContinuousLinearMap.proj (Sum.inl v)
noncomputable def exz (V W : Type) [Fintype V] [Fintype W] : (V → ℝ) →L[ℝ] (V ⊕ W → ℝ) :=
  ContinuousLinearMap.pi fun k => k.elim (fun v => ContinuousLinearMap.proj v) (fun _ => 0)
noncomputable def ezr (V W : Type) [Fintype V] [Fintype W] : (W → ℝ) →L[ℝ] (V ⊕ W → ℝ) :=
  ContinuousLinearMap.pi fun k => k.elim (fun _ => 0) (fun w => ContinuousLinearMap.proj w)

noncomputable instance algVW : Algebra (RR V) (OO (V ⊕ W → ℝ)) := (pull (inlp V W)).toAlgebra

lemma smd (r : RR V) (s : OO (V ⊕ W → ℝ)) : r • s = pull (inlp V W) r * s := Algebra.smul_def r s

/-- Pulling back along a map over `V` is linear over germs in `V`. -/
noncomputable def pl (φ : (V ⊕ W → ℝ) →L[ℝ] (V ⊕ W → ℝ)) (h : (inlp V W).comp φ = inlp V W) :
    OO (V ⊕ W → ℝ) →ₗ[RR V] OO (V ⊕ W → ℝ) where
  toFun := pull φ
  map_add' := map_add _
  map_smul' r s := by rw [smd, map_mul, pull_pull, h]; exact (smd r _).symm

lemma inl_zs (w : W) : (inlp V W).comp (zs {Sum.inr w}) = inlp V W := by
  ext1 x; funext v; simp [inlp, zs_apply]

noncomputable def hq (w : W) (F : OO (V ⊕ W → ℝ)) : OO (V ⊕ W → ℝ) := (had1 (Sum.inr w) F).choose

lemma hq_spec (w : W) (F : OO (V ⊕ W → ℝ)) : F - pull (zs {Sum.inr w}) F = X (Sum.inr w) * hq w F :=
  (had1 (Sum.inr w) F).choose_spec

noncomputable def Hq (w : W) : OO (V ⊕ W → ℝ) →ₗ[RR V] OO (V ⊕ W → ℝ) where
  toFun F := hq w F
  map_add' F G := by
    have a := hq_spec w F
    have b := hq_spec w G
    have c := hq_spec w (F + G)
    rw [map_add] at c
    exact sub_eq_zero.1 (X_ne (Sum.inr w) (by linear_combination a + b - c))
  map_smul' r F := by
    have a := hq_spec w F
    have c := hq_spec w (r • F)
    have d : pull (zs {Sum.inr w}) (r • F) = r • pull (zs {Sum.inr w}) F := (pl _ (inl_zs w)).map_smul r F
    rw [d, ← smul_sub, a, ← mul_smul_comm] at c
    refine (sub_eq_zero.1 (X_ne (Sum.inr w) ?_)).symm
    rw [mul_sub, sub_eq_zero]; exact c

lemma Hq_spec (w : W) (F : OO (V ⊕ W → ℝ)) : F - pull (zs {Sum.inr w}) F = X (Sum.inr w) * Hq w F := hq_spec w F

lemma tel_lin (s : Finset W) : ∃ H : W → (OO (V ⊕ W → ℝ) →ₗ[RR V] OO (V ⊕ W → ℝ)), ∀ F,
    F - pull (zs (s.map Function.Embedding.inr)) F = ∑ w ∈ s, X (Sum.inr w) * H w F := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun F => by rw [Finset.map_empty, zs_empty, pull_id]; simp⟩
  | insert a s ha ih =>
    obtain ⟨H, hH⟩ := ih
    refine ⟨fun w => if w = a then Hq a else (H w).comp (pl _ (inl_zs a)), fun F => ?_⟩
    have e : pull (zs ((insert a s).map Function.Embedding.inr)) F = pull (zs (s.map Function.Embedding.inr)) (pull (zs {Sum.inr a}) F) := by
      rw [pull_pull, zs_comp', Finset.map_insert]; rfl
    rw [e, Finset.sum_insert ha]
    have h1 := hH (pull (zs {Sum.inr a}) F)
    have h2 := Hq_spec a F
    have h3 : ∑ w ∈ s, X (Sum.inr w) * (if w = a then Hq a else (H w).comp (pl _ (inl_zs a))) F =
        ∑ w ∈ s, X (Sum.inr w) * H w (pull (zs {Sum.inr a}) F) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have : w ≠ a := fun h => ha (h ▸ hw)
      rw [if_neg this]; rfl
    rw [h3]
    simp only [if_true]
    linear_combination h1 + h2

/-- Restriction to the origin in the second group of variables. -/
noncomputable def rho : OO (V ⊕ W → ℝ) →ₗ[RR V] RR V where
  toFun := pull (exz V W)
  map_add' := map_add _
  map_smul' r s := by
    rw [smd, map_mul, pull_pull]
    have : (inlp V W).comp (exz V W) = ContinuousLinearMap.id ℝ _ := by ext1 x; funext v; simp [inlp, exz]
    rw [this, pull_id]; rfl

lemma good (k : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (δ : ι → (OO (V ⊕ W → ℝ) →ₗ[RR V] RR V)) (m : ι → OO (V ⊕ W → ℝ)),
    ∀ F, F - ∑ i, δ i F • m i ∈ IsLocalRing.maximalIdeal (OO (V ⊕ W → ℝ)) ^ k := by
  induction k with
  | zero => exact ⟨Empty, inferInstance, fun i => i.elim, fun i => i.elim, fun F => by simp⟩
  | succ k ih =>
    obtain ⟨ι, _, δ, m, h⟩ := ih
    obtain ⟨H, hH⟩ := tel_lin (V := V) (Finset.univ : Finset W)
    refine ⟨Option (W × ι), inferInstance, fun o => o.elim rho (fun p => (δ p.2).comp (H p.1)),
      fun o => o.elim 1 (fun p => X (Sum.inr p.1) * m p.2), fun F => ?_⟩
    have e1 : pull (zs (Finset.univ.map Function.Embedding.inr)) F = rho F • (1 : OO (V ⊕ W → ℝ)) := by
      rw [smd, mul_one]
      change _ = pull _ (pull _ F)
      rw [pull_pull]
      have : zs (Finset.univ.map (Function.Embedding.inr : W ↪ V ⊕ W)) = (exz V W).comp (inlp V W) := by
        ext1 x; funext k
        cases k <;> simp [zs_apply, inlp, exz]
      rw [this]
    have e2 : F - ∑ o : Option (W × ι), (o.elim rho (fun p => (δ p.2).comp (H p.1)) : OO (V ⊕ W → ℝ) →ₗ[RR V] RR V) F •
        (o.elim 1 (fun p => X (Sum.inr p.1) * m p.2) : OO (V ⊕ W → ℝ)) =
        ∑ w, X (Sum.inr w) * (H w F - ∑ i, δ i (H w F) • m i) := by
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      simp only [Option.elim, LinearMap.comp_apply, mul_sub, Finset.sum_sub_distrib]
      rw [← e1, ← hH F]
      have : ∀ w : W, ∑ i, δ i (H w F) • (X (Sum.inr w) * m i) = X (Sum.inr w) * ∑ i, δ i (H w F) • m i := by
        intro w; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (mul_smul_comm _ _ _).symm
      simp only [this]; ring
    rw [e2]
    refine Ideal.sum_mem _ fun w _ => ?_
    rw [pow_succ']
    exact Ideal.mul_mem_mul ((mem_max _).2 rfl) (h _)

/-- The ideal of all values of linear functionals on `F`. -/
noncomputable def tr (F : OO (V ⊕ W → ℝ)) : Ideal (RR V) := Ideal.span {r | ∃ δ : OO (V ⊕ W → ℝ) →ₗ[RR V] RR V, r = δ F}

lemma mem_tr (F : OO (V ⊕ W → ℝ)) : F ∈ (tr F).map (pull (inlp V W)) := by
  set I := (tr F).map (pull (inlp V W))
  have h : ∀ k, F ∈ I ⊔ IsLocalRing.maximalIdeal (OO (V ⊕ W → ℝ)) ^ k := by
    intro k
    obtain ⟨ι, _, δ, m, h⟩ := good (V := V) (W := W) k
    have e : F = ∑ i, δ i F • m i + (F - ∑ i, δ i F • m i) := by ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.sum_mem _ fun i _ => ?_)) (Ideal.mem_sup_right (h F))
    rw [smd]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨δ i, rfl⟩))
  have := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R := OO (V ⊕ W → ℝ)) (M := OO (V ⊕ W → ℝ) ⧸ I)
    (IsLocalRing.maximalIdeal _) (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Submodule.mem_bot (OO (V ⊕ W → ℝ)), ← this, Submodule.mem_iInf]
  intro k
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (h k)
  have e : Ideal.Quotient.mk I F = b • (1 : OO (V ⊕ W → ℝ) ⧸ I) := by
    rw [← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add, Algebra.smul_def, mul_one]; rfl
  rw [e]
  exact Submodule.smul_mem_smul hb Submodule.mem_top

lemma map_max {x : OO (V ⊕ W → ℝ)} (hx : x ∈ (IsLocalRing.maximalIdeal (RR V)).map (pull (inlp V W)))
    (δ : OO (V ⊕ W → ℝ) →ₗ[RR V] RR V) : δ x ∈ IsLocalRing.maximalIdeal (RR V) := by
  have h : ∀ s, δ (s * x) ∈ IsLocalRing.maximalIdeal (RR V) := by
    refine Submodule.span_induction (p := fun x _ => ∀ s, δ (s * x) ∈ IsLocalRing.maximalIdeal (RR V)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨r, hr, rfl⟩ s
      have : s * pull (inlp V W) r = r • s := by rw [smd, mul_comm]
      change δ (s * pull (inlp V W) r) ∈ _
      rw [this, map_smul]; exact Ideal.mul_mem_right _ _ hr
    · intro s; rw [mul_zero, map_zero]; exact Ideal.zero_mem _
    · intro x y _ _ h1 h2 s; rw [mul_add, map_add]; exact Ideal.add_mem _ (h1 s) (h2 s)
    · intro a x _ h s; rw [smul_eq_mul, ← mul_assoc]; exact h _
  simpa using h 1

noncomputable def inrp (V W : Type) [Fintype V] [Fintype W] : (V ⊕ W → ℝ) →L[ℝ] (W → ℝ) :=
  ContinuousLinearMap.pi fun v => ContinuousLinearMap.proj (Sum.inr v)

lemma vanish {x : OO (V ⊕ W → ℝ)} (hx : pull (ezr V W) x = 0) :
    x ∈ (IsLocalRing.maximalIdeal (RR V)).map (pull (inlp V W)) := by
  have h := tel (Finset.univ.map (Function.Embedding.inl : V ↪ V ⊕ W)) x
  have e : pull (zs (Finset.univ.map (Function.Embedding.inl : V ↪ V ⊕ W))) x = 0 := by
    have : zs (Finset.univ.map (Function.Embedding.inl : V ↪ V ⊕ W)) = (ezr V W).comp (inrp V W) := by
      ext1 x; funext k; cases k <;> simp [zs_apply, ezr, inrp]
    rw [this, ← pull_pull, hx, map_zero]
  rw [e, sub_zero] at h
  refine Ideal.span_le.2 ?_ h
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨v, _, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hk)
  exact Ideal.mem_map_of_mem (pull (inlp V W)) ((mem_max (X v)).2 rfl)

theorem expand_ring (F : OO (V ⊕ W → ℝ)) : ∃ (N : ℕ) (a : Fin N → RR V) (G : Fin N → OO (V ⊕ W → ℝ)),
    F = ∑ i, a i • G i ∧ ∀ v : Fin N → ℝ, v ≠ 0 → pull (ezr V W) (∑ i, cst (V → ℝ) (v i) • G i) ≠ 0 := by
  classical
  have hex : ∃ N : ℕ, ∃ a : Fin N → RR V, Ideal.span (range a) = tr F :=
    Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (tr F))
  obtain ⟨a, ha⟩ := Nat.find_spec hex
  have hmin := fun M (h : M < Nat.find hex) => Nat.find_min hex h
  generalize Nat.find hex = N at a ha hmin
  have hF := mem_tr F
  rw [← ha, Ideal.map_span, ← range_comp] at hF
  obtain ⟨G, hG⟩ := Ideal.mem_span_range_iff_exists_fun.1 hF
  have hG' : F = ∑ i, a i • G i := by
    rw [← hG]; exact Finset.sum_congr rfl fun i _ => by rw [smd, mul_comm]; rfl
  refine ⟨N, a, G, hG', fun v hv h0 => ?_⟩
  have h1 := fun δ => map_max (vanish h0) δ
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hv
  have hi0' : v i0 ≠ 0 := hi0
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := i0.pos; omega⟩
  let a' : Fin M → RR V := fun j => a (i0.succAbove j) - cst (V → ℝ) (v (i0.succAbove j) / v i0) * a i0
  have am : ∀ i, a i ∈ tr F := fun i => by rw [← ha]; exact Ideal.subset_span ⟨i, rfl⟩
  have le1 : Ideal.span (range a') ≤ tr F := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    exact Ideal.sub_mem _ (am _) (Ideal.mul_mem_left _ _ (am _))
  have le2 : tr F ≤ Ideal.span (range a') ⊔ IsLocalRing.maximalIdeal (RR V) • tr F := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨δ, rfl⟩
    let g : Fin (M+1) → ℝ := fun i => ev0 _ (δ (G i))
    have hg : ∑ i, v i * g i = 0 := by
      have := (mem_max _).1 (h1 δ)
      simpa [map_sum, map_smul, smul_eq_mul, map_mul, cst, ev0_gm] using this
    have e1 : δ F = ∑ i, cst (V → ℝ) (g i) * a i + ∑ i, (δ (G i) - cst (V → ℝ) (g i)) * a i := by
      rw [← Finset.sum_add_distrib]
      conv_lhs => rw [hG', map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; ring
    have cadd : ∀ x y : ℝ, cst (V → ℝ) (x + y) = cst (V → ℝ) x + cst (V → ℝ) y := fun _ _ => rfl
    have cmul : ∀ x y : ℝ, cst (V → ℝ) (x * y) = cst (V → ℝ) x * cst (V → ℝ) y := fun _ _ => rfl
    have csum : ∀ f : Fin M → ℝ, cst (V → ℝ) (∑ j, f j) = ∑ j, cst (V → ℝ) (f j) := by
      intro f; exact map_sum (⟨⟨cst (V → ℝ), rfl⟩, cadd⟩ : ℝ →+ RR V) f _
    have e2 : ∑ i, cst (V → ℝ) (g i) * a i = ∑ j, cst (V → ℝ) (g (i0.succAbove j)) * a' j := by
      rw [Fin.sum_univ_succAbove _ i0] at hg ⊢
      have : g i0 = - ∑ j, g (i0.succAbove j) * (v (i0.succAbove j) / v i0) := by
        have : ∑ j, g (i0.succAbove j) * (v (i0.succAbove j) / v i0) = (∑ j, v (i0.succAbove j) * g (i0.succAbove j)) / v i0 := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [this]; field_simp; linarith
      have c : cst (V → ℝ) (g i0) + ∑ j, cst (V → ℝ) (g (i0.succAbove j)) * cst (V → ℝ) (v (i0.succAbove j) / v i0) = 0 := by
        simp only [← cmul]
        rw [← csum, ← cadd, this, neg_add_cancel]; rfl
      simp only [a', mul_sub, Finset.sum_sub_distrib]
      have d : ∑ j, cst (V → ℝ) (g (i0.succAbove j)) * (cst (V → ℝ) (v (i0.succAbove j) / v i0) * a i0) =
          (∑ j, cst (V → ℝ) (g (i0.succAbove j)) * cst (V → ℝ) (v (i0.succAbove j) / v i0)) * a i0 := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [d]; linear_combination a i0 * c
    change δ F ∈ _
    rw [e1, e2]
    refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)))
      (Ideal.mem_sup_right (Submodule.sum_mem _ fun i _ => ?_))
    refine Submodule.smul_mem_smul ((mem_max _).2 ?_) (am i)
    rw [map_sub]; exact sub_self _
  have le3 : tr F ≤ Ideal.span (range a') :=
    Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian (tr F)) (IsLocalRing.maximalIdeal_le_jacobson _) le2
  exact hmin M (Nat.lt_succ_self M) ⟨a', le_antisymm le1 le3⟩

/-- Expansion with respect to the variables in `W`, with coefficients analytic in `V`. -/
theorem expand {F : (V ⊕ W → ℝ) → ℝ} (hF : AnalyticAt ℝ F 0) :
    ∃ (N : ℕ) (a : Fin N → (V → ℝ) → ℝ) (G : Fin N → (V ⊕ W → ℝ) → ℝ), (∀ i, AnalyticAt ℝ (a i) 0) ∧
      (∀ i, AnalyticAt ℝ (G i) 0) ∧ (∀ᶠ x in 𝓝 0, F x = ∑ i, a i (x ∘ Sum.inl) * G i x) ∧
      ∀ v : Fin N → ℝ, v ≠ 0 → ¬ ∀ᶠ y : W → ℝ in 𝓝 0, ∑ i, v i * G i (Sum.elim (0 : V → ℝ) y) = 0 := by
  obtain ⟨N, a, G, h1, h2⟩ := expand_ring (gm F hF)
  choose a' ha' ea using fun i => gm_surj (a i)
  choose G' hG' eG using fun i => gm_surj (G i)
  have e0 : ∀ y, ezr V W y = Sum.elim (0 : V → ℝ) y := by intro y; funext k; cases k <;> simp [ezr]
  have e1 : ∀ x, inlp V W x = x ∘ Sum.inl := fun x => rfl
  refine ⟨N, a', G', ha', hG', ?_, fun v hv hc => h2 v hv ?_⟩
  · have : gm F hF = ∑ i, pull (inlp V W) (gm (a' i) (ha' i)) * gm (G' i) (hG' i) := by
      rw [h1]; exact Finset.sum_congr rfl fun i _ => by rw [smd, ea, eG]
    simp only [pull_gm, gm_mul, gm_sum] at this
    exact gm_eq.1 this
  · have : ∑ i, cst (V → ℝ) (v i) • G i = ∑ i, pull (inlp V W) (gm (fun _ => v i) analyticAt_const) * gm (G' i) (hG' i) :=
      Finset.sum_congr rfl fun i _ => by rw [smd, eG]; rfl
    rw [this]
    simp only [pull_gm, gm_mul, gm_sum]
    rw [gm_zero, gm_eq]
    simpa only [e0] using hc
end trace

end OMA.Ran
end

/-! ### Part: Tfn -/
section
namespace OMA.Ran

open Filter Topology Set

def cube (ι : Type) : Set (ι → ℝ) := {x | ∀ i, x i ∈ Icc (-1:ℝ) 1}

open Classical in
/-- A function restricted to the cube and extended by zero. -/
noncomputable def res {ι : Type} (g : (ι → ℝ) → ℝ) (y : ι → ℝ) : ℝ := if y ∈ cube ι then g y else 0

/-- Functions built from coordinates, field operations, absolute value and restricted analytic functions. -/
inductive TF {V : Type} : ((V → ℝ) → ℝ) → Prop
  | coord (v : V) : TF (fun x => x v)
  | const (c : ℝ) : TF (fun _ => c)
  | add {f g : (V → ℝ) → ℝ} : TF f → TF g → TF (fun x => f x + g x)
  | mul {f g : (V → ℝ) → ℝ} : TF f → TF g → TF (fun x => f x * g x)
  | inv {f : (V → ℝ) → ℝ} : TF f → TF (fun x => (f x)⁻¹)
  | abs {f : (V → ℝ) → ℝ} : TF f → TF (fun x => |f x|)
  | an {ι : Type} (hι : Fintype ι) (g : (ι → ℝ) → ℝ) (hg : AnalyticOnNhd ℝ g (cube ι)) (t : ι → (V → ℝ) → ℝ) :
      (∀ i, TF (t i)) → TF (fun x => res g (fun i => t i x))

section
variable {V U : Type}

lemma TF.comp {f : (V → ℝ) → ℝ} (hf : TF f) {s : V → (U → ℝ) → ℝ} (hs : ∀ v, TF (s v)) :
    TF (fun x => f (fun v => s v x)) := by
  induction hf with
  | coord v => exact hs v
  | const c => exact .const c
  | add _ _ h1 h2 => exact h1.add h2
  | mul _ _ h1 h2 => exact h1.mul h2
  | inv _ h1 => exact h1.inv
  | abs _ h1 => exact h1.abs
  | an hι g hg t _ h => exact .an hι g hg _ h

lemma TF.neg {f : (V → ℝ) → ℝ} (hf : TF f) : TF (fun x => - f x) := by
  have := (TF.const (-1)).mul hf; simpa using this
lemma TF.sub {f g : (V → ℝ) → ℝ} (hf : TF f) (hg : TF g) : TF (fun x => f x - g x) := by
  have := hf.add hg.neg; simpa [sub_eq_add_neg] using this
lemma TF.sum {ι : Type} (s : Finset ι) {f : ι → (V → ℝ) → ℝ} (hf : ∀ i, TF (f i)) : TF (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using TF.const 0
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hf a).add ih

/-- Sets given by sign conditions on such functions. -/
def QS (S : Set (V → ℝ)) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (f : κ → (V → ℝ) → ℝ) (W : Set (κ → SignType)), (∀ j, TF (f j)) ∧
    S = {x | (fun j => SignType.sign (f j x)) ∈ W}

lemma QS.congr {S T : Set (V → ℝ)} (h : QS S) (e : ∀ x, x ∈ T ↔ x ∈ S) : QS T := by
  rwa [Set.ext e]

lemma QS.compl {S : Set (V → ℝ)} (h : QS S) : QS Sᶜ := by
  obtain ⟨κ, _, f, W, hf, rfl⟩ := h; exact ⟨κ, inferInstance, f, Wᶜ, hf, rfl⟩

lemma QS.inter {S T : Set (V → ℝ)} (h : QS S) (h' : QS T) : QS (S ∩ T) := by
  obtain ⟨κ, _, f, W, hf, rfl⟩ := h
  obtain ⟨κ', _, f', W', hf', rfl⟩ := h'
  exact ⟨κ ⊕ κ', inferInstance, Sum.elim f f', {s | (fun j => s (.inl j)) ∈ W ∧ (fun j => s (.inr j)) ∈ W'},
    fun j => by cases j; exacts [hf _, hf' _], rfl⟩

lemma QS.union {S T : Set (V → ℝ)} (h : QS S) (h' : QS T) : QS (S ∪ T) := by
  have := (h.compl.inter h'.compl).compl; rwa [← compl_union, compl_compl] at this

lemma QS.empty : QS (∅ : Set (V → ℝ)) := ⟨Empty, inferInstance, fun j => j.elim, ∅, fun j => j.elim, rfl⟩

lemma QS.biUnion {ι : Type} (s : Finset ι) {S : ι → Set (V → ℝ)} (h : ∀ i ∈ s, QS (S i)) : QS (⋃ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using QS.empty
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (by simp)).union (ih fun i hi => h i (by simp [hi]))

lemma QS.iUnion {ι : Type} [Fintype ι] {S : ι → Set (V → ℝ)} (h : ∀ i, QS (S i)) : QS (⋃ i, S i) := by
  have := QS.biUnion Finset.univ fun i _ => h i; simpa using this

lemma QS.iInter {ι : Type} [Fintype ι] {S : ι → Set (V → ℝ)} (h : ∀ i, QS (S i)) : QS (⋂ i, S i) := by
  have := (QS.iUnion fun i => (h i).compl).compl; rwa [compl_iUnion, iInter_congr fun i => compl_compl (S i)] at this

lemma QS.pre {S : Set (V → ℝ)} (h : QS S) {s : V → (U → ℝ) → ℝ} (hs : ∀ v, TF (s v)) :
    QS {x : U → ℝ | (fun v => s v x) ∈ S} := by
  obtain ⟨κ, _, f, W, hf, rfl⟩ := h
  exact ⟨κ, inferInstance, fun j x => f j (fun v => s v x), W, fun j => (hf j).comp hs, rfl⟩

lemma QS.sgn {f : (V → ℝ) → ℝ} (hf : TF f) (W : Set SignType) : QS {x | SignType.sign (f x) ∈ W} :=
  ⟨Unit, inferInstance, fun _ => f, {s | s () ∈ W}, fun _ => hf, rfl⟩
lemma QS.pos {f : (V → ℝ) → ℝ} (hf : TF f) : QS {x | 0 < f x} :=
  (QS.sgn hf {1}).congr fun x => by simp [sign_eq_one_iff]
lemma QS.le {f g : (V → ℝ) → ℝ} (hf : TF f) (hg : TF g) : QS {x | f x ≤ g x} :=
  (QS.pos (hf.sub hg)).compl.congr fun x => by simp
lemma QS.lt {f g : (V → ℝ) → ℝ} (hf : TF f) (hg : TF g) : QS {x | f x < g x} :=
  (QS.pos (hg.sub hf)).congr fun x => by simp

/-- Near 0 an analytic function agrees with one of our functions. -/
lemma local_tf [Fintype V] {f : (V → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ F, TF F ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ u : V → ℝ, (∀ i, |u i| ≤ ε) → F u = f u := by
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 hf.eventually_analyticAt
  have hc : ∀ x ∈ cube V, (r/2) • x ∈ Metric.ball (0 : V → ℝ) r := by
    intro x hx
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => abs_le.2 (hx i)
    nlinarith
  have hg : AnalyticOnNhd ℝ (fun x : V → ℝ => f ((r/2) • x)) (cube V) := by
    intro x hx
    exact AnalyticAt.comp' (g := f) (hB _ (hc x hx)) (((r/2) • ContinuousLinearMap.id ℝ (V → ℝ)).analyticAt x)
  refine ⟨_, TF.an inferInstance _ hg (fun i x => (r/2)⁻¹ * x i) fun i => (TF.const _).mul (TF.coord i), ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < r/2 by positivity)] with ε hε u hu
  have hm : (fun i => (r/2)⁻¹ * u i) ∈ cube V := by
    intro i
    rw [Set.mem_Icc, ← abs_le, abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
    exact (hu i).trans hε.2
  simp only [res]
  rw [if_pos hm]
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
end

end OMA.Ran
end

/-! ### Part: Loc -/
section
namespace OMA.Ran

open Filter Topology Set

/-- Local elimination of `n` variables for every family and every sign condition. -/
def PP (n : ℕ) : Prop := ∀ (V : Type) (_ : Fintype V) (κ : Type) (_ : Fintype κ) (F : κ → (V ⊕ Fin n → ℝ) → ℝ),
  (∀ j, AnalyticAt ℝ (F j) 0) → ∀ (W : Set (κ → SignType)), ∀ N0 ∈ 𝓝 (0 : V ⊕ Fin n → ℝ), ∃ N ∈ 𝓝 (0 : V ⊕ Fin n → ℝ), N ⊆ N0 ∧
    QS {u : V → ℝ | ∃ y : Fin n → ℝ, Sum.elim u y ∈ N ∧ (fun j => SignType.sign (F j (Sum.elim u y))) ∈ W}

/-- The same for families that do not vanish identically on the central fibre. -/
def PR (n : ℕ) : Prop := ∀ (V : Type) (_ : Fintype V) (κ : Type) (_ : Fintype κ) (F : κ → (V ⊕ Fin n → ℝ) → ℝ),
  (∀ j, AnalyticAt ℝ (F j) 0) → (∀ j, ¬ ∀ᶠ y : Fin n → ℝ in 𝓝 0, F j (Sum.elim (0 : V → ℝ) y) = 0) →
  ∀ (W : Set (κ → SignType)), ∀ N0 ∈ 𝓝 (0 : V ⊕ Fin n → ℝ), ∃ N ∈ 𝓝 (0 : V ⊕ Fin n → ℝ), N ⊆ N0 ∧
    QS {u : V → ℝ | ∃ y : Fin n → ℝ, Sum.elim u y ∈ N ∧ (fun j => SignType.sign (F j (Sum.elim u y))) ∈ W}

lemma box_nhds {V : Type} [Fintype V] {ε : ℝ} (h : 0 < ε) : {u : V → ℝ | ∀ i, |u i| ≤ ε} ∈ 𝓝 (0 : V → ℝ) := by
  filter_upwards [Metric.ball_mem_nhds (0 : V → ℝ) h] with u hu i
  rw [mem_ball_zero_iff] at hu
  exact (norm_le_pi_norm u i).trans hu.le

lemma elim_cont {V U : Type} : Continuous fun p : (V → ℝ) × (U → ℝ) => (Sum.elim p.1 p.2 : V ⊕ U → ℝ) := by
  refine continuous_pi fun k => ?_
  cases k <;> simp <;> fun_prop

/-- `x ↦ Sum.elim x 0` and friends as linear maps. -/
noncomputable def cl {K U : Type} [Fintype K] [Fintype U] (f : (K → ℝ) →ₗ[ℝ] (U → ℝ)) : (K → ℝ) →L[ℝ] (U → ℝ) :=
  LinearMap.toContinuousLinearMap f

lemma an_exz {V U : Type} [Fintype V] [Fintype U] {f : (V ⊕ U → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (fun u : V → ℝ => f (Sum.elim u 0)) 0 := by
  have := comp_an hf (exz V U)
  have e : ∀ x, exz V U x = Sum.elim x 0 := by intro x; funext k; cases k <;> simp [exz]
  simpa only [e] using this

lemma tf_family {V κ : Type} [Fintype V] [Finite κ] {f : κ → (V → ℝ) → ℝ} (hf : ∀ j, AnalyticAt ℝ (f j) 0) :
    ∃ F : κ → (V → ℝ) → ℝ, (∀ j, TF (F j)) ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ j, ∀ u : V → ℝ, (∀ i, |u i| ≤ ε) → F j u = f j u := by
  choose F h1 h2 using fun j => local_tf (hf j)
  exact ⟨F, h1, eventually_all.2 h2⟩

lemma small_box {V : Type} [Fintype V] {P : (V → ℝ) → Prop} (h : ∀ᶠ u in 𝓝 0, P u) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ u : V → ℝ, (∀ i, |u i| ≤ ε) → P u := by
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 h
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε u hu
  refine hB u ?_
  rw [mem_ball_zero_iff]
  exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hε.1.le).2 hu) hε.2

lemma qs_box {V : Type} [Fintype V] (ε : ℝ) : QS {u : V → ℝ | ∀ i, |u i| ≤ ε} :=
  (QS.iInter fun i : V => QS.le (TF.coord i).abs (TF.const ε)).congr fun x => by simp

theorem pp_zero : PP 0 := by
  intro V _ κ _ F hF W N0 hN0
  obtain ⟨G, hG, h1⟩ := tf_family fun j => an_exz (hF j)
  have h2 : ∀ᶠ u : V → ℝ in 𝓝 0, (Sum.elim u 0 : V ⊕ Fin 0 → ℝ) ∈ N0 := by
    have : Continuous fun u : V → ℝ => (Sum.elim u 0 : V ⊕ Fin 0 → ℝ) := elim_cont.comp (by fun_prop : Continuous fun u : V → ℝ => (u, (0 : Fin 0 → ℝ)))
    exact (this.tendsto' 0 0 (by funext k; cases k <;> rfl)).eventually hN0
  obtain ⟨ε, ⟨h1, h2⟩, h3⟩ := ((h1.and (small_box h2)).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := h3
  have y0 : ∀ y : Fin 0 → ℝ, y = 0 := fun y => Subsingleton.elim _ _
  refine ⟨{x | ∀ i, |x (Sum.inl i)| ≤ ε}, ?_, ?_, ?_⟩
  · have : Tendsto (fun x : V ⊕ Fin 0 → ℝ => x ∘ Sum.inl) (𝓝 0) (𝓝 0) :=
      (by fun_prop : Continuous fun x : V ⊕ Fin 0 → ℝ => x ∘ Sum.inl).tendsto' _ _ rfl
    exact this (box_nhds hε)
  · intro x hx
    have := h2 (x ∘ Sum.inl) hx
    have e : (Sum.elim (x ∘ Sum.inl) 0 : V ⊕ Fin 0 → ℝ) = x := by funext k; cases k with | inl v => rfl | inr i => exact i.elim0
    rwa [e] at this
  · refine ((qs_box ε).inter (⟨κ, inferInstance, G, W, hG, rfl⟩ : QS {x | (fun j => SignType.sign (G j x)) ∈ W})).congr fun u => ?_
    constructor
    · rintro ⟨y, hy, hW⟩
      have hy' : ∀ i, |u i| ≤ ε := hy
      refine ⟨hy', ?_⟩
      rw [y0 y] at hW
      simpa only [mem_setOf_eq, h1 _ u hy'] using hW
    · rintro ⟨hy, hW⟩
      have hy' : ∀ i, |u i| ≤ ε := hy
      refine ⟨0, hy, ?_⟩
      simpa only [mem_setOf_eq, h1 _ u hy'] using hW

/-- Tarski elimination for one variable in an interval, for monic polynomials with general coefficients. -/
lemma tarski {κ : Type} [Fintype κ] (d : κ → ℕ) (σ : κ → SignType) (δ : ℝ) (W : Set (κ → SignType)) :
    OMA.Per.SAK (RingHom.id ℝ) {c : (Σ j, Fin (d j)) → ℝ | ∃ t : ℝ, |t| ≤ δ ∧
      (fun j => σ j * SignType.sign (t ^ d j + ∑ i, c ⟨j, i⟩ * t ^ (i:ℕ))) ∈ W} := by
  let p : κ ⊕ Bool → MvPolynomial (Option (Σ j, Fin (d j))) ℝ := Sum.elim
    (fun j => MvPolynomial.X none ^ d j + ∑ i : Fin (d j), MvPolynomial.X (some ⟨j, i⟩) * MvPolynomial.X none ^ (i:ℕ))
    (fun b => if b then MvPolynomial.C δ - MvPolynomial.X none else MvPolynomial.C δ + MvPolynomial.X none)
  have h := OMA.Per.SAK.of_signs (f := RingHom.id ℝ) p
    {s | s (.inr true) ≠ -1 ∧ s (.inr false) ≠ -1 ∧ (fun j => σ j * s (.inl j)) ∈ W}
  have h2 := OMA.Per.proj_option _ h
  convert h2 using 1
  ext c
  simp only [mem_setOf_eq]
  refine exists_congr fun t => ?_
  have a : ∀ x : ℝ, SignType.sign x ≠ -1 ↔ 0 ≤ x := by
    intro x; rw [ne_eq, sign_eq_neg_one_iff, not_lt]
  simp only [a, p, Sum.elim_inl, Sum.elim_inr, if_true, Bool.false_eq_true, if_false, MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub,
    MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C, RingHom.id_apply,
    Option.elim]
  rw [abs_le, ← and_assoc]
  refine and_congr ?_ Iff.rfl
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem pr_succ (n : ℕ) (ih : PP n) : PR (n+1) := by
  classical
  intro V _ κ _ F hF hne W N0 hN0
  have ae : ∀ j, AnalyticAt ℝ (fun y : Fin (n+1) → ℝ => F j (Sum.elim (0 : V → ℝ) y)) 0 := by
    intro j
    have := comp_an (hF j) (ezr V (Fin (n+1)))
    have e : ∀ x, ezr V (Fin (n+1)) x = Sum.elim (0 : V → ℝ) x := by intro x; funext k; cases k <;> simp [ezr]
    simpa only [e] using this
  obtain ⟨e, he, hd⟩ := direction Finset.univ (fun j y => F j (Sum.elim (0 : V → ℝ) y)) (fun j _ => ae j) (fun j _ => hne j)
  obtain ⟨L, hL⟩ := coords (n := n) (by simp) he
  -- linear change of coordinates
  let Λ : ((V ⊕ Fin n → ℝ) × ℝ) →L[ℝ] (V ⊕ Fin (n+1) → ℝ) := ContinuousLinearMap.pi fun k => k.elim
    (fun v => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ⊕ Fin n => ℝ) (Sum.inl v)).comp (ContinuousLinearMap.fst ℝ _ _))
    (fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => ℝ) i).comp (L.toContinuousLinearMap.comp
      (((inrp V (Fin n)).comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _))))
  have hΛ : ∀ w t, Λ (w, t) = Sum.elim (w ∘ Sum.inl) (L (w ∘ Sum.inr, t)) := by
    intro w t; funext k; cases k <;> rfl
  let Λi : (V ⊕ Fin (n+1) → ℝ) → (V ⊕ Fin n → ℝ) × ℝ := fun x =>
    (Sum.elim (x ∘ Sum.inl) (L.symm (x ∘ Sum.inr)).1, (L.symm (x ∘ Sum.inr)).2)
  have cΛi : Continuous Λi := by
    have a : Continuous fun x : V ⊕ Fin (n+1) → ℝ => L.symm (x ∘ Sum.inr) := L.symm.continuous.comp (by fun_prop)
    exact (elim_cont.comp ((by fun_prop : Continuous fun x : V ⊕ Fin (n+1) → ℝ => x ∘ Sum.inl).prodMk (continuous_fst.comp a))).prodMk
      (continuous_snd.comp a)
  have Λi0 : Λi 0 = 0 := by
    have : L.symm ((0 : V ⊕ Fin (n+1) → ℝ) ∘ Sum.inr) = 0 := map_zero L.symm
    simp only [Λi, this]
    refine Prod.ext (funext fun k => by cases k <;> rfl) rfl
  have ΛΛi : ∀ x, Λ (Λi x) = x := by
    intro x; rw [hΛ]
    have : ((Sum.elim (x ∘ Sum.inl) (L.symm (x ∘ Sum.inr)).1 : V ⊕ Fin n → ℝ) ∘ Sum.inr, (L.symm (x ∘ Sum.inr)).2) = L.symm (x ∘ Sum.inr) := rfl
    rw [this, L.apply_symm_apply]
    funext k; cases k <;> rfl
  have Λi_e : ∀ u y' t, Λi (Sum.elim u (L (y', t))) = (Sum.elim u y', t) := by
    intro u y' t
    have : (Sum.elim u (L (y', t)) : V ⊕ Fin (n+1) → ℝ) ∘ Sum.inr = L (y', t) := rfl
    simp only [Λi, this, L.symm_apply_apply]; rfl
  have hH : ∀ j, AnalyticAt ℝ (fun z => F j (Λ z)) 0 := fun j => comp_an (hF j) Λ
  have hH0 : ∀ j, ¬ ∀ᶠ t in 𝓝 (0:ℝ), F j (Λ (0, t)) = 0 := by
    intro j hc
    refine hd j (Finset.mem_univ _) ?_
    filter_upwards [hc] with t ht
    rw [hΛ] at ht
    have a : L ((0 : V ⊕ Fin n → ℝ) ∘ Sum.inr, t) = t • e := by
      rw [← hL, ← map_smul]; congr 1; simp
    rw [a] at ht; exact ht
  choose d l U hl l0 hU U0 hP using fun j => wprep (hH j) (hH0 j)
  have g1 : ∀ᶠ z in 𝓝 (0 : (V ⊕ Fin n → ℝ) × ℝ), Λ z ∈ N0 ∧ ∀ j, SignType.sign (F j (Λ z)) =
      SignType.sign (U j 0) * SignType.sign (z.2 ^ d j + ∑ i, l j z.1 i * z.2 ^ (i:ℕ)) := by
    refine ((clm_tendsto Λ).eventually hN0).and (eventually_all.2 fun j => ?_)
    have s1 : ∀ᶠ z in 𝓝 (0 : (V ⊕ Fin n → ℝ) × ℝ), SignType.sign (U j z) = SignType.sign (U j 0) := by
      rcases lt_or_gt_of_ne (U0 j) with h | h
      · filter_upwards [(hU j).continuousAt.eventually_lt continuousAt_const h] with z hz
        rw [sign_neg h, sign_neg hz]
      · filter_upwards [continuousAt_const.eventually_lt (hU j).continuousAt h] with z hz
        rw [sign_pos h, sign_pos hz]
    filter_upwards [s1, hP j] with z h1 h2
    rw [h2, sign_mul, h1]
  have g1' : ∀ᶠ z in 𝓝 (0 : V ⊕ Fin n → ℝ) ×ˢ 𝓝 (0:ℝ), Λ z ∈ N0 ∧ ∀ j, SignType.sign (F j (Λ z)) =
      SignType.sign (U j 0) * SignType.sign (z.2 ^ d j + ∑ i, l j z.1 i * z.2 ^ (i:ℕ)) := by
    rw [← nhds_prod_eq]; exact g1
  obtain ⟨pa, ha, pb, hb, hab⟩ := Filter.eventually_prod_iff.1 g1'
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 hb
  let δ := r / 2
  have hδ : 0 < δ := by positivity
  have hb' : ∀ t : ℝ, |t| ≤ δ → pb t := fun t ht => hB t (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]; exact lt_of_le_of_lt ht (by simp only [δ]; linarith))
  obtain ⟨κ', _, p, Ws, hS⟩ := tarski d (fun j => SignType.sign (U j 0)) δ W
  let lam : (V ⊕ Fin n → ℝ) → (Σ j, Fin (d j)) → ℝ := fun w q => l q.1 w q.2
  have hlam : ∀ q, AnalyticAt ℝ (fun w => lam w q) 0 := fun q => analyticAt_pi_iff.1 (hl q.1) q.2
  let b : κ' → (V ⊕ Fin n → ℝ) → ℝ := fun k w => MvPolynomial.aeval (lam w) (p k)
  have hbA : ∀ k, AnalyticAt ℝ (b k) 0 := fun k => AnalyticAt.aeval_mvPolynomial hlam (p k)
  have hbW : ∀ w, (fun k => SignType.sign (b k w)) ∈ Ws ↔ ∃ t : ℝ, |t| ≤ δ ∧
      (fun j => SignType.sign (U j 0) * SignType.sign (t ^ d j + ∑ i, l j w i * t ^ (i:ℕ))) ∈ W := by
    intro w
    have := Set.ext_iff.1 hS (lam w)
    exact this.symm
  obtain ⟨N1, hN1, hN1a, hQ⟩ := ih V inferInstance κ' inferInstance b hbA Ws {w | pa w} ha
  refine ⟨{x | (Λi x).1 ∈ N1 ∧ |(Λi x).2| ≤ δ}, ?_, ?_, hQ.congr fun u => ?_⟩
  · have t1 : Tendsto Λi (𝓝 0) (𝓝 0) := cΛi.tendsto' _ _ Λi0
    have t2 : Tendsto (fun x => (Λi x).1) (𝓝 0) (𝓝 0) := (continuous_fst.tendsto' (0 : (V ⊕ Fin n → ℝ) × ℝ) 0 rfl).comp t1
    have t3 : Tendsto (fun x => (Λi x).2) (𝓝 0) (𝓝 0) := (continuous_snd.tendsto' (0 : (V ⊕ Fin n → ℝ) × ℝ) 0 rfl).comp t1
    filter_upwards [t2 hN1, t3 (Metric.ball_mem_nhds 0 hδ)] with x h1 h2
    refine ⟨h1, ?_⟩
    have : ‖(Λi x).2‖ < δ := by simpa using h2
    exact this.le
  · rintro x ⟨h1, h2⟩
    have := (hab (hN1a h1) (hb' _ h2)).1
    change Λ (Λi x) ∈ N0 at this
    rwa [ΛΛi] at this
  · constructor
    · rintro ⟨y, ⟨h1, h2⟩, h3⟩
      let y' := (L.symm y).1
      let t := (L.symm y).2
      have hy : y = L (y', t) := by simp [y', t]
      have e1 : Λi (Sum.elim u y) = (Sum.elim u y', t) := by rw [hy]; exact Λi_e u y' t
      rw [e1] at h1 h2
      refine ⟨y', h1, (hbW _).2 ⟨t, h2, ?_⟩⟩
      have := (hab (hN1a h1) (hb' _ h2)).2
      have e2 : Λ (Sum.elim u y', t) = Sum.elim u y := by rw [← e1, ΛΛi]
      simp only [e2] at this
      simpa only [this] using h3
    · rintro ⟨y', h1, h2⟩
      obtain ⟨t, ht, h3⟩ := (hbW _).1 h2
      refine ⟨L (y', t), ?_, ?_⟩
      · change (Λi _).1 ∈ N1 ∧ |(Λi _).2| ≤ δ
        rw [Λi_e]; exact ⟨h1, ht⟩
      · have := (hab (hN1a h1) (hb' _ ht)).2
        have e2 : Λ (Sum.elim u y', t) = Sum.elim u (L (y', t)) := by rw [hΛ]; rfl
        simp only [e2] at this
        simpa only [this] using h3

end OMA.Ran
end

/-! ### Part: Cor -/
section
namespace OMA.Ran

open Filter Topology Set

theorem pp_of_pr (n : ℕ) (ih : PR n) : PP n := by
  classical
  intro V _ κ _ F hF W N0 hN0
  choose M a G ha hG hE hI using fun j => expand (hF j)
  let I := Σ j, Fin (M j)
  obtain ⟨A, hA, hAε⟩ := tf_family (fun q : I => ha q.1 q.2)
  let ρ : κ → (V → ℝ) → ℝ := fun j u => ∑ i, |A ⟨j, i⟩ u|
  let v : (V → ℝ) → I → ℝ := fun u q => A q u * (ρ q.1 u)⁻¹
  have hρ : ∀ j, TF (ρ j) := fun j => TF.sum _ fun i => (hA _).abs
  have hv : ∀ q, TF (fun u => v u q) := fun q => (hA q).mul (hρ q.1).inv
  have ρ0 : ∀ j u, 0 ≤ ρ j u := fun j u => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have vn : ∀ j u, ρ j u ≠ 0 → ∑ i, |v u ⟨j, i⟩| = 1 := by
    intro j u h
    have : ∀ i, |v u ⟨j, i⟩| = |A ⟨j, i⟩ u| * (ρ j u)⁻¹ := by
      intro i; simp only [v]; rw [abs_mul, abs_inv, abs_of_nonneg (ρ0 j u)]
    simp only [this]
    rw [← Finset.sum_mul]; exact mul_inv_cancel₀ h
  have vb : ∀ u, v u ∈ Metric.closedBall (0 : I → ℝ) 1 := by
    intro u
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun q => ?_
    obtain ⟨j, i⟩ := q
    by_cases h : ρ j u = 0
    · simp [v, h]
    · rw [← vn j u h]
      exact Finset.single_le_sum (f := fun i => |v u ⟨j, i⟩|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  -- the neighbourhood on which everything is visible
  let U1 : Set (V ⊕ Fin n → ℝ) := {x | x ∈ N0 ∧ (∀ j, F j x = ∑ i, A ⟨j, i⟩ (x ∘ Sum.inl) * G j i x)}
  have hU1 : U1 ∈ 𝓝 0 := by
    have t : Tendsto (fun x : V ⊕ Fin n → ℝ => x ∘ Sum.inl) (𝓝 0) (𝓝 0) :=
      (by fun_prop : Continuous fun x : V ⊕ Fin n → ℝ => x ∘ Sum.inl).tendsto' _ _ rfl
    obtain ⟨ε, h1, h2⟩ := (hAε.and self_mem_nhdsWithin).exists
    filter_upwards [hN0, eventually_all.2 hE, t (box_nhds h2)] with x hx h3 h4
    refine ⟨hx, fun j => ?_⟩
    rw [h3 j]
    exact Finset.sum_congr rfl fun i _ => by rw [h1 ⟨j, i⟩ _ h4]
  have hU1m := mem_of_mem_nhds hU1
  -- projections from the larger space
  let P2 : ((V ⊕ I) ⊕ Fin n → ℝ) → (V ⊕ Fin n → ℝ) := fun x => Sum.elim (x ∘ Sum.inl ∘ Sum.inl) (x ∘ Sum.inr)
  have cP2 : Continuous P2 := elim_cont.comp (by fun_prop : Continuous fun x : (V ⊕ I) ⊕ Fin n → ℝ => (x ∘ Sum.inl ∘ Sum.inl, x ∘ Sum.inr))
  let pt : (V ⊕ Fin n → ℝ) → (I → ℝ) → ((V ⊕ I) ⊕ Fin n → ℝ) := fun x w => Sum.elim (Sum.elim (x ∘ Sum.inl) w) (x ∘ Sum.inr)
  have cpt : Continuous fun p : (V ⊕ Fin n → ℝ) × (I → ℝ) => pt p.1 p.2 := by
    have h1 : Continuous fun p : (V ⊕ Fin n → ℝ) × (I → ℝ) => ((p.1 ∘ Sum.inl, p.2) : (V → ℝ) × (I → ℝ)) := by fun_prop
    have h2 : Continuous fun p : (V ⊕ Fin n → ℝ) × (I → ℝ) => (p.1 ∘ Sum.inr : Fin n → ℝ) := by fun_prop
    exact elim_cont.comp ((elim_cont.comp h1).prodMk h2)
  have P2pt : ∀ x w, P2 (pt x w) = x := by intro x w; funext k; cases k <;> rfl
  have claim : ∀ v0 : I → ℝ, ∃ N' ∈ 𝓝 (pt 0 v0), N' ⊆ {x | P2 x ∈ U1} ∧
      QS {u : V → ℝ | ∃ y : Fin n → ℝ, pt (Sum.elim u y) (v u) ∈ N' ∧ (fun j => SignType.sign (F j (Sum.elim u y))) ∈ W} := by
    intro v0
    let Z : κ → Prop := fun j => ∀ i, v0 ⟨j, i⟩ = 0
    let H : κ → ((V ⊕ I) ⊕ Fin n → ℝ) → ℝ := fun j x =>
      if Z j then 1 else ∑ i, (x (Sum.inl (Sum.inr ⟨j, i⟩)) + v0 ⟨j, i⟩) * G j i (P2 x)
    have P2l : ∃ φ : ((V ⊕ I) ⊕ Fin n → ℝ) →L[ℝ] (V ⊕ Fin n → ℝ), ∀ x, φ x = P2 x :=
      ⟨ContinuousLinearMap.pi fun k => k.elim (fun v => ContinuousLinearMap.proj (Sum.inl (Sum.inl v))) (fun i => ContinuousLinearMap.proj (Sum.inr i)),
        fun x => by funext k; cases k <;> rfl⟩
    obtain ⟨φ, hφ⟩ := P2l
    have hH : ∀ j, AnalyticAt ℝ (H j) 0 := by
      intro j
      by_cases hz : Z j
      · have : H j = fun _ => 1 := by funext x; simp only [H, if_pos hz]
        rw [this]; exact analyticAt_const
      · have : H j = fun x => ∑ i, (x (Sum.inl (Sum.inr ⟨j, i⟩)) + v0 ⟨j, i⟩) * G j i (φ x) := by
          funext x; simp only [H, if_neg hz, hφ]
        rw [this]
        exact Finset.analyticAt_fun_sum _ fun i _ => ((coord_an _).add analyticAt_const).mul (comp_an (hG j i) φ)
    have hHn : ∀ j, ¬ ∀ᶠ y : Fin n → ℝ in 𝓝 0, H j (Sum.elim (0 : V ⊕ I → ℝ) y) = 0 := by
      intro j hc
      by_cases hz : Z j
      · obtain ⟨y, hy⟩ := hc.exists
        simp only [H, if_pos hz] at hy; exact one_ne_zero hy
      · refine hI j (fun i => v0 ⟨j, i⟩) (fun h => hz fun i => congrFun h i) ?_
        filter_upwards [hc] with y hy
        simp only [H, if_neg hz] at hy
        have : P2 (Sum.elim (0 : V ⊕ I → ℝ) y) = Sum.elim (0 : V → ℝ) y := by funext k; cases k <;> rfl
        simpa [this] using hy
    let N2 : Set ((V ⊕ I) ⊕ Fin n → ℝ) := {x | P2 x ∈ U1 ∧ ∀ j, Z j → ∑ i, |x (Sum.inl (Sum.inr ⟨j, i⟩))| < 1}
    have hN2 : N2 ∈ 𝓝 0 := by
      have t : Tendsto P2 (𝓝 0) (𝓝 0) := cP2.tendsto' _ _ (by funext k; cases k <;> rfl)
      refine Filter.inter_mem (t hU1) ?_
      refine eventually_all.2 fun j => ?_
      have c : Continuous fun x : (V ⊕ I) ⊕ Fin n → ℝ => ∑ i, |x (Sum.inl (Sum.inr ⟨j, i⟩))| := by fun_prop
      have := c.continuousAt.eventually_lt (continuousAt_const (y := (1:ℝ))) (x₀ := 0) (by simp)
      filter_upwards [this] with x hx _ using hx
    obtain ⟨N3, hN3, hN3s, hQ⟩ := ih (V ⊕ I) inferInstance κ inferInstance H hH hHn
      {s | (fun j => if Z j then 0 else s j) ∈ W} N2 hN2
    have es : ∀ x w, pt x w - pt 0 v0 = pt x (w - v0) := by
      intro x w; funext k
      rcases k with (k | k) | k <;> simp [pt]
    refine ⟨{x | x - pt 0 v0 ∈ N3}, ?_, ?_, ?_⟩
    · have : Tendsto (fun x => x - pt 0 v0) (𝓝 (pt 0 v0)) (𝓝 0) :=
        (by fun_prop : Continuous fun x : (V ⊕ I) ⊕ Fin n → ℝ => x - pt 0 v0).tendsto' _ _ (sub_self _)
      exact this hN3
    · intro x hx
      have h1 := (hN3s hx).1
      have : P2 (x - pt 0 v0) = P2 x := by funext k; cases k <;> simp [P2, pt]
      rwa [this] at h1
    · have hs : ∀ q : V ⊕ I, TF (fun u : V → ℝ => (Sum.elim u (v u - v0) : V ⊕ I → ℝ) q) := by
        intro q; cases q with
        | inl k => exact TF.coord k
        | inr q => exact (hv q).sub (TF.const _)
      refine (hQ.pre hs).congr fun u => ?_
      refine exists_congr fun y => ?_
      have e1 : pt (Sum.elim u y) (v u) - pt 0 v0 = Sum.elim (Sum.elim u (v u - v0)) y := by rw [es]; rfl
      simp only [mem_setOf_eq, e1]
      refine and_congr_right fun hm => ?_
      have hm2 := hN3s hm
      have p2 : P2 (Sum.elim (Sum.elim u (v u - v0)) y) = Sum.elim u y := by funext k; cases k <;> rfl
      have hF2 := hm2.1.2
      rw [p2] at hF2
      have key : (fun j => SignType.sign (F j (Sum.elim u y))) =
          fun j => if Z j then 0 else SignType.sign (H j (Sum.elim (Sum.elim u (v u - v0)) y)) := by
        funext j
        have hFj : F j (Sum.elim u y) = ∑ i, A ⟨j, i⟩ u * G j i (Sum.elim u y) := hF2 j
        have zero : ρ j u = 0 → F j (Sum.elim u y) = 0 := by
          intro h
          rw [hFj]
          refine Finset.sum_eq_zero fun i _ => ?_
          have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (A ⟨j, i⟩ u)).1 h i (Finset.mem_univ i)
          rw [abs_eq_zero.1 this, zero_mul]
        by_cases hz : Z j
        · rw [if_pos hz, zero, sign_zero]
          by_contra h
          have h1 := vn j u h
          have h2 := hm2.2 j hz
          have : ∀ i, (Sum.elim (Sum.elim u (v u - v0)) y : (V ⊕ I) ⊕ Fin n → ℝ) (Sum.inl (Sum.inr ⟨j, i⟩)) = v u ⟨j, i⟩ := by
            intro i; change v u ⟨j, i⟩ - v0 ⟨j, i⟩ = _; rw [hz i, sub_zero]
          simp only [this] at h2
          linarith
        · rw [if_neg hz]
          have hHj : H j (Sum.elim (Sum.elim u (v u - v0)) y) = ∑ i, v u ⟨j, i⟩ * G j i (Sum.elim u y) := by
            simp only [H, if_neg hz, p2]
            refine Finset.sum_congr rfl fun i _ => ?_
            change (v u ⟨j, i⟩ - v0 ⟨j, i⟩ + v0 ⟨j, i⟩) * _ = _
            rw [sub_add_cancel]
          rw [hHj]
          by_cases h : ρ j u = 0
          · rw [zero h]; congr 1; symm
            refine Finset.sum_eq_zero fun i _ => ?_
            simp [v, h]
          · have hp : 0 < ρ j u := lt_of_le_of_ne (ρ0 j u) (Ne.symm h)
            have : F j (Sum.elim u y) = ρ j u * ∑ i, v u ⟨j, i⟩ * G j i (Sum.elim u y) := by
              rw [hFj, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [v]; field_simp
            rw [this, sign_mul, sign_pos hp, one_mul]
      rw [key]
  choose N' hN' hsub hQ using claim
  have hcov : ∀ᶠ x in 𝓝 (0 : V ⊕ Fin n → ℝ), ∃ t : Finset (I → ℝ), True := Eventually.of_forall fun _ => ⟨∅, trivial⟩
  obtain ⟨t, ht⟩ : ∃ t : Finset (I → ℝ), ∀ w ∈ Metric.closedBall (0 : I → ℝ) 1, ∃ v0 ∈ t, N' v0 ∈ 𝓝 (pt 0 w) := by
    have hc := (isCompact_closedBall (0 : I → ℝ) 1)
    have cw : Continuous fun w => pt 0 w := cpt.comp (by fun_prop : Continuous fun w : I → ℝ => ((0 : V ⊕ Fin n → ℝ), w))
    obtain ⟨t, _, ht⟩ := hc.elim_nhds_subcover (fun v0 => {w | N' v0 ∈ 𝓝 (pt 0 w)}) fun v0 _ =>
      cw.continuousAt.eventually (eventually_mem_nhds_iff.2 (hN' v0))
    refine ⟨t, fun w hw => ?_⟩
    obtain ⟨v0, h1, h2⟩ := mem_iUnion₂.1 (ht hw)
    exact ⟨v0, h1, h2⟩
  have tube : ∀ᶠ x in 𝓝 (0 : V ⊕ Fin n → ℝ), ∀ w ∈ Metric.closedBall (0 : I → ℝ) 1, ∃ v0 ∈ t, pt x w ∈ N' v0 := by
    refine (isCompact_closedBall (0 : I → ℝ) 1).eventually_forall_of_forall_eventually fun w hw => ?_
    obtain ⟨v0, h1, h2⟩ := ht w hw
    have c : Tendsto (fun p : (V ⊕ Fin n → ℝ) × (I → ℝ) => pt p.1 p.2) (𝓝 (0, w)) (𝓝 (pt 0 w)) := cpt.tendsto (0, w)
    filter_upwards [c h2] with p hp using ⟨v0, h1, hp⟩
  refine ⟨{x | ∃ v0 ∈ t, pt x (v (x ∘ Sum.inl)) ∈ N' v0}, ?_, ?_, ?_⟩
  · filter_upwards [tube] with x hx using hx _ (vb _)
  · rintro x ⟨v0, _, hx⟩
    have := hsub v0 hx
    have h2 : P2 (pt x (v (x ∘ Sum.inl))) ∈ U1 := this
    rw [P2pt] at h2; exact h2.1
  · refine (QS.biUnion t fun v0 _ => hQ v0).congr fun u => ?_
    simp only [mem_iUnion, mem_setOf_eq, exists_prop]
    constructor
    · rintro ⟨y, ⟨v0, h1, h2⟩, h3⟩; exact ⟨v0, h1, y, h2, h3⟩
    · rintro ⟨v0, h1, y, h2, h3⟩; exact ⟨y, ⟨v0, h1, h2⟩, h3⟩

theorem pp_all : ∀ n, PP n := by
  intro n
  induction n with
  | zero => exact pp_zero
  | succ n ih => exact pp_of_pr _ (pr_succ n ih)

/-- Elimination over the compact cube. -/
theorem glob (n : ℕ) {V κ : Type} [Fintype V] [Fintype κ] (F : κ → (V ⊕ Fin n → ℝ) → ℝ)
    (hF : ∀ j, AnalyticOnNhd ℝ (F j) (cube (V ⊕ Fin n))) (W : Set (κ → SignType)) :
    QS {u : V → ℝ | ∃ y : Fin n → ℝ, Sum.elim u y ∈ cube (V ⊕ Fin n) ∧ (fun j => SignType.sign (F j (Sum.elim u y))) ∈ W} := by
  classical
  have hc : IsCompact (cube (V ⊕ Fin n)) := by
    have : cube (V ⊕ Fin n) = Set.pi univ fun _ => Icc (-1:ℝ) 1 := by ext x; simp only [cube, mem_setOf_eq, Set.mem_pi, mem_univ, true_implies]
    rw [this]; exact isCompact_univ_pi fun _ => isCompact_Icc
  have key : ∀ x0 ∈ cube (V ⊕ Fin n), ∃ N ∈ 𝓝 x0, QS {u : V → ℝ | ∃ y : Fin n → ℝ, Sum.elim u y ∈ N ∧
      Sum.elim u y ∈ cube (V ⊕ Fin n) ∧ (fun j => SignType.sign (F j (Sum.elim u y))) ∈ W} := by
    intro x0 hx0
    let H : κ ⊕ ((V ⊕ Fin n) × Bool) → (V ⊕ Fin n → ℝ) → ℝ := Sum.elim (fun j x => F j (x + x0))
      (fun p x => if p.2 then 1 - (x p.1 + x0 p.1) else 1 + (x p.1 + x0 p.1))
    have hH : ∀ j, AnalyticAt ℝ (H j) 0 := by
      rintro (j | ⟨k, b⟩)
      · exact AnalyticAt.comp' (g := F j) (by rw [zero_add]; exact hF j x0 hx0) (analyticAt_id.add analyticAt_const)
      · cases b
        · exact analyticAt_const.add ((coord_an k).add analyticAt_const)
        · exact analyticAt_const.sub ((coord_an k).add analyticAt_const)
    obtain ⟨N, hN, _, hQ⟩ := pp_all n V inferInstance _ inferInstance H hH
      {s | (∀ p, s (.inr p) ≠ -1) ∧ (fun j => s (.inl j)) ∈ W} univ univ_mem
    have a : ∀ x : ℝ, SignType.sign x ≠ -1 ↔ 0 ≤ x := by
      intro x; rw [ne_eq, sign_eq_neg_one_iff, not_lt]
    refine ⟨{x | x - x0 ∈ N}, ?_, ?_⟩
    · have : Tendsto (fun x => x - x0) (𝓝 x0) (𝓝 0) :=
        (by fun_prop : Continuous fun x : V ⊕ Fin n → ℝ => x - x0).tendsto' _ _ (sub_self _)
      exact this hN
    · have hs : ∀ k : V, TF (fun u : V → ℝ => u k - x0 (Sum.inl k)) := fun k => (TF.coord k).sub (TF.const _)
      refine (hQ.pre hs).congr fun u => ?_
      have e : ∀ y y' : Fin n → ℝ, y' = y - x0 ∘ Sum.inr →
          (Sum.elim (fun k => u k - x0 (Sum.inl k)) y' : V ⊕ Fin n → ℝ) = Sum.elim u y - x0 := by
        rintro y _ rfl; funext k; cases k <;> rfl
      have e2 : ∀ y : Fin n → ℝ, ((∀ p, SignType.sign (H (.inr p) (Sum.elim u y - x0)) ≠ -1) ∧
          (fun j => SignType.sign (H (.inl j) (Sum.elim u y - x0))) ∈ W) ↔
          (Sum.elim u y ∈ cube (V ⊕ Fin n) ∧ (fun j => SignType.sign (F j (Sum.elim u y))) ∈ W) := by
        intro y
        simp only [H, Sum.elim_inl, Sum.elim_inr, sub_add_cancel, a, Pi.sub_apply]
        refine and_congr ?_ Iff.rfl
        constructor
        · intro h k
          have h1 := h (k, true); have h2 := h (k, false)
          simp at h1 h2
          constructor <;> linarith
        · rintro h ⟨k, b⟩
          have := h k
          cases b <;> simp <;> linarith [this.1, this.2]
      constructor
      · rintro ⟨y, h1, h2⟩
        refine ⟨y - x0 ∘ Sum.inr, ?_⟩
        rw [e y _ rfl]
        exact ⟨h1, (e2 y).2 h2⟩
      · rintro ⟨y', h1, h2⟩
        have := e (y' + x0 ∘ Sum.inr) y' (by simp)
        rw [this] at h1 h2
        exact ⟨y' + x0 ∘ Sum.inr, h1, (e2 _).1 h2⟩
  choose! N hN hQ using key
  obtain ⟨t, hts, ht⟩ := hc.elim_nhds_subcover N hN
  refine (QS.biUnion t fun x0 h => hQ x0 (hts x0 h)).congr fun u => ?_
  simp only [mem_iUnion, mem_setOf_eq, exists_prop]
  constructor
  · rintro ⟨y, h1, h2⟩
    obtain ⟨x0, h3, h4⟩ := mem_iUnion₂.1 (ht h1)
    exact ⟨x0, h3, y, h4, h1, h2⟩
  · rintro ⟨x0, _, y, _, h1, h2⟩; exact ⟨y, h1, h2⟩

end OMA.Ran
end

/-! ### Part: Flt -/
section
namespace OMA.Ran

open Filter Topology Set

lemma cube_compact (ι : Type) : IsCompact (cube ι) := by
  have : cube ι = Set.pi univ fun _ => Icc (-1:ℝ) 1 := by ext x; simp only [cube, mem_setOf_eq, Set.mem_pi, mem_univ, true_implies]
  rw [this]; exact isCompact_univ_pi fun _ => isCompact_Icc

/-- Basic sets: polynomial conditions and graphs of analytic functions over the cube. -/
inductive BB {V : Type} : Set (V → ℝ) → Prop
  | poly (p : MvPolynomial V ℝ) : BB {x | 0 < MvPolynomial.eval x p}
  | an {ι : Type} (hι : Fintype ι) (σ : ι → V) (v : V) (g : (ι → ℝ) → ℝ) (hg : AnalyticOnNhd ℝ g (cube ι)) :
      BB {x | (fun i => x (σ i)) ∈ cube ι ∧ x v = g (fun i => x (σ i))}
  | compl {S : Set (V → ℝ)} : BB S → BB Sᶜ
  | inter {S T : Set (V → ℝ)} : BB S → BB T → BB (S ∩ T)

section
variable {V U : Type}

lemma BB.congr {S T : Set (V → ℝ)} (h : BB S) (e : ∀ x, x ∈ T ↔ x ∈ S) : BB T := by rwa [Set.ext e]
lemma BB.union {S T : Set (V → ℝ)} (h : BB S) (h' : BB T) : BB (S ∪ T) := by
  have := (h.compl.inter h'.compl).compl; rwa [← compl_union, compl_compl] at this
lemma BB.empty : BB (∅ : Set (V → ℝ)) := (BB.poly 0).congr fun x => by simp
lemma BB.biUnion {ι : Type} (s : Finset ι) {S : ι → Set (V → ℝ)} (h : ∀ i ∈ s, BB (S i)) : BB (⋃ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BB.empty
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (by simp)).union (ih fun i hi => h i (by simp [hi]))
lemma BB.iInter {ι : Type} [Fintype ι] {S : ι → Set (V → ℝ)} (h : ∀ i, BB (S i)) : BB (⋂ i, S i) := by
  have := (BB.biUnion Finset.univ fun i _ => (h i).compl).compl
  refine this.congr fun x => by simp
lemma BB.zero (p : MvPolynomial V ℝ) : BB {x | MvPolynomial.eval x p = 0} :=
  ((BB.poly p).compl.inter (BB.poly (-p)).compl).congr fun x => by
    simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff, map_neg, not_lt, Left.neg_nonpos_iff]
    exact ⟨fun h => by rw [h]; simp, fun h => le_antisymm h.1 h.2⟩

lemma BB.pre {S : Set (V → ℝ)} (h : BB S) (e : V → U) : BB {x : U → ℝ | (fun v => x (e v)) ∈ S} := by
  induction h with
  | poly p =>
    refine (BB.poly (MvPolynomial.rename e p)).congr fun x => ?_
    change 0 < MvPolynomial.eval (fun v => x (e v)) p ↔ 0 < MvPolynomial.eval x (MvPolynomial.rename e p)
    rw [MvPolynomial.eval_rename]; rfl
  | an hι σ v g hg => exact BB.an hι (fun i => e (σ i)) (e v) g hg
  | compl _ h => exact h.compl
  | inter _ _ h h' => exact h.inter h'

lemma BB.signs {κ : Type} [Fintype κ] (v : κ → V) (W : Set (κ → SignType)) :
    BB {x : V → ℝ | (fun j => SignType.sign (x (v j))) ∈ W} := by
  classical
  have one : ∀ (k : V) (s : SignType), BB {x : V → ℝ | SignType.sign (x k) = s} := by
    intro k s
    rcases OMA.Per.signType_cases s with rfl | rfl | rfl
    · exact (BB.zero (MvPolynomial.X k)).congr fun x => by simp [sign_eq_zero_iff]
    · exact (BB.poly (MvPolynomial.X k)).congr fun x => by simp [sign_eq_one_iff]
    · exact (BB.poly (-MvPolynomial.X k)).congr fun x => by simp [sign_eq_neg_one_iff]
  refine (BB.biUnion (Finset.univ.filter fun w : κ → SignType => w ∈ W) fun w _ => BB.iInter fun j => one (v j) (w j)).congr fun x => ?_
  simp only [mem_setOf_eq, Finset.mem_filter, Finset.mem_univ, true_and, mem_iUnion, mem_iInter, exists_prop]
  exact ⟨fun h => ⟨_, h, fun j => rfl⟩, fun ⟨w, hw, h⟩ => by rwa [← funext h] at hw⟩

lemma BB.cubes {ι : Type} [Fintype ι] (v : ι → V) : BB {x : V → ℝ | (fun i => x (v i)) ∈ cube ι} := by
  have h1 : ∀ k : V, BB {x : V → ℝ | x k ≤ 1} := fun k =>
    (BB.poly (MvPolynomial.X k - 1 : MvPolynomial V ℝ)).compl.congr fun x => by simp
  have h2 : ∀ k : V, BB {x : V → ℝ | -1 ≤ x k} := fun k =>
    (BB.poly (-1 - MvPolynomial.X k : MvPolynomial V ℝ)).compl.congr fun x => by simp
  refine (BB.iInter fun i : ι => (h2 (v i)).inter (h1 (v i))).congr fun x => ?_
  simp only [mem_iInter, mem_inter_iff, mem_setOf_eq]
  exact Iff.rfl

/-- Projections of basic sets. -/
def ES (S : Set (V → ℝ)) : Prop := ∃ (U : Type) (_ : Fintype U) (B : Set (V ⊕ U → ℝ)), BB B ∧ S = {x | ∃ w : U → ℝ, Sum.elim x w ∈ B}

lemma ES.congr {S T : Set (V → ℝ)} (h : ES S) (e : ∀ x, x ∈ T ↔ x ∈ S) : ES T := by rwa [Set.ext e]

lemma ES.of {S : Set (V → ℝ)} (h : BB S) : ES S :=
  ⟨Empty, inferInstance, _, h.pre Sum.inl, Set.ext fun x => ⟨fun hx => ⟨fun i => i.elim, hx⟩, fun ⟨_, hx⟩ => hx⟩⟩

lemma ES.pre {S : Set (V → ℝ)} (h : ES S) (e : V → U) : ES {x : U → ℝ | (fun v => x (e v)) ∈ S} := by
  obtain ⟨I, _, B, hB, rfl⟩ := h
  refine ⟨I, inferInstance, _, hB.pre (Sum.map e id), ?_⟩
  ext x
  simp only [mem_setOf_eq]
  refine exists_congr fun w => ?_
  have : (fun v => (Sum.elim x w : U ⊕ I → ℝ) (Sum.map e id v)) = Sum.elim (fun v => x (e v)) w := by funext k; cases k <;> rfl
  rw [this]

lemma ES.inter {S T : Set (V → ℝ)} (h : ES S) (h' : ES T) : ES (S ∩ T) := by
  obtain ⟨I, _, B, hB, rfl⟩ := h
  obtain ⟨I', _, B', hB', rfl⟩ := h'
  refine ⟨I ⊕ I', inferInstance, _, (hB.pre (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl))).inter (hB'.pre (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))), ?_⟩
  ext x
  have a : ∀ w : I ⊕ I' → ℝ, (fun v => (Sum.elim x w : V ⊕ (I ⊕ I') → ℝ) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) v)) = Sum.elim x (w ∘ Sum.inl) := by
    intro w; funext k; cases k <;> rfl
  have b : ∀ w : I ⊕ I' → ℝ, (fun v => (Sum.elim x w : V ⊕ (I ⊕ I') → ℝ) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr) v)) = Sum.elim x (w ∘ Sum.inr) := by
    intro w; funext k; cases k <;> rfl
  simp only [mem_inter_iff, mem_setOf_eq, a, b]
  constructor
  · rintro ⟨⟨w, h⟩, ⟨w', h'⟩⟩; exact ⟨Sum.elim w w', h, h'⟩
  · rintro ⟨w, h, h'⟩; exact ⟨⟨_, h⟩, ⟨_, h'⟩⟩

lemma ES.biInter {ι : Type} (s : Finset ι) {S : ι → Set (V → ℝ)} (h : ∀ i ∈ s, ES (S i)) : ES (⋂ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (ES.of BB.empty.compl).congr fun x => by simp
  | insert a s ha ih =>
    rw [Finset.set_biInter_insert]
    exact (h a (by simp)).inter (ih fun i hi => h i (by simp [hi]))

lemma ES.ex [Fintype U] {S : Set (V ⊕ U → ℝ)} (h : ES S) : ES {x : V → ℝ | ∃ y : U → ℝ, Sum.elim x y ∈ S} := by
  obtain ⟨I, _, B, hB, rfl⟩ := h
  refine ⟨U ⊕ I, inferInstance, _, hB.pre (Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (Sum.inr ∘ Sum.inr)), ?_⟩
  ext x
  have a : ∀ w : U ⊕ I → ℝ, (fun v => (Sum.elim x w : V ⊕ (U ⊕ I) → ℝ) (Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (Sum.inr ∘ Sum.inr) v)) =
      Sum.elim (Sum.elim x (w ∘ Sum.inl)) (w ∘ Sum.inr) := by
    intro w; funext k; rcases k with (k | k) | k <;> rfl
  simp only [mem_setOf_eq, a]
  constructor
  · rintro ⟨y, w, h⟩; exact ⟨Sum.elim y w, h⟩
  · rintro ⟨w, h⟩; exact ⟨_, _, h⟩

/-- The graph of a function is a projection of a basic set. -/
def GG (f : (V → ℝ) → ℝ) : Prop := ES {x : V ⊕ Unit → ℝ | x (.inr ()) = f (fun v => x (.inl v))}

lemma GG.subst {ι : Type} [Fintype ι] {t : ι → (V → ℝ) → ℝ} (ht : ∀ i, GG (t i)) {R : Set (V ⊕ ι → ℝ)} (hR : BB R) :
    ES {x : V → ℝ | Sum.elim x (fun i => t i x) ∈ R} := by
  have h1 : ∀ i, ES {x : V ⊕ ι → ℝ | x (.inr i) = t i (fun v => x (.inl v))} := fun i =>
    ES.pre (ht i) (Sum.elim Sum.inl (fun _ => Sum.inr i))
  refine (((ES.biInter Finset.univ fun i _ => h1 i).inter (ES.of hR)).ex).congr fun x => ?_
  simp only [Finset.mem_univ, iInter_true, mem_setOf_eq, mem_inter_iff, mem_iInter, Sum.elim_inr, Sum.elim_inl]
  constructor
  · intro h; exact ⟨_, fun i => rfl, h⟩
  · rintro ⟨y, h1, h2⟩
    have : y = fun i => t i x := funext h1
    rwa [this] at h2

lemma GG.rel {ι : Type} [Fintype ι] {t : ι → (V → ℝ) → ℝ} (ht : ∀ i, GG (t i)) {R : Set ((V ⊕ Unit) ⊕ ι → ℝ)} (hR : BB R)
    {f : (V → ℝ) → ℝ} (h : ∀ (x : V → ℝ) (z : ℝ), z = f x ↔ (Sum.elim (Sum.elim x fun _ => z) (fun i => t i x) : (V ⊕ Unit) ⊕ ι → ℝ) ∈ R) :
    GG f := by
  have h1 : ∀ i, GG (fun x : V ⊕ Unit → ℝ => t i (fun v => x (.inl v))) := fun i =>
    (ES.pre (ht i) (Sum.map Sum.inl id)).congr fun x => Iff.rfl
  refine (GG.subst h1 hR).congr fun x => ?_
  have := h (fun v => x (.inl v)) (x (.inr ()))
  have e : (Sum.elim (fun v => x (.inl v)) fun _ => x (.inr ()) : V ⊕ Unit → ℝ) = x := by funext k; cases k <;> rfl
  rw [e] at this
  exact this

lemma TF.graph {f : (V → ℝ) → ℝ} (hf : TF f) : GG f := by
  induction hf with
  | coord v =>
    exact (ES.of (BB.zero (MvPolynomial.X (.inr ()) - MvPolynomial.X (.inl v)))).congr fun x => by simp [sub_eq_zero]
  | const c =>
    exact (ES.of (BB.zero (MvPolynomial.X (.inr ()) - MvPolynomial.C c))).congr fun x => by simp [sub_eq_zero]
  | @add f g _ _ h1 h2 =>
    refine GG.rel (ι := Bool) (t := fun b => if b then f else g) (fun b => by cases b; exacts [h2, h1])
      (BB.zero (MvPolynomial.X (.inl (.inr ())) - (MvPolynomial.X (.inr true) + MvPolynomial.X (.inr false)))) fun x z => ?_
    simp [sub_eq_zero]
  | @mul f g _ _ h1 h2 =>
    refine GG.rel (ι := Bool) (t := fun b => if b then f else g) (fun b => by cases b; exacts [h2, h1])
      (BB.zero (MvPolynomial.X (.inl (.inr ())) - (MvPolynomial.X (.inr true) * MvPolynomial.X (.inr false)))) fun x z => ?_
    simp [sub_eq_zero]
  | @inv f _ h1 =>
    refine GG.rel (ι := Unit) (t := fun _ => f) (fun _ => h1)
      ((BB.zero (MvPolynomial.X (.inl (.inr ())) * MvPolynomial.X (.inr ()) - 1)).union
        ((BB.zero (MvPolynomial.X (.inl (.inr ())))).inter (BB.zero (MvPolynomial.X (.inr ()))))) fun x z => ?_
    simp only [mem_union, mem_inter_iff, mem_setOf_eq, map_sub, map_mul, MvPolynomial.eval_X, map_one, Sum.elim_inl, Sum.elim_inr, sub_eq_zero]
    constructor
    · rintro rfl
      by_cases h : f x = 0
      · right; simp [h]
      · left; exact inv_mul_cancel₀ h
    · rintro (h | ⟨h1, h2⟩)
      · exact eq_inv_of_mul_eq_one_left h
      · rw [h1, h2, inv_zero]
  | @abs f _ h1 =>
    refine GG.rel (ι := Unit) (t := fun _ => f) (fun _ => h1)
      (((BB.zero (MvPolynomial.X (.inl (.inr ())) - MvPolynomial.X (.inr ()))).inter (BB.poly (-MvPolynomial.X (.inr ()))).compl).union
        ((BB.zero (MvPolynomial.X (.inl (.inr ())) + MvPolynomial.X (.inr ()))).inter (BB.poly (-MvPolynomial.X (.inr ()))))) fun x z => ?_
    simp only [mem_union, mem_inter_iff, mem_setOf_eq, map_sub, map_add, map_neg, mem_compl_iff, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro rfl
      rcases le_or_gt 0 (f x) with h | h
      · left; rw [abs_of_nonneg h]; constructor <;> linarith
      · right; rw [abs_of_neg h]; constructor <;> linarith
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
  | @an ι hι g hg t _ h1 =>
    have hc : BB {x : (V ⊕ Unit) ⊕ ι → ℝ | (fun i => x (.inr i)) ∈ cube ι} := by
      exact BB.cubes Sum.inr
    refine GG.rel (t := t) h1 ((BB.an hι Sum.inr (.inl (.inr ())) g hg).union (hc.compl.inter (BB.zero (MvPolynomial.X (.inl (.inr ())))))) fun x z => ?_
    simp only [mem_union, mem_inter_iff, mem_setOf_eq, mem_compl_iff, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr, res]
    by_cases h : (fun i => t i x) ∈ cube ι <;> simp [h]

lemma QS.es {S : Set (V → ℝ)} (h : QS S) : ES S := by
  obtain ⟨κ, _, f, W, hf, rfl⟩ := h
  exact (GG.subst (fun j => (hf j).graph) (BB.signs (V := V ⊕ κ) Sum.inr W)).congr fun x => Iff.rfl

/-- Invert the chosen coordinates. -/
noncomputable def fl (τ : V → Bool) (z : V → ℝ) : V → ℝ := fun v => if τ v then (z v)⁻¹ else z v

lemma fl_fl (τ : V → Bool) (z : V → ℝ) : fl τ (fl τ z) = z := by
  funext v; simp only [fl]; split_ifs <;> simp

lemma proj_an [Fintype V] (v : V) (x : V → ℝ) : AnalyticAt ℝ (fun x : V → ℝ => x v) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) v).analyticAt x

lemma poly_fl [Fintype V] [DecidableEq V] (τ : V → Bool) (p : MvPolynomial V ℝ) :
    ∃ (N : ℕ) (q : (V → ℝ) → ℝ), (∀ x, AnalyticAt ℝ q x) ∧ ∀ z : V → ℝ, (∀ v, τ v = true → z v ≠ 0) →
      q z = (∏ v, if τ v then z v else 1) ^ (2 * N) * MvPolynomial.eval (fl τ z) p := by
  have mA : ∀ (s : Finset V) x, AnalyticAt ℝ (fun z : V → ℝ => ∏ v ∈ s, if τ v then z v else 1) x := by
    intro s x
    refine Finset.analyticAt_fun_prod _ fun v _ => ?_
    by_cases h : τ v
    · simpa [h] using proj_an v x
    · simpa [h] using analyticAt_const
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun _ => a, fun _ => analyticAt_const, fun z _ => by simp⟩
  | add p p' h h' =>
    obtain ⟨N, q, hq, e⟩ := h
    obtain ⟨N', q', hq', e'⟩ := h'
    refine ⟨N + N', fun z => q z * (∏ v, if τ v then z v else 1) ^ (2 * N') + q' z * (∏ v, if τ v then z v else 1) ^ (2 * N),
      fun x => ((hq x).mul ((mA _ x).pow _)).add ((hq' x).mul ((mA _ x).pow _)), fun z hz => ?_⟩
    simp only [e z hz, e' z hz, map_add]; ring
  | mul_X p v h =>
    obtain ⟨N, q, hq, e⟩ := h
    by_cases ht : τ v
    · refine ⟨N + 1, fun z => q z * (z v * (∏ k ∈ Finset.univ.erase v, if τ k then z k else 1) ^ 2),
        fun x => (hq x).mul ((proj_an v x).mul ((mA _ x).pow _)), fun z hz => ?_⟩
      have hm := Finset.mul_prod_erase Finset.univ (fun k => if τ k then z k else 1) (Finset.mem_univ v)
      simp only [ht, if_true] at hm
      have h0 := hz v ht
      simp only [e z hz, map_mul, MvPolynomial.eval_X]
      have : fl τ z v = (z v)⁻¹ := by simp [fl, ht]
      rw [this, ← hm]; field_simp
      ring
    · refine ⟨N + 1, fun z => q z * (z v * (∏ k, if τ k then z k else 1) ^ 2),
        fun x => (hq x).mul ((proj_an v x).mul ((mA _ x).pow _)), fun z hz => ?_⟩
      simp only [e z hz, map_mul, MvPolynomial.eval_X]
      have : fl τ z v = z v := by simp [fl, ht]
      rw [this]; ring

lemma BB.bounded [Fintype V] {S : Set (V → ℝ)} (h : BB S) (τ : V → Bool) :
    ∃ (κ : Type) (_ : Fintype κ) (F : κ → (V → ℝ) → ℝ) (W : Set (κ → SignType)), (∀ j, AnalyticOnNhd ℝ (F j) (cube V)) ∧
      ∀ z ∈ cube V, (∀ v, τ v = true → z v ≠ 0 ∧ |z v| < 1) → (fl τ z ∈ S ↔ (fun j => SignType.sign (F j z)) ∈ W) := by
  classical
  induction h with
  | poly p =>
    obtain ⟨N, q, hq, e⟩ := poly_fl τ p
    refine ⟨Unit, inferInstance, fun _ => q, {s | s () = 1}, fun _ x _ => hq x, fun z _ hz => ?_⟩
    have h0 : 0 < (∏ v, if τ v then z v else 1) ^ (2 * N) := by
      rw [pow_mul]
      refine pow_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (Finset.prod_ne_zero_iff.2 fun v _ => ?_)))) _
      by_cases h : τ v
      · simpa [h] using (hz v h).1
      · simp [h]
    simp only [mem_setOf_eq, sign_eq_one_iff, e z fun v h => (hz v h).1]
    exact (mul_pos_iff_of_pos_left h0).symm
  | @an ι hι σ v g hg =>
    by_cases hex : ∃ i, τ (σ i) = true
    · obtain ⟨i, hi⟩ := hex
      refine ⟨Empty, inferInstance, fun j => j.elim, ∅, fun j => j.elim, fun z _ hz => ?_⟩
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
      intro hc
      exfalso
      have h1 := hc i
      have h2 := hz _ hi
      have : fl τ z (σ i) = (z (σ i))⁻¹ := by simp [fl, hi]
      simp only [this] at h1
      have h3 : |(z (σ i))⁻¹| ≤ 1 := abs_le.2 h1
      rw [abs_inv] at h3
      have h4 : 0 < |z (σ i)| := abs_pos.2 h2.1
      have := (inv_le_one₀ h4).1 h3
      linarith [h2.2]
    · push Not at hex
      have hs : ∀ z : V → ℝ, (fun i => fl τ z (σ i)) = fun i => z (σ i) := by
        intro z; funext i; simp [fl, hex i]
      have gA : AnalyticOnNhd ℝ (fun z : V → ℝ => g fun i => z (σ i)) (cube V) := by
        intro z hz
        exact AnalyticAt.comp' (g := g) (hg _ fun i => hz (σ i)) (analyticAt_pi_iff.2 fun i => proj_an (σ i) z)
      refine ⟨Unit, inferInstance, fun _ z => if τ v then 1 - z v * g (fun i => z (σ i)) else z v - g (fun i => z (σ i)),
        {s | s () = 0}, fun _ z hz => ?_, fun z hzc hz => ?_⟩
      · by_cases h : τ v
        · have a : AnalyticAt ℝ (fun z : V → ℝ => 1 - z v * g fun i => z (σ i)) z := analyticAt_const.sub ((proj_an v z).mul (gA z hz))
          simpa only [h, if_true] using a
        · have a : AnalyticAt ℝ (fun z : V → ℝ => z v - g fun i => z (σ i)) z := (proj_an v z).sub (gA z hz)
          simpa only [h, if_false, Bool.false_eq_true] using a
      · have hm : (fun i => z (σ i)) ∈ cube ι := fun i => hzc (σ i)
        simp only [mem_setOf_eq, hs, hm, true_and, sign_eq_zero_iff]
        by_cases h : τ v
        · have h0 := (hz v h).1
          simp only [h, if_true, fl]
          constructor
          · intro e; rw [← e, mul_inv_cancel₀ h0, sub_self]
          · intro e; exact inv_eq_of_mul_eq_one_right (by linarith)
        · simp [h, fl, sub_eq_zero]
  | compl _ h =>
    obtain ⟨κ, _, F, W, hF, e⟩ := h
    exact ⟨κ, inferInstance, F, Wᶜ, hF, fun z h1 h2 => not_congr (e z h1 h2)⟩
  | inter _ _ h h' =>
    obtain ⟨κ, _, F, W, hF, e⟩ := h
    obtain ⟨κ', _, F', W', hF', e'⟩ := h'
    exact ⟨κ ⊕ κ', inferInstance, Sum.elim F F', {s | (fun j => s (.inl j)) ∈ W ∧ (fun j => s (.inr j)) ∈ W'},
      fun j => by cases j; exacts [hF _, hF' _], fun z h1 h2 => and_congr (e z h1 h2) (e' z h1 h2)⟩

lemma glob' [Fintype V] [Fintype U] {κ : Type} [Fintype κ] (F : κ → (V ⊕ U → ℝ) → ℝ)
    (hF : ∀ j, AnalyticOnNhd ℝ (F j) (cube (V ⊕ U))) (W : Set (κ → SignType)) :
    QS {u : V → ℝ | ∃ y : U → ℝ, Sum.elim u y ∈ cube (V ⊕ U) ∧ (fun j => SignType.sign (F j (Sum.elim u y))) ∈ W} := by
  let e := Fintype.equivFin U
  have h := glob (Fintype.card U) (fun j (x : V ⊕ Fin (Fintype.card U) → ℝ) => F j (fun k => x (Sum.map id e k))) (fun j x hx =>
    AnalyticAt.comp' (g := F j) (hF j _ fun k => hx _) (analyticAt_pi_iff.2 fun k => proj_an _ x)) W
  refine h.congr fun u => ?_
  have a : ∀ y : Fin (Fintype.card U) → ℝ, (fun k => (Sum.elim u y : V ⊕ Fin (Fintype.card U) → ℝ) (Sum.map id e k)) = Sum.elim u (y ∘ e) := by
    intro y; funext k; cases k <;> rfl
  have b : ∀ y : Fin (Fintype.card U) → ℝ, (Sum.elim u y ∈ cube (V ⊕ Fin (Fintype.card U))) ↔ Sum.elim u (y ∘ e) ∈ cube (V ⊕ U) := by
    intro y
    constructor
    · intro h k; have := h (Sum.map id e k); cases k <;> exact this
    · intro h k
      cases k with
      | inl k => exact h (.inl k)
      | inr k => have := h (.inr (e.symm k)); simpa using this
  simp only [mem_setOf_eq, a, b]
  constructor
  · rintro ⟨y, h⟩; refine ⟨y ∘ e.symm, ?_⟩
    have : (y ∘ e.symm) ∘ e = y := by funext k; simp
    rw [this]; exact h
  · rintro ⟨y, h⟩; exact ⟨_, h⟩

theorem ES.qs [Fintype V] {S : Set (V → ℝ)} (h : ES S) : QS S := by
  classical
  obtain ⟨U, _, B, hB, rfl⟩ := h
  choose κ iκ F W hF hW using fun τ => hB.bounded τ
  let H : ∀ τ, κ τ ⊕ (U × Bool) → (V ⊕ U → ℝ) → ℝ := fun τ => Sum.elim (F τ) (fun p x => if p.2 then x (.inr p.1) else 1 - x (.inr p.1) ^ 2)
  have hH : ∀ τ j, AnalyticOnNhd ℝ (H τ j) (cube (V ⊕ U)) := by
    rintro τ (j | ⟨i, b⟩) x hx
    · exact hF τ j x hx
    · cases b
      · exact analyticAt_const.sub ((proj_an _ x).pow 2)
      · exact proj_an _ x
  have q1 := fun τ : V ⊕ U → Bool => glob' (H τ) (hH τ)
    {s | (fun j => s (.inl j)) ∈ W τ ∧ ∀ i, τ (.inr i) = true → s (.inr (i, true)) ≠ 0 ∧ s (.inr (i, false)) = 1}
  have q2 := fun τ : V ⊕ U → Bool => (q1 τ).pre (s := fun v x => if τ (.inl v) then (x v)⁻¹ else x v) fun v => by
    by_cases h : τ (.inl v)
    · simpa [h] using (TF.coord v).inv
    · simpa [h] using TF.coord v
  have q3 : ∀ τ : V ⊕ U → Bool, QS {x : V → ℝ | ∀ v, τ (.inl v) = true ↔ 1 < |x v|} := by
    intro τ
    refine (QS.iInter fun v : V => (?_ : QS {x : V → ℝ | τ (.inl v) = true ↔ 1 < |x v|})).congr fun x => by simp
    have a := QS.lt (TF.const (V := V) 1) (TF.coord v).abs
    by_cases h : τ (.inl v)
    · simpa [h] using a
    · exact a.compl.congr fun x => by simp [h]
  refine (QS.iUnion fun τ => (q2 τ).inter (q3 τ)).congr fun x => ?_
  simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
  have e1 : ∀ (τ : V ⊕ U → Bool) (w : U → ℝ), (Sum.elim (fun v => if τ (.inl v) then (x v)⁻¹ else x v) (fun i => fl τ (Sum.elim x w) (.inr i)) : V ⊕ U → ℝ) =
      fl τ (Sum.elim x w) := by
    intro τ w; funext k; cases k <;> rfl
  have sg : ∀ r : ℝ, SignType.sign (1 - r ^ 2) = 1 ↔ |r| < 1 := by
    intro r; rw [sign_eq_one_iff, sub_pos, sq_lt_one_iff_abs_lt_one]
  constructor
  · rintro ⟨w, hw⟩
    let τ : V ⊕ U → Bool := fun k => decide (1 < |(Sum.elim x w : V ⊕ U → ℝ) k|)
    have ht : ∀ k, τ k = true ↔ 1 < |(Sum.elim x w : V ⊕ U → ℝ) k| := fun k => by simp [τ]
    set z := fl τ (Sum.elim x w) with hz
    have z1 : ∀ k, τ k = true → z k ≠ 0 ∧ |z k| < 1 := by
      intro k hk
      have h1 := (ht k).1 hk
      have : z k = ((Sum.elim x w : V ⊕ U → ℝ) k)⁻¹ := by simp [hz, fl, hk]
      rw [this]
      have h2 : (Sum.elim x w : V ⊕ U → ℝ) k ≠ 0 := by intro h; rw [h, abs_zero] at h1; linarith
      exact ⟨inv_ne_zero h2, by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ h1⟩
    have z2 : z ∈ cube (V ⊕ U) := by
      intro k
      rw [Set.mem_Icc, ← abs_le]
      by_cases hk : τ k
      · exact (z1 k hk).2.le
      · have : z k = (Sum.elim x w : V ⊕ U → ℝ) k := by simp [hz, fl, hk]
        rw [this]; exact not_lt.1 fun h => hk ((ht k).2 h)
    refine ⟨τ, ⟨fun i => z (.inr i), ?_, ?_, ?_⟩, fun v => ht (.inl v)⟩
    · rw [e1]; exact z2
    · rw [e1]
      refine (hW τ z z2 z1).1 ?_
      rw [hz, fl_fl]; exact hw
    · intro i hi
      have := z1 _ hi
      refine ⟨?_, (sg _).2 this.2⟩
      rw [ne_eq, sign_eq_zero_iff]; exact this.1
  · rintro ⟨τ, ⟨y, h1, h2, h3⟩, h4⟩
    set z : V ⊕ U → ℝ := Sum.elim (fun v => if τ (.inl v) then (x v)⁻¹ else x v) y with hz
    have z1 : ∀ k, τ k = true → z k ≠ 0 ∧ |z k| < 1 := by
      rintro (v | i) hk
      · have h1 := (h4 v).1 hk
        have : z (.inl v) = (x v)⁻¹ := by simp [hz, hk]
        rw [this]
        have h2 : x v ≠ 0 := by intro h; rw [h, abs_zero] at h1; linarith
        exact ⟨inv_ne_zero h2, by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ h1⟩
      · have := h3 i hk
        refine ⟨fun h => this.1 (sign_eq_zero_iff.2 h), (sg _).1 this.2⟩
    have := (hW τ z h1 z1).2 h2
    refine ⟨fun i => fl τ z (.inr i), ?_⟩
    have e : (Sum.elim x fun i => fl τ z (.inr i) : V ⊕ U → ℝ) = fl τ z := by
      funext k; cases k with
      | inl v => simp only [Sum.elim_inl, fl, hz]; split_ifs <;> simp
      | inr i => rfl
    rw [e]; exact this

theorem QS.ex [Fintype V] [Fintype U] {S : Set (V ⊕ U → ℝ)} (h : QS S) : QS {x : V → ℝ | ∃ y : U → ℝ, Sum.elim x y ∈ S} :=
  h.es.ex.qs
end

end OMA.Ran
end

/-! ### Part: Odm -/
section
namespace OMA.Ran

open Filter Topology Set

/-- On the right of every point a one-variable function of our class is meromorphic. -/
def RM (f : ℝ → ℝ) : Prop := ∀ a : ℝ, ∃ h : ℝ → ℝ, MeromorphicAt h a ∧ f =ᶠ[𝓝[>] a] h

lemma gt_le_ne (a : ℝ) : 𝓝[>] a ≤ 𝓝[≠] a := nhdsWithin_mono _ fun _ hx => ne_of_gt hx

lemma mero_sign {h : ℝ → ℝ} {a : ℝ} (hh : MeromorphicAt h a) : ∃ s : SignType, ∀ᶠ t in 𝓝[>] a, SignType.sign (h t) = s := by
  by_cases ho : meromorphicOrderAt h a = ⊤
  · refine ⟨0, ?_⟩
    filter_upwards [(meromorphicOrderAt_eq_top_iff.1 ho).filter_mono (gt_le_ne a)] with t ht
    rw [ht, sign_zero]
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 ho
    obtain ⟨g, hg, g0, he⟩ := (meromorphicOrderAt_eq_int_iff hh).1 hn.symm
    have e1 := he.filter_mono (gt_le_ne a)
    have pos : ∀ᶠ t in 𝓝[>] a, 0 < (t - a) ^ n := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact zpow_pos (sub_pos.2 ht) _
    rcases lt_or_gt_of_ne g0 with h0 | h0
    · refine ⟨-1, ?_⟩
      have c := (hg.continuousAt.eventually_lt continuousAt_const h0).filter_mono (nhdsWithin_le_nhds (s := Ioi a))
      filter_upwards [e1, pos, c] with t h1 h2 h3
      rw [h1, smul_eq_mul]; exact sign_neg (mul_neg_of_pos_of_neg h2 h3)
    · refine ⟨1, ?_⟩
      have c := (continuousAt_const.eventually_lt hg.continuousAt h0).filter_mono (nhdsWithin_le_nhds (s := Ioi a))
      filter_upwards [e1, pos, c] with t h1 h2 h3
      rw [h1, smul_eq_mul]; exact sign_pos (mul_pos h2 h3)

lemma mero_const (a c : ℝ) : MeromorphicAt (fun _ => c) a := (analyticAt_const (𝕜 := ℝ)).meromorphicAt

/-- A meromorphic germ that is bounded on the right extends analytically. -/
lemma mero_ext {h : ℝ → ℝ} {a : ℝ} (hh : MeromorphicAt h a) (hb : ∀ᶠ t in 𝓝[>] a, h t ∈ Icc (-1:ℝ) 1) :
    ∃ H : ℝ → ℝ, AnalyticAt ℝ H a ∧ h =ᶠ[𝓝[>] a] H ∧ H a ∈ Icc (-1:ℝ) 1 := by
  have key : ∃ H : ℝ → ℝ, AnalyticAt ℝ H a ∧ h =ᶠ[𝓝[>] a] H := by
    by_cases ho : meromorphicOrderAt h a = ⊤
    · exact ⟨fun _ => 0, analyticAt_const, (meromorphicOrderAt_eq_top_iff.1 ho).filter_mono (gt_le_ne a)⟩
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 ho
      by_cases h0 : 0 ≤ n
      · obtain ⟨g, hg, g0, he⟩ := (meromorphicOrderAt_eq_int_iff hh).1 hn.symm
        obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
        refine ⟨fun t => (t - a) ^ m * g t, ((analyticAt_id.sub analyticAt_const).pow m).mul hg, ?_⟩
        filter_upwards [he.filter_mono (gt_le_ne a)] with t ht
        rw [ht]; simp
      · exfalso
        have h1 : meromorphicOrderAt h a < 0 := by rw [← hn]; exact_mod_cast not_le.1 h0
        have h2 := ((tendsto_cobounded_iff_meromorphicOrderAt_neg hh).2 h1).mono_left (gt_le_ne a)
        have h3 : ∀ᶠ t in 𝓝[>] a, h t ∈ (Icc (-1:ℝ) 1)ᶜ := h2 (Bornology.isBounded_def.1 (Metric.isBounded_Icc (-1:ℝ) 1))
        obtain ⟨t, h4, h5⟩ := (hb.and h3).exists
        exact h5 h4
  obtain ⟨H, hH, he⟩ := key
  refine ⟨H, hH, he, ?_⟩
  refine isClosed_Icc.mem_of_tendsto (hH.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi a))) ?_
  filter_upwards [hb, he] with t h1 h2
  rwa [← h2]

lemma TF.rm {V : Type} {f : (V → ℝ) → ℝ} (hf : TF f) {s : V → ℝ → ℝ} (hs : ∀ v, RM (s v)) : RM (fun t => f fun v => s v t) := by
  induction hf with
  | coord v => exact hs v
  | const c => exact fun a => ⟨_, mero_const a c, EventuallyEq.rfl⟩
  | add _ _ h1 h2 =>
    intro a
    obtain ⟨h, hm, he⟩ := h1 a
    obtain ⟨h', hm', he'⟩ := h2 a
    exact ⟨_, hm.add hm', he.add he'⟩
  | mul _ _ h1 h2 =>
    intro a
    obtain ⟨h, hm, he⟩ := h1 a
    obtain ⟨h', hm', he'⟩ := h2 a
    exact ⟨_, hm.mul hm', he.mul he'⟩
  | inv _ h1 =>
    intro a
    obtain ⟨h, hm, he⟩ := h1 a
    exact ⟨_, hm.inv, he.inv⟩
  | abs _ h1 =>
    intro a
    obtain ⟨h, hm, he⟩ := h1 a
    obtain ⟨σ, hσ⟩ := mero_sign hm
    refine ⟨_, (mero_const a (σ : ℝ)).mul hm, ?_⟩
    filter_upwards [he, hσ] with t h1 h2
    simp only [h1, Pi.mul_apply, ← h2]
    exact (sign_mul_self _).symm
  | @an ι hι g hg t _ h1 =>
    intro a
    choose h hm he using fun i => h1 i a
    have side : ∀ i, (∀ᶠ r in 𝓝[>] a, h i r ∈ Icc (-1:ℝ) 1) ∨ ∀ᶠ r in 𝓝[>] a, h i r ∉ Icc (-1:ℝ) 1 := by
      intro i
      obtain ⟨s1, e1⟩ := mero_sign ((hm i).add (mero_const a 1))
      obtain ⟨s2, e2⟩ := mero_sign ((mero_const a 1).add (hm i).neg)
      have nn : ∀ x : ℝ, 0 ≤ x ↔ SignType.sign x ≠ -1 := by intro x; rw [ne_eq, sign_eq_neg_one_iff, not_lt]
      by_cases hs : s1 ≠ -1 ∧ s2 ≠ -1
      · left
        filter_upwards [e1, e2] with r h1 h2
        have a1 := (nn _).2 (h1 ▸ hs.1); have a2 := (nn _).2 (h2 ▸ hs.2)
        simp only [Pi.add_apply, Pi.neg_apply] at a1 a2
        constructor <;> linarith
      · right
        filter_upwards [e1, e2] with r h1 h2 hc
        refine hs ⟨?_, ?_⟩
        · rw [← h1, ← nn]; simp only [Pi.add_apply]; linarith [hc.1]
        · rw [← h2, ← nn]; simp only [Pi.add_apply, Pi.neg_apply]; linarith [hc.2]
    have heq : ∀ᶠ r in 𝓝[>] a, ∀ i, t i (fun v => s v r) = h i r := eventually_all.2 he
    by_cases hall : ∀ i, ∀ᶠ r in 𝓝[>] a, h i r ∈ Icc (-1:ℝ) 1
    · choose H hH hHe hHm using fun i => mero_ext (hm i) (hall i)
      have gA : AnalyticAt ℝ (fun r => g fun i => H i r) a :=
        AnalyticAt.comp' (g := g) (hg (fun i => H i a) hHm) (analyticAt_pi_iff.2 hH)
      refine ⟨_, gA.meromorphicAt, ?_⟩
      filter_upwards [heq, eventually_all.2 hall, eventually_all.2 hHe] with r h1 h2 h3
      have : (fun i => t i (fun v => s v r)) = fun i => H i r := funext fun i => by rw [h1 i, h3 i]
      simp only [this, res]
      exact if_pos fun i => by
        change t i (fun v => s v r) ∈ Icc (-1:ℝ) 1
        rw [h1 i]; exact h2 i
    · obtain ⟨i, hi⟩ := not_forall.1 hall
      have hi' := (side i).resolve_left hi
      refine ⟨_, mero_const a 0, ?_⟩
      filter_upwards [heq, hi'] with r h1 h2
      simp only [res]
      exact if_neg fun hc => h2 (by have := hc i; simpa only [h1 i] using this)

lemma QS.side {V : Type} {S : Set (V → ℝ)} (h : QS S) {s : V → ℝ → ℝ} (hs : ∀ v, RM (s v)) (a : ℝ) :
    (∀ᶠ t in 𝓝[>] a, (fun v => s v t) ∈ S) ∨ ∀ᶠ t in 𝓝[>] a, (fun v => s v t) ∉ S := by
  obtain ⟨κ, _, f, W, hf, rfl⟩ := h
  have : ∀ j, ∃ σ : SignType, ∀ᶠ t in 𝓝[>] a, SignType.sign (f j fun v => s v t) = σ := by
    intro j
    obtain ⟨h, hm, he⟩ := (hf j).rm hs a
    obtain ⟨σ, hσ⟩ := mero_sign hm
    exact ⟨σ, by filter_upwards [he, hσ] with t h1 h2; rw [h1, h2]⟩
  choose σ hσ using this
  have hall := eventually_all.2 hσ
  by_cases hW : σ ∈ W
  · left; filter_upwards [hall] with t ht
    change (fun j => _) ∈ W; rwa [funext ht]
  · right; filter_upwards [hall] with t ht
    change (fun j => _) ∉ W; rwa [funext ht]

/-- A compact set of reals that is constant on both sides of every point is a finite union of closed intervals. -/
lemma intervals {A : Set ℝ} (hc : IsCompact A) (hr : ∀ a, (∀ᶠ t in 𝓝[>] a, t ∈ A) ∨ ∀ᶠ t in 𝓝[>] a, t ∉ A)
    (hl : ∀ a, (∀ᶠ t in 𝓝[<] a, t ∈ A) ∨ ∀ᶠ t in 𝓝[<] a, t ∉ A) :
    ∃ S : Finset (ℝ × ℝ), A = ⋃ p ∈ S, Icc p.1 p.2 := by
  classical
  have key : ∀ a, ∃ ε > 0, (Ioo a (a + ε) ⊆ A ∨ Ioo a (a + ε) ⊆ Aᶜ) ∧ (Ioo (a - ε) a ⊆ A ∨ Ioo (a - ε) a ⊆ Aᶜ) := by
    intro a
    have R : ∀ B : Set ℝ, (∀ᶠ t in 𝓝[>] a, t ∈ B) → ∃ ε > 0, Ioo a (a + ε) ⊆ B := by
      intro B hB
      obtain ⟨u, hu, h⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hB
      exact ⟨u - a, sub_pos.2 hu, by rwa [add_sub_cancel]⟩
    have L : ∀ B : Set ℝ, (∀ᶠ t in 𝓝[<] a, t ∈ B) → ∃ ε > 0, Ioo (a - ε) a ⊆ B := by
      intro B hB
      obtain ⟨u, hu, h⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hB
      exact ⟨a - u, sub_pos.2 hu, by rwa [sub_sub_cancel]⟩
    have h1 : ∃ ε > 0, Ioo a (a + ε) ⊆ A ∨ Ioo a (a + ε) ⊆ Aᶜ := by
      rcases hr a with h | h
      · obtain ⟨ε, h0, h⟩ := R _ h; exact ⟨ε, h0, .inl h⟩
      · obtain ⟨ε, h0, h⟩ := R Aᶜ h; exact ⟨ε, h0, .inr h⟩
    have h2 : ∃ ε > 0, Ioo (a - ε) a ⊆ A ∨ Ioo (a - ε) a ⊆ Aᶜ := by
      rcases hl a with h | h
      · obtain ⟨ε, h0, h⟩ := L _ h; exact ⟨ε, h0, .inl h⟩
      · obtain ⟨ε, h0, h⟩ := L Aᶜ h; exact ⟨ε, h0, .inr h⟩
    obtain ⟨ε, h0, h1⟩ := h1
    obtain ⟨ε', h0', h2⟩ := h2
    have s1 : Ioo a (a + min ε ε') ⊆ Ioo a (a + ε) := Ioo_subset_Ioo_right (by linarith [min_le_left ε ε'])
    have s2 : Ioo (a - min ε ε') a ⊆ Ioo (a - ε') a := Ioo_subset_Ioo_left (by linarith [min_le_right ε ε'])
    exact ⟨min ε ε', lt_min h0 h0', h1.imp s1.trans s1.trans, h2.imp s2.trans s2.trans⟩
  choose ε h0 hR hL using key
  obtain ⟨t, _, ht⟩ := hc.elim_nhds_subcover (fun a => Ioo (a - ε a) (a + ε a)) fun a _ =>
    Ioo_mem_nhds (by linarith [h0 a]) (by linarith [h0 a])
  let T : Finset (ℝ × ℝ) := t.image (fun a => (a, a)) ∪ t.image (fun a => (a, a + ε a)) ∪ t.image (fun a => (a - ε a, a))
  refine ⟨T.filter fun p => Icc p.1 p.2 ⊆ A, Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun p hp => (Finset.mem_filter.1 hp).2)⟩
  have cl : ∀ u v, u < v → Ioo u v ⊆ A → Icc u v ⊆ A := by
    intro u v huv h
    rw [← closure_Ioo huv.ne]; exact closure_minimal h hc.isClosed
  obtain ⟨a, ha, h1, h2⟩ := mem_iUnion₂.1 (ht hx)
  rcases lt_trichotomy x a with h | rfl | h
  · have := (hL a).resolve_right fun h' => h' ⟨h1, h⟩ hx
    refine mem_iUnion₂.2 ⟨(a - ε a, a), Finset.mem_filter.2 ⟨?_, cl _ _ (by linarith [h0 a]) this⟩, h1.le, h.le⟩
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)
  · refine mem_iUnion₂.2 ⟨(x, x), Finset.mem_filter.2 ⟨?_, by simpa using hx⟩, le_rfl, le_rfl⟩
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun a => (a, a)) ha))
  · have := (hR a).resolve_right fun h' => h' ⟨h, h2⟩ hx
    refine mem_iUnion₂.2 ⟨(a, a + ε a), Finset.mem_filter.2 ⟨?_, cl _ _ (by linarith [h0 a]) this⟩, h.le, h2.le⟩
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun a => (a, a + ε a)) ha))

theorem QS.one {A : Set (Fin 1 → ℝ)} (hc : IsCompact A) (h : QS A) :
    ∃ S : Finset (ℝ × ℝ), A = ⋃ p ∈ S, {x : Fin 1 → ℝ | p.1 ≤ x 0 ∧ x 0 ≤ p.2} := by
  let c : ℝ → Fin 1 → ℝ := fun t _ => t
  have cc : Continuous c := by fun_prop
  have ce : ∀ x : Fin 1 → ℝ, c (x 0) = x := fun x => funext fun i => by rw [Subsingleton.elim i 0]
  have hA : (c ⁻¹' A) = (fun x : Fin 1 → ℝ => x 0) '' A := by
    ext t; constructor
    · intro ht; exact ⟨_, ht, rfl⟩
    · rintro ⟨x, hx, rfl⟩; rw [mem_preimage, ce]; exact hx
  have hc' : IsCompact (c ⁻¹' A) := by rw [hA]; exact hc.image (continuous_apply 0)
  have r1 : ∀ v : Fin 1, RM ((fun _ t => t : Fin 1 → ℝ → ℝ) v) := fun _ a => ⟨_, analyticAt_id.meromorphicAt, EventuallyEq.rfl⟩
  have r2 : ∀ v : Fin 1, RM ((fun _ t => -t : Fin 1 → ℝ → ℝ) v) := fun _ a => ⟨_, analyticAt_id.neg.meromorphicAt, EventuallyEq.rfl⟩
  obtain ⟨S, hS⟩ := intervals hc' (fun a => h.side r1 a) (fun a => by
    have t : Tendsto (fun x : ℝ => -x) (𝓝[<] a) (𝓝[>] (-a)) := tendsto_neg_nhdsLT
    refine (h.side r2 (-a)).imp (fun h => ?_) fun h => ?_
    · filter_upwards [t.eventually h] with x hx
      change (fun _ => x) ∈ A
      simpa only [neg_neg] using hx
    · filter_upwards [t.eventually h] with x hx
      change (fun _ => x) ∉ A
      simpa only [neg_neg] using hx)
  refine ⟨S, ?_⟩
  ext x
  have : x ∈ A ↔ x 0 ∈ c ⁻¹' A := by rw [mem_preimage, ce]
  rw [this, hS]; simp

end OMA.Ran
end

/-! ### Part: Fml -/
section
namespace OMA.Ran

open Filter Topology Set FirstOrder
open OMA.S_arxiv_2611_16672_c2

section
variable {α : Type}

abbrev LA := analyticLanguage false
abbrev LU := LA[[(univ : Set ℝ)]]

lemma term_tf {β : Type} (t : LU.Term β) : TF (fun x : β → ℝ => t.realize x) := by
  induction t with
  | var v => exact TF.coord v
  | @func n f ts ih =>
    rcases f with f | c
    · have e : (fun x : β → ℝ => (Language.Term.func (Sum.inl f) ts : LU.Term β).realize x) =
          fun x => Language.Structure.funMap (L := LA) f (fun i => (ts i).realize x) := by
        funext x
        exact Language.withConstants_funMap_sumInl (L := LA) (M := ℝ) (α := (univ : Set ℝ))
      rw [e]
      have f' : AnalyticSymbol false n := f
      change TF (fun x => Language.Structure.funMap (L := LA) f (fun i => (ts i).realize x))
      cases f with
      | add => exact (ih 0).add (ih 1)
      | mul => exact (ih 0).mul (ih 1)
      | neg => exact (ih 0).neg
      | restricted g hg =>
        have a := TF.an inferInstance g hg _ ih
        convert a using 2
        unfold res
        classical
        exact if_congr Iff.rfl rfl rfl
    · cases n with
      | zero =>
        have e : (fun x : β → ℝ => (Language.Term.func (Sum.inr c) ts : LU.Term β).realize x) =
            fun _ => Language.Structure.funMap (L := LU) (Sum.inr c : LU.Functions 0) (default : Fin 0 → ℝ) := by
          funext x
          exact congrArg (Language.Structure.funMap (L := LU) (M := ℝ) (Sum.inr c : LU.Functions 0)) (Subsingleton.elim _ _)
        rw [e]; exact TF.const _
      | succ n => exact (IsEmpty.false c).elim

lemma formula_qs [Fintype α] {n : ℕ} (φ : LU.BoundedFormula α n) :
    QS {x : α ⊕ Fin n → ℝ | φ.Realize (x ∘ Sum.inl) (x ∘ Sum.inr)} := by
  have e : ∀ {n : ℕ} (x : α ⊕ Fin n → ℝ), (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) : α ⊕ Fin n → ℝ) = x := fun x => by
    funext k; cases k <;> rfl
  induction φ with
  | falsum => exact QS.empty
  | equal t s =>
    refine ((QS.le (term_tf t) (term_tf s)).inter (QS.le (term_tf s) (term_tf t))).congr fun x => ?_
    simp only [mem_setOf_eq, Language.BoundedFormula.Realize, e, mem_inter_iff]
    exact le_antisymm_iff
  | @rel n l R ts =>
    rcases R with R | R
    · have R' : OrderSymbol l := R
      cases R with
      | lt =>
        refine (QS.lt (term_tf (ts 0)) (term_tf (ts 1))).congr fun x => ?_
        simp only [mem_setOf_eq, Language.BoundedFormula.Realize, e]
        exact iff_of_eq (Language.withConstants_relMap_sumInl (L := LA) (M := ℝ) (α := (univ : Set ℝ)))
    · exact (IsEmpty.false R).elim
  | imp _ _ h h' =>
    refine (h.compl.union h').congr fun x => ?_
    simp only [mem_setOf_eq, Language.BoundedFormula.Realize, mem_union, mem_compl_iff]
    exact imp_iff_not_or
  | @all n φ h =>
    let m : α ⊕ Fin (n+1) → (α ⊕ Fin n) ⊕ Unit := Sum.elim (fun a => .inl (.inl a)) (Fin.lastCases (.inr ()) fun i => .inl (.inr i))
    have h1 : QS {x : (α ⊕ Fin n) ⊕ Unit → ℝ | (fun v => x (m v)) ∈ {x : α ⊕ Fin (n+1) → ℝ | φ.Realize (x ∘ Sum.inl) (x ∘ Sum.inr)}ᶜ} :=
      h.compl.pre fun v => TF.coord (m v)
    refine h1.ex.compl.congr fun x => ?_
    simp only [mem_setOf_eq, mem_compl_iff, Language.BoundedFormula.Realize, not_exists, not_not]
    have a : ∀ y : Unit → ℝ, ((fun v => (Sum.elim x y : (α ⊕ Fin n) ⊕ Unit → ℝ) (m v)) ∘ Sum.inl) = x ∘ Sum.inl := fun y => rfl
    have b : ∀ y : Unit → ℝ, ((fun v => (Sum.elim x y : (α ⊕ Fin n) ⊕ Unit → ℝ) (m v)) ∘ Sum.inr) = Fin.snoc (x ∘ Sum.inr) (y ()) := by
      intro y; funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [m]
    simp only [a, b]
    exact ⟨fun h y => h (y ()), fun h t => h fun _ => t⟩
end

lemma definable_qs {n : ℕ} {A : Set (Space n)} (h : DefinableSet false A) : QS A := by
  obtain ⟨φ, rfl⟩ := h
  refine ((formula_qs φ).pre (U := Fin n) (s := Sum.elim (fun i x => x i) (fun i _ => i.elim0))
    (by rintro (i | i); exacts [TF.coord i, i.elim0])).congr fun x => ?_
  exact iff_of_eq (congrArg (Language.BoundedFormula.Realize φ x) (Subsingleton.elim _ _))

theorem main (A : Set (Space 1)) (hc : IsCompact A) (h : DefinableSet false A) :
    ∃ S : Finset (ℝ × ℝ), A = ⋃ p ∈ S, {x : Space 1 | p.1 ≤ x 0 ∧ x 0 ≤ p.2} :=
  (definable_qs h).one hc

end OMA.Ran
end

/-- Compact sets of reals definable with restricted analytic functions are finite unions of closed intervals. -/
theorem OMA.solution : OMA.R_arxiv_2611_16672_c2_R1.H1 := by
  intro A hc h
  exact OMA.Ran.main A hc h
