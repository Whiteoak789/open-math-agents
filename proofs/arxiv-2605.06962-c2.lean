import OMAStatements.S_arxiv_2605_06962_c2
import Mathlib

/-!
Counterexample with nonzero coefficients, at `n = 9`. The uniform measure on the multiples of
`1/7` and the primitive multiples of `1/15` maximizes the observable, but every preimage
selector whose image closure contains its support has at least 11 jumps, so no flower with at
most 9 petals contains it. The source says that all maximizing measures lie in such a flower.

Scope: the counterexample is a non-ergodic maximizing measure (five tied periodic orbits). The
conjecture for observables with a unique maximizing measure is not refuted.
-/

open Filter MeasureTheory Set
open scoped Topology

theorem p38_half_ne : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
  intro h
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  simp only [zsmul_eq_mul, mul_one] at hn
  have h2 : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have h3 : 2 * n = 1 := Int.cast_injective h2
  omega

theorem p38_tors (z : AddCircle (1 : ℝ)) (h : (2 : ℤ) • z = 0) :
    z = 0 ∨ z = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective z
  change (2 : ℤ) • (r : AddCircle (1 : ℝ)) = 0 at h
  change (r : AddCircle (1 : ℝ)) = 0 ∨ (r : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  simp only [zsmul_eq_mul, mul_one, Int.cast_ofNat] at hn
  rcases Int.even_or_odd' n with ⟨k, hk | hk⟩
  · left
    rw [AddCircle.coe_eq_zero_iff]
    refine ⟨k, ?_⟩
    rw [hk] at hn
    push_cast at hn
    simp only [zsmul_eq_mul, mul_one]
    linarith
  · right
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨k, ?_⟩
    rw [hk] at hn
    push_cast at hn
    simp only [zsmul_eq_mul, mul_one]
    linarith

/-- The selector takes the branch `t / 2` at the lift `t`. -/
def p38_E (η : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) (t : ℝ) : Prop :=
  η (t : AddCircle (1 : ℝ)) = ((t / 2 : ℝ) : AddCircle (1 : ℝ))

theorem p38_double_half (t : ℝ) :
    (2 : ℤ) • ((t / 2 : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) := by
  rw [← AddCircle.coe_zsmul]
  congr 1
  simp only [zsmul_eq_mul, Int.cast_ofNat]
  ring

theorem p38_branch (η : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) (hη : ∀ x, (2 : ℤ) • η x = x)
    (t : ℝ) : η (t : AddCircle (1 : ℝ)) - ((t / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 ∨
      η (t : AddCircle (1 : ℝ)) - ((t / 2 : ℝ) : AddCircle (1 : ℝ)) =
        ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  apply p38_tors
  rw [smul_sub, hη, p38_double_half, sub_self]

theorem p38_notE (η : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) (hη : ∀ x, (2 : ℤ) • η x = x)
    (t : ℝ) (h : ¬ p38_E η t) : η (t : AddCircle (1 : ℝ)) =
      ((t / 2 : ℝ) : AddCircle (1 : ℝ)) + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  rcases p38_branch η hη t with h1 | h1
  · exact absurd (sub_eq_zero.mp h1) h
  · rw [← h1]
    abel

theorem p38_const (η : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) (hη : ∀ x, (2 : ℤ) • η x = x)
    (J : Finset (AddCircle (1 : ℝ))) (hc : ∀ x ∉ J, ContinuousAt η x) (u v : ℝ) (huv : u ≤ v)
    (h : ∀ s ∈ Icc u v, (s : AddCircle (1 : ℝ)) ∉ J) : p38_E η u ↔ p38_E η v := by
  have hcoe : Continuous (fun s : ℝ => (s : AddCircle (1 : ℝ))) := AddCircle.continuous_mk' (1 : ℝ)
  have hhalf : Continuous (fun s : ℝ => ((s / 2 : ℝ) : AddCircle (1 : ℝ))) :=
    hcoe.comp (continuous_id.div_const 2)
  have hcont : ContinuousOn (fun s : ℝ => η (s : AddCircle (1 : ℝ)) -
      ((s / 2 : ℝ) : AddCircle (1 : ℝ))) (Icc u v) := by
    intro s hs
    apply ContinuousAt.continuousWithinAt
    have h1 : ContinuousAt (fun s : ℝ => η (s : AddCircle (1 : ℝ))) s :=
      ContinuousAt.comp (f := fun s : ℝ => (s : AddCircle (1 : ℝ))) (g := η)
        (hc _ (h s hs)) hcoe.continuousAt
    exact h1.sub hhalf.continuousAt
  have hT : IsDiscrete ({0, ((1 / 2 : ℝ) : AddCircle (1 : ℝ))} : Set (AddCircle (1 : ℝ))) :=
    (Set.toFinite _).isDiscrete
  have key : η (u : AddCircle (1 : ℝ)) - ((u / 2 : ℝ) : AddCircle (1 : ℝ)) =
      η (v : AddCircle (1 : ℝ)) - ((v / 2 : ℝ) : AddCircle (1 : ℝ)) := isPreconnected_Icc.constant_of_mapsTo hT hcont
    (fun s _ => by
      rcases p38_branch η hη s with h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1) (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv)
  unfold p38_E
  rw [← sub_eq_zero, key, sub_eq_zero]

theorem p38_jump (η : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) (hη : ∀ x, (2 : ℤ) • η x = x)
    (J : Finset (AddCircle (1 : ℝ))) (hc : ∀ x ∉ J, ContinuousAt η x) (t δ : ℝ) (hδ : 0 < δ)
    (hJ : ∀ s : ℝ, |s - t| ≤ δ → (s : AddCircle (1 : ℝ)) ∈ J → s = t)
    (left right : AddCircle (1 : ℝ)) (hne : left ≠ right)
    (hl : Tendsto (fun h : ℝ => η ((t : AddCircle (1 : ℝ)) + (h : AddCircle (1 : ℝ))))
      (𝓝[<] (0 : ℝ)) (𝓝 left))
    (hr : Tendsto (fun h : ℝ => η ((t : AddCircle (1 : ℝ)) + (h : AddCircle (1 : ℝ))))
      (𝓝[>] (0 : ℝ)) (𝓝 right)) : ¬ (p38_E η (t - δ) ↔ p38_E η (t + δ)) := by
  classical
  intro hiff
  have hcoe : Continuous (fun s : ℝ => (s : AddCircle (1 : ℝ))) := AddCircle.continuous_mk' (1 : ℝ)
  let z : AddCircle (1 : ℝ) := if p38_E η (t - δ) then 0 else ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  have val : ∀ s : ℝ, (p38_E η s ↔ p38_E η (t - δ)) →
      η (s : AddCircle (1 : ℝ)) = ((s / 2 : ℝ) : AddCircle (1 : ℝ)) + z := by
    intro s hs
    by_cases h0 : p38_E η (t - δ)
    · have h1 : η (s : AddCircle (1 : ℝ)) = ((s / 2 : ℝ) : AddCircle (1 : ℝ)) := hs.mpr h0
      simp only [z, if_pos h0, add_zero, h1]
    · have h1 := p38_notE η hη s (fun h => h0 (hs.mp h))
      simp only [z, if_neg h0, h1]
  have hlim : Tendsto (fun h : ℝ => (((t + h) / 2 : ℝ) : AddCircle (1 : ℝ)) + z) (𝓝 (0 : ℝ))
      (𝓝 (((t / 2 : ℝ) : AddCircle (1 : ℝ)) + z)) := by
    have h1 : Continuous (fun h : ℝ => (((t + h) / 2 : ℝ) : AddCircle (1 : ℝ)) + z) :=
      (hcoe.comp ((continuous_const.add continuous_id).div_const 2)).add continuous_const
    have h2 := h1.tendsto 0
    simpa only [add_zero] using h2
  have el : left = ((t / 2 : ℝ) : AddCircle (1 : ℝ)) + z := by
    refine tendsto_nhds_unique hl ((hlim.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT (show -δ < 0 by linarith)] with h hh
    have e : (t : AddCircle (1 : ℝ)) + (h : AddCircle (1 : ℝ)) = ((t + h : ℝ) : AddCircle (1 : ℝ)) :=
      rfl
    rw [e]
    refine (val (t + h) ?_).symm
    refine (p38_const η hη J hc (t - δ) (t + h) (by linarith [hh.1]) ?_).symm
    intro s hs hsJ
    have h3 := hJ s (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2, hh.2]⟩) hsJ
    linarith [hs.2, hh.2]
  have er : right = ((t / 2 : ℝ) : AddCircle (1 : ℝ)) + z := by
    refine tendsto_nhds_unique hr ((hlim.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ from hδ)] with h hh
    have e : (t : AddCircle (1 : ℝ)) + (h : AddCircle (1 : ℝ)) = ((t + h : ℝ) : AddCircle (1 : ℝ)) :=
      rfl
    rw [e]
    refine (val (t + h) ?_).symm
    refine (p38_const η hη J hc (t + h) (t + δ) (by linarith [hh.2]) ?_).trans hiff.symm
    intro s hs hsJ
    have h3 := hJ s (abs_le.mpr ⟨by linarith [hs.1, hh.1], by linarith [hs.2]⟩) hsJ
    linarith [hs.1, hh.1]
  exact hne (el.trans er.symm)

noncomputable def p38_phi (p : Prop) : ℕ := by
  classical
  exact if p then 0 else 1

theorem p38_phi_t {p : Prop} (h : p) : p38_phi p = 0 := by
  unfold p38_phi
  exact if_pos h

theorem p38_phi_f {p : Prop} (h : ¬ p) : p38_phi p = 1 := by
  unfold p38_phi
  exact if_neg h

theorem p38_prop (a r l m q : Prop) (h1 : ¬ (a ↔ r)) (h2 : ¬ (a ↔ l)) (h3 : r ↔ m)
    (h4 : ¬ (l ↔ q)) : ¬ (m ↔ q) := by
  tauto

theorem p38_step (η : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) (hη : ∀ x, (2 : ℤ) • η x = x)
    (J : Finset (AddCircle (1 : ℝ))) (hc : ∀ x ∉ J, ContinuousAt η x)
    (hj : ∀ x ∈ J, ∃ left right : AddCircle (1 : ℝ), left ≠ right ∧
      Tendsto (fun t : ℝ => η (x + (t : AddCircle (1 : ℝ)))) (𝓝[<] (0 : ℝ)) (𝓝 left) ∧
      Tendsto (fun t : ℝ => η (x + (t : AddCircle (1 : ℝ)))) (𝓝[>] (0 : ℝ)) (𝓝 right) ∧
      (η x = left ∨ η x = right))
    (t t' δ : ℝ) (hδ : 0 < δ) (htt : t + δ < t' - δ)
    (hJ : ∀ s : ℝ, |s - t| ≤ δ → (s : AddCircle (1 : ℝ)) ∈ J → s = t)
    (hJ' : ∀ s : ℝ, |s - t'| ≤ δ → (s : AddCircle (1 : ℝ)) ∈ J → s = t')
    (l l' : Prop) (ch : ℕ) (h1 : ch ≤ 1) (h0 : (l ↔ l') → ch = 0)
    (hP : (t : AddCircle (1 : ℝ)) ∈ J ∨ (p38_E η t ↔ l)) :
    ∃ T : Finset ℝ, (∀ s ∈ T, t - δ ≤ s ∧ s < t' - δ ∧ (s : AddCircle (1 : ℝ)) ∈ J) ∧
      ch + p38_phi (p38_E η (t - δ) ↔ l) ≤ T.card + p38_phi (p38_E η (t' - δ) ↔ l') := by
  have H3 : ¬ (p38_E η (t + δ) ↔ p38_E η (t' - δ)) →
      ∃ s : ℝ, t + δ < s ∧ s < t' - δ ∧ (s : AddCircle (1 : ℝ)) ∈ J := by
    intro hn
    by_contra hcon
    apply hn
    refine p38_const η hη J hc _ _ htt.le ?_
    intro s hs hsJ
    apply hcon
    refine ⟨s, lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_, hsJ⟩
    · intro he
      have h3 := hJ s (abs_le.mpr ⟨by linarith, by linarith⟩) hsJ
      linarith
    · intro he
      have h3 := hJ' s (abs_le.mpr ⟨by linarith, by linarith⟩) hsJ
      linarith
  have phile : ∀ p : Prop, p38_phi p ≤ 1 := by
    intro p
    by_cases hp : p
    · rw [p38_phi_t hp]
      omega
    · rw [p38_phi_f hp]
  by_cases htJ : (t : AddCircle (1 : ℝ)) ∈ J
  · have H2 : ¬ (p38_E η (t - δ) ↔ p38_E η (t + δ)) := by
      obtain ⟨left, right, hne, hl, hr, _⟩ := hj _ htJ
      exact p38_jump η hη J hc t δ hδ hJ left right hne hl hr
    by_cases hR : p38_E η (t + δ) ↔ p38_E η (t' - δ)
    · refine ⟨{t}, ?_, ?_⟩
      · intro s hs
        rw [Finset.mem_singleton] at hs
        subst hs
        exact ⟨by linarith, by linarith, htJ⟩
      · rw [Finset.card_singleton]
        by_cases hL : p38_E η (t - δ) ↔ l
        · rw [p38_phi_t hL]
          omega
        · rw [p38_phi_f hL]
          by_cases hl : l ↔ l'
          · rw [h0 hl]
            omega
          · have : ¬ (p38_E η (t' - δ) ↔ l') := p38_prop _ _ _ _ _ H2 hL hR hl
            rw [p38_phi_f this]
            omega
    · obtain ⟨s, hs1, hs2, hsJ⟩ := H3 hR
      refine ⟨{t, s}, ?_, ?_⟩
      · intro r hr
        rw [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with hr | hr
        · subst hr
          exact ⟨by linarith, by linarith, htJ⟩
        · subst hr
          exact ⟨by linarith, hs2, hsJ⟩
      · have hne : t ≠ s := by
          intro h
          linarith
        rw [Finset.card_pair hne]
        have := phile (p38_E η (t - δ) ↔ l)
        omega
  · have hPt : p38_E η t ↔ l := hP.resolve_left htJ
    have hno : ∀ s : ℝ, |s - t| ≤ δ → (s : AddCircle (1 : ℝ)) ∉ J := by
      intro s hs hsJ
      have h3 := hJ s hs hsJ
      subst h3
      exact htJ hsJ
    have hL : p38_E η (t - δ) ↔ p38_E η t := p38_const η hη J hc _ _ (by linarith) (fun s hs =>
      hno s (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩))
    have hR : p38_E η t ↔ p38_E η (t + δ) := p38_const η hη J hc _ _ (by linarith) (fun s hs =>
      hno s (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩))
    rw [p38_phi_t (hL.trans hPt)]
    by_cases hR2 : p38_E η (t + δ) ↔ p38_E η (t' - δ)
    · refine ⟨∅, fun s hs => absurd hs (Finset.notMem_empty s), ?_⟩
      rw [Finset.card_empty]
      by_cases hl : l ↔ l'
      · rw [h0 hl]
        omega
      · have : ¬ (p38_E η (t' - δ) ↔ l') := fun h =>
          hl (hPt.symm.trans (hR.trans (hR2.trans h)))
        rw [p38_phi_f this]
        omega
    · obtain ⟨s, hs1, hs2, hsJ⟩ := H3 hR2
      refine ⟨{s}, ?_, ?_⟩
      · intro r hr
        rw [Finset.mem_singleton] at hr
        subst hr
        exact ⟨by linarith, hs2, hsJ⟩
      · rw [Finset.card_singleton]
        omega

def p38_tau (i : ℕ) : ℕ := [0, 7, 14, 15, 28, 30, 45, 49, 56, 60, 75, 77, 90, 91, 98].getD i 105

def p38_sig (i : ℕ) : ℕ := [0, 2, 4, 5, 8, 9, 12, 14, 1, 3, 6, 7, 10, 11, 13].getD i 0

def p38_num (i : ℕ) : ℕ := [0, 56, 7, 60, 14, 15, 75, 77, 28, 30, 90, 91, 45, 98, 49].getD i 0

noncomputable def p38_t (i : ℕ) : ℝ := (p38_tau i : ℝ) / 105

noncomputable def p38_q (i : ℕ) : AddCircle (1 : ℝ) :=
  (((p38_num i : ℝ) / 105 : ℝ) : AddCircle (1 : ℝ))

theorem p38_gap (i : ℕ) (hi : i < 15) : p38_t i + 1 / 105 ≤ p38_t (i + 1) := by
  have h : ∀ i < 15, p38_tau i + 1 ≤ p38_tau (i + 1) := by decide
  have h1 : ((p38_tau i + 1 : ℕ) : ℝ) ≤ (p38_tau (i + 1) : ℝ) := Nat.cast_le.mpr (h i hi)
  push_cast at h1
  unfold p38_t
  linarith

theorem p38_numtau (i : ℕ) (hi : i < 15) :
    (p38_tau i % 2 = 0 → p38_q i = ((p38_t i / 2 : ℝ) : AddCircle (1 : ℝ))) ∧
    (p38_tau i % 2 ≠ 0 → p38_q i = ((p38_t i / 2 : ℝ) : AddCircle (1 : ℝ)) +
      ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) := by
  have h : ∀ i < 15, (p38_tau i % 2 = 0 → 2 * p38_num i = p38_tau i) ∧
      (p38_tau i % 2 ≠ 0 → 2 * p38_num i = p38_tau i + 105) := by decide
  constructor
  · intro h0
    have h1 : ((2 * p38_num i : ℕ) : ℝ) = (p38_tau i : ℝ) := by rw [(h i hi).1 h0]
    push_cast at h1
    unfold p38_q p38_t
    congr 1
    linarith
  · intro h0
    have h1 : ((2 * p38_num i : ℕ) : ℝ) = ((p38_tau i + 105 : ℕ) : ℝ) := by rw [(h i hi).2 h0]
    push_cast at h1
    rw [← AddCircle.coe_add]
    unfold p38_q p38_t
    congr 1
    linarith

theorem p38_dq (i : ℕ) (hi : i < 15) :
    (2 : ℤ) • p38_q i = (p38_t i : AddCircle (1 : ℝ)) := by
  by_cases h0 : p38_tau i % 2 = 0
  · rw [(p38_numtau i hi).1 h0, p38_double_half]
  · rw [(p38_numtau i hi).2 h0, smul_add, p38_double_half]
    have h1 : (2 : ℤ) • ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff]
      refine ⟨1, ?_⟩
      simp only [zsmul_eq_mul, Int.cast_one, Int.cast_ofNat, one_mul]
      norm_num
    rw [h1, add_zero]

theorem p38_dq_sig (i : ℕ) (hi : i < 15) : (2 : ℤ) • p38_q i = p38_q (p38_sig i) := by
  have h : ∀ i < 15, p38_num (p38_sig i) = p38_tau i := by decide
  rw [p38_dq i hi]
  unfold p38_q p38_t
  rw [h i hi]

/-- Every point of the closure of the image lies on the selected branch, or over a jump. -/
theorem p38_mem (η : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) (hη : ∀ x, (2 : ℤ) • η x = x)
    (J : Finset (AddCircle (1 : ℝ))) (hc : ∀ x ∉ J, ContinuousAt η x)
    (p : AddCircle (1 : ℝ)) (hp : p ∈ closure (range η)) :
    (2 : ℤ) • p ∈ J ∨ η ((2 : ℤ) • p) = p := by
  by_cases hJ : (2 : ℤ) • p ∈ J
  · exact Or.inl hJ
  · right
    have hcl := mem_closure_iff_clusterPt.mp hp
    have hne : (𝓝 p ⊓ 𝓟 (range η)).NeBot := hcl
    have hd : Tendsto (fun y : AddCircle (1 : ℝ) => (2 : ℤ) • y) (𝓝 p ⊓ 𝓟 (range η))
        (𝓝 ((2 : ℤ) • p)) :=
      ((continuous_zsmul (2 : ℤ)).tendsto p).mono_left inf_le_left
    have h1 : Tendsto (fun y : AddCircle (1 : ℝ) => η ((2 : ℤ) • y)) (𝓝 p ⊓ 𝓟 (range η))
        (𝓝 (η ((2 : ℤ) • p))) := Tendsto.comp (hc _ hJ) hd
    have h2 : Tendsto (fun y : AddCircle (1 : ℝ) => η ((2 : ℤ) • y)) (𝓝 p ⊓ 𝓟 (range η))
        (𝓝 p) := by
      have h3 : Tendsto (fun y : AddCircle (1 : ℝ) => y) (𝓝 p ⊓ 𝓟 (range η)) (𝓝 p) :=
        tendsto_id.mono_left inf_le_left
      refine h3.congr' ?_
      have h4 : range η ∈ 𝓝 p ⊓ 𝓟 (range η) := mem_inf_of_right (mem_principal_self _)
      filter_upwards [h4] with y hy
      obtain ⟨x, rfl⟩ := hy
      rw [hη]
    exact tendsto_nhds_unique h1 h2

theorem p38_delta (J : Finset (AddCircle (1 : ℝ))) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 1000 ∧ ∀ i < 16, ∀ s : ℝ, |s - p38_t i| ≤ δ →
      (s : AddCircle (1 : ℝ)) ∈ J → s = p38_t i := by
  classical
  have hcoe : Continuous (fun s : ℝ => (s : AddCircle (1 : ℝ))) := AddCircle.continuous_mk' (1 : ℝ)
  have one : ∀ t : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s - t| ≤ δ →
      (s : AddCircle (1 : ℝ)) ∈ J → s = t := by
    intro t
    have hcl : IsClosed ((J.erase (t : AddCircle (1 : ℝ)) : Finset (AddCircle (1 : ℝ))) :
        Set (AddCircle (1 : ℝ))) := (Finset.finite_toSet _).isClosed
    have hop : IsOpen {s : ℝ | (s : AddCircle (1 : ℝ)) ∉ J.erase (t : AddCircle (1 : ℝ))} :=
      hcl.isOpen_compl.preimage hcoe
    have hmem : t ∈ {s : ℝ | (s : AddCircle (1 : ℝ)) ∉ J.erase (t : AddCircle (1 : ℝ))} :=
      Finset.notMem_erase _ _
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hop t hmem
    refine ⟨min (ε / 2) (1 / 4), lt_min (by linarith) (by norm_num), ?_⟩
    intro s hs hsJ
    have h1 : |s - t| ≤ ε / 2 := hs.trans (min_le_left _ _)
    have h2 : |s - t| ≤ 1 / 4 := hs.trans (min_le_right _ _)
    have h3 : s ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      linarith
    have h4 : (s : AddCircle (1 : ℝ)) ∉ J.erase (t : AddCircle (1 : ℝ)) := hb h3
    have h5 : (s : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) := by
      by_contra hne
      exact h4 (Finset.mem_erase.mpr ⟨hne, hsJ⟩)
    have h6 := abs_le.mp h2
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := t - 1 / 2)
      ⟨by linarith [h6.1], by linarith [h6.2]⟩ ⟨by linarith, by linarith⟩).mp h5
  have all : ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 1000 ∧ ∀ i < n, ∀ s : ℝ, |s - p38_t i| ≤ δ →
      (s : AddCircle (1 : ℝ)) ∈ J → s = p38_t i := by
    intro n
    induction n with
    | zero => exact ⟨1 / 2000, by norm_num, by norm_num, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ n ih =>
      obtain ⟨d, hd, hd2, hd3⟩ := ih
      obtain ⟨e, he, he2⟩ := one (p38_t n)
      refine ⟨min d e, lt_min hd he, (min_le_left _ _).trans_lt hd2, ?_⟩
      intro i hi s hs hsJ
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
      · exact hd3 i h s (hs.trans (min_le_left _ _)) hsJ
      · subst h
        exact he2 s (hs.trans (min_le_right _ _)) hsJ
  exact all 16

theorem p38_count (η : AddCircle (1 : ℝ) → AddCircle (1 : ℝ)) (hη : ∀ x, (2 : ℤ) • η x = x)
    (J : Finset (AddCircle (1 : ℝ))) (hc : ∀ x ∉ J, ContinuousAt η x)
    (hj : ∀ x ∈ J, ∃ left right : AddCircle (1 : ℝ), left ≠ right ∧
      Tendsto (fun t : ℝ => η (x + (t : AddCircle (1 : ℝ)))) (𝓝[<] (0 : ℝ)) (𝓝 left) ∧
      Tendsto (fun t : ℝ => η (x + (t : AddCircle (1 : ℝ)))) (𝓝[>] (0 : ℝ)) (𝓝 right) ∧
      (η x = left ∨ η x = right))
    (hq : ∀ i < 15, p38_q i ∈ closure (range η)) : 11 ≤ J.card := by
  classical
  obtain ⟨δ, hδ, hδ2, hJ⟩ := p38_delta J
  have hP : ∀ i < 15, (p38_t i : AddCircle (1 : ℝ)) ∈ J ∨
      (p38_E η (p38_t i) ↔ p38_tau i % 2 = 0) := by
    intro i hi
    have h1 := p38_mem η hη J hc _ (hq i hi)
    rw [p38_dq i hi] at h1
    rcases h1 with h1 | h1
    · exact Or.inl h1
    · right
      unfold p38_E
      rw [h1]
      constructor
      · intro h2
        by_contra h0
        rw [(p38_numtau i hi).2 h0] at h2
        exact p38_half_ne (left_eq_add.mp h2.symm)
      · exact (p38_numtau i hi).1
  have ind : ∀ i ≤ 15, ∃ T : Finset ℝ,
      (∀ s ∈ T, p38_t 0 - δ ≤ s ∧ s < p38_t i - δ ∧ (s : AddCircle (1 : ℝ)) ∈ J) ∧
      (∑ j ∈ Finset.range i, (p38_tau j + p38_tau (j + 1)) % 2) +
        p38_phi (p38_E η (p38_t 0 - δ) ↔ p38_tau 0 % 2 = 0) ≤
        T.card + p38_phi (p38_E η (p38_t i - δ) ↔ p38_tau i % 2 = 0) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨∅, fun s hs => absurd hs (Finset.notMem_empty s), ?_⟩
      simp only [Finset.range_zero, Finset.sum_empty, Finset.card_empty, le_refl]
    | succ i ih =>
      intro hi
      obtain ⟨T, hT, hT2⟩ := ih (by omega)
      have g := p38_gap i (by omega)
      obtain ⟨T', hT', hT2'⟩ := p38_step η hη J hc hj (p38_t i) (p38_t (i + 1)) δ hδ
        (by linarith) (hJ i (by omega)) (hJ (i + 1) (by omega))
        (p38_tau i % 2 = 0) (p38_tau (i + 1) % 2 = 0) ((p38_tau i + p38_tau (i + 1)) % 2)
        (by omega) (by intro h; omega) (hP i (by omega))
      refine ⟨T ∪ T', ?_, ?_⟩
      · intro s hs
        rcases Finset.mem_union.mp hs with hs | hs
        · obtain ⟨h1, h2, h3⟩ := hT s hs
          exact ⟨h1, by linarith, h3⟩
        · obtain ⟨h1, h2, h3⟩ := hT' s hs
          refine ⟨?_, h2, h3⟩
          have h5 : ∀ i < 15, p38_tau 0 ≤ p38_tau i := by decide
          have h6 : (p38_tau 0 : ℝ) ≤ (p38_tau i : ℝ) := Nat.cast_le.mpr (h5 i (by omega))
          have h4 : p38_t 0 ≤ p38_t i := by
            unfold p38_t
            linarith
          linarith
      · have hdis : Disjoint T T' := by
          rw [Finset.disjoint_left]
          intro s h1 h2
          have h3 := (hT s h1).2.1
          have h4 := (hT' s h2).1
          linarith
        rw [Finset.card_union_of_disjoint hdis, Finset.sum_range_succ]
        omega
  obtain ⟨T, hT, hT2⟩ := ind 15 le_rfl
  have t0 : p38_t 0 = 0 := by
    have h : p38_tau 0 = 0 := by decide
    unfold p38_t
    rw [h]
    norm_num
  have t15 : p38_t 15 = 1 := by
    have h : p38_tau 15 = 105 := by decide
    unfold p38_t
    rw [h]
    norm_num
  have hsum : (∑ j ∈ Finset.range 15, (p38_tau j + p38_tau (j + 1)) % 2) = 11 := by decide
  have e0 : p38_tau 0 % 2 = 0 := by decide
  have e15 : ¬ p38_tau 15 % 2 = 0 := by decide
  rw [t0, t15] at hT hT2
  have hper : ((1 - δ : ℝ) : AddCircle (1 : ℝ)) = ((0 - δ : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨1, ?_⟩
    simp only [zsmul_eq_mul, Int.cast_one, one_mul]
    ring
  have hhalf : (((1 - δ) / 2 : ℝ) : AddCircle (1 : ℝ)) =
      (((0 - δ) / 2 : ℝ) : AddCircle (1 : ℝ)) + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← AddCircle.coe_add]
    congr 1
    ring
  have hflip : p38_E η (1 - δ) ↔ ¬ p38_E η (0 - δ) := by
    constructor
    · intro h1 h2
      unfold p38_E at h1 h2
      rw [hper, h2, hhalf] at h1
      exact p38_half_ne (left_eq_add.mp h1)
    · intro h1
      have h2 := p38_notE η hη _ h1
      unfold p38_E
      rw [hper, h2, hhalf]
  have hphi : p38_phi (p38_E η (0 - δ) ↔ p38_tau 0 % 2 = 0) =
      p38_phi (p38_E η (1 - δ) ↔ p38_tau 15 % 2 = 0) := by
    have hiff : (p38_E η (0 - δ) ↔ p38_tau 0 % 2 = 0) ↔
        (p38_E η (1 - δ) ↔ p38_tau 15 % 2 = 0) := by
      tauto
    rw [propext hiff]
  rw [hsum, hphi] at hT2
  have hcard : T.card ≤ J.card := by
    apply Finset.card_le_card_of_injOn (fun s : ℝ => (s : AddCircle (1 : ℝ)))
    · intro s hs
      exact (hT s hs).2.2
    · intro s hs r hr hsr
      have h1 := hT s hs
      have h2 := hT r hr
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0 - δ)
        ⟨h1.1, by linarith [h1.2.1]⟩ ⟨h2.1, by linarith [h2.2.1]⟩).mp hsr
  omega

noncomputable def p38_W (c : ℝ) : ℝ :=
  -81920 * c ^ 11 - 81920 * c ^ 10 + 225792 * c ^ 9 + 246272 * c ^ 8 - 200832 * c ^ 7 - 257280 * c ^ 6 + 52928 * c ^ 5 + 104416 * c ^ 4 + 2708 * c ^ 3 - 12772 * c ^ 2 + 1338 * c + 1311

noncomputable def p38_G (c : ℝ) : ℝ :=
  327680 * c ^ 13 - 495616 * c ^ 12 - 813056 * c ^ 11 + 1451008 * c ^ 10 + 635648 * c ^ 9 - 1596416 * c ^ 8 - 64960 * c ^ 7 + 767968 * c ^ 6 - 113088 * c ^ 5 - 128872 * c ^ 4 + 23308 * c ^ 3 - 720 * c ^ 2 + 1846 * c - 63

theorem p38_bern0 (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ 26 * s ^ 0 * t ^ 11 +
      156 * s ^ 1 * t ^ 10 +
      10578 * s ^ 2 * t ^ 9 +
      22397 * s ^ 3 * t ^ 8 +
      12176 * s ^ 4 * t ^ 7 +
      3076 * s ^ 5 * t ^ 6 +
      15260 * s ^ 6 * t ^ 5 +
      21464 * s ^ 7 * t ^ 4 +
      11574 * s ^ 8 * t ^ 3 +
      2678 * s ^ 9 * t ^ 2 +
      262 * s ^ 10 * t ^ 1 +
      25 * s ^ 11 * t ^ 0 := by
  positivity

theorem p38_W0 (c : ℝ) (h1 : 0 ≤ (2 * c - (-2))) (h2 : 0 ≤ (-1 - 2 * c)) : 0 ≤ p38_W c := by
  have h := p38_bern0 (2 * c - (-2)) (-1 - 2 * c) h1 h2
  have e : 26 * (2 * c - (-2)) ^ 0 * (-1 - 2 * c) ^ 11 +
      156 * (2 * c - (-2)) ^ 1 * (-1 - 2 * c) ^ 10 +
      10578 * (2 * c - (-2)) ^ 2 * (-1 - 2 * c) ^ 9 +
      22397 * (2 * c - (-2)) ^ 3 * (-1 - 2 * c) ^ 8 +
      12176 * (2 * c - (-2)) ^ 4 * (-1 - 2 * c) ^ 7 +
      3076 * (2 * c - (-2)) ^ 5 * (-1 - 2 * c) ^ 6 +
      15260 * (2 * c - (-2)) ^ 6 * (-1 - 2 * c) ^ 5 +
      21464 * (2 * c - (-2)) ^ 7 * (-1 - 2 * c) ^ 4 +
      11574 * (2 * c - (-2)) ^ 8 * (-1 - 2 * c) ^ 3 +
      2678 * (2 * c - (-2)) ^ 9 * (-1 - 2 * c) ^ 2 +
      262 * (2 * c - (-2)) ^ 10 * (-1 - 2 * c) ^ 1 +
      25 * (2 * c - (-2)) ^ 11 * (-1 - 2 * c) ^ 0 = 2 * p38_W c := by
    unfold p38_W
    ring
  rw [e] at h
  linarith

theorem p38_bern1 (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ 13421772800 * s ^ 0 * t ^ 11 +
      162470559744 * s ^ 1 * t ^ 10 +
      4360541044736 * s ^ 2 * t ^ 9 +
      59200779583488 * s ^ 3 * t ^ 8 +
      354573824032768 * s ^ 4 * t ^ 7 +
      985917581393920 * s ^ 5 * t ^ 6 +
      1125171528691712 * s ^ 6 * t ^ 5 +
      255452961101312 * s ^ 7 * t ^ 4 +
      41479288460864 * s ^ 8 * t ^ 3 +
      83700452574536 * s ^ 9 * t ^ 2 +
      34002198370872 * s ^ 10 * t ^ 1 +
      3807075622587 * s ^ 11 * t ^ 0 := by
  positivity

theorem p38_W1 (c : ℝ) (h1 : 0 ≤ (16 * c - (-8))) (h2 : 0 ≤ (9 - 16 * c)) : 0 ≤ p38_W c := by
  have h := p38_bern1 (16 * c - (-8)) (9 - 16 * c) h1 h2
  have e : 13421772800 * (16 * c - (-8)) ^ 0 * (9 - 16 * c) ^ 11 +
      162470559744 * (16 * c - (-8)) ^ 1 * (9 - 16 * c) ^ 10 +
      4360541044736 * (16 * c - (-8)) ^ 2 * (9 - 16 * c) ^ 9 +
      59200779583488 * (16 * c - (-8)) ^ 3 * (9 - 16 * c) ^ 8 +
      354573824032768 * (16 * c - (-8)) ^ 4 * (9 - 16 * c) ^ 7 +
      985917581393920 * (16 * c - (-8)) ^ 5 * (9 - 16 * c) ^ 6 +
      1125171528691712 * (16 * c - (-8)) ^ 6 * (9 - 16 * c) ^ 5 +
      255452961101312 * (16 * c - (-8)) ^ 7 * (9 - 16 * c) ^ 4 +
      41479288460864 * (16 * c - (-8)) ^ 8 * (9 - 16 * c) ^ 3 +
      83700452574536 * (16 * c - (-8)) ^ 9 * (9 - 16 * c) ^ 2 +
      34002198370872 * (16 * c - (-8)) ^ 10 * (9 - 16 * c) ^ 1 +
      3807075622587 * (16 * c - (-8)) ^ 11 * (9 - 16 * c) ^ 0 = 36799168453296722542592 * p38_W c := by
    unfold p38_W
    ring
  rw [e] at h
  linarith

theorem p38_bern2 (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ 1269025207529 * s ^ 0 * t ^ 11 +
      14885822397829 * s ^ 1 * t ^ 10 +
      77113088558303 * s ^ 2 * t ^ 9 +
      230758935780507 * s ^ 3 * t ^ 8 +
      438104657461530 * s ^ 4 * t ^ 7 +
      545349652957842 * s ^ 5 * t ^ 6 +
      443741722900062 * s ^ 6 * t ^ 5 +
      227641545443190 * s ^ 7 * t ^ 4 +
      68083978091757 * s ^ 8 * t ^ 3 +
      10441105705049 * s ^ 9 * t ^ 2 +
      794206488019 * s ^ 10 * t ^ 1 +
      29011761023 * s ^ 11 * t ^ 0 := by
  positivity

theorem p38_W2 (c : ℝ) (h1 : 0 ≤ (16 * c - (9))) (h2 : 0 ≤ (15 - 16 * c)) : 0 ≤ p38_W c := by
  have h := p38_bern2 (16 * c - (9)) (15 - 16 * c) h1 h2
  have e : 1269025207529 * (16 * c - (9)) ^ 0 * (15 - 16 * c) ^ 11 +
      14885822397829 * (16 * c - (9)) ^ 1 * (15 - 16 * c) ^ 10 +
      77113088558303 * (16 * c - (9)) ^ 2 * (15 - 16 * c) ^ 9 +
      230758935780507 * (16 * c - (9)) ^ 3 * (15 - 16 * c) ^ 8 +
      438104657461530 * (16 * c - (9)) ^ 4 * (15 - 16 * c) ^ 7 +
      545349652957842 * (16 * c - (9)) ^ 5 * (15 - 16 * c) ^ 6 +
      443741722900062 * (16 * c - (9)) ^ 6 * (15 - 16 * c) ^ 5 +
      227641545443190 * (16 * c - (9)) ^ 7 * (15 - 16 * c) ^ 4 +
      68083978091757 * (16 * c - (9)) ^ 8 * (15 - 16 * c) ^ 3 +
      10441105705049 * (16 * c - (9)) ^ 9 * (15 - 16 * c) ^ 2 +
      794206488019 * (16 * c - (9)) ^ 10 * (15 - 16 * c) ^ 1 +
      29011761023 * (16 * c - (9)) ^ 11 * (15 - 16 * c) ^ 0 = 129850124217090048 * p38_W c := by
    unfold p38_W
    ring
  rw [e] at h
  linarith

theorem p38_bern3 (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ 87035283069 * s ^ 0 * t ^ 11 +
      719849555376 * s ^ 1 * t ^ 10 +
      2752778958392 * s ^ 2 * t ^ 9 +
      6672235976960 * s ^ 3 * t ^ 8 +
      11875923149312 * s ^ 4 * t ^ 7 +
      16571477123072 * s ^ 5 * t ^ 6 +
      18020012326912 * s ^ 6 * t ^ 5 +
      14532001398784 * s ^ 7 * t ^ 4 +
      8133018648576 * s ^ 8 * t ^ 3 +
      2900545765376 * s ^ 9 * t ^ 2 +
      571364868096 * s ^ 10 * t ^ 1 +
      44023414784 * s ^ 11 * t ^ 0 := by
  positivity

theorem p38_W3 (c : ℝ) (h1 : 0 ≤ (16 * c - (15))) (h2 : 0 ≤ (16 - 16 * c)) : 0 ≤ p38_W c := by
  have h := p38_bern3 (16 * c - (15)) (16 - 16 * c) h1 h2
  have e : 87035283069 * (16 * c - (15)) ^ 0 * (16 - 16 * c) ^ 11 +
      719849555376 * (16 * c - (15)) ^ 1 * (16 - 16 * c) ^ 10 +
      2752778958392 * (16 * c - (15)) ^ 2 * (16 - 16 * c) ^ 9 +
      6672235976960 * (16 * c - (15)) ^ 3 * (16 - 16 * c) ^ 8 +
      11875923149312 * (16 * c - (15)) ^ 4 * (16 - 16 * c) ^ 7 +
      16571477123072 * (16 * c - (15)) ^ 5 * (16 - 16 * c) ^ 6 +
      18020012326912 * (16 * c - (15)) ^ 6 * (16 - 16 * c) ^ 5 +
      14532001398784 * (16 * c - (15)) ^ 7 * (16 - 16 * c) ^ 4 +
      8133018648576 * (16 * c - (15)) ^ 8 * (16 - 16 * c) ^ 3 +
      2900545765376 * (16 * c - (15)) ^ 9 * (16 - 16 * c) ^ 2 +
      571364868096 * (16 * c - (15)) ^ 10 * (16 - 16 * c) ^ 1 +
      44023414784 * (16 * c - (15)) ^ 11 * (16 - 16 * c) ^ 0 = 1073741824 * p38_W c := by
    unfold p38_W
    ring
  rw [e] at h
  linarith

theorem p38_W_nonneg (c : ℝ) (h1 : -1 ≤ c) (h2 : c ≤ 1) : 0 ≤ p38_W c := by
  rcases le_total c (-1 / 2) with h | h
  · exact p38_W0 c (by linarith) (by linarith)
  · rcases le_total c (9 / 16) with h3 | h3
    · exact p38_W1 c (by linarith) (by linarith)
    · rcases le_total c (15 / 16) with h4 | h4
      · exact p38_W2 c (by linarith) (by linarith)
      · exact p38_W3 c (by linarith) (by linarith)

noncomputable def p38_h (c : ℝ) : ℝ :=
  2 * (p38_W c * ((1 - c) * (8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1) ^ 2 *
    (16 * c ^ 4 - 8 * c ^ 3 - 16 * c ^ 2 + 8 * c + 1) ^ 2))

/-- The observable written as a polynomial in the cosine. -/
noncomputable def p38_P (c : ℝ) : ℝ :=
  2898 * c + 3566 * (4 * c ^ 3 - 3 * c) - 4921 * (16 * c ^ 5 - 20 * c ^ 3 + 5 * c) +
    2648 * (64 * c ^ 7 - 112 * c ^ 5 + 56 * c ^ 3 - 7 * c) -
    1543 * (256 * c ^ 9 - 576 * c ^ 7 + 432 * c ^ 5 - 120 * c ^ 3 + 9 * c)

theorem p38_h_nonneg (c : ℝ) (h1 : -1 ≤ c) (h2 : c ≤ 1) : 0 ≤ p38_h c := by
  have h3 := p38_W_nonneg c h1 h2
  have h4 : 0 ≤ 1 - c := by linarith
  unfold p38_h
  exact mul_nonneg (by norm_num) (mul_nonneg h3
    (mul_nonneg (mul_nonneg h4 (sq_nonneg _)) (sq_nonneg _)))

theorem p38_cert (c : ℝ) :
    p38_P c = 2648 - p38_h c - p38_G c + p38_G (2 * c ^ 2 - 1) := by
  unfold p38_P p38_h p38_G p38_W
  ring

theorem p38_cos3 (x : ℝ) : Real.cos (3 * x) = 4 * Real.cos x ^ 3 - 3 * Real.cos x :=
  Real.cos_three_mul x

theorem p38_cosrec (x k : ℝ) :
    Real.cos ((k + 2) * x) =
      2 * (2 * Real.cos x ^ 2 - 1) * Real.cos (k * x) - Real.cos ((k - 2) * x) := by
  have h1 : (k + 2) * x = k * x + 2 * x := by ring
  have h2 : (k - 2) * x = k * x - 2 * x := by ring
  rw [h1, h2, Real.cos_add, Real.cos_sub, Real.cos_two_mul]
  ring

theorem p38_cos5 (x : ℝ) : Real.cos (5 * x) =
    16 * Real.cos x ^ 5 - 20 * Real.cos x ^ 3 + 5 * Real.cos x := by
  have h := p38_cosrec x 3
  rw [show (3 : ℝ) + 2 = 5 by norm_num, show (3 : ℝ) - 2 = 1 by norm_num, one_mul,
    p38_cos3] at h
  rw [h]
  ring

theorem p38_cos7 (x : ℝ) : Real.cos (7 * x) =
    64 * Real.cos x ^ 7 - 112 * Real.cos x ^ 5 + 56 * Real.cos x ^ 3 - 7 * Real.cos x := by
  have h := p38_cosrec x 5
  rw [show (5 : ℝ) + 2 = 7 by norm_num, show (5 : ℝ) - 2 = 3 by norm_num, p38_cos5,
    p38_cos3] at h
  rw [h]
  ring

theorem p38_cos9 (x : ℝ) : Real.cos (9 * x) =
    256 * Real.cos x ^ 9 - 576 * Real.cos x ^ 7 + 432 * Real.cos x ^ 5 -
      120 * Real.cos x ^ 3 + 9 * Real.cos x := by
  have h := p38_cosrec x 7
  rw [show (7 : ℝ) + 2 = 9 by norm_num, show (7 : ℝ) - 2 = 5 by norm_num, p38_cos7,
    p38_cos5] at h
  rw [h]
  ring

noncomputable def p38_C (x : AddCircle (1 : ℝ)) : ℝ := (AddCircle.toCircle x : ℂ).re

theorem p38_C_coe (t : ℝ) :
    p38_C (t : AddCircle (1 : ℝ)) = Real.cos (2 * Real.pi * t) := by
  unfold p38_C
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, div_one]

theorem p38_C_nsmul (k : ℕ) (t : ℝ) :
    (AddCircle.toCircle (k • (t : AddCircle (1 : ℝ))) : ℂ).re =
      Real.cos (k * (2 * Real.pi * t)) := by
  have h := p38_C_coe (k • t)
  unfold p38_C at h
  rw [AddCircle.coe_nsmul] at h
  rw [h, nsmul_eq_mul]
  congr 1
  ring

theorem p38_C_cont : Continuous p38_C := by
  have h1 : Continuous (fun t : ℝ => p38_C (t : AddCircle (1 : ℝ))) := by
    have h2 : (fun t : ℝ => p38_C (t : AddCircle (1 : ℝ))) =
        fun t : ℝ => Real.cos (2 * Real.pi * t) := funext p38_C_coe
    rw [h2]
    fun_prop
  first
    | exact QuotientAddGroup.isQuotientMap_mk.continuous_iff.mpr h1
    | exact continuous_coinduced_dom.mpr h1
    | exact Complex.continuous_re.comp
        (continuous_subtype_val.comp AddCircle.continuous_toCircle)

theorem p38_C_double (x : AddCircle (1 : ℝ)) :
    p38_C ((2 : ℤ) • x) = 2 * p38_C x ^ 2 - 1 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  change p38_C ((2 : ℤ) • (t : AddCircle (1 : ℝ))) = 2 * p38_C (t : AddCircle (1 : ℝ)) ^ 2 - 1
  rw [← AddCircle.coe_zsmul, p38_C_coe, p38_C_coe, ← Real.cos_two_mul]
  congr 1
  simp only [zsmul_eq_mul, Int.cast_ofNat]
  ring

theorem p38_C_bd (x : AddCircle (1 : ℝ)) : -1 ≤ p38_C x ∧ p38_C x ≤ 1 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  change -1 ≤ p38_C (t : AddCircle (1 : ℝ)) ∧ p38_C (t : AddCircle (1 : ℝ)) ≤ 1
  rw [p38_C_coe]
  exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- A cosine value at a multiple of `1/15` that is not a multiple of `1/3` or `1/5`. -/
theorem p38_psi15 (c x : ℝ) (u : ℕ) (hc : c = Real.cos x) (hx : 15 * x = u * (2 * Real.pi))
    (h3 : ¬ 3 ∣ u) (h5 : ¬ 5 ∣ u) :
    16 * c ^ 4 - 8 * c ^ 3 - 16 * c ^ 2 + 8 * c + 1 = 0 := by
  have hpi := Real.pi_pos
  have hone : Real.cos (15 * x) = 1 := by
    rw [hx]
    exact Real.cos_nat_mul_two_pi u
  have y1 : Real.cos (5 * x) ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp h
    have h1 : ((3 * n : ℤ) : ℝ) * (2 * Real.pi) = ((u : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      linarith
    have h2 : ((3 * n : ℤ) : ℝ) = ((u : ℤ) : ℝ) := mul_right_cancel₀ (by positivity) h1
    have h4 : 3 * n = (u : ℤ) := Int.cast_injective h2
    omega
  have w1 : Real.cos (3 * x) ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp h
    have h1 : ((5 * n : ℤ) : ℝ) * (2 * Real.pi) = ((u : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      linarith
    have h2 : ((5 * n : ℤ) : ℝ) = ((u : ℤ) : ℝ) := mul_right_cancel₀ (by positivity) h1
    have h4 : 5 * n = (u : ℤ) := Int.cast_injective h2
    omega
  have y2 : 2 * Real.cos (5 * x) + 1 = 0 := by
    have h := p38_cos3 (5 * x)
    rw [show 3 * (5 * x) = 15 * x by ring, hone] at h
    have h6 : (Real.cos (5 * x) - 1) * (2 * Real.cos (5 * x) + 1) ^ 2 = 0 := by
      linear_combination -h
    rcases mul_eq_zero.mp h6 with h7 | h7
    · exact absurd (sub_eq_zero.mp h7) y1
    · exact (pow_eq_zero_iff two_ne_zero).mp h7
  have w2 : 4 * Real.cos (3 * x) ^ 2 + 2 * Real.cos (3 * x) - 1 = 0 := by
    have h := p38_cos5 (3 * x)
    rw [show 5 * (3 * x) = 15 * x by ring, hone] at h
    have h6 : (Real.cos (3 * x) - 1) *
        (4 * Real.cos (3 * x) ^ 2 + 2 * Real.cos (3 * x) - 1) ^ 2 = 0 := by
      linear_combination -h
    rcases mul_eq_zero.mp h6 with h7 | h7
    · exact absurd (sub_eq_zero.mp h7) w1
    · exact (pow_eq_zero_iff two_ne_zero).mp h7
  rw [p38_cos5, ← hc] at y2
  rw [p38_cos3, ← hc] at w2
  linear_combination 2 * c * y2 - w2

theorem p38_h_zero (i : ℕ) (hi : i < 15) : p38_h (p38_C (p38_q i)) = 0 := by
  have tab : ∀ i < 15, p38_num i = 15 * (p38_num i / 15) ∨
      (p38_num i = 7 * (p38_num i / 7) ∧ ¬ 3 ∣ p38_num i / 7 ∧ ¬ 5 ∣ p38_num i / 7) := by decide
  unfold p38_q
  rw [p38_C_coe]
  rcases tab i hi with h | ⟨h, h3, h5⟩
  · have h1 : (p38_num i : ℝ) = 15 * ((p38_num i / 15 : ℕ) : ℝ) := by
      exact_mod_cast h
    have h2 : Real.cos (7 * (2 * Real.pi * ((p38_num i : ℝ) / 105))) = 1 := by
      have e : 7 * (2 * Real.pi * ((p38_num i : ℝ) / 105)) =
          ((p38_num i / 15 : ℕ) : ℝ) * (2 * Real.pi) := by
        rw [h1]
        ring
      rw [e]
      exact Real.cos_nat_mul_two_pi _
    rw [p38_cos7] at h2
    generalize Real.cos (2 * Real.pi * ((p38_num i : ℝ) / 105)) = c at h2 ⊢
    have h6 : (1 - c) * (8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1) ^ 2 = 0 := by
      linear_combination -h2
    unfold p38_h
    rw [h6]
    ring
  · have h1 : (p38_num i : ℝ) = 7 * ((p38_num i / 7 : ℕ) : ℝ) := by
      exact_mod_cast h
    have h6 := p38_psi15 _ (2 * Real.pi * ((p38_num i : ℝ) / 105)) (p38_num i / 7) rfl
      (by rw [h1]; ring) h3 h5
    unfold p38_h
    rw [h6]
    ring

noncomputable def p38_a (k : ℕ) : ℝ :=
  if k = 1 then 2898 else if k = 3 then 3566 else if k = 5 then -4921 else
    if k = 7 then 2648 else -1543

theorem p38_sum5 (f : ℕ → ℝ) :
    ∑ k ∈ ({1, 3, 5, 7, 9} : Finset ℕ), f k = f 1 + f 3 + f 5 + f 7 + f 9 := by
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton]
  · ring
  all_goals decide

theorem p38_obs (x : AddCircle (1 : ℝ)) :
    OMA.S_arxiv_2605_06962_c2.observable 9 p38_a (fun _ => 0) x = p38_P (p38_C x) := by
  have hs : (Finset.Icc 1 9).filter Odd = {1, 3, 5, 7, 9} := by decide
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  change OMA.S_arxiv_2605_06962_c2.observable 9 p38_a (fun _ => 0) (t : AddCircle (1 : ℝ)) =
    p38_P (p38_C (t : AddCircle (1 : ℝ)))
  have hsum : OMA.S_arxiv_2605_06962_c2.observable 9 p38_a (fun _ => 0)
      (t : AddCircle (1 : ℝ)) =
      ∑ k ∈ (Finset.Icc 1 9).filter Odd, p38_a k * Real.cos (k * (2 * Real.pi * t)) := by
    unfold OMA.S_arxiv_2605_06962_c2.observable
    refine Finset.sum_congr rfl ?_
    intro k _
    change p38_a k * (AddCircle.toCircle (k • (t : AddCircle (1 : ℝ))) : ℂ).re +
      0 * (AddCircle.toCircle (k • (t : AddCircle (1 : ℝ))) : ℂ).im = _
    rw [p38_C_nsmul, zero_mul, add_zero]
  have a1 : p38_a 1 = 2898 := by norm_num [p38_a]
  have a3 : p38_a 3 = 3566 := by norm_num [p38_a]
  have a5 : p38_a 5 = -4921 := by norm_num [p38_a]
  have a7 : p38_a 7 = 2648 := by norm_num [p38_a]
  have a9 : p38_a 9 = -1543 := by norm_num [p38_a]
  rw [hsum, hs, p38_sum5, a1, a3, a5, a7, a9, p38_C_coe, Nat.cast_one, one_mul, Nat.cast_ofNat, Nat.cast_ofNat,
    Nat.cast_ofNat, Nat.cast_ofNat, p38_cos3, p38_cos5, p38_cos7, p38_cos9]
  unfold p38_P
  ring

noncomputable local instance p38_ms : MeasurableSpace (AddCircle (1 : ℝ)) :=
  (AddCircle.measureSpace (1 : ℝ)).toMeasurableSpace

local instance p38_bs : BorelSpace (AddCircle (1 : ℝ)) :=
  by
    first
      | exact QuotientAddGroup.borelSpace
      | exact (inferInstance : @BorelSpace (ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)) _
          (QuotientAddGroup.measurableSpace _))

theorem p38_integral (ν : Measure (AddCircle (1 : ℝ))) (hν : IsProbabilityMeasure ν)
    (hT : MeasurePreserving (fun x : AddCircle (1 : ℝ) => (2 : ℤ) • x) ν ν) :
    ∫ x, p38_P (p38_C x) ∂ν = 2648 - ∫ x, p38_h (p38_C x) ∂ν := by
  have hG : Continuous (fun x => p38_G (p38_C x)) := by
    unfold p38_G
    have := p38_C_cont
    fun_prop
  have hh : Continuous (fun x => p38_h (p38_C x)) := by
    unfold p38_h p38_W
    have := p38_C_cont
    fun_prop
  have hd : Continuous (fun x : AddCircle (1 : ℝ) => (2 : ℤ) • x) := continuous_zsmul 2
  have integ : ∀ f : AddCircle (1 : ℝ) → ℝ, Continuous f → Integrable f ν := fun f hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have h1 : (fun x => p38_P (p38_C x)) = fun x =>
      ((2648 - p38_h (p38_C x)) - p38_G (p38_C x)) + p38_G (p38_C ((2 : ℤ) • x)) := by
    funext x
    rw [p38_cert, p38_C_double]
  have hG2 : Continuous (fun x : AddCircle (1 : ℝ) => p38_G (p38_C ((2 : ℤ) • x))) := hG.comp hd
  have hmap : ∫ x, p38_G (p38_C ((2 : ℤ) • x)) ∂ν = ∫ x, p38_G (p38_C x) ∂ν := by
    have h2 := integral_map (μ := ν) hT.measurable.aemeasurable
      (f := fun x => p38_G (p38_C x)) hG.aestronglyMeasurable
    rw [hT.map_eq] at h2
    exact h2.symm
  have i1 : Integrable (fun x => 2648 - p38_h (p38_C x)) ν := integ _ (continuous_const.sub hh)
  have i2 : Integrable (fun x => (2648 - p38_h (p38_C x)) - p38_G (p38_C x)) ν :=
    integ _ ((continuous_const.sub hh).sub hG)
  have i3 : Integrable (fun _ : AddCircle (1 : ℝ) => (2648 : ℝ)) ν := integ _ continuous_const
  have c1 : ∫ _ : AddCircle (1 : ℝ), (2648 : ℝ) ∂ν = 2648 := by
    rw [integral_const, probReal_univ, one_smul]
  rw [h1, integral_add i2 (integ _ hG2), integral_sub i1 (integ _ hG),
    integral_sub i3 (integ _ hh), hmap, c1]
  ring

noncomputable def p38_mu : Measure (AddCircle (1 : ℝ)) :=
  (15 : ENNReal)⁻¹ • ∑ i ∈ Finset.range 15, Measure.dirac (p38_q i)

theorem p38_mu_apply (s : Set (AddCircle (1 : ℝ))) (hs : MeasurableSet s) :
    p38_mu s = (15 : ENNReal)⁻¹ * ∑ i ∈ Finset.range 15, s.indicator 1 (p38_q i) := by
  unfold p38_mu
  rw [Measure.smul_apply, smul_eq_mul]
  first
    | rw [Measure.finsetSum_apply]
    | rw [Measure.finset_sum_apply]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => Measure.dirac_apply' _ hs)

theorem p38_mu_prob : IsProbabilityMeasure p38_mu := by
  constructor
  rw [p38_mu_apply _ MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem p38_mu_inv :
    MeasurePreserving (fun x : AddCircle (1 : ℝ) => (2 : ℤ) • x) p38_mu p38_mu := by
  have hm : Measurable (fun x : AddCircle (1 : ℝ) => (2 : ℤ) • x) :=
    (continuous_zsmul (2 : ℤ)).measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, p38_mu_apply _ (hm hs), p38_mu_apply _ hs]
  congr 1
  have b1 : ∀ i < 15, p38_sig i < 15 := by decide
  have b2 : ∀ i < 15, ∀ j < 15, p38_sig i = p38_sig j → i = j := by decide
  have b3 : ∀ j < 15, ∃ i < 15, p38_sig i = j := by decide
  refine Finset.sum_bij (fun i _ => p38_sig i) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_range.mpr (b1 i (Finset.mem_range.mp hi))
  · intro i hi j hj hij
    exact b2 i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij
  · intro j hj
    obtain ⟨i, hi, hij⟩ := b3 j (Finset.mem_range.mp hj)
    exact ⟨i, Finset.mem_range.mpr hi, hij⟩
  · intro i hi
    have h := p38_dq_sig i (Finset.mem_range.mp hi)
    rw [← h]
    first
      | rfl
      | simp [Set.indicator]

theorem p38_mu_h : ∫ x, p38_h (p38_C x) ∂p38_mu = 0 := by
  have hh : Continuous (fun x => p38_h (p38_C x)) := by
    unfold p38_h p38_W
    have := p38_C_cont
    fun_prop
  have hm : MeasurableSet {x : AddCircle (1 : ℝ) | ¬ p38_h (p38_C x) = 0} :=
    (isClosed_eq hh continuous_const).measurableSet.compl
  apply integral_eq_zero_of_ae
  change ∀ᵐ x ∂p38_mu, p38_h (p38_C x) = 0
  rw [ae_iff, p38_mu_apply _ hm]
  have hz : ∑ i ∈ Finset.range 15,
      ({x : AddCircle (1 : ℝ) | ¬ p38_h (p38_C x) = 0}).indicator (1 : AddCircle (1 : ℝ) → ENNReal) (p38_q i) =
      0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply indicator_of_notMem
    intro hx
    exact hx (p38_h_zero i (Finset.mem_range.mp hi))
  rw [hz, mul_zero]

theorem p38_supp (i : ℕ) (hi : i < 15) : p38_q i ∈ p38_mu.support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  have h1 : p38_mu {p38_q i} ≤ p38_mu U :=
    measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU))
  refine lt_of_lt_of_le ?_ h1
  rw [p38_mu_apply _ (measurableSet_singleton _), pos_iff_ne_zero]
  apply mul_ne_zero
  · exact ENNReal.inv_ne_zero.mpr (by norm_num)
  · intro h0
    have h2 := (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_range.mpr hi)
    rw [indicator_of_mem (mem_singleton _), Pi.one_apply] at h2
    exact one_ne_zero h2

theorem p38_max (ν : Measure (AddCircle (1 : ℝ))) (hν : IsProbabilityMeasure ν)
    (hT : MeasurePreserving (fun x : AddCircle (1 : ℝ) => (2 : ℤ) • x) ν ν) :
    ∫ x, p38_P (p38_C x) ∂ν ≤ ∫ x, p38_P (p38_C x) ∂p38_mu := by
  rw [p38_integral ν hν hT, p38_integral p38_mu p38_mu_prob p38_mu_inv, p38_mu_h]
  have h : 0 ≤ ∫ x, p38_h (p38_C x) ∂ν :=
    integral_nonneg (fun x => p38_h_nonneg _ (p38_C_bd x).1 (p38_C_bd x).2)
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2605_06962_c2.main) := by
  intro h
  have hobs : OMA.S_arxiv_2605_06962_c2.observable 9 p38_a (fun _ => 0) =
      fun x => p38_P (p38_C x) := funext p38_obs
  have hmax : OMA.S_arxiv_2605_06962_c2.Maximizes
      (OMA.S_arxiv_2605_06962_c2.observable 9 p38_a (fun _ => 0)) p38_mu := by
    rw [hobs]
    intro ν hν
    exact p38_max ν hν.1 hν.2
  obtain ⟨F, ⟨η, J, hJ9, hη, hj, hc, hF⟩, hsub⟩ := h 9 (by norm_num) (by decide) p38_a
    (fun _ => 0) ⟨1, by decide, by norm_num, Or.inl (by norm_num [p38_a])⟩ p38_mu
    ⟨p38_mu_prob, p38_mu_inv⟩ hmax
  have hq : ∀ i < 15, p38_q i ∈ closure (range η) := by
    intro i hi
    rw [← hF]
    exact hsub (p38_supp i hi)
  have h11 := p38_count η hη J hc hj hq
  omega
