import OMAStatements.S_arxiv_2608_06044_c2
import Mathlib

open SimpleGraph OMA.S_arxiv_2608_06044_c2

namespace L3KE.RomanJoin

theorem optimal {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    ∃ f : V → ℕ, valid G k f ∧ minimumWeight G k = ∑ v, f v := by
  classical
  have hne : {n | ∃ f : V → ℕ, valid G k f ∧ n = ∑ v, f v}.Nonempty := by
    refine ⟨∑ _ : V, k, fun _ => k, ⟨fun _ => le_rfl, ?_⟩, rfl⟩
    intro v h
    simp only at h
    subst h
    exact Nat.zero_le _
  obtain ⟨f, hf, hw⟩ := Nat.sInf_mem hne
  exact ⟨f, hf, hw⟩

theorem min_le {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) {f : V → ℕ}
    (hf : valid G k f) : minimumWeight G k ≤ ∑ v, f v :=
  Nat.sInf_le ⟨f, hf, rfl⟩

theorem valid_iff {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (f : V → ℕ) : valid G k f ↔
      (∀ v, f v ≤ k) ∧ ∀ v, f v = 0 → k ≤ ∑ u : V, if G.Adj v u then f u else 0 := by
  classical
  unfold valid
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun v hv => ?_⟩
    have := h2 v hv
    convert this using 2 with u
    split_ifs <;> rfl
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun v hv => ?_⟩
    have := h2 v hv
    convert this using 2 with u
    split_ifs <;> rfl

/-- Neighbour weight is at most total weight. -/
theorem nsum_le {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ)
    (v : V) : (∑ u : V, if G.Adj v u then f u else 0) ≤ ∑ u, f u := by
  apply Finset.sum_le_sum
  intro u _
  split_ifs <;> omega

/-- Neighbour weight of a vertex not adjacent to `z`, plus `f z`, is at most the total. -/
theorem nsum_add_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℕ) (v z : V) (hz : ¬ G.Adj v z) :
    (∑ u : V, if G.Adj v u then f u else 0) + f z ≤ ∑ u, f u := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ z), ← Finset.sum_erase_add _ _ (Finset.mem_univ z)]
  simp only [hz, if_false, add_zero]
  gcongr with u _
  split_ifs <;> omega

theorem two_le_sum {V : Type} [Fintype V] [DecidableEq V] (f : V → ℕ) (a b : V) (hab : a ≠ b) :
    f a + f b ≤ ∑ u, f u := by
  have : ({a, b} : Finset V).sum f = f a + f b := Finset.sum_pair hab
  rw [← this]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- A graph without a universal vertex has domination weight at least two. -/
theorem two_le_of_noUniv {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (hG : ∀ u, ¬ Universal G u) {g : V → ℕ} (hg : valid G 1 g) : 2 ≤ ∑ v, g v := by
  classical
  rw [valid_iff] at hg
  by_contra hlt
  push_neg at hlt
  by_cases h0 : ∑ v, g v = 0
  · obtain ⟨v⟩ := ‹Nonempty V›
    have hv : g v = 0 := (Finset.sum_eq_zero_iff.mp h0) v (Finset.mem_univ v)
    have := hg.2 v hv
    have := nsum_le G g v
    omega
  · obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    apply hG z
    intro x hx
    have hx0 : g x = 0 := by
      have := two_le_sum g z x (Ne.symm hx)
      omega
    have h1 := hg.2 x hx0
    by_contra hadj
    have hadj' : ¬ G.Adj x z := fun h => hadj h.symm
    have := nsum_add_le G g x z hadj'
    omega

/-- On at least two vertices, a Roman {2} function has weight at least two. -/
theorem two_le_of_two {V : Type} [Fintype V] (G : SimpleGraph V) (a b : V) (hab : a ≠ b)
    {f : V → ℕ} (hf : valid G 2 f) : 2 ≤ ∑ v, f v := by
  classical
  rw [valid_iff] at hf
  by_cases h : ∃ v, f v = 0
  · obtain ⟨v, hv⟩ := h
    exact le_trans (hf.2 v hv) (nsum_le G f v)
  · push_neg at h
    have := two_le_sum f a b hab
    have := Nat.one_le_iff_ne_zero.mpr (h a)
    have := Nat.one_le_iff_ne_zero.mpr (h b)
    omega

theorem one_le_of_nonempty {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) (k : ℕ)
    (hk : 1 ≤ k) {f : V → ℕ} (hf : valid G k f) : 1 ≤ ∑ v, f v := by
  classical
  rw [valid_iff] at hf
  obtain ⟨v⟩ := ‹Nonempty V›
  by_cases hv : f v = 0
  · exact le_trans hk (le_trans (hf.2 v hv) (nsum_le G f v))
  · exact le_trans (Nat.one_le_iff_ne_zero.mpr hv)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))

/-- `γ_{R2} ≤ 2 γ`. -/
theorem roman_le {V : Type} [Fintype V] (G : SimpleGraph V) :
    minimumWeight G 2 ≤ 2 * minimumWeight G 1 := by
  classical
  obtain ⟨f, hf, hw⟩ := optimal G 1
  rw [valid_iff] at hf
  have hd : valid G 2 (fun v => 2 * f v) := by
    rw [valid_iff]
    refine ⟨fun v => by have := hf.1 v; omega, ?_⟩
    intro v hv
    have h := hf.2 v (by simpa using hv)
    have : (∑ u : V, if G.Adj v u then 2 * f u else 0) =
        2 * ∑ u : V, if G.Adj v u then f u else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      split_ifs <;> simp
    rw [this]
    omega
  have := min_le G 2 hd
  rw [hw, Finset.mul_sum]
  exact this

variable {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)

noncomputable instance : DecidableRel (join G H).Adj := Classical.decRel _

theorem nsum_inl [DecidableRel G.Adj] (F : V ⊕ W → ℕ) (v : V) :
    (∑ x : V ⊕ W, if (join G H).Adj (Sum.inl v) x then F x else 0) =
      (∑ u : V, if G.Adj v u then F (Sum.inl u) else 0) + ∑ w : W, F (Sum.inr w) := by
  rw [Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro u _
    by_cases h : G.Adj v u
    · rw [if_pos h, if_pos (show (join G H).Adj (Sum.inl v) (Sum.inl u) from h)]
    · rw [if_neg h, if_neg (show ¬ (join G H).Adj (Sum.inl v) (Sum.inl u) from h)]
  · apply Finset.sum_congr rfl
    intro w _
    exact if_pos trivial

theorem nsum_inr [DecidableRel H.Adj] (F : V ⊕ W → ℕ) (w : W) :
    (∑ x : V ⊕ W, if (join G H).Adj (Sum.inr w) x then F x else 0) =
      (∑ v : V, F (Sum.inl v)) + ∑ u : W, if H.Adj w u then F (Sum.inr u) else 0 := by
  rw [Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro u _
    exact if_pos trivial
  · apply Finset.sum_congr rfl
    intro u _
    by_cases h : H.Adj w u
    · rw [if_pos h, if_pos (show (join G H).Adj (Sum.inr w) (Sum.inr u) from h)]
    · rw [if_neg h, if_neg (show ¬ (join G H).Adj (Sum.inr w) (Sum.inr u) from h)]

omit [Fintype V] [Fintype W] in
/-- A universal vertex of the join is universal in its side. -/
theorem univ_side (z : V ⊕ W) (hz : Universal (join G H) z) :
    (∃ u, Universal G u) ∨ (∃ u, Universal H u) := by
  cases z with
  | inl u =>
    left
    exact ⟨u, fun v hv => hz (Sum.inl v) (fun h => hv (Sum.inl_injective h))⟩
  | inr u =>
    right
    exact ⟨u, fun v hv => hz (Sum.inr v) (fun h => hv (Sum.inr_injective h))⟩


omit [Fintype V] in
theorem two_of_noUniv [Nonempty V] (hG : ∀ u, ¬ Universal G u) : ∃ a b : V, a ≠ b := by
  obtain ⟨a⟩ := ‹Nonempty V›
  have h := hG a
  unfold Universal at h
  push_neg at h
  obtain ⟨b, hb, _⟩ := h
  exact ⟨a, b, Ne.symm hb⟩

/-- A graph with a universal vertex has domination number one. -/
theorem gamma1_univ {X : Type} [Fintype X] [Nonempty X] (G' : SimpleGraph X) (z : X)
    (hz : Universal G' z) : minimumWeight G' 1 = 1 := by
  classical
  apply le_antisymm
  · have hv : valid G' 1 (fun x => if x = z then 1 else 0) := by
      rw [valid_iff]
      refine ⟨fun x => by split_ifs <;> omega, ?_⟩
      intro x hx
      have hxz : x ≠ z := by
        intro h
        simp [h] at hx
      have hadj : G'.Adj x z := (hz x hxz).symm
      calc 1 = (if G'.Adj x z then (fun x => if x = z then 1 else 0) z else 0) := by simp [hadj]
        _ ≤ _ := Finset.single_le_sum (f := fun u => if G'.Adj x u then
              (fun x => if x = z then 1 else 0) u else 0) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ z)
    have := min_le G' 1 hv
    simpa using this
  · obtain ⟨f, hf, hw⟩ := optimal G' 1
    rw [hw]
    exact one_le_of_nonempty G' 1 le_rfl hf

theorem roman_of_univ [Nonempty V] [Nonempty W]
    (hU : (∃ u, Universal G u) ∨ (∃ u, Universal H u)) : Roman (join G H) := by
  classical
  obtain ⟨v0⟩ := ‹Nonempty V›
  obtain ⟨w0⟩ := ‹Nonempty W›
  have hz : ∃ z, Universal (join G H) z := by
    rcases hU with ⟨u, hu⟩ | ⟨u, hu⟩
    · refine ⟨Sum.inl u, ?_⟩
      intro x hx
      cases x with
      | inl v => exact hu v (fun h => hx (by rw [h]))
      | inr w => trivial
    · refine ⟨Sum.inr u, ?_⟩
      intro x hx
      cases x with
      | inl v => trivial
      | inr w => exact hu w (fun h => hx (by rw [h]))
  obtain ⟨z, hz⟩ := hz
  have h1 := gamma1_univ (join G H) z hz
  have h2 : minimumWeight (join G H) 2 = 2 := by
    apply le_antisymm
    · have := roman_le (join G H)
      omega
    · obtain ⟨f, hf, hw⟩ := optimal (join G H) 2
      rw [hw]
      exact two_le_of_two (join G H) (Sum.inl v0) (Sum.inr w0) Sum.inl_ne_inr hf
  unfold Roman
  omega

theorem gamma1_join [Nonempty V] [Nonempty W] (hG : ∀ u, ¬ Universal G u)
    (hH : ∀ u, ¬ Universal H u) : minimumWeight (join G H) 1 = 2 := by
  classical
  obtain ⟨a⟩ := ‹Nonempty V›
  obtain ⟨b⟩ := ‹Nonempty W›
  apply le_antisymm
  · let F : V ⊕ W → ℕ := Sum.elim (fun v => if v = a then 1 else 0) (fun w => if w = b then 1 else 0)
    have hv : valid (join G H) 1 F := by
      rw [valid_iff]
      refine ⟨?_, ?_⟩
      · intro x
        cases x with
        | inl v => simp only [F, Sum.elim_inl]; split_ifs <;> omega
        | inr w => simp only [F, Sum.elim_inr]; split_ifs <;> omega
      · intro x hx
        cases x with
        | inl v =>
          rw [nsum_inl]
          have : (∑ w : W, F (Sum.inr w)) = 1 := by simp [F]
          omega
        | inr w =>
          rw [nsum_inr]
          have : (∑ v : V, F (Sum.inl v)) = 1 := by simp [F]
          omega
    have := min_le (join G H) 1 hv
    have hs : (∑ x, F x) = 2 := by simp [F, Fintype.sum_sum_type]
    omega
  · obtain ⟨f, hf, hw⟩ := optimal (join G H) 1
    rw [hw]
    refine two_le_of_noUniv (join G H) (fun z hz => ?_) hf
    rcases univ_side G H z hz with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact hG u hu
    · exact hH u hu

/-- (i) a light Roman {2} function of `G` gives one of the join. -/
theorem con_i [Nonempty V] [Nonempty W] (hG : ∀ u, ¬ Universal G u)
    (h : minimumWeight G 2 ≤ 3) : minimumWeight (join G H) 2 ≤ 3 := by
  classical
  obtain ⟨a, b, hab⟩ := two_of_noUniv G hG
  obtain ⟨f, hf, hw⟩ := optimal G 2
  have hf2 := two_le_of_two G a b hab hf
  rw [valid_iff] at hf
  let F : V ⊕ W → ℕ := Sum.elim f (fun _ => 0)
  have hv : valid (join G H) 2 F := by
    rw [valid_iff]
    refine ⟨?_, ?_⟩
    · intro x
      cases x with
      | inl v => exact hf.1 v
      | inr w => simp [F]
    · intro x hx
      cases x with
      | inl v =>
        rw [nsum_inl]
        have := hf.2 v hx
        simpa [F] using this
      | inr w =>
        rw [nsum_inr]
        have : (∑ v : V, F (Sum.inl v)) = ∑ v, f v := rfl
        omega
  have := min_le (join G H) 2 hv
  have hs : (∑ x, F x) = ∑ v, f v := by simp [F, Fintype.sum_sum_type]
  omega

/-- (ii) the same with `H`. -/
theorem con_ii [Nonempty V] [Nonempty W] (hH : ∀ u, ¬ Universal H u)
    (h : minimumWeight H 2 ≤ 3) : minimumWeight (join G H) 2 ≤ 3 := by
  classical
  obtain ⟨a, b, hab⟩ := two_of_noUniv H hH
  obtain ⟨f, hf, hw⟩ := optimal H 2
  have hf2 := two_le_of_two H a b hab hf
  rw [valid_iff] at hf
  let F : V ⊕ W → ℕ := Sum.elim (fun _ => 0) f
  have hv : valid (join G H) 2 F := by
    rw [valid_iff]
    refine ⟨?_, ?_⟩
    · intro x
      cases x with
      | inl v => simp [F]
      | inr w => exact hf.1 w
    · intro x hx
      cases x with
      | inl v =>
        rw [nsum_inl]
        have : (∑ w : W, F (Sum.inr w)) = ∑ w, f w := rfl
        omega
      | inr w =>
        rw [nsum_inr]
        have := hf.2 w hx
        simpa [F] using this
  have := min_le (join G H) 2 hv
  have hs : (∑ x, F x) = ∑ w, f w := by simp [F, Fintype.sum_sum_type]
  omega

/-- (iii) a dominating pair of `G` plus one vertex of `H`. -/
theorem con_iii [Nonempty V] [Nonempty W] (hG : ∀ u, ¬ Universal G u)
    (h : minimumWeight G 1 ≤ 2) : minimumWeight (join G H) 2 ≤ 3 := by
  classical
  obtain ⟨b⟩ := ‹Nonempty W›
  obtain ⟨g, hg, hw⟩ := optimal G 1
  have hg2 := two_le_of_noUniv G hG hg
  rw [valid_iff] at hg
  let F : V ⊕ W → ℕ := Sum.elim g (fun w => if w = b then 1 else 0)
  have hv : valid (join G H) 2 F := by
    rw [valid_iff]
    refine ⟨?_, ?_⟩
    · intro x
      cases x with
      | inl v => have := hg.1 v; simp only [F, Sum.elim_inl]; omega
      | inr w => simp only [F, Sum.elim_inr]; split_ifs <;> omega
    · intro x hx
      cases x with
      | inl v =>
        rw [nsum_inl]
        have h1 := hg.2 v hx
        have : (∑ w : W, F (Sum.inr w)) = 1 := by simp [F]
        have e : (∑ u : V, if G.Adj v u then F (Sum.inl u) else 0) =
            ∑ u : V, if G.Adj v u then g u else 0 := rfl
        omega
      | inr w =>
        rw [nsum_inr]
        have : (∑ v : V, F (Sum.inl v)) = ∑ v, g v := rfl
        omega
  have := min_le (join G H) 2 hv
  have hs : (∑ x, F x) = (∑ v, g v) + 1 := by simp [F, Fintype.sum_sum_type]
  omega

/-- (iv) the same with `H`. -/
theorem con_iv [Nonempty V] [Nonempty W] (hH : ∀ u, ¬ Universal H u)
    (h : minimumWeight H 1 ≤ 2) : minimumWeight (join G H) 2 ≤ 3 := by
  classical
  obtain ⟨a⟩ := ‹Nonempty V›
  obtain ⟨g, hg, hw⟩ := optimal H 1
  have hg2 := two_le_of_noUniv H hH hg
  rw [valid_iff] at hg
  let F : V ⊕ W → ℕ := Sum.elim (fun v => if v = a then 1 else 0) g
  have hv : valid (join G H) 2 F := by
    rw [valid_iff]
    refine ⟨?_, ?_⟩
    · intro x
      cases x with
      | inl v => simp only [F, Sum.elim_inl]; split_ifs <;> omega
      | inr w => have := hg.1 w; simp only [F, Sum.elim_inr]; omega
    · intro x hx
      cases x with
      | inl v =>
        rw [nsum_inl]
        have : (∑ w : W, F (Sum.inr w)) = ∑ w, g w := rfl
        omega
      | inr w =>
        rw [nsum_inr]
        have h1 := hg.2 w hx
        have : (∑ v : V, F (Sum.inl v)) = 1 := by simp [F]
        have e : (∑ u : W, if H.Adj w u then F (Sum.inr u) else 0) =
            ∑ u : W, if H.Adj w u then g u else 0 := rfl
        omega
  have := min_le (join G H) 2 hv
  have hs : (∑ x, F x) = 1 + ∑ w, g w := by simp [F, Fintype.sum_sum_type]
  omega


/-- Support of a function as a `0/1` function. -/
def supp {X : Type} (f : X → ℕ) (x : X) : ℕ := if f x = 0 then 0 else 1

theorem supp_le {X : Type} (f : X → ℕ) (x : X) : supp f x ≤ f x := by
  unfold supp; split_ifs <;> omega

/-- If `f` gives weight at least one to the neighbours of `v`, so does its support. -/
theorem nsum_supp {X : Type} [Fintype X] (G' : SimpleGraph X) [DecidableRel G'.Adj]
    (f : X → ℕ) (v : X) (h : 1 ≤ ∑ u : X, if G'.Adj v u then f u else 0) :
    1 ≤ ∑ u : X, if G'.Adj v u then supp f u else 0 := by
  have hne : (∑ u : X, if G'.Adj v u then f u else 0) ≠ 0 := by omega
  obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hadj : G'.Adj v u := by
    by_contra hc
    simp [hc] at hu
  have hfu : f u ≠ 0 := by simpa [hadj] using hu
  calc 1 = (if G'.Adj v u then supp f u else 0) := by simp [hadj, supp, hfu]
    _ ≤ _ := Finset.single_le_sum (f := fun u => if G'.Adj v u then supp f u else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)

/-- The case analysis: a Roman {2} function of the join of weight at most three gives one of the
four light objects in a factor. -/
theorem cases_light (F : V ⊕ W → ℕ) (hF : valid (join G H) 2 F) (h3 : ∑ x, F x ≤ 3) :
    minimumWeight G 2 ≤ 3 ∨ minimumWeight H 2 ≤ 3 ∨ minimumWeight G 1 ≤ 2 ∨
      minimumWeight H 1 ≤ 2 := by
  classical
  rw [valid_iff] at hF
  rw [Fintype.sum_sum_type] at h3
  set a := ∑ v : V, F (Sum.inl v) with ha
  set b := ∑ w : W, F (Sum.inr w) with hb
  by_cases hb0 : b = 0
  · left
    have hv : valid G 2 (fun v => F (Sum.inl v)) := by
      rw [valid_iff]
      refine ⟨fun v => hF.1 _, fun v hv => ?_⟩
      have := hF.2 (Sum.inl v) hv
      rw [nsum_inl] at this
      omega
    have := min_le G 2 hv
    omega
  by_cases ha0 : a = 0
  · right; left
    have hv : valid H 2 (fun w => F (Sum.inr w)) := by
      rw [valid_iff]
      refine ⟨fun w => hF.1 _, fun w hw => ?_⟩
      have := hF.2 (Sum.inr w) hw
      rw [nsum_inr] at this
      omega
    have := min_le H 2 hv
    omega
  by_cases hb1 : b = 1
  · right; right; left
    have hv : valid G 1 (supp (fun v => F (Sum.inl v))) := by
      rw [valid_iff]
      refine ⟨fun v => by unfold supp; split_ifs <;> omega, fun v hv => ?_⟩
      have hv' : F (Sum.inl v) = 0 := by
        unfold supp at hv
        split_ifs at hv with h
        · exact h
      have := hF.2 (Sum.inl v) hv'
      rw [nsum_inl] at this
      exact nsum_supp G (fun v => F (Sum.inl v)) v (by omega)
    have h1 := min_le G 1 hv
    have h2 : (∑ v, supp (fun v => F (Sum.inl v)) v) ≤ a :=
      Finset.sum_le_sum (fun v _ => supp_le _ v)
    omega
  · right; right; right
    have ha1 : a = 1 := by omega
    have hv : valid H 1 (supp (fun w => F (Sum.inr w))) := by
      rw [valid_iff]
      refine ⟨fun w => by unfold supp; split_ifs <;> omega, fun w hw => ?_⟩
      have hw' : F (Sum.inr w) = 0 := by
        unfold supp at hw
        split_ifs at hw with h
        · exact h
      have := hF.2 (Sum.inr w) hw'
      rw [nsum_inr] at this
      exact nsum_supp H (fun w => F (Sum.inr w)) w (by omega)
    have h1 := min_le H 1 hv
    have h2 : (∑ w, supp (fun w => F (Sum.inr w)) w) ≤ b :=
      Finset.sum_le_sum (fun w _ => supp_le _ w)
    omega

end L3KE.RomanJoin

open L3KE.RomanJoin in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_06044_c2.main := by
  intro V W _ _ _ _ G H
  by_cases hU : (∃ u, Universal G u) ∨ (∃ u, Universal H u)
  · exact ⟨fun _ => Or.inl hU, fun _ => roman_of_univ G H hU⟩
  have hG : ∀ u, ¬ Universal G u := fun u hu => hU (Or.inl ⟨u, hu⟩)
  have hH : ∀ u, ¬ Universal H u := fun u hu => hU (Or.inr ⟨u, hu⟩)
  have h1 := gamma1_join G H hG hH
  have hle := roman_le (join G H)
  unfold Roman
  rw [h1]
  constructor
  · intro h4
    right
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hc
      have := con_iii G H hG (by omega)
      omega
    · by_contra hc
      have := con_iv G H hH (by omega)
      omega
    · by_contra hc
      have := con_i G H hG (by omega)
      omega
    · by_contra hc
      have := con_ii G H hH (by omega)
      omega
  · rintro (h | ⟨c1, c2, c3, c4⟩)
    · exact absurd h hU
    · by_contra hne
      obtain ⟨F, hF, hw⟩ := optimal (join G H) 2
      rcases cases_light G H F hF (by omega) with h | h | h | h <;> omega
