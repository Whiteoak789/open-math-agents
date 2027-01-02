import OMAStatements.S_mo_419171

private lemma sep {X : Type} [AddCommGroup X] [Module ℝ X] {s : Set X} {q F : X → ℝ} {p : ℝ}
    (hf : ConvexOn ℝ Set.univ F)
    (hm : ∀ x ∈ s, ∀ y ∈ s, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → a * q x + b * q y = 0 →
      p ≤ F (a • x + b • y))
    (h0 : ∀ x ∈ s, q x = 0 → p ≤ F x)
    (neg : ∃ x ∈ s, q x < 0) (pos : ∃ y ∈ s, 0 < q y) :
    ∃ k : ℝ, ∀ x ∈ s, p ≤ F x + k * q x := by
  let T : Set ℝ := {t | ∃ y ∈ s, 0 < q y ∧ t = (p - F y) / q y}
  have ub x (hx : x ∈ s) (hn : q x < 0) : (p - F x) / q x ∈ upperBounds T := by
    rintro _ ⟨y, hy, hp, rfl⟩
    have hd : 0 < q y - q x := by linarith
    let A := q y / (q y - q x); let B := -q x / (q y - q x)
    have hA : 0 ≤ A := by positivity
    have hB : 0 ≤ B := div_nonneg (neg_nonneg.2 hn.le) hd.le
    have h1 : A + B = 1 := by dsimp [A, B]; field_simp; ring
    have h2 : A * q x + B * q y = 0 := by dsimp [A, B]; field_simp; ring
    have h3 := (hm x hx y hy A B hA hB h1 h2).trans (hf.2 trivial trivial hA hB h1)
    dsimp [A, B] at h3; field_simp at h3
    rw [le_div_iff_of_neg hn, div_mul_eq_mul_div, le_div_iff₀ hp]; nlinarith
  obtain ⟨w, hw, hn⟩ := neg; obtain ⟨y, hy, hp⟩ := pos
  refine ⟨sSup T, fun x hx => ?_⟩
  rcases lt_trichotomy (q x) 0 with h | h | h
  · have := (le_div_iff_of_neg h).1 (csSup_le (⟨(p - F y) / q y, y, hy, hp, rfl⟩ : T.Nonempty) (ub x hx h)); linarith
  · simpa [h] using h0 x hx h
  · have := (div_le_iff₀ h).1 (le_csSup (⟨(p - F w) / q w, ub w hw hn⟩ : BddAbove T) ⟨x, hx, h, rfl⟩); linarith

private lemma rem {X : Type} [AddCommGroup X] [Module ℝ X] {s : Set X} (hs : Convex ℝ s)
    {q F : X → ℝ} (hq : ConvexOn ℝ Set.univ q) (hf : ConvexOn ℝ Set.univ F) {p : ℝ}
    (neg : ∃ x ∈ s, q x < 0) (base : ∀ x ∈ s, q x ≤ 0 → p ≤ F x) :
    ∃ k ≥ 0, ∀ x ∈ s, p ≤ F x + k * q x := by
  by_cases pos : ∃ y ∈ s, 0 < q y
  · obtain ⟨k, hk⟩ := sep hf (fun x hx y hy a b ha hb h1 h2 =>
      base _ (hs hx hy ha hb h1) ((hq.2 trivial trivial ha hb h1).trans h2.le))
      (fun x hx h => base x hx h.le) neg pos
    refine ⟨max 0 k, le_max_left .., fun x hx => ?_⟩
    rcases le_total 0 k with h | h
    · simpa [max_eq_right h] using hk x hx
    · rw [max_eq_left h, zero_mul, add_zero]
      rcases le_or_gt (q x) 0 with hq' | hq'
      · exact base x hx hq'
      · nlinarith [hk x hx]
  · push_neg at pos; exact ⟨0, le_rfl, fun x hx => by simpa using base x hx (pos x hx)⟩

theorem OMA.solution : type_of% @OMA.S_mo_419171.main := by
  rintro X _ _ f g a b c d p hf hg ⟨w, hw, ha, hb⟩ base
  have aff (t : X →ₗ[ℝ] ℝ) e x y A B (h : A + B = 1) :
      t (A • x + B • y) + e = A * (t x + e) + B * (t y + e) := by
    simp; nlinarith [congrArg (· * e) h]
  have cv (t : X →ₗ[ℝ] ℝ) e : ConvexOn ℝ Set.univ fun x => t x + e :=
    ⟨convex_univ, fun x _ y _ A B _ _ h => (aff t e x y A B h).le⟩
  let E : Set X := {x | b x + d = 0}
  have ce : Convex ℝ E := fun x hx y hy A B _ _ h => by
    show b _ + d = 0; rw [aff b d x y A B h, hx, hy]; ring
  have cs : Convex ℝ ({x | a x + c ≤ 0} ∩ E) := fun x hx y hy A B hA hB h =>
    ⟨by show a _ + c ≤ 0; rw [aff a c x y A B h]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hA hx.1) (mul_nonpos_of_nonneg_of_nonpos hB hy.1),
     ce hx.2 hy.2 hA hB h⟩
  obtain ⟨l, hl, H⟩ := rem cs hg hf ⟨w, ⟨ha, hb⟩, hw⟩ fun x hx h => base x h hx.1 hx.2
  let F x := f x + l * g x
  have cf : ConvexOn ℝ Set.univ F := hf.add (hg.smul hl)
  have ⟨m, hm, Hm⟩ : ∃ m ≥ 0, ∀ x ∈ E, p ≤ F x + m * (a x + c) := by
    by_cases h : ∃ x ∈ E, a x + c < 0
    · exact rem ce (cv a c) cf h fun x hx hq => H x ⟨hq, hx⟩
    · refine ⟨0, le_rfl, fun x hx => ?_⟩
      have : a x + c ≤ 0 := le_of_not_gt fun hp => h ⟨w + w - x, by show b _ + d = 0; simp; linarith [show b x + d = 0 from hx], by simp; linarith⟩
      simpa [F] using H x ⟨this, hx⟩
  let G x := F x + m * (a x + c)
  have cg : ConvexOn ℝ Set.univ G := cf.add ((cv a c).smul hm)
  by_cases pos : ∃ y, 0 < b y + d
  · obtain ⟨y, hy⟩ := pos
    obtain ⟨v, hv⟩ := sep cg (s := Set.univ) (q := fun x => b x + d)
      (fun x _ y _ A B _ _ h1 h2 => Hm _ (by show b _ + d = 0; rw [aff b d x y A B h1]; exact h2))
      (fun x _ hx => Hm x hx) ⟨w + w - y, trivial, by simp; linarith⟩ ⟨y, trivial, hy⟩
    exact ⟨l, m, v, hl, hm, fun x => hv x trivial⟩
  · push_neg at pos
    exact ⟨l, m, 0, hl, hm, fun x => by
      have h1 := pos x; have h2 := pos (w + w - x); simp at h2
      simpa [G, F] using Hm x (show b x + d = 0 by linarith)⟩
