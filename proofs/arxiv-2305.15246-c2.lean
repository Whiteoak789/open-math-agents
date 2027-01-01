import OMAStatements.S_arxiv_2305_15246_c2
import Mathlib

namespace WebDist
open OMA.S_arxiv_2305_15246_c2

lemma att (ω : ℕ → ℤ → Bool) (s : ℕ) (x : ℤ) (t : ℕ) (y : ℤ) :
    D ω s x t y = ⊤ ∨ ∃ γ : Path s x t y, D ω s x t y = jumps ω γ.1 s t := by
  rcases isEmpty_or_nonempty (Path s x t y) with h | h
  · left; unfold D; exact iInf_of_empty _
  · right
    obtain ⟨γ, hγ⟩ := ciInf_mem (fun γ : Path s x t y => (jumps ω γ.1 s t : ℕ∞))
    exact ⟨γ, hγ.symm⟩

lemma D_le (ω : ℕ → ℤ → Bool) {s : ℕ} {x : ℤ} {t : ℕ} {y : ℤ} (γ : Path s x t y) :
    D ω s x t y ≤ jumps ω γ.1 s t := iInf_le (fun γ : Path s x t y => (jumps ω γ.1 s t : ℕ∞)) γ

lemma jumps_add (ω : ℕ → ℤ → Bool) (γ : ℕ → ℤ) {s t u : ℕ} (h : s ≤ t) (h' : t ≤ u) :
    jumps ω γ s u = jumps ω γ s t + jumps ω γ t u :=
  (Finset.sum_Ico_consecutive _ h h').symm

lemma jumps_congr (ω : ℕ → ℤ → Bool) (γ η : ℕ → ℤ) {s t : ℕ} (h : ∀ k, s ≤ k → k ≤ t → γ k = η k) :
    jumps ω γ s t = jumps ω η s t := by
  unfold jumps
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Ico] at hk
  rw [h k hk.1 (by omega), h (k+1) (by omega) (by omega)]

lemma tri (ω : ℕ → ℤ → Bool) {s t u : ℕ} {x z y : ℤ} (h : s ≤ t) (h' : t ≤ u)
    (γ η : ℕ → ℤ) (hγ : ∀ k, γ (k + 1) = γ k + 1 ∨ γ (k + 1) = γ k - 1)
    (hη : ∀ k, η (k + 1) = η k + 1 ∨ η (k + 1) = η k - 1)
    (h1 : γ s = x) (h2 : γ t = z) (h3 : η t = z) (h4 : η u = y) :
    D ω s x u y ≤ (jumps ω γ s t + jumps ω η t u : ℕ) := by
  let ζ : ℕ → ℤ := fun k => if k ≤ t then γ k else η k
  have e1 : ∀ k, s ≤ k → k ≤ t → ζ k = γ k := fun k _ hk => if_pos hk
  have e2 : ∀ k, t ≤ k → k ≤ u → ζ k = η k := by
    intro k hk _
    rcases hk.eq_or_lt with rfl | hk
    · simp [ζ, h2, h3]
    · exact if_neg (by omega)
  have hs : ∀ k, ζ (k + 1) = ζ k + 1 ∨ ζ (k + 1) = ζ k - 1 := by
    intro k
    rcases lt_trichotomy k t with hk | rfl | hk
    · simp only [ζ, if_pos hk.le, if_pos (Nat.succ_le_of_lt hk)]; exact hγ k
    · have := hη k
      simp only [ζ, le_refl, if_true, if_neg (Nat.not_succ_le_self k)]; rw [h2, ← h3]; exact this
    · simp only [ζ, if_neg (not_le.2 hk), if_neg (show ¬ k + 1 ≤ t by omega)]; exact hη k
  have := D_le ω (⟨ζ, hs, by rw [e1 s le_rfl h, h1], by rw [e2 u h' le_rfl, h4]⟩ : Path s x u y)
  simp only at this
  rwa [jumps_add ω ζ h h', jumps_congr ω ζ γ e1, jumps_congr ω ζ η e2] at this

lemma meet (γ η : ℕ → ℤ) (hγ : ∀ k, γ (k + 1) = γ k + 1 ∨ γ (k + 1) = γ k - 1)
    (hη : ∀ k, η (k + 1) = η k + 1 ∨ η (k + 1) = η k - 1) (s n : ℕ)
    (h0 : γ s ≤ η s) (he : Even (η s - γ s)) (h1 : η (s + n) ≤ γ (s + n)) :
    ∃ k, s ≤ k ∧ k ≤ s + n ∧ γ k = η k := by
  induction n generalizing s with
  | zero => exact ⟨s, le_rfl, le_rfl, le_antisymm h0 h1⟩
  | succ n ih =>
    rcases h0.eq_or_lt with h | h
    · exact ⟨s, le_rfl, by omega, h⟩
    · obtain ⟨c, hc⟩ := he
      obtain ⟨k, a, b, e⟩ := ih (s + 1) (by have := hγ s; have := hη s; omega)
        (by
          rw [Int.even_iff]
          have := hγ s; have := hη s; omega)
        (by rwa [show s + 1 + n = s + (n + 1) by omega])
      exact ⟨k, by omega, by omega, e⟩

lemma arrow_cases (ω : ℕ → ℤ → Bool) (k : ℕ) (x : ℤ) : arrow ω k x = 1 ∨ arrow ω k x = -1 := by
  unfold arrow; split_ifs <;> simp

lemma follow (ω : ℕ → ℤ → Bool) (γ : ℕ → ℤ) (s n : ℕ) (h : jumps ω γ s (s + n) = 0) :
    γ (s + n) = walk ω s (γ s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [jumps_add ω γ (Nat.le_add_right s n) (by omega), Nat.add_eq_zero_iff] at h
    have h2 := h.2
    rw [show s + (n + 1) = s + n + 1 by omega] at h2 ⊢
    simp only [jumps, Nat.Ico_succ_singleton, Finset.sum_singleton] at h2
    have h3 : γ (s + n + 1) = γ (s + n) + arrow ω (s + n) (γ (s + n)) := by
      by_contra hc; simp [hc] at h2
    rw [h3, ih h.1]; rfl

theorem zero_iff (ω : ℕ → ℤ → Bool) (s n : ℕ) (x y : ℤ) :
    D ω s x (s + n) y = 0 ↔ y = walk ω s x n := by
  constructor
  · intro h
    rcases att ω s x (s + n) y with h' | ⟨γ, h'⟩
    · rw [h] at h'; simp at h'
    · rw [h] at h'
      have := follow ω γ.1 s n (by exact_mod_cast h'.symm)
      rw [γ.2.2.1, γ.2.2.2] at this; exact this
  · rintro rfl
    let ζ : ℕ → ℤ := fun k => if s ≤ k then walk ω s x (k - s) else x - (s - k : ℕ)
    have a : ∀ k, s ≤ k → ζ (k + 1) = ζ k + arrow ω k (ζ k) := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      simp only [ζ, if_pos hk, if_pos (show s ≤ s + m + 1 by omega)]
      rw [show s + m + 1 - s = m + 1 by omega, show s + m - s = m by omega]; rfl
    have z0 : ζ s = x := by simp [ζ, walk]
    have hs : ∀ k, ζ (k + 1) = ζ k + 1 ∨ ζ (k + 1) = ζ k - 1 := by
      intro k
      rcases le_or_gt s k with hk | hk
      · rw [a k hk]; rcases arrow_cases ω k (ζ k) with h | h <;> rw [h] <;> omega
      · left
        rcases Nat.lt_or_ge (k + 1) s with h | h
        · simp only [ζ, if_neg (not_le.2 hk), if_neg (not_le.2 h)]; omega
        · have : s = k + 1 := by omega
          subst this
          rw [z0]; simp [ζ]
    have := D_le ω (⟨ζ, hs, z0, by simp [ζ]⟩ : Path s x (s + n) (walk ω s x n))
    have j : jumps ω ζ s (s + n) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [if_pos (a k (Finset.mem_Ico.1 hk).1)]
    simp only [j] at this
    simpa using this

theorem comp (ω : ℕ → ℤ → Bool) (s t u : ℕ) (x y : ℤ) (h : s ≤ t) (h' : t ≤ u) :
    D ω s x u y = ⨅ z : ℤ, D ω s x t z + D ω t z u y := by
  apply le_antisymm
  · refine le_iInf fun z => ?_
    rcases att ω s x t z with e | ⟨γ, e⟩
    · simp [e]
    rcases att ω t z u y with e' | ⟨η, e'⟩
    · simp [e']
    rw [e, e']
    exact_mod_cast tri ω h h' γ.1 η.1 γ.2.1 η.2.1 γ.2.2.1 γ.2.2.2 η.2.2.1 η.2.2.2
  · refine le_iInf fun γ => ?_
    refine (iInf_le _ (γ.1 t)).trans ?_
    rw [jumps_add ω γ.1 h h']
    push_cast
    exact add_le_add (D_le ω (⟨γ.1, γ.2.1, γ.2.2.1, rfl⟩ : Path s x t (γ.1 t)))
      (D_le ω (⟨γ.1, γ.2.1, rfl, γ.2.2.2⟩ : Path t (γ.1 t) u y))

theorem quad (ω : ℕ → ℤ → Bool) (s t : ℕ) (x₁ x₂ y₁ y₂ : ℤ) (h : s ≤ t) (hx : x₁ ≤ x₂)
    (hy : y₁ ≤ y₂) (he : Even (x₂ - x₁)) :
    D ω s x₁ t y₁ + D ω s x₂ t y₂ ≤ D ω s x₁ t y₂ + D ω s x₂ t y₁ := by
  rcases att ω s x₁ t y₂ with e | ⟨γ, e⟩
  · simp [e]
  rcases att ω s x₂ t y₁ with e' | ⟨η, e'⟩
  · simp [e']
  obtain ⟨g, g1, g2, g3⟩ := γ
  obtain ⟨f, f1, f2, f3⟩ := η
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨k, a, b, c⟩ := meet g f g1 f1 s n (by rw [g2, f2]; exact hx) (by rwa [g2, f2])
    (by rw [g3, f3]; exact hy)
  rw [e, e']
  refine (add_le_add (tri ω a b g f g1 f1 g2 rfl c.symm f3)
    (tri ω a b f g f1 g1 f2 rfl c g3)).trans ?_
  simp only
  rw [jumps_add ω g a b, jumps_add ω f a b]
  exact_mod_cast (by omega)

end WebDist

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_15246_c2.main := fun ω =>
  ⟨WebDist.zero_iff ω, WebDist.comp ω, WebDist.quad ω⟩
