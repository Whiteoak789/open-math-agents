import OMAStatements.S_mo_369917_c2
import Mathlib

open scoped Pointwise

namespace Mo369917Aux

open OMA.S_mo_369917_c2

/-- Exchanging the two labelled families of a paradoxical decomposition. -/
theorem swap_P {G : Type} [Group G] {m n : ℕ} (h : P G m n) : P G n m := by
  obtain ⟨A, x, y, hne, hdisj, hcov, hx, hy⟩ := h
  refine ⟨fun k => A k.swap, y, x, fun k => hne _, ?_, ?_, hy, hx⟩
  · intro a _ b _ hab
    refine hdisj (Set.mem_univ _) (Set.mem_univ _) ?_
    intro hEq
    exact hab (by simpa using congrArg Sum.swap hEq)
  · have hsurj : Function.Surjective (Sum.swap : Fin n ⊕ Fin m → Fin m ⊕ Fin n) :=
      fun k => ⟨k.swap, by simp⟩
    simpa using (hsurj.iUnion_comp (fun k : Fin m ⊕ Fin n => A k)).trans hcov

/-- Each of the two families of a paradoxical decomposition is nonempty. -/
theorem one_le_right {G : Type} [Group G] {m n : ℕ} (h : P G m n) : 1 ≤ n := by
  obtain ⟨A, x, y, hne, hdisj, hcov, hx, hy⟩ := h
  have h1 : (1 : G) ∈ ⋃ j, (y j) • A (Sum.inr j) := by rw [hy]; trivial
  rw [Set.mem_iUnion] at h1
  obtain ⟨j, -⟩ := h1
  exact j.pos

/-- A family of a paradoxical decomposition cannot consist of a single piece. -/
theorem two_le_left {G : Type} [Group G] {m n : ℕ} (h : P G m n) : 2 ≤ m := by
  have hn : 1 ≤ n := one_le_right h
  have hm : 1 ≤ m := one_le_right (swap_P h)
  by_contra hcon
  have hm1 : m = 1 := by omega
  subst hm1
  obtain ⟨A, x, y, hne, hdisj, hcov, hx, hy⟩ := h
  have hA : A (Sum.inl 0) = Set.univ := by
    ext g
    simp only [Set.mem_univ, iff_true]
    have hmem : x 0 * g ∈ ⋃ i, (x i) • A (Sum.inl i) := by rw [hx]; trivial
    rw [Set.mem_iUnion] at hmem
    obtain ⟨i, hi⟩ := hmem
    have hi0 : i = 0 := Subsingleton.elim _ _
    subst hi0
    rw [Set.mem_smul_set] at hi
    obtain ⟨b, hb, hbx⟩ := hi
    rw [smul_eq_mul] at hbx
    have : b = g := mul_left_cancel hbx
    rwa [this] at hb
  obtain ⟨g, hg⟩ := hne (Sum.inr ⟨0, hn⟩)
  have hd : Disjoint (A (Sum.inl 0)) (A (Sum.inr ⟨0, hn⟩)) :=
    hdisj (Set.mem_univ _) (Set.mem_univ _) (by simp)
  exact Set.disjoint_left.mp hd (by rw [hA]; trivial) hg

end Mo369917Aux

open Mo369917Aux OMA.S_mo_369917_c2

theorem OMA.solution : type_of% @OMA.S_mo_369917_c2.main := by
  intro G _
  refine ⟨fun m n => ⟨swap_P, swap_P⟩, fun m n h => ⟨two_le_left h, two_le_left (swap_P h)⟩, ?_⟩
  rintro ⟨⟨m, n, hsum, hP⟩, -⟩
  have hm : 2 ≤ m := two_le_left hP
  have hn : 2 ≤ n := two_le_left (swap_P hP)
  have hm5 : m ≤ 5 := by omega
  interval_cases m
  · have : n = 5 := by omega
    subst this
    exact Or.inl ⟨hP, swap_P hP⟩
  · have : n = 4 := by omega
    subst this
    exact Or.inr ⟨hP, swap_P hP⟩
  · have : n = 3 := by omega
    subst this
    exact Or.inr ⟨swap_P hP, hP⟩
  · have : n = 2 := by omega
    subst this
    exact Or.inl ⟨swap_P hP, hP⟩
