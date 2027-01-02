import OMAReductions.R_wp_1_factorization_conjecture_R1_H2_R1

/-
Released under the Apache License 2.0.
Uses the merged reduction by galkatz373 and Mathlib Hall and matching APIs.
-/

section

open Finset

private theorem decomposition {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) :
    ∀ N : V → Finset V, (∀ a, #(N a) = k + 1) → (∀ b, #{a | b ∈ N a} = k + 1) →
      ∃ d : V → V → Fin (k + 1),
        ∀ a b c e, b ∈ N a → e ∈ N c → d a b = d c e → (a = c ↔ b = e) := by
  induction k with
  | zero =>
    intro N h1 h2
    refine ⟨0, fun a b c e h h' _ => ⟨?_, ?_⟩⟩ <;> rintro rfl
    · exact card_le_one.1 (h1 a).le b h e h'
    · exact card_le_one.1 (h2 b).le a (by simpa) c (by simpa)
  | succ k ih =>
    intro N h1 h2
    obtain ⟨f, hf, hm⟩ := (all_card_le_biUnion_card_iff_exists_injective N).1 fun A =>
      Nat.le_of_mul_le_mul_right (card_mul_le_card_mul (fun a b => b ∈ N a)
        (fun a ha => (h1 a).ge.trans (card_le_card fun b hb => by simpa [hb] using ⟨a, ha, hb⟩))
        (fun b _ => (card_le_card (filter_subset_filter _ A.subset_univ)).trans (h2 b).le))
        (k + 1).succ_pos
    obtain ⟨d, hd⟩ := ih (fun a => (N a).erase (f a))
      (fun a => by rw [card_erase_of_mem (hm a), h1]; rfl) fun b => by
        obtain ⟨a, rfl⟩ := Finite.surjective_of_injective hf b
        have : ({x | f a ∈ (N x).erase (f x)} : Finset V) =
            ({x | f a ∈ N x} : Finset V).erase a := by
          ext; simp [hf.eq_iff, eq_comm]
        rw [this, card_erase_of_mem (by simpa using hm a), h2]; rfl
    refine ⟨fun x y => if y = f x then Fin.last _ else (d x y).castSucc,
      fun a b c e h h' he => ?_⟩
    dsimp only at he
    split_ifs at he with h3 h4 h4
    · rw [h3, h4, hf.eq_iff]
    · exact (Fin.castSucc_ne_last _ he.symm).elim
    · exact (Fin.castSucc_ne_last _ he).elim
    · exact hd a b c e (mem_erase.2 ⟨h3, h⟩) (mem_erase.2 ⟨h4, h'⟩) (Fin.castSucc_inj.1 he)

end

theorem OMA.solution : OMA.R_wp_1_factorization_conjecture_R1_H2_R1.H1 := by
  intro n k _ _ _ hk _ G _ hreg _ ⟨s⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨d, hd⟩ := decomposition (j + 1) (G.neighborFinset ·) hreg fun x => by
    rw [← hreg x]; exact congrArg Finset.card (by ext; simp [G.adj_comm])
  refine OMA.R_wp_1_factorization_conjecture_R1.coloring_of_pair G
    (fun x y => (if s x = 0 then d x y else 0) + if s y = 0 then d y x else 0)
    (fun _ _ => add_comm _ _) fun v y z hy hz e => ?_
  have h1 := s.valid hy
  have h2 := s.valid hz
  replace hy := (G.mem_neighborFinset _ _).2 hy
  replace hz := (G.mem_neighborFinset _ _).2 hz
  by_cases hv : s v = 0
  · rw [hv] at h1 h2
    simp [hv, h1.symm, h2.symm] at e
    exact (hd v y v z hy hz e).1 rfl
  · have h3 : s y = 0 := by omega
    have h4 : s z = 0 := by omega
    simp [hv, h3, h4] at e
    exact (hd y v z v (by simpa [G.adj_comm] using hy) (by simpa [G.adj_comm] using hz) e).2 rfl
