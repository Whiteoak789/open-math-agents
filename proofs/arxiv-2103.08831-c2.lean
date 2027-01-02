import OMAStatements.S_arxiv_2103_08831_c2
import Mathlib

namespace W5_08831

open SimpleGraph

theorem cf3 {V : Type} (H : SimpleGraph V) :
    H.CliqueFree 3 ↔ ∀ a b c, H.Adj a b → H.Adj a c → H.Adj b c → False := by
  classical
  constructor
  · intro h a b c hab hac hbc
    exact h {a, b, c} (is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩)
  · intro h t ht
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.1 ht
    exact h a b c hab hac hbc

theorem key {V : Type} (H : SimpleGraph V) (hH : H.CliqueFree 3) (x y : V)
    (h : ¬ (H ⊔ edge x y).CliqueFree 3) : ∃ z, H.Adj x z ∧ H.Adj z y := by
  rw [cf3] at h hH
  push_neg at h
  obtain ⟨a, b, c, hab, hac, hbc⟩ := h
  simp only [sup_adj, edge_adj] at hab hac hbc
  rcases hab with hab | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h1⟩ <;>
  rcases hac with hac | ⟨⟨h2, h3⟩ | ⟨h2, h3⟩, h4⟩ <;>
  rcases hbc with hbc | ⟨⟨h5, h6⟩ | ⟨h5, h6⟩, h7⟩ <;>
  first
  | exact (hH a b c hab hac hbc).elim
  | (subst_vars; exact (H.irrefl (by assumption)).elim)
  | (subst_vars; first | exact absurd rfl h1 | exact absurd rfl h4 | exact absurd rfl h7)
  | (subst_vars; exact ⟨_, by assumption, (by assumption : H.Adj _ _).symm⟩)
  | (subst_vars; exact ⟨_, (by assumption : H.Adj _ _).symm, by assumption⟩)
  | (subst_vars; exact ⟨_, by assumption, by assumption⟩)
  | (subst_vars; exact ⟨_, (by assumption : H.Adj _ _).symm, (by assumption : H.Adj _ _).symm⟩)

end W5_08831

open OMA.S_arxiv_2103_08831_c2 W5_08831 SimpleGraph in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_08831_c2.main := by
  intro G _ S h0 hneg
  have adj : ∀ x y : G, (cay S).Adj x y ↔ y - x ∈ S := by
    intro x y
    simp only [cay, fromRel_adj]
    constructor
    · rintro ⟨-, h | h⟩
      · exact h
      · simpa using hneg _ h
    · intro h
      refine ⟨fun e => h0 (by simpa [e] using h), Or.inl h⟩
  constructor
  · rintro ⟨hcf, hsat⟩
    refine ⟨fun a ha b hb hab => ?_, fun d hd hdS => ?_⟩
    · exact (cf3 _).1 hcf 0 a (a + b) ((adj _ _).2 (by simpa using ha))
        ((adj _ _).2 (by simpa using hab)) ((adj _ _).2 (by simpa using hb))
    · have hna : ¬ (cay S).Adj 0 d := by rw [adj]; simpa using hdS
      obtain ⟨z, h1, h2⟩ := key _ hcf 0 d (hsat 0 d (Ne.symm hd) hna)
      rw [adj] at h1 h2
      exact ⟨z - 0, h1, d - z, h2, by abel⟩
  · rintro ⟨hsf, hcov⟩
    refine ⟨(cf3 _).2 fun a b c hab hac hbc => ?_, fun x y hxy hn => ?_⟩
    · rw [adj] at hab hac hbc
      exact hsf _ hab _ hbc (by simpa using hac)
    · rw [adj] at hn
      obtain ⟨a, ha, b, hb, hab⟩ := hcov (y - x) (sub_ne_zero.2 (Ne.symm hxy)) hn
      intro hcf
      have hy : y = x + (a + b) := by rw [hab]; abel
      have hb' : y - (x + a) = b := by rw [hy]; abel
      refine (cf3 _).1 hcf x (x + a) y (Or.inl ((adj _ _).2 (by simpa using ha))) ?_
        (Or.inl ((adj _ _).2 (by rw [hb']; exact hb)))
      right
      rw [edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, hxy⟩
