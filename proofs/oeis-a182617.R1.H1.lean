import OMAReductions.R_oeis_a182617_R1

-- Step oeis-a182617.R1.H1: hypothesis H1 of reduction oeis-a182617.R1
-- Credit: @Whiteoak789
-- H1 := ∀ s t : ℕ, s ≤ t → cells s ≤ cells t

namespace OMA.WOa182617
open OMA.S_oeis_a182617

theorem walk_succ (t : ℕ) : walk (t + 1) = step (walk t) := by
  unfold walk
  rw [Function.iterate_succ_apply']

theorem visited_mono {s t : ℕ} (h : s ≤ t) : ∀ x ∈ (walk s).2.2, x ∈ (walk t).2.2 := by
  induction t, h using Nat.le_induction with
  | base => exact fun x hx => hx
  | succ t _ ih =>
    intro x hx
    rw [walk_succ]
    exact List.mem_cons_of_mem _ (ih x hx)

theorem cells_finite (t : ℕ) :
    {c : ℤ × ℤ | ∀ k : Fin 6, c + dvec k ∈ (walk t).2.2}.Finite := by
  apply ((walk t).2.2.finite_toSet.image (fun x => x - dvec 0)).subset
  intro c hc
  exact ⟨c + dvec 0, hc 0, by simp⟩

end OMA.WOa182617

open OMA.WOa182617 in
theorem OMA.solution : OMA.R_oeis_a182617_R1.H1 := by
  intro s t h
  unfold OMA.S_oeis_a182617.cells
  apply Set.ncard_le_ncard _ (cells_finite t)
  intro c hc k
  exact visited_mono h _ (hc k)
