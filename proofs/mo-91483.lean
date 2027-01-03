import OMAStatements.S_mo_91483
import Mathlib
-- Credit: @pankajarm

private def adjB (a b : Fin 6) : Bool :=
  (a.val, b.val) ∈ [(0,1),(1,0),(1,2),(2,1),(2,3),(3,2),(3,4),(4,3),(2,5),(5,2),(3,5),(5,3)]

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
private theorem rigid_aux : ∀ a0 a1 : Fin 6, adjB a0 a1 = true → ∀ a2 : Fin 6, adjB a1 a2 = true → a2 ≠ a0 →
    ∀ a3 : Fin 6, adjB a2 a3 = true → a3 ≠ a1 → a3 ≠ a0 →
    ∀ a4 : Fin 6, adjB a3 a4 = true → a4 ≠ a2 → a4 ≠ a1 → a4 ≠ a0 →
    ∀ a5 : Fin 6, adjB a2 a5 = true → adjB a3 a5 = true → a5 ≠ a0 → a5 ≠ a1 → a5 ≠ a4 →
    a0 = 0 ∧ a1 = 1 ∧ a2 = 2 ∧ a3 = 3 ∧ a4 = 4 ∧ a5 = 5 := by decide

theorem OMA.solution : type_of% @OMA.S_mo_91483.main :=
  ⟨⟨fun a b => adjB a b = true, ⟨by decide⟩, ⟨by decide⟩⟩, fun φ => by
    have h a b (hab : adjB a b = true) : adjB (φ a) (φ b) = true := φ.map_adj_iff.2 hab
    have ne a b (hab : a ≠ b) : φ a ≠ φ b := fun e => hab (φ.injective e)
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := rigid_aux _ _ (h 0 1 rfl) _ (h 1 2 rfl) (ne 2 0 (by decide))
      _ (h 2 3 rfl) (ne 3 1 (by decide)) (ne 3 0 (by decide)) _ (h 3 4 rfl) (ne 4 2 (by decide))
      (ne 4 1 (by decide)) (ne 4 0 (by decide)) _ (h 2 5 rfl) (h 3 5 rfl) (ne 5 0 (by decide))
      (ne 5 1 (by decide)) (ne 5 4 (by decide))
    exact RelIso.ext fun x => by fin_cases x <;> assumption⟩
