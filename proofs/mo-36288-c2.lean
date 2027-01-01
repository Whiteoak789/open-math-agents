import OMAStatements.S_mo_36288_c2
import Mathlib.Init

open OMA.S_mo_36288_c2

theorem OMA.solution : type_of% @OMA.S_mo_36288_c2.main := by
  intro R _ _ _ _ hl a b
  obtain ⟨az, za, mz, zm, mo, om, comm, assoc, cancel⟩ := hl
  have entry (P Q : Mat R) (a b : R) (h : mult (mult P (N a)) Q = N b) :
      b = (P.1 * Q.2.2.2) * a := by
    have e := congrArg (fun M : Mat R => M.2.1) h
    simp only [mult, N, mz, zm, az, za] at e
    rw [assoc, comm Q.2.2.2 a, ← assoc]
    exact e.symm
  constructor
  · simp only [mult, N, mz, zm, az]
  constructor
  · rintro ⟨P, Q, _, _, h, k⟩
    have hb := entry P Q a b h
    have ha := entry Q P b a k
    by_cases h0 : b = 0
    · rw [h0, mz] at ha
      exact ⟨1, 1, mo 1, by rw [h0, ha, mz]⟩
    · refine ⟨P.1 * Q.2.2.2, Q.1 * P.2.2.2, ?_, hb⟩
      apply cancel b _ h0
      rw [assoc, ← ha, ← hb]
  · rintro ⟨u, v, huv, rfl⟩
    have hvu := (comm v u).trans huv
    refine ⟨(u,0,0,1), (v,0,0,1), ?_, ?_, ?_, ?_⟩ <;>
      simp only [mult, N, mz, zm, mo, om, az, za, huv, hvu, ← assoc]
