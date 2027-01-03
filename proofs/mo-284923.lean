import OMAStatements.S_mo_284923
open OMA.S_mo_284923

theorem OMA.solution : type_of% @OMA.S_mo_284923.main := by
  intro B I _ _ _ _ D m hm
  have p0 (r p n : ℤ) : PageCycle D m r p n 0 := by simp [PageCycle, InFiltration, SplitDifferential.total]
  have van {r : ℤ} (hr : 2 ≤ r) (hc : r = m → CorrectionCriterion D) : PageDifferentialVanishes D m r := fun p n x hx => by
    by_cases hout : m < p + r
    · have hz : D.total n x = 0 := Prod.ext (hx.2.1 (by omega)) (hx.2.2 hout)
      exact ⟨0, 0, p0 _ _ _, p0 _ _ _, by rw [hz, zero_add]; exact Prod.ext (by simp [SplitDifferential.total]) (by simp [SplitDifferential.total])⟩
    by_cases hp : p = 0
    · subst p; have hb : D.quotient n x.1 = 0 := hx.2.1 (by omega)
      by_cases he : r = m
      · obtain ⟨i, hi⟩ := hc he n x.1 hb
        exact ⟨0, (0, i + x.2), p0 _ _ _, ⟨⟨fun _ => rfl, fun _ => by omega⟩, ⟨fun _ => map_zero _, fun _ => by omega⟩⟩,
          by simp [SplitDifferential.total, hb, map_add, hi]⟩
      · have tsq : D.total (n + 1) (D.total n x) = 0 := Prod.ext (D.quotient_sq n x.1) <| by
          change D.twisting (n + 1) (D.quotient n x.1) + D.ideal (n + 1) (D.twisting n x.1 + D.ideal n x.2) = 0
          rw [map_add, ← add_assoc, D.twisting_sq, D.ideal_sq, zero_add]
        exact ⟨D.total n x, 0, ⟨⟨fun _ => hb, fun _ => by omega⟩, by simp [tsq, InFiltration]⟩, p0 _ _ _, by simp [SplitDifferential.total]⟩
    · exact ⟨0, x, p0 _ _ _, ⟨⟨fun _ => hx.1.1 (by omega), fun _ => hx.1.2 (by omega)⟩,
        by simpa only [show p + 1 + (r - 1) = p + r by omega] using hx.2⟩, by simp⟩
  refine ⟨⟨fun h n b hb => ?_, fun h r hr => van hr fun _ => h⟩, fun r hr => van (by omega) (by omega)⟩
  obtain ⟨u, v, hu, hv, huv⟩ := h m hm 0 n (b, 0) (by simp [PageCycle, InFiltration, SplitDifferential.total, hb])
  have hu0 : u = 0 := Prod.ext (hu.1.1 (by omega)) (hu.1.2 (by omega))
  exact ⟨v.2, by simpa [SplitDifferential.total, hu0, hv.1.1 (by omega)] using (congrArg Prod.snd huv).symm⟩
