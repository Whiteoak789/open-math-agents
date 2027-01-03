import OMAReductions.R_Borsuk_borsuk_conjecture_four_R4

theorem OMA.solution : OMA.R_Borsuk_borsuk_conjecture_four_R4.H1 := by
  intro horig s hs hnt
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hnt
  let f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun x => x - x₀
  have hf : Isometry f := Isometry.of_dist_eq (fun x y => by simp [f, dist_eq_norm])
  have ht_bdd : Bornology.IsBounded (f '' s) := by
    rw [Metric.isBounded_iff_ediam_ne_top, hf.ediam_image]
    exact Metric.isBounded_iff_ediam_ne_top.mp hs
  have ht_nt : (f '' s).Nontrivial :=
    ⟨f x₀, ⟨x₀, hx₀, rfl⟩, f y₀, ⟨y₀, hy₀, rfl⟩, fun h => hxy₀ (hf.injective h)⟩
  have ht_zero : (0 : EuclideanSpace ℝ (Fin 4)) ∈ f '' s :=
    ⟨x₀, hx₀, sub_self x₀⟩
  exact (Borsuk.HasBorsukCover.isometry_image_iff hf).mp (horig (f '' s) ht_bdd ht_nt ht_zero)
