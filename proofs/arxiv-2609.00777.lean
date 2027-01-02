import OMAStatements.S_arxiv_2609_00777

open OMA.S_arxiv_2609_00777

private lemma aff_eq {Ω : Type*} (A B : Set (Ω → ℝ)) (hA : ∀ a ∈ A, a ∈ affineSpan B)
    (hB : ∀ b ∈ B, b ∈ affineSpan A) : affineSpan A = affineSpan B :=
  le_antisymm (Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨Submodule.subset_span (Set.mem_insert _ _), hA⟩))
    (Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨Submodule.subset_span (Set.mem_insert _ _), hB⟩))

private lemma imp_lin {Ω : Type*} (T : Finset Ω) (c : Ω → Cell) (f g : ℝ → ℝ) (a d : ℝ)
    (hfg : ∀ x, f x = g x + a * x + d) (hne : (observed T c).Nonempty) :
    impute T (fun ω => numericMap f (c ω)) = impute T (fun ω => numericMap g (c ω)) + a • impute T c + d • (1 : Ω → ℝ) := by
  have hobs (h : ℝ → ℝ) : observed T (fun ω => numericMap h (c ω)) = observed T c := by
    unfold observed; refine Finset.filter_congr fun ω _ => ?_; dsimp only; cases c ω <;> rfl
  have hcard : ((observed T c).card : ℝ) ≠ 0 := mod_cast (Finset.card_pos.2 hne).ne'
  have hsum : (∑ s ∈ observed T c, (numericMap f (c s)).elim id (fun _ => (0 : ℝ))) =
      (∑ s ∈ observed T c, (numericMap g (c s)).elim id (fun _ => (0 : ℝ))) +
      a * (∑ s ∈ observed T c, (c s).elim id (fun _ => (0 : ℝ))) + (observed T c).card * d := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, show ((observed T c).card : ℝ) * d = ∑ _ ∈ observed T c, d by simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    unfold observed at hs; rw [Finset.mem_filter] at hs
    cases h : c s with | inl x => simp [numericMap, hfg] | inr u => rw [h] at hs; simp at hs
  funext ω; unfold impute; rw [hobs, hobs]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
  cases c ω with
  | inl x => simp [numericMap, hfg]
  | inr u => rw [hsum]; simp only [numericMap, Sum.elim_inr]; field_simp

private lemma span_shift {Ω ι J : Type*} (T : Finset Ω) (X : Ω → ι → Cell) (p : J → ι)
    (hobs : ∀ i, (observed T fun ω => X ω i).Nonempty) (f g : ℝ → ℝ) (a d : ℝ) (hfg : ∀ x, f x = g x + a * x + d) :
    affineSpan (Set.range (fun i => impute T fun ω => X ω i) ∪ Set.range (fun j => impute T fun ω => numericMap f (X ω (p j)))) =
    affineSpan (Set.range (fun i => impute T fun ω => X ω i) ∪ Set.range (fun j => impute T fun ω => numericMap g (X ω (p j)))) := by
  have key (j) := imp_lin T (fun ω => X ω (p j)) f g a d hfg (hobs (p j))
  refine aff_eq _ _ ?_ ?_ <;> rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
  · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩))
  · beta_reduce; rw [key j]; exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨p j, rfl⟩)))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
  · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨i, rfl⟩))
  · beta_reduce; rw [show (impute T fun ω => numericMap g (X ω (p j))) = (impute T fun ω => numericMap f (X ω (p j))) - a • impute T (fun ω => X ω (p j)) - d • 1 by rw [key j]; abel]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨p j, rfl⟩)))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_00777.main := by
  intro Ω ι J₂ J₃ T X p₂ p₃ hobs Z₂ Z₃ base h₂ h₃
  refine ⟨le_antisymm ?_ ?_,
    span_shift T X p₂ hobs H₂ (· ^ 2) 0 (-1) fun x => by unfold H₂; ring,
    span_shift T X p₃ hobs H₃ (· ^ 3) (-2) 0 fun x => by unfold H₃; ring,
    fun C m s hs => aff_eq _ _ ?_ ?_⟩
  · have mn (f : ℝ → ℝ) (hf : Measurable f) : Measurable (numericMap f) := Measurable.sumElim (measurable_inl.comp hf) measurable_inr
    have hg : Measurable (fun x : ι → Cell => (x, fun j => numericMap H₂ (x (p₂ j)), fun j => numericMap H₃ (x (p₃ j)))) :=
      measurable_id.prodMk ((measurable_pi_lambda _ fun j => (mn _ (by unfold H₂; fun_prop)).comp (measurable_pi_apply _)).prodMk
        (measurable_pi_lambda _ fun j => (mn _ (by unfold H₃; fun_prop)).comp (measurable_pi_apply _)))
    have hcomp : (fun ω => (X ω, Z₂ ω, Z₃ ω)) = (fun x : ι → Cell => (x, fun j => numericMap H₂ (x (p₂ j)), fun j => numericMap H₃ (x (p₃ j)))) ∘ X := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hg.comap_le
  · rw [show X = Prod.fst ∘ (fun ω => (X ω, Z₂ ω, Z₃ ω)) from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  · rintro _ ⟨j, rfl⟩; beta_reduce
    rw [show (fun ω => (C j ω - m j) / s j) = (1 / s j) • C j + (-(m j) / s j) • 1 by funext ω; simp; field_simp; ring]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
  · rintro _ ⟨j, rfl⟩
    rw [show C j = s j • (fun ω => (C j ω - m j) / s j) + m j • 1 by funext ω; simp; field_simp [hs j]; ring]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
