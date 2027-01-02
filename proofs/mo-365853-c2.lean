import OMAStatements.S_mo_365853_c2

open OMA.S_mo_365853_c2 MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_365853_c2.main := by
  intro r w M hw hM
  have hlo (j : Fin r) : 0 ≤ lo w j := Finset.sum_nonneg fun k _ => hw k
  have hend (j : Fin r) :
      lo w j + w j = ∑ k ∈ insert j (Finset.univ.filter (· < j)), w k := by
    rw [Finset.sum_insert (by simp), lo, add_comm]
  have hend_le (j : Fin r) : lo w j + w j ≤ M := by
    rw [hend]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hw k).trans hM
  have hsep (j k : Fin r) (h : j < k) : lo w j + w j ≤ lo w k := by
    rw [hend, lo]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hw i)
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with rfl | hi
    · exact h
    · exact hi.trans h
  have hsub (j : Fin r) : A w j ⊆ Set.Ico 0 M :=
    fun _ hu => ⟨(hlo j).trans hu.1, hu.2.trans_le (hend_le j)⟩
  have hdis (j k : Fin r) (h : j < k) : Disjoint (A w j) (A w k) := by
    rw [Set.disjoint_left]
    intro u hu hv
    exact (not_lt_of_ge ((hsep j k h).trans hv.1)) hu.2
  have hvol (j : Fin r) : volume (A w j) = ENNReal.ofReal (w j) := by
    rw [A, Real.volume_Ico, add_sub_cancel_left]
  refine ⟨hsub, ?_, hvol, ?_⟩
  · intro j k h
    rcases lt_or_gt_of_ne h with hjk | hkj
    · exact hdis j k hjk
    · exact (hdis k j hkj).symm
  · intro g
    have hm (j : Fin r) : MeasurableSet (A w j) := measurableSet_Ico
    have hi (j : Fin r) :
        Integrable ((A w j).indicator (fun _ => g j)) volume := by
      rw [integrable_indicator_iff (hm j)]
      exact integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_lt_top.ne)
    rw [integral_finset_sum _ (fun j _ => (hi j).integrableOn)]
    apply Finset.sum_congr rfl
    intro j _
    rw [setIntegral_indicator (hm j), Set.inter_eq_right.mpr (hsub j),
      setIntegral_const, Measure.real, hvol, ENNReal.toReal_ofReal (hw j), smul_eq_mul]
