import OMAStatements.S_arxiv_2407_09881
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_09881.main := by
  intro G H _ _ _ φ χ μ lon hc hμ hl hne
  have hab : Commute (φ μ) (φ lon) := hc.map φ
  let ψ : Multiplicative (ℤ × ℤ) →* H :=
    { toFun := fun x => φ μ ^ (Multiplicative.toAdd x).1 * φ lon ^ (Multiplicative.toAdd x).2
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
        have h := (hab.zpow_zpow (Multiplicative.toAdd y).1 (Multiplicative.toAdd x).2).symm
        calc φ μ ^ (Multiplicative.toAdd x).1 * φ μ ^ (Multiplicative.toAdd y).1 *
              (φ lon ^ (Multiplicative.toAdd x).2 * φ lon ^ (Multiplicative.toAdd y).2)
            = φ μ ^ (Multiplicative.toAdd x).1 * (φ lon ^ (Multiplicative.toAdd x).2 *
                φ μ ^ (Multiplicative.toAdd y).1) * φ lon ^ (Multiplicative.toAdd y).2 := by rw [h.eq]; group
          _ = _ := by group }
  have hinj : Function.Injective ψ := (injective_iff_map_eq_one ψ).2 fun x hx => by
    have hm : (Multiplicative.toAdd x).1 = 0 := by
      have h1 := congrArg χ hx
      simp [ψ, hl] at h1
      exact h1.resolve_left hμ
    have hn : (Multiplicative.toAdd x).2 = 0 := by
      simp [ψ, hm] at hx
      exact hx.resolve_left hne
    exact Multiplicative.toAdd.injective (Prod.ext hm hn)
  have hrange : ψ.range = (Subgroup.closure {μ, lon}).map φ := by
    rw [MonoidHom.map_closure, Set.image_pair]
    refine le_antisymm ?_ ((Subgroup.closure_le _).2 ?_)
    · rintro _ ⟨x, rfl⟩
      exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)
        (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)
    · rintro _ (rfl | rfl)
      · exact ⟨Multiplicative.ofAdd (1, 0), by simp [ψ]⟩
      · exact ⟨Multiplicative.ofAdd (0, 1), by simp [ψ]⟩
  exact ⟨(MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)⟩
