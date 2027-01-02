import OMAStatements.S_mo_263445
import Mathlib

namespace OMA.MO263445

open MeasureTheory Finset
open scoped ENNReal

/-- Finner's inequality, integrating over the coordinates in `s`. -/
private lemma finner {d : ℕ} {ι : Type*} [Fintype ι] (S : ι → Finset (Fin d)) (w : ι → ℝ)
    (hw : ∀ j, 0 ≤ w j) (f : ι → (Fin d → ℝ) → ℝ≥0∞) (m : ∀ j, Measurable (f j))
    (hf : ∀ j, DependsOn (f j) (S j))
    (s : Finset (Fin d)) (hs : ∀ i ∈ s, ∑ j with i ∈ S j, w j = 1) (x : Fin d → ℝ) :
    (∫⋯∫⁻_s, fun x => ∏ j, f j x ^ w j) x ≤ ∏ j, (∫⋯∫⁻_(s ∩ S j), f j) x ^ w j := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | insert i s hi ih =>
    have mG (j) : Measurable fun t => (∫⋯∫⁻_(s ∩ S j), f j) (Function.update x i t) :=
      ((m j).lmarginal _).comp (measurable_update x)
    have hc (t) : ∏ j with i ∉ S j, (∫⋯∫⁻_(s ∩ S j), f j) (Function.update x i t) ^ w j =
        ∏ j with i ∉ S j, (∫⋯∫⁻_(insert i s ∩ S j), f j) x ^ w j := by
      refine prod_congr rfl fun j hj => ?_
      rw [mem_filter] at hj
      rw [insert_inter_of_notMem hj.2]
      congr 1
      refine lintegral_congr fun y => hf j fun a ha => ?_
      simp [Function.updateFinset, ne_of_mem_of_not_mem (mem_coe.1 ha) hj.2]
    rw [lmarginal_insert _ (by fun_prop) hi]
    refine (lintegral_mono fun t => ih (fun k hk => hs k (mem_insert_of_mem hk)) _).trans ?_
    simp only [← prod_filter_mul_prod_filter_not univ (fun j => i ∈ S j), hc]
    rw [lintegral_mul_const _ (by fun_prop)]
    refine mul_le_mul' ((ENNReal.lintegral_prod_norm_pow_le _ (fun j _ => (mG j).aemeasurable)
      (hs i (mem_insert_self _ _)) fun j _ => hw j).trans_eq (prod_congr rfl fun j hj => ?_)) le_rfl
    rw [insert_inter_of_mem (mem_filter.1 hj).2, lmarginal_insert _ (m j) (by simp [hi])]

end OMA.MO263445

theorem OMA.solution : type_of% @OMA.S_mo_263445.main :=
  by
  intro d k hk1 _ f hf
  set q := (d - 1).choose (k - 1) with hq
  have hq0 : q ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h := OMA.MO263445.finner (fun I : {I : Finset (Fin d) // I.card = k} => I.1)
    (fun _ => (q : ℝ)⁻¹) (fun _ => by positivity) (fun I x => f I (fun a => x a) ^ q)
    (fun I => ((hf I).comp (by fun_prop)).pow_const _)
    (fun I _ _ e => congrArg (f I · ^ q) (funext fun a => e a a.2)) Finset.univ (fun i _ => ?_) 0
  · rw [MeasureTheory.lmarginal_univ] at h
    simp only [Finset.univ_inter, ENNReal.pow_rpow_inv_natCast hq0] at h
    simpa [MeasureTheory.lmarginal, Function.updateFinset, ← MeasureTheory.volume_pi] using h
  · rw [Finset.sum_const, nsmul_eq_mul, mul_inv_eq_one₀ (Nat.cast_ne_zero.2 hq0), Nat.cast_inj,
      hq, ← Finset.card_map (Function.Embedding.subtype _)]
    convert Finset.card_filter_powersetCard_subset {i} Finset.univ k (Finset.subset_univ _)
      (by simpa) using 2
    · ext; simp [and_comm]
    · simp
    · simp
