import OMAStatements.S_arxiv_2305_01196_c2
import Mathlib

namespace SimSim
open OMA.S_arxiv_2305_01196_c2

lemma mem_joint {m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : Fin m → Module.End ℂ V) (χ : Fin m → ℂ) (x : V) :
    x ∈ jointEigenspace A χ ↔ ∀ i, A i x = χ i • x := by
  simp [jointEigenspace, Submodule.mem_iInf]

lemma invariant {m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (A B : Fin m → Module.End ℂ V) (h : SimultaneouslySimilar A B) (χ : Fin m → ℂ) :
    Module.finrank ℂ (jointEigenspace A χ) = Module.finrank ℂ (jointEigenspace B χ) := by
  obtain ⟨S, hS⟩ := h
  have hmap : (jointEigenspace A χ).map (S : V →ₗ[ℂ] V) = jointEigenspace B χ := by
    ext y
    rw [Submodule.mem_map, mem_joint]
    constructor
    · rintro ⟨x, hx, rfl⟩ i
      rw [mem_joint] at hx
      have := hS i x
      rw [hx i, map_smul] at this
      exact this.symm
    · intro hy
      refine ⟨S.symm y, ?_, by simp⟩
      rw [mem_joint]
      intro i
      apply S.injective
      rw [hS, map_smul]
      simpa using hy i
  rw [← hmap]
  exact (LinearEquiv.finrank_map_eq S _).symm

lemma internal {m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : Fin m → Module.End ℂ V) (hc : ∀ i j, Commute (A i) (A j))
    (hs : ∀ i, (A i).IsSemisimple) : DirectSum.IsInternal (jointEigenspace A) := by
  have he : ∀ χ, jointEigenspace A χ = ⨅ i, (A i).maxGenEigenspace (χ i) := by
    intro χ
    unfold jointEigenspace
    refine iInf_congr fun i => ?_
    exact ((hs i).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace (χ i)).symm
  have he' : jointEigenspace A = fun χ => ⨅ i, (A i).maxGenEigenspace (χ i) := funext he
  rw [he']
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo A
      fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hc j i) φ
  · exact Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute A
      (fun i j _ => hc i j) fun i => Module.End.iSup_maxGenEigenspace_eq_top (A i)

lemma complete {m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A B : Fin m → Module.End ℂ V)
    (hA : DirectSum.IsInternal (jointEigenspace A)) (hB : DirectSum.IsInternal (jointEigenspace B))
    (h : ∀ χ, Module.finrank ℂ (jointEigenspace A χ) = Module.finrank ℂ (jointEigenspace B χ)) :
    SimultaneouslySimilar A B := by
  classical
  have e : ∀ χ, jointEigenspace A χ ≃ₗ[ℂ] jointEigenspace B χ :=
    fun χ => LinearEquiv.ofFinrankEq _ _ (h χ)
  let a := LinearEquiv.ofBijective (DirectSum.coeLinearMap (jointEigenspace A)) hA
  let b := LinearEquiv.ofBijective (DirectSum.coeLinearMap (jointEigenspace B)) hB
  let S : V ≃ₗ[ℂ] V := a.symm ≪≫ₗ (DFinsupp.mapRange.linearEquiv e) ≪≫ₗ b
  have key : ∀ χ (v : jointEigenspace A χ), S (v : V) = (e χ v : V) := by
    intro χ v
    have h1 : a.symm (v : V) = DirectSum.lof ℂ _ _ χ v := by
      rw [LinearEquiv.symm_apply_eq]
      exact (DirectSum.coeLinearMap_lof (R := ℂ) (jointEigenspace A) χ v).symm
    change b (DFinsupp.mapRange.linearEquiv e (a.symm (v : V))) = _
    rw [h1]
    have h2 : DFinsupp.mapRange.linearEquiv e (DirectSum.lof ℂ _ _ χ v) =
        DirectSum.lof ℂ _ (fun χ => jointEigenspace B χ) χ (e χ v) := by
      exact DFinsupp.mapRange_single (hf := fun i => map_zero (e i))
    rw [h2]
    exact DirectSum.coeLinearMap_lof (R := ℂ) (jointEigenspace B) χ (e χ v)
  refine ⟨S, fun i x => ?_⟩
  have hx : x ∈ ⨆ χ, jointEigenspace A χ := by rw [hA.submodule_iSup_eq_top]; trivial
  induction hx using Submodule.iSup_induction' with
  | mem χ x hx =>
    have hx' := (mem_joint A χ x).1 hx i
    have hy := (mem_joint B χ _).1 (e χ ⟨x, hx⟩).2 i
    rw [hx', map_smul, key χ ⟨x, hx⟩, hy]
  | zero => simp
  | add x y _ _ h1 h2 => simp only [map_add, h1, h2]

def N : Module.End ℂ (Fin 4 → ℂ) where
  toFun v := ![v 2, v 3, 0, 0]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

def M : Module.End ℂ (Fin 4 → ℂ) where
  toFun v := ![v 2, 0, v 3, 0]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

lemma N_apply (v) : N v = ![v 2, v 3, 0, 0] := rfl
lemma M_apply (v) : M v = ![v 2, 0, v 3, 0] := rfl

lemma eig (c : ℂ) (v : Fin 4 → ℂ) : N v = c • v ↔ M v = c • v := by
  rw [N_apply, M_apply]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp at h0 h1 h2 h3
    by_cases hc : c = 0
    · subst hc
      ext i; fin_cases i <;> simp_all
    · simp only [hc, false_or] at h2 h3
      rw [h2] at h0; rw [h3] at h1
      simp [hc] at h0 h1
      ext i; fin_cases i <;> simp_all
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp at h0 h1 h2 h3
    by_cases hc : c = 0
    · subst hc
      ext i; fin_cases i <;> simp_all
    · simp only [hc, false_or] at h1 h3
      rw [h3] at h2
      simp [hc] at h2
      rw [h2] at h0
      simp [hc] at h0
      ext i; fin_cases i <;> simp_all

end SimSim

open SimSim OMA.S_arxiv_2305_01196_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2305_01196_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m V _ _ _ A B h χ
    exact invariant A B h χ
  · intro m V _ _ _ A B hA hB sA sB
    exact ⟨fun h χ => invariant A B h χ, complete A B (internal A hA sA) (internal B hB sB)⟩
  · refine ⟨fun _ => N, fun _ => M, ?_, ?_⟩
    · intro χ
      ext v
      rw [mem_joint, mem_joint]
      exact forall_congr' fun i => eig _ _
    · rintro ⟨S, hS⟩
      have h1 : ∀ x, S (N (N x)) = M (M (S x)) := fun x => by rw [hS 0, hS 0]
      have h2 := h1 (S.symm ![0, 0, 0, 1])
      rw [S.apply_symm_apply] at h2
      have h3 : N (N (S.symm ![0, 0, 0, 1])) = 0 := by
        rw [N_apply, N_apply]; ext i; fin_cases i <;> simp
      rw [h3, map_zero] at h2
      have h4 := congrFun h2 0
      simp [M_apply] at h4
