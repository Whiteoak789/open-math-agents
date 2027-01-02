import OMAStatements.S_arxiv_1806_05168_c2
import Mathlib

namespace BockTurner
open OMA.S_arxiv_1806_05168_c2 LinearMap Module

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

lemma dimE (f : V →ₗ[ZMod 2] V) (h : f ∘ₗ f = 0) :
    finrank (ZMod 2) (E₂ f) + 2 * finrank (ZMod 2) (range f) = finrank (ZMod 2) V := by
  have hle : range f ≤ ker f := LinearMap.range_le_ker_iff.2 h
  have h1 := Submodule.finrank_quotient_add_finrank ((range f).submoduleOf (ker f))
  have h2 := (Submodule.submoduleOfEquivOfLe hle).finrank_eq
  have h3 := f.finrank_range_add_finrank_ker
  rw [h2] at h1
  change finrank (ZMod 2) (ker f ⧸ (range f).submoduleOf (ker f)) + _ = _
  omega

end BockTurner

open BockTurner OMA.S_arxiv_1806_05168_c2 LinearMap Module in
theorem OMA.solution : type_of% @OMA.S_arxiv_1806_05168_c2.main := by
  intro V _ _ _ β ν T hβ hT hν h
  have bb : ∀ v, β (β v) = 0 := fun v => LinearMap.congr_fun hβ v
  have nn : ∀ v, ν (ν v) = 0 := fun v => by
    have : ν v ∈ ker ν := hν ▸ LinearMap.mem_range_self ν v
    exact this
  have tv : ∀ v, T v = β (ν v) + ν (β v) := fun v => by rw [h]; rfl
  have cb : ∀ v, T (β v) = β (T v) := fun v => by rw [tv, tv, map_add, bb, bb]; simp
  have cn : ∀ v, T (ν v) = ν (T v) := fun v => by rw [tv, tv, map_add, nn, nn]; simp
  have dβ := dimE β hβ
  have dT := dimE T hT
  have rle : range T ≤ range β ⊔ (range β).map ν := by
    rintro _ ⟨v, rfl⟩
    rw [tv]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, ⟨v, rfl⟩, rfl⟩
  have r1 : finrank (ZMod 2) (range T) ≤ 2 * finrank (ZMod 2) (range β) := by
    have a := Submodule.finrank_mono rle
    have b := Submodule.finrank_add_le_finrank_add_finrank (range β) ((range β).map ν)
    have c := Submodule.finrank_map_le ν (range β)
    omega
  refine ⟨?_, ?_, by omega, ?_⟩
  · intro v hv
    rw [LinearMap.mem_ker] at hv
    rw [tv, hv, map_zero, add_zero]; exact ⟨_, rfl⟩
  · have key : ∀ f : V →ₗ[ZMod 2] V, (∀ v, T (f v) = f (T v)) →
        (∀ v ∈ ker T, f v ∈ ker T) ∧ ∀ v ∈ range T, f v ∈ range T := by
      intro f hf
      refine ⟨fun v hv => ?_, ?_⟩
      · rw [LinearMap.mem_ker] at hv ⊢; rw [hf, hv, map_zero]
      · rintro _ ⟨v, rfl⟩; exact ⟨f v, hf v⟩
    rintro f (rfl | rfl)
    · exact key _ cb
    · exact key _ cn
  · intro A B t
    have dec : ∀ v, ∃ a ∈ A, ∃ b ∈ B, a + b = v := fun v =>
      Submodule.mem_sup.1 (t.compl.sup_eq_top ▸ Submodule.mem_top)
    have dis : ∀ v, v ∈ A → v ∈ B → v = 0 := fun v h1 h2 =>
      Submodule.disjoint_def.1 t.compl.disjoint v h1 h2
    have rB : range β ≤ B := by
      rintro _ ⟨v, rfl⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := dec v
      rw [map_add, t.βB b hb, add_zero]; exact t.βA a ha
    have rA : range ν ≤ A := by
      rintro _ ⟨v, rfl⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := dec v
      rw [map_add, t.νA a ha, zero_add]; exact t.νB b hb
    have inj : ∀ b ∈ B, ν b = 0 → b = 0 := fun b hb h0 =>
      dis b (rA (hν ▸ (LinearMap.mem_ker.2 h0))) hb
    constructor
    · have s1 : range β ≤ range T := by
        rintro _ ⟨v, rfl⟩
        obtain ⟨a, ha, b, hb, rfl⟩ := dec v
        have : a ∈ range ν := hν ▸ (LinearMap.mem_ker.2 (t.νA a ha))
        obtain ⟨w, rfl⟩ := this
        obtain ⟨a', ha', b', hb', rfl⟩ := dec w
        refine ⟨b', ?_⟩
        rw [tv, t.βB b' hb', map_add, map_add, t.βB b hb, t.νA a' ha']; simp
      have s2 : (range β).map ν ≤ range T := by
        rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
        obtain ⟨a, ha, b, hb, rfl⟩ := dec v
        refine ⟨a, ?_⟩
        rw [tv, t.νA a ha, map_add, t.βB b hb]; simp
      have hd : range β ⊓ (range β).map ν = ⊥ := by
        rw [eq_bot_iff]
        rintro x ⟨h1, ⟨y, _, rfl⟩⟩
        exact dis _ (rA ⟨y, rfl⟩) (rB h1)
      have a := Submodule.finrank_mono (sup_le s1 s2)
      have b := Submodule.finrank_sup_add_finrank_inf_eq (range β) ((range β).map ν)
      rw [hd, finrank_bot] at b
      have c : finrank (ZMod 2) ((range β).map ν) = finrank (ZMod 2) (range β) := by
        have e : (range β).map ν = range (ν.domRestrict (range β)) := by
          rw [LinearMap.range_domRestrict]
        rw [e]
        refine LinearMap.finrank_range_of_inj ?_
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        rintro ⟨x, hx⟩ h0
        have := inj x (rB hx) h0
        exact Subtype.ext this
      omega
    · intro v hv
      rw [LinearMap.mem_ker, tv] at hv
      have h1 : β (ν v) ∈ B := rB ⟨_, rfl⟩
      have h2 : ν (β v) = -β (ν v) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hv
      have h3 : ν (β v) = 0 := dis _ (rA ⟨_, rfl⟩) (h2 ▸ B.neg_mem h1)
      exact inj _ (rB ⟨v, rfl⟩) h3
