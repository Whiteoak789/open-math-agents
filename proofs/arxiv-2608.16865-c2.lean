import OMAStatements.S_arxiv_2608_16865_c2
import Mathlib

namespace L3KD16865
open OMA.S_arxiv_2608_16865_c2

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- Monomial matrices on any finite index type. -/
def mono (τ : Equiv.Perm Y) (w : Y → ℂ) : Matrix Y Y ℂ := fun i j => if i = τ j then w i else 0

lemma mono_mul (τ τ' : Equiv.Perm Y) (w w' : Y → ℂ) :
    mono τ w * mono τ' w' = mono (τ'.trans τ) (fun i => w i * w' (τ.symm i)) := by
  ext i j
  simp only [Matrix.mul_apply, mono]
  rw [Finset.sum_eq_single (τ' j)]
  · rw [if_pos rfl]
    simp only [Equiv.trans_apply]
    by_cases h : i = τ (τ' j)
    · subst h; simp
    · simp [h]
  · intro k _ hk
    simp [hk]
  · simp

lemma perm_eq_of_mono_eq (τ τ' : Equiv.Perm Y) (w w' : Y → ℂ) (hw : ∀ i, w i ≠ 0)
    (h : mono τ w = mono τ' w') : τ = τ' := by
  ext1 j
  have := congrFun (congrFun h (τ j)) j
  simp only [mono, if_true] at this
  by_contra hne
  rw [if_neg hne] at this
  exact hw _ this

/-- The permutation of `X × X × X` acting as `σ` on the first two factors. -/
def s12 {X : Type} (σ : Equiv.Perm (X × X)) : Equiv.Perm (X × X × X) :=
  ((Equiv.prodAssoc X X X).symm.trans (Equiv.prodCongr σ (Equiv.refl X))).trans (Equiv.prodAssoc X X X)

/-- The permutation of `X × X × X` acting as `σ` on the last two factors. -/
def s23 {X : Type} (σ : Equiv.Perm (X × X)) : Equiv.Perm (X × X × X) :=
  Equiv.prodCongr (Equiv.refl X) σ

variable {X : Type} [Fintype X] [DecidableEq X]

lemma R12_mono (σ : Equiv.Perm (X × X)) (d : X × X → ℂ) :
    R12 (monomial σ d) = mono (s12 σ) (fun i => d (i.1, i.2.1)) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [R12, monomial, mono, s12, Equiv.trans_apply, Equiv.prodAssoc_symm_apply,
    Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, Equiv.prodAssoc_apply]
  generalize σ (a', b') = p
  obtain ⟨p1, p2⟩ := p
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

lemma R23_mono (σ : Equiv.Perm (X × X)) (d : X × X → ℂ) :
    R23 (monomial σ d) = mono (s23 σ) (fun i => d i.2) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [R23, monomial, mono, s23, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq]
  generalize σ (b', c') = p
  obtain ⟨p1, p2⟩ := p
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

end L3KD16865

open OMA.S_arxiv_2608_16865_c2 L3KD16865 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_16865_c2.main := by
  intro X _ _ σ d hd hYB
  unfold IsYB at hYB ⊢
  rw [R12_mono, R23_mono, mono_mul, mono_mul, mono_mul, mono_mul] at hYB
  rw [R12_mono, R23_mono, mono_mul, mono_mul, mono_mul, mono_mul]
  have hperm := perm_eq_of_mono_eq _ _ _ _
    (fun i => mul_ne_zero (mul_ne_zero (hd _) (hd _)) (hd _)) hYB
  rw [hperm]
