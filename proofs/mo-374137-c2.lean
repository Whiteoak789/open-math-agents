import OMAStatements.S_mo_374137_c2
import Mathlib

namespace MO374137C2

open ComplexConjugate

lemma nsq_ne (c d : ℂ) (h : c ≠ 0 ∨ d ≠ 0) : c * conj c + d * conj d ≠ 0 := by
  rw [Complex.mul_conj, Complex.mul_conj]
  have : 0 < Complex.normSq c + Complex.normSq d := by
    rcases h with h | h
    · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h) (Complex.normSq_nonneg d)
    · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg c) (Complex.normSq_pos.mpr h)
  exact_mod_cast this.ne'

/-- Fields for the complement of `Π₂`. -/
noncomputable def v : Fin 3 → (Fin 4 → ℂ) → (Fin 4 → ℂ) :=
  ![fun p => ![p 2, 0, p 3, 0], fun p => ![0, p 2, 0, p 3],
    fun p => ![p 0 * conj (p 3), p 1 * conj (p 3), -(p 0 * conj (p 2)), -(p 1 * conj (p 2))]]

/-- Fields for the complement of `Π₁`. -/
noncomputable def u : Fin 3 → (Fin 4 → ℂ) → (Fin 4 → ℂ) :=
  ![fun p => ![p 0, p 1, 0, 0], fun p => ![0, 0, p 0, p 1],
    fun p => ![conj (p 1) * p 2, -(conj (p 0) * p 2), conj (p 1) * p 3, -(conj (p 0) * p 3)]]

lemma cont_vec (f : (Fin 4 → ℂ) → Fin 4 → ℂ) (h : ∀ k, Continuous fun p => f p k) :
    Continuous f := continuous_pi h

lemma v_cont : ∀ j, Continuous (v j) := by
  intro j
  apply cont_vec
  intro k
  fin_cases j <;> fin_cases k <;> simp [v] <;> fun_prop

lemma u_cont : ∀ j, Continuous (u j) := by
  intro j
  apply cont_vec
  intro k
  fin_cases j <;> fin_cases k <;> simp [u] <;> fun_prop

lemma v_span (p : Fin 4 → ℂ) (hp : p 2 ≠ 0 ∨ p 3 ≠ 0) (i : Fin 4) :
    OMA.S_mo_374137_c2.w p i ∈ Submodule.span ℂ (Set.range fun j => v j p) := by
  have hN := nsq_ne (p 2) (p 3) hp
  set N := p 2 * conj (p 2) + p 3 * conj (p 3) with hNdef
  rw [Submodule.mem_span_range_iff_exists_fun]
  fin_cases i
  · refine ⟨![N⁻¹ * (p 0 * conj (p 2)), N⁻¹ * (p 1 * conj (p 2)), N⁻¹ * p 3], ?_⟩
    funext k
    fin_cases k <;> simp [Fin.sum_univ_three, v, OMA.S_mo_374137_c2.w] <;> field_simp <;>
      rw [hNdef] <;> ring
  · refine ⟨![N⁻¹ * (p 0 * conj (p 3)), N⁻¹ * (p 1 * conj (p 3)), -(N⁻¹ * p 2)], ?_⟩
    funext k
    fin_cases k <;> simp [Fin.sum_univ_three, v, OMA.S_mo_374137_c2.w] <;> field_simp <;>
      rw [hNdef] <;> ring
  · refine ⟨![1, 0, 0], ?_⟩
    funext k
    fin_cases k <;> simp [Fin.sum_univ_three, v, OMA.S_mo_374137_c2.w]
  · refine ⟨![0, 1, 0], ?_⟩
    funext k
    fin_cases k <;> simp [Fin.sum_univ_three, v, OMA.S_mo_374137_c2.w]

lemma u_span (p : Fin 4 → ℂ) (hp : p 0 ≠ 0 ∨ p 1 ≠ 0) (i : Fin 4) :
    OMA.S_mo_374137_c2.w p i ∈ Submodule.span ℂ (Set.range fun j => u j p) := by
  have hN := nsq_ne (p 0) (p 1) hp
  set N := p 0 * conj (p 0) + p 1 * conj (p 1) with hNdef
  rw [Submodule.mem_span_range_iff_exists_fun]
  fin_cases i
  · refine ⟨![1, 0, 0], ?_⟩
    funext k
    fin_cases k <;> simp [Fin.sum_univ_three, u, OMA.S_mo_374137_c2.w]
  · refine ⟨![0, 1, 0], ?_⟩
    funext k
    fin_cases k <;> simp [Fin.sum_univ_three, u, OMA.S_mo_374137_c2.w]
  · refine ⟨![N⁻¹ * (p 2 * conj (p 0)), N⁻¹ * (p 3 * conj (p 0)), N⁻¹ * p 1], ?_⟩
    funext k
    fin_cases k <;> simp [Fin.sum_univ_three, u, OMA.S_mo_374137_c2.w] <;> field_simp <;>
      rw [hNdef] <;> ring
  · refine ⟨![N⁻¹ * (p 2 * conj (p 1)), N⁻¹ * (p 3 * conj (p 1)), -(N⁻¹ * p 0)], ?_⟩
    funext k
    fin_cases k <;> simp [Fin.sum_univ_three, u, OMA.S_mo_374137_c2.w] <;> field_simp <;>
      rw [hNdef] <;> ring

end MO374137C2

theorem OMA.solution : type_of% @OMA.S_mo_374137_c2.main :=
  ⟨⟨MO374137C2.v, MO374137C2.v_cont, MO374137C2.v_span⟩,
    ⟨MO374137C2.u, MO374137C2.u_cont, MO374137C2.u_span⟩⟩
