import OMAStatements.S_mo_157527_c2
-- Problem: mo-157527-c2
-- Upstream: open-math-agents statements/mo-157527-c2.lean (declaration OMA.S_mo_157527_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Induction on d = k - dim(U ⊓ W). If U = W take the constant chain. Otherwise pick w ∈ W \ U, and (by an intermediate-dimension lemma, built by adjoining vectors one at a time) a hyperplane A of U containing I = U ⊓ W. Put U′ = A ⊔ Kw (dimension k) and B = U ⊔ Kw (dimension k+1): U and U′ lie on the pencil (A, B), and I ⊔ Kw ≤ U′ ⊓ W, so dim(U′ ⊓ W) ≥ dim I + 1; prepend U to the chain from U′ to W given by induction. Finally k - dim(U ⊓ W) ≤ n - k because dim(U ⊔ W) + dim(U ⊓ W) = 2k and dim(U ⊔ W) ≤ n.
-/
namespace OMA.S_mo_157527_c2

open Module

theorem sup_span_finrank {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A : Submodule K V) (w : V) (hw : w ∉ A) :
    finrank K ↥(A ⊔ Submodule.span K {w}) = finrank K A + 1 := by
  have hw0 : w ≠ 0 := fun h => hw (h ▸ A.zero_mem)
  have hd : Disjoint A (Submodule.span K {w}) := (Submodule.disjoint_span_singleton' hw0).mpr hw
  have := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span K {w})
  rw [hd.eq_bot, finrank_bot, add_zero, finrank_span_singleton hw0] at this
  exact this

theorem intermediate {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : Submodule K V) : ∀ (j : ℕ) (S : Submodule K V), S ≤ T →
    finrank K S + j ≤ finrank K T → ∃ R : Submodule K V, S ≤ R ∧ R ≤ T ∧ finrank K R = finrank K S + j := by
  intro j
  induction j with
  | zero => intro S hST _; exact ⟨S, le_rfl, hST, rfl⟩
  | succ j ih =>
    intro S hST h
    have hlt : S < T := lt_of_le_of_ne hST (fun he => by rw [he] at h; omega)
    obtain ⟨t, htT, htS⟩ := SetLike.exists_of_lt hlt
    have h1 := sup_span_finrank S t htS
    obtain ⟨R, h2, h3, h4⟩ := ih (S ⊔ Submodule.span K {t})
      (sup_le hST ((Submodule.span_singleton_le_iff_mem _ _).mpr htT)) (by rw [h1]; omega)
    exact ⟨R, le_sup_left.trans h2, h3, by rw [h4, h1]; ring⟩

theorem chain (K : Type*) [Field K] (k n : ℕ) : ∀ d : ℕ, ∀ U W : Gr K k n,
    k - finrank K ↥(U.val ⊓ W.val : Submodule K (Fin n → K)) ≤ d →
    ∃ (m : ℕ) (P : Fin (m + 1) → Gr K k n),
      m ≤ k - finrank K ↥(U.val ⊓ W.val : Submodule K (Fin n → K)) ∧
      P 0 = U ∧ P (Fin.last m) = W ∧ ∀ i : Fin m, OnPencil (P i.castSucc) (P i.succ) := by
  intro d
  induction d with
  | zero =>
    intro U W hd
    have hIU : (U.val ⊓ W.val : Submodule K (Fin n → K)) = U.val :=
      Submodule.eq_of_le_of_finrank_le inf_le_left (by rw [U.2]; omega)
    have hIW : (U.val ⊓ W.val : Submodule K (Fin n → K)) = W.val :=
      Submodule.eq_of_le_of_finrank_le inf_le_right (by rw [W.2]; omega)
    have hUW : U = W := Subtype.ext (hIU.symm.trans hIW)
    exact ⟨0, fun _ => U, Nat.zero_le _, rfl, hUW, fun i => i.elim0⟩
  | succ d ih =>
    intro U W hd
    by_cases hUW : U = W
    · exact ⟨0, fun _ => U, Nat.zero_le _, rfl, hUW, fun i => i.elim0⟩
    set I : Submodule K (Fin n → K) := U.val ⊓ W.val with hI
    have hIk : finrank K I < k := by
      by_contra hc
      have hIU : I = U.val := Submodule.eq_of_le_of_finrank_le inf_le_left (by rw [U.2]; omega)
      have hIW : I = W.val := Submodule.eq_of_le_of_finrank_le inf_le_right (by rw [W.2]; omega)
      exact hUW (Subtype.ext (hIU.symm.trans hIW))
    have hWU : ¬ W.val ≤ U.val := by
      intro hle
      exact hUW (Subtype.ext (Submodule.eq_of_le_of_finrank_le hle (by rw [U.2, W.2])).symm)
    obtain ⟨w, hwW, hwU⟩ := SetLike.not_le_iff_exists.mp hWU
    obtain ⟨A, hIA, hAU, hAd⟩ := intermediate U.val (k - 1 - finrank K I) I inf_le_left
      (by rw [U.2]; omega)
    have hwA : w ∉ A := fun h => hwU (hAU h)
    have hU'd := sup_span_finrank A w hwA
    let U' : Gr K k n := ⟨A ⊔ Submodule.span K {w}, by rw [hU'd, hAd]; omega⟩
    have hpen : OnPencil U U' := by
      refine ⟨A, U.val ⊔ Submodule.span K {w}, by rw [hAd]; omega, ?_, hAU, le_sup_left,
        le_sup_left, sup_le_sup_right hAU _⟩
      rw [sup_span_finrank U.val w hwU, U.2]
    have hle : I ⊔ Submodule.span K {w} ≤ (U'.val ⊓ W.val : Submodule K (Fin n → K)) :=
      le_inf (sup_le (hIA.trans le_sup_left) le_sup_right)
        (sup_le inf_le_right ((Submodule.span_singleton_le_iff_mem _ _).mpr hwW))
    have hwI : w ∉ I := fun h => hwU (Submodule.mem_inf.mp h).1
    have hmono := Submodule.finrank_mono hle
    rw [sup_span_finrank I w hwI] at hmono
    obtain ⟨m', P', h1, h2, h3, h4⟩ := ih U' W (by omega)
    refine ⟨m' + 1, Fin.cons U P', by omega, rfl, ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ]; exact h3
    · intro i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, h2]
        exact hpen
      | succ j =>
        rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
        exact h4 j

theorem sol_aux :
    ∀ (K : Type*) [Field K] (k n : ℕ), 0 < k → k < n →
      ∀ U W : Gr K k n,
        ∃ (m : ℕ) (P : Fin (m + 1) → Gr K k n),
          m ≤ k - Module.finrank K (U.val ⊓ W.val : Submodule K (Fin n → K)) ∧
          m ≤ min k (n - k) ∧
          P 0 = U ∧ P (Fin.last m) = W ∧
          ∀ i : Fin m, OnPencil (P i.castSucc) (P i.succ)
 := by
  intro K _ k n hk hkn U W
  obtain ⟨m, P, h1, h2, h3, h4⟩ := chain K k n _ U W le_rfl
  refine ⟨m, P, h1, ?_, h2, h3, h4⟩
  have hs := Submodule.finrank_sup_add_finrank_inf_eq U.val W.val
  have hle : finrank K ↥(U.val ⊔ W.val) ≤ n := by
    have := Submodule.finrank_le (U.val ⊔ W.val)
    rwa [Module.finrank_fin_fun] at this
  rw [U.2, W.2] at hs
  exact le_min (by omega) (by omega)

end OMA.S_mo_157527_c2

theorem OMA.solution : type_of% @OMA.S_mo_157527_c2.main := OMA.S_mo_157527_c2.sol_aux
