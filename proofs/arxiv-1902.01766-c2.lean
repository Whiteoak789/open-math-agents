import OMAStatements.S_arxiv_1902_01766_c2
import Mathlib

namespace ToarBackward
open OMA.S_arxiv_1902_01766_c2 Matrix

lemma frob_trace {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : frobSq M = (M * Mᵀ).trace := by
  simp [frobSq, Matrix.trace, Matrix.mul_apply, sq]

lemma frob_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frobSq M := by unfold frobSq; positivity

lemma frob_zero {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} (h : frobSq M ≤ 0) : M = 0 := by
  have h0 := le_antisymm h (frob_nonneg M)
  unfold frobSq at h0
  ext i j
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at h0
  have h1 := h0 i (Finset.mem_univ _)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)] at h1
  simpa using h1 j (Finset.mem_univ _)

/-- Pythagoras for the perturbations. -/
lemma pyth {n k : ℕ} {E F : Matrix (Fin n) (Fin n) ℝ} {V W R : Matrix (Fin n) (Fin k) ℝ}
    (hV : Vᵀ * V + Wᵀ * W = 1) (h : E * V + F * W = -R) :
    frobSq E + frobSq F = frobSq R + frobSq (E + R * Vᵀ) + frobSq (F + R * Wᵀ) := by
  have h1 : (E * V * Rᵀ).trace + (F * W * Rᵀ).trace = -(R * Rᵀ).trace := by
    rw [← trace_add, ← Matrix.add_mul, h, Matrix.neg_mul, trace_neg]
  have h2 : (R * (Vᵀ * V) * Rᵀ).trace + (R * (Wᵀ * W) * Rᵀ).trace = (R * Rᵀ).trace := by
    rw [← trace_add, ← Matrix.add_mul, ← Matrix.mul_add, hV, Matrix.mul_one]
  have h3 : ∀ (X : Matrix (Fin n) (Fin n) ℝ) (Y : Matrix (Fin n) (Fin k) ℝ),
      frobSq (X + R * Yᵀ) = frobSq X + 2 * (X * Y * Rᵀ).trace + (R * (Yᵀ * Y) * Rᵀ).trace := by
    intro X Y
    have e : (R * Yᵀ * Xᵀ).trace = (X * Y * Rᵀ).trace := by
      rw [← trace_transpose]; simp [Matrix.mul_assoc]
    rw [frob_trace, frob_trace, transpose_add, transpose_mul, transpose_transpose, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      trace_add, trace_add, trace_add, e]
    simp only [Matrix.mul_assoc]; ring
  rw [h3, h3, frob_trace R]; linarith

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- An unreduced Arnoldi relation forces the basis to span the Krylov spaces of `T`. -/
lemma arnoldi {k : ℕ} (T : M →ₗ[ℝ] M) (v : Fin (k + 1) → M) (H : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (hH : ∀ (i : Fin (k + 1)) (j : Fin k), (j : ℕ) + 1 < i → H i j = 0) (hs : ∀ j : Fin k, H j.succ j ≠ 0)
    (h : ∀ j : Fin k, T (v j.castSucc) = ∑ i, H i j • v i) :
    ∀ m ≤ k, Submodule.span ℝ {x | ∃ i : Fin (k + 1), (i : ℕ) ≤ m ∧ x = v i} =
      Submodule.span ℝ {x | ∃ i ≤ m, x = (T ^ i) (v 0)} := by
  intro m
  induction m with
  | zero =>
    intro _
    congr 1; ext x; constructor
    · rintro ⟨i, hi, rfl⟩
      have : i = 0 := Fin.ext (by simpa using hi)
      exact ⟨0, le_rfl, by simp [this]⟩
    · rintro ⟨i, hi, rfl⟩
      have : i = 0 := by omega
      exact ⟨0, by simp, by simp [this]⟩
  | succ m ih =>
    intro hm
    have IH := ih (by omega)
    let j : Fin k := ⟨m, by omega⟩
    have hS : Submodule.span ℝ {x | ∃ i : Fin (k + 1), (i : ℕ) ≤ m ∧ x = v i} ≤
        Submodule.span ℝ {x | ∃ i : Fin (k + 1), (i : ℕ) ≤ m + 1 ∧ x = v i} :=
      Submodule.span_mono fun x ⟨i, hi, e⟩ => ⟨i, by omega, e⟩
    have hK : Submodule.span ℝ {x | ∃ i ≤ m, x = (T ^ i) (v 0)} ≤
        Submodule.span ℝ {x | ∃ i ≤ m + 1, x = (T ^ i) (v 0)} :=
      Submodule.span_mono fun x ⟨i, hi, e⟩ => ⟨i, by omega, e⟩
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x ⟨i, hi, rfl⟩
      rcases Nat.lt_or_ge i (m + 1) with h1 | h1
      · exact hK (IH ▸ Submodule.subset_span ⟨i, by omega, rfl⟩)
      have hij : i = j.succ := Fin.ext (by simp [j]; omega)
      have h2 : T (v j.castSucc) ∈ Submodule.span ℝ {x | ∃ i ≤ m + 1, x = (T ^ i) (v 0)} := by
        have h3 : v j.castSucc ∈ Submodule.span ℝ {x | ∃ i ≤ m, x = (T ^ i) (v 0)} :=
          IH ▸ Submodule.subset_span ⟨j.castSucc, by simp [j], rfl⟩
        have h4 := Submodule.mem_map_of_mem (f := T) h3
        rw [Submodule.map_span] at h4
        refine Submodule.span_mono ?_ h4
        rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨i + 1, by omega, by rw [pow_succ']; rfl⟩
      rw [h j, ← Finset.add_sum_erase _ _ (Finset.mem_univ j.succ)] at h2
      have h5 : ∑ i ∈ Finset.univ.erase j.succ, H i j • v i ∈
          Submodule.span ℝ {x | ∃ i ≤ m + 1, x = (T ^ i) (v 0)} := by
        refine Submodule.sum_mem _ fun i hi => ?_
        rcases Nat.lt_or_ge i (m + 1) with h6 | h6
        · exact Submodule.smul_mem _ _ (hK (IH ▸ Submodule.subset_span ⟨i, by omega, rfl⟩))
        · have h7 : i ≠ j.succ := (Finset.mem_erase.1 hi).1
          have h8 : (i : ℕ) ≠ m + 1 := fun e => h7 (Fin.ext (by simp [j, e]))
          rw [hH i j (by simp [j]; omega), zero_smul]; exact Submodule.zero_mem _
      have h9 := (Submodule.add_mem_iff_left _ h5).1 h2
      rw [hij]
      exact (Submodule.smul_mem_iff _ (hs j)).1 h9
    · rw [Submodule.span_le]
      rintro x ⟨i, hi, rfl⟩
      rcases Nat.lt_or_ge i (m + 1) with h1 | h1
      · exact hS (IH ▸ Submodule.subset_span ⟨i, by omega, rfl⟩)
      have hi' : i = m + 1 := by omega
      subst hi'
      have h3 : (T ^ m) (v 0) ∈ Submodule.span ℝ {x | ∃ i : Fin (k + 1), (i : ℕ) ≤ m ∧ x = v i} :=
        IH ▸ Submodule.subset_span ⟨m, le_rfl, rfl⟩
      have h4 := Submodule.mem_map_of_mem (f := T) h3
      rw [Submodule.map_span] at h4
      have h5 : T ((T ^ m) (v 0)) = (T ^ (m + 1)) (v 0) := by rw [pow_succ']; rfl
      rw [h5] at h4
      refine Submodule.span_le.2 ?_ h4
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      let j' : Fin k := ⟨i, by omega⟩
      have e : i = j'.castSucc := Fin.ext (by simp [j'])
      rw [e, h j']
      refine Submodule.sum_mem _ fun l _ => ?_
      rcases Nat.lt_or_ge (i + 1) l with h6 | h6
      · rw [hH l j' (by simpa [j'] using h6), zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, by omega, rfl⟩)

/-- The linearisation of the quadratic problem. -/
def lin {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) :=
  LinearMap.prod (A.mulVecLin.coprod B.mulVecLin) (LinearMap.fst ℝ _ _)

lemma lin_pow {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (r₁ r₀ : Fin n → ℝ) (i : ℕ) :
    (lin A B ^ i) (r₀, r₁) = (krylovSeq A B r₁ r₀ (i + 1), krylovSeq A B r₁ r₀ i) := by
  induction i with
  | zero => simp [krylovSeq]
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    simp [lin, krylovSeq]

lemma col_mul {n m k : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) (H : Matrix (Fin m) (Fin k) ℝ) (j : Fin k) :
    (V * H)ᵀ j = ∑ i, H i j • Vᵀ i := by
  ext a; simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]

lemma col_mulVec {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin n) (Fin k) ℝ) (j : Fin k) :
    (A * V)ᵀ j = A *ᵥ Vᵀ j := by
  ext a; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

lemma spans {n k : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {V₁ V₂ : Matrix (Fin n) (Fin (k + 1)) ℝ}
    {H : Matrix (Fin (k + 1)) (Fin k) ℝ} (hH : ∀ (i : Fin (k + 1)) (j : Fin k), (j : ℕ) + 1 < i → H i j = 0) (hs : ∀ j : Fin k, H j.succ j ≠ 0)
    (h1 : A * init V₁ + B * init V₂ = V₁ * H) (h2 : init V₁ = V₂ * H) :
    Submodule.span ℝ (Set.range V₁ᵀ ∪ Set.range V₂ᵀ) = krylovSpace A B (V₂ᵀ 0) (V₁ᵀ 0) (k + 1) := by
  let v : Fin (k + 1) → (Fin n → ℝ) × (Fin n → ℝ) := fun i => (V₁ᵀ i, V₂ᵀ i)
  have key := arnoldi (lin A B) v H hH hs (fun j => by
    have e1 : A *ᵥ V₁ᵀ j.castSucc + B *ᵥ V₂ᵀ j.castSucc = ∑ i, H i j • V₁ᵀ i := by
      rw [← col_mul, ← h1, transpose_add, show ∀ X Y : Matrix (Fin k) (Fin n) ℝ, (X + Y) j = X j + Y j from fun _ _ => rfl, col_mulVec, col_mulVec]; rfl
    have e2 : V₁ᵀ j.castSucc = ∑ i, H i j • V₂ᵀ i := by rw [← col_mul, ← h2]; rfl
    apply Prod.ext
    · rw [Prod.fst_sum]; simpa [lin, v] using e1
    · rw [Prod.snd_sum]; simpa [lin, v] using e2) k le_rfl
  have hp : ∀ i, (lin A B ^ i) (v 0) = _ := fun i => lin_pow A B (V₂ᵀ 0) (V₁ᵀ 0) i
  simp only [hp] at key
  unfold krylovSpace
  apply le_antisymm
  · rw [Submodule.span_le]
    have mem : ∀ i, v i ∈ Submodule.span ℝ {x | ∃ i ≤ k, x = (krylovSeq A B (V₂ᵀ 0) (V₁ᵀ 0) (i + 1),
        krylovSeq A B (V₂ᵀ 0) (V₁ᵀ 0) i)} := fun i => key ▸ Submodule.subset_span ⟨i, by omega, rfl⟩
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · have := Submodule.mem_map_of_mem (f := LinearMap.fst ℝ _ _) (mem i)
      rw [Submodule.map_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
      exact ⟨l + 1, by omega, rfl⟩
    · have := Submodule.mem_map_of_mem (f := LinearMap.snd ℝ _ _) (mem i)
      rw [Submodule.map_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
      exact ⟨l, by omega, rfl⟩
  · rw [Submodule.span_le]
    rintro x ⟨i, hi, rfl⟩
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; exact Submodule.subset_span (Or.inr ⟨0, rfl⟩)
    obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
    have : (krylovSeq A B (V₂ᵀ 0) (V₁ᵀ 0) (l + 1), krylovSeq A B (V₂ᵀ 0) (V₁ᵀ 0) l) ∈
        Submodule.span ℝ {x | ∃ i : Fin (k + 1), (i : ℕ) ≤ k ∧ x = v i} :=
      key ▸ Submodule.subset_span ⟨l, by omega, rfl⟩
    have := Submodule.mem_map_of_mem (f := LinearMap.fst ℝ _ _) this
    rw [Submodule.map_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    exact Or.inl ⟨l, rfl⟩

end ToarBackward

open ToarBackward OMA.S_arxiv_1902_01766_c2 Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_01766_c2.main := by
  intro n k A B V₁ V₂ H R hH h1 h2 hV
  have back : IsBackward A B V₁ V₂ H (-(R * (init V₁)ᵀ)) (-(R * (init V₂)ᵀ)) := by
    unfold IsBackward
    have : R * ((init V₁)ᵀ * init V₁) + R * ((init V₂)ᵀ * init V₂) = R := by rw [← Matrix.mul_add, hV, Matrix.mul_one]
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    calc _ = (A * init V₁ + B * init V₂) - (R * ((init V₁)ᵀ * init V₁) + R * ((init V₂)ᵀ * init V₂)) := by abel
      _ = _ := by rw [this, h1]; abel
  have res : ∀ E F, IsBackward A B V₁ V₂ H E F → E * init V₁ + F * init V₂ = -R := by
    intro E F h
    unfold IsBackward at h
    rw [Matrix.add_mul, Matrix.add_mul] at h
    have : E * init V₁ + F * init V₂ =
      (A * init V₁ + E * init V₁ + (B * init V₂ + F * init V₂)) - (A * init V₁ + B * init V₂) := by abel
    rw [this, h, h1]; abel
  refine ⟨⟨back, ?_⟩, fun E F h hne => ?_, fun hs E F h => spans hH hs h h2⟩
  · rw [pyth hV (res _ _ back)]; simp [frobSq]
  · have hp := pyth hV (res E F h)
    by_contra hc
    have a := frob_nonneg (E + R * (init V₁)ᵀ)
    have b := frob_nonneg (F + R * (init V₂)ᵀ)
    have a' := frob_zero (M := E + R * (init V₁)ᵀ) (by linarith)
    have b' := frob_zero (M := F + R * (init V₂)ᵀ) (by linarith)
    exact hne (Prod.ext (eq_neg_of_add_eq_zero_left a') (eq_neg_of_add_eq_zero_left b'))
