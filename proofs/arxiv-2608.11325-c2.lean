import OMAStatements.S_arxiv_2608_11325_c2
import Mathlib

open Polynomial OMA.S_arxiv_2608_11325_c2

namespace L3KE.Bivector

variable {K : Type} [Field K]

/-- Per-degree rank-nullity bookkeeping (the earlier edition's Theorem 3.1 conjunct, used here
only as a helper). -/
theorem dimEq (C : ℕ → Type) [∀ k, AddCommGroup (C k)] [∀ k, Module K (C k)]
    [∀ k, Module.Finite K (C k)] (d : ∀ k, C (k + 1) →ₗ[K] C k)
    (hd : ∀ k, d k ∘ₗ d (k + 1) = 0) (k : ℕ) :
    Module.finrank K (C k) = Module.finrank K (H C d k) + r C d k + r C d (k + 1) := by
  have hle : LinearMap.range (d k) ≤ Z C d k := by
    cases k with
    | zero => exact le_top
    | succ j =>
      rintro _ ⟨y, rfl⟩
      exact LinearMap.congr_fun (hd j) y
  set Bd := (LinearMap.range (d k)).comap (Z C d k).subtype with hBd
  have e : Bd ≃ₗ[K] LinearMap.range (d k) :=
    { toFun := fun z => ⟨z.val.val, z.property⟩
      invFun := fun z => ⟨⟨z.val, hle z.property⟩, z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hq := Bd.finrank_quotient_add_finrank
  have hq' : Module.finrank K (H C d k) + Module.finrank K (LinearMap.range (d k)) =
      Module.finrank K (Z C d k) := by rw [← e.finrank_eq]; exact hq
  have hz : Module.finrank K (Z C d k) + r C d k = Module.finrank K (C k) := by
    cases k with
    | zero =>
      show Module.finrank K (⊤ : Submodule K (C 0)) + 0 = _
      rw [add_zero, finrank_top]
    | succ j =>
      show Module.finrank K (LinearMap.ker (d j)) + Module.finrank K (LinearMap.range (d j)) = _
      rw [add_comm]
      exact (d j).finrank_range_add_finrank_ker
  show Module.finrank K (C k) = _ + _ + Module.finrank K (LinearMap.range (d k))
  omega

/-- Ranks are forced by cell counts and Betti numbers. -/
theorem forced (C : ℕ → Type) [∀ k, AddCommGroup (C k)] [∀ k, Module K (C k)]
    [∀ k, Module.Finite K (C k)] (d : ∀ k, C (k + 1) →ₗ[K] C k)
    (hd : ∀ k, d k ∘ₗ d (k + 1) = 0) (c b s : ℕ → ℕ)
    (hcs : ∀ k, c k = b k + (match k with | 0 => 0 | j + 1 => s j) + s k)
    (hc : ∀ k, Module.finrank K (C k) = c k) (hb : ∀ k, Module.finrank K (H C d k) = b k) :
    ∀ k, r C d (k + 1) = s k := by
  intro k
  induction k with
  | zero =>
    have h := dimEq C d hd 0
    have h2 := hcs 0
    rw [hc, hb] at h
    simp only [show r C d 0 = 0 from rfl] at h
    simp only at h2
    omega
  | succ j ih =>
    have h := dimEq C d hd (j + 1)
    have h2 := hcs (j + 1)
    rw [hc, hb, ih] at h
    simp only at h2
    omega

theorem cells6_eq (k : ℕ) : cells6 k = sphere14 k +
    (match k with | 0 => 0 | j + 1 => corr6 j) + corr6 k := by
  rcases Nat.lt_or_ge k 16 with h | h
  · interval_cases k <;> rfl
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 16 := ⟨k - 16, by omega⟩
    simp [cells6, corr6, sphere14]

theorem cells5_eq (k : ℕ) : cells5 k = sphere9 k +
    (match k with | 0 => 0 | j + 1 => corr5 j) + corr5 k := by
  rcases Nat.lt_or_ge k 11 with h | h
  · interval_cases k <;> rfl
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 11 := ⟨k - 11, by omega⟩
    simp [cells5, corr5, sphere9]

/-- The shifted rank sequence `0, B₀, B₁, ...`. -/
def rk (k : ℕ) : ℕ := match k with | 0 => 0 | j + 1 => corr6 j

/-- The model complex: `C_k = K^{β_k} × K^{r_k} × K^{r_{k+1}}`. -/
abbrev CC (K : Type) [Field K] (k : ℕ) : Type :=
  (Fin (sphere14 k) → K) × (Fin (rk k) → K) × (Fin (rk (k + 1)) → K)

/-- The model differential `(x, y, z) ↦ (0, 0, y)`. -/
def dd (K : Type) [Field K] (k : ℕ) : CC K (k + 1) →ₗ[K] CC K k :=
  (LinearMap.inr K _ _ ∘ₗ LinearMap.inr K _ _) ∘ₗ
    (LinearMap.fst K _ _ ∘ₗ LinearMap.snd K _ _)

theorem dd_comp (k : ℕ) : dd K k ∘ₗ dd K (k + 1) = 0 := by
  ext x <;> simp [dd]

theorem range_dd (k : ℕ) :
    Module.finrank K (LinearMap.range (dd K k)) = rk (k + 1) := by
  have hs : LinearMap.range (LinearMap.fst K (Fin (rk (k + 1)) → K) (Fin (rk (k + 2)) → K) ∘ₗ
      LinearMap.snd K (Fin (sphere14 (k + 1)) → K) _) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    exact ⟨(0, y, 0), rfl⟩
  have hi : Function.Injective (LinearMap.inr K (Fin (sphere14 k) → K) _ ∘ₗ
      LinearMap.inr K (Fin (rk k) → K) (Fin (rk (k + 1)) → K)) := by
    intro a b h
    simpa using h
  unfold dd
  rw [LinearMap.range_comp_of_range_eq_top _ hs, LinearMap.finrank_range_of_inj hi]
  simp

theorem finrank_CC (k : ℕ) : Module.finrank K (CC K k) = cells6 k := by
  rw [cells6_eq]
  simp only [CC, Module.finrank_prod, Module.finrank_fin_fun]
  cases k <;> simp [rk]; ring

theorem r_dd (k : ℕ) : r (CC K) (dd K) k = rk k := by
  cases k with
  | zero => rfl
  | succ j => exact range_dd j

end L3KE.Bivector

open L3KE.Bivector in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_11325_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [F6, E6, Q6, R6, cells6, Finset.sum_range_succ]
    ring
  · simp [cells6, corr6, Finset.sum_range_succ]
    ring
  · intro K _ C _ _ _ d hd hc hb
    exact forced C d hd cells6 sphere14 corr6 cells6_eq hc hb
  · intro K _
    refine ⟨CC K, inferInstance, inferInstance, inferInstance, dd K, dd_comp, finrank_CC, ?_⟩
    intro k
    have h := dimEq (CC K) (dd K) dd_comp k
    rw [finrank_CC, r_dd, r_dd, cells6_eq] at h
    cases k <;> simp only [rk] at h ⊢ <;> omega
  · simp [F5, Q5, cells5, Finset.sum_range_succ]
    ring
  · simp [cells5, corr5, Finset.sum_range_succ]
    ring
  · intro K _ C _ _ _ d hd hc hb
    exact forced C d hd cells5 sphere9 corr5 cells5_eq hc hb
