import OMAStatements.S_mo_379035_c2
import Mathlib

namespace P379035
open OMA.S_mo_379035_c2

variable {p : ℕ} [Fact p.Prime]

private lemma finite_case (G M : Type) [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] [AddCommGroup M] [Module ℚ_[p] M] [TopologicalSpace M]
    (ρ : Representation ℚ_[p] G M) (k : ℕ) (f : C(Fin (k + 2) → G, M)) (hf : Equivariant ρ f)
    (hd : ∀ g, d f g = 0) :
    ∃ b : C(Fin (k + 1) → G, M), Equivariant ρ b ∧ ∀ g, d b g = f g := by
  have := Fintype.ofFinite G
  have hc : (Fintype.card G : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨⟨fun g => (Fintype.card G : ℚ_[p])⁻¹ • ∑ t : G, f (Fin.cons t g),
    continuous_of_discreteTopology⟩, ?_, ?_⟩
  · intro s g
    change (_ : ℚ_[p]) • _ = ρ s ((_ : ℚ_[p]) • _)
    rw [map_smul, map_sum]
    congr 1
    refine (Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun t => ?_).symm
    rw [← hf]
    congr 1
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  · intro g
    have key : ∀ t : G, ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
        f (Fin.cons t fun j => g (i.succAbove j)) = f g := by
      intro t
      have h := hd (Fin.cons t g)
      unfold d at h
      rw [Fin.sum_univ_succ] at h
      have e0 : (fun j => (Fin.cons t g : Fin (k + 3) → G) ((0 : Fin (k + 3)).succAbove j)) = g := by
        funext j; simp
      have e1 : ∀ i : Fin (k + 2), (fun j => (Fin.cons t g : Fin (k + 3) → G) (i.succ.succAbove j))
          = Fin.cons t fun j => g (i.succAbove j) := by
        intro i; funext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simp
        · simp [Fin.succ_succAbove_succ]
      rw [e0] at h
      simp only [e1, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one,
        neg_smul, Finset.sum_neg_distrib] at h
      exact (sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h)).symm
    change ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • ((Fintype.card G : ℚ_[p])⁻¹ •
      ∑ t : G, f (Fin.cons t fun j => g (i.succAbove j))) = f g
    have : ∀ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • ((Fintype.card G : ℚ_[p])⁻¹ •
        ∑ t : G, f (Fin.cons t fun j => g (i.succAbove j))) = (Fintype.card G : ℚ_[p])⁻¹ •
        ∑ t : G, (-1 : ℤ) ^ (i : ℕ) • f (Fin.cons t fun j => g (i.succAbove j)) := by
      intro i; rw [smul_comm, Finset.smul_sum]
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.smul_sum, Finset.sum_comm,
      Finset.sum_congr rfl fun t _ => key t, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℚ_[p], smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Continuous additive maps ℤ_p^n → ℚ_p are linear. -/
private lemma linear {n : ℕ} (c : (Fin n → ℤ_[p]) →+ ℚ_[p]) (hc : Continuous c) (x : Fin n → ℤ_[p]) :
    c x = ∑ i, (x i : ℚ_[p]) * c (Pi.single i 1) := by
  have h : ∀ i (z : ℤ_[p]), c (Pi.single i z) = (z : ℚ_[p]) * c (Pi.single i 1) := by
    intro i
    refine congrFun (PadicInt.denseRange_intCast.equalizer ?_ ?_ ?_)
    · exact hc.comp (continuous_pi fun j => by
        by_cases hj : j = i
        · subst hj; simp only [Pi.single_eq_same]; exact continuous_id
        · simpa [hj] using continuous_const)
    · exact Continuous.mul continuous_subtype_val continuous_const
    · funext m
      have : (Pi.single i (m : ℤ_[p]) : Fin n → ℤ_[p]) = m • Pi.single i 1 := by
        rw [← Pi.single_smul]; simp
      change c (Pi.single i (m : ℤ_[p])) = ((m : ℤ_[p]) : ℚ_[p]) * _
      rw [this, map_zsmul]; simp
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
  exact Finset.sum_congr rfl fun i _ => h i _

private lemma d_one {G : Type} [TopologicalSpace G] (f : C(Fin 2 → G, ℚ_[p])) (g : Fin 3 → G) :
    d f g = f ![g 1, g 2] - f ![g 0, g 2] + f ![g 0, g 1] := by
  have e0 : (fun j => g ((0 : Fin 3).succAbove j)) = ![g 1, g 2] := by
    funext j; fin_cases j <;> rfl
  have e1 : (fun j => g ((1 : Fin 3).succAbove j)) = ![g 0, g 2] := by
    funext j; fin_cases j <;> rfl
  have e2 : (fun j => g ((2 : Fin 3).succAbove j)) = ![g 0, g 1] := by
    funext j; fin_cases j <;> rfl
  unfold d
  rw [Fin.sum_univ_three, e0, e1, e2]
  simp [sub_eq_add_neg]

private lemma degree_one (n : ℕ) (f : C(Fin 2 → Zp p n, ℚ_[p])) :
    (Equivariant (1 : Representation ℚ_[p] (Zp p n) ℚ_[p]) f ∧ ∀ g, d f g = 0) ↔
    ∃ L : (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] ℚ_[p], ∀ g, f g = L (diff (g 0) (g 1)) := by
  constructor
  · rintro ⟨he, hd⟩
    have he' : ∀ s a b : Zp p n, f ![s * a, s * b] = f ![a, b] := by
      intro s a b
      have := he s ![a, b]
      rw [show (fun i => s * (![a, b] : Fin 2 → Zp p n) i) = ![s * a, s * b] by
        funext i; fin_cases i <;> rfl] at this
      exact this
    have hadd : ∀ x y : Zp p n, f ![1, x * y] = f ![1, x] + f ![1, y] := by
      intro x y
      have h := hd ![1, x, x * y]
      rw [d_one] at h
      have h' := he' x 1 y
      rw [mul_one] at h'
      change f ![x, x * y] - f ![1, x * y] + f ![1, x] = 0 at h
      linear_combination h' - h
    let c : (Fin n → ℤ_[p]) →+ ℚ_[p] := AddMonoidHom.mk'
      (fun x => f ![1, Multiplicative.ofAdd x]) fun x y => hadd _ _
    have hc : Continuous c := by
      refine f.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_const
      · exact continuous_ofAdd
    refine ⟨∑ i, (LinearMap.proj i).smulRight (c (Pi.single i 1)), fun g => ?_⟩
    have h1 : f g = c (Multiplicative.toAdd ((g 0)⁻¹ * g 1)) := by
      have := he' (g 0) 1 ((g 0)⁻¹ * g 1)
      rw [mul_one, mul_inv_cancel_left] at this
      rw [show g = ![g 0, g 1] by funext i; fin_cases i <;> rfl]
      exact this
    rw [h1, linear c hc]
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp [diff, sub_eq_add_neg, add_comm]
  · rintro ⟨L, hL⟩
    refine ⟨fun s g => ?_, fun g => ?_⟩
    · rw [hL, hL]
      change _ = L _
      congr 1
      funext i
      simp [diff]
    · rw [d_one, hL, hL, hL, ← map_sub, ← map_add, ← map_zero L]
      congr 1
      funext i
      simp [diff]

private lemma unique (n : ℕ) (L L' : (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] ℚ_[p])
    (h : ∀ g h : Zp p n, L (diff g h) = L' (diff g h)) : L = L' := by
  refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
  have := h 1 (Multiplicative.ofAdd (Pi.single i 1))
  have e : diff (1 : Zp p n) (Multiplicative.ofAdd (Pi.single i 1)) = Pi.single i 1 := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [diff]
    · simp [diff, hj]
  rw [e] at this
  exact this

private lemma cobound (n : ℕ) (b : C(Fin 1 → Zp p n, ℚ_[p]))
    (hb : Equivariant (1 : Representation ℚ_[p] (Zp p n) ℚ_[p]) b) (g) : d b g = 0 := by
  have h : ∀ x : Fin 1 → Zp p n, b x = b fun _ => 1 := by
    intro x
    have := hb (x 0) fun _ => 1
    rw [show (fun i : Fin 1 => x 0 * 1) = x by funext i; rw [mul_one, Subsingleton.elim i 0]] at this
    exact this
  unfold d
  rw [Fin.sum_univ_two, h, h fun j => g ((1 : Fin 2).succAbove j)]
  simp

end P379035

theorem OMA.solution : type_of% @OMA.S_mo_379035_c2.main := by
  intro p _
  exact ⟨fun G M _ _ _ _ _ _ _ ρ k f => P379035.finite_case G M ρ k f,
    fun n => ⟨P379035.degree_one n, P379035.unique n, P379035.cobound n⟩⟩
