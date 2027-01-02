import OMAStatements.S_mo_229941_c2
-- Problem: mo-229941-c2
-- Upstream: open-math-agents statements/mo-229941-c2.lean (declaration OMA.S_mo_229941_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Lemmas on partialProd: pp g 0 = 1 and pp g (j+1) = pp g j * g j (induction on n), hence pp is continuous and pp of (x_j⁻¹ x_{j+1}) is x_0⁻¹ x_i. So toHom (toInhom F) = F for equivariant F (equivariance at x_0⁻¹), toInhom (toHom f) = f always; continuity and equivariance of toHom f are direct. dHom ∘ toHom = toHom ∘ dInhom: split Σ over Fin (n+2) as i = 0, i = j+1 (j < n) and i = n+1; the i = 0 term gives x_0·y_0·f(y∘succ), the last term f(y∘castSucc), and for i = j+1 the differences of x∘succAbove(j+1) are exactly mulFace j y (case split k < j, k = j, k > j on values). The last claim follows: F = toHom (toInhom F).
-/
namespace OMA.S_mo_229941_c2

theorem pp_zero {G : Type} [Group G] : ∀ {n : ℕ} (g : Fin n → G), partialProd g 0 = 1
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem pp_succ {G : Type} [Group G] : ∀ {n : ℕ} (g : Fin n → G) (j : Fin n),
    partialProd g j.succ = partialProd g j.castSucc * g j
  | 0, _, j => j.elim0
  | n + 1, g, j => by
    cases j using Fin.cases with
    | zero =>
      show g 0 * partialProd (fun k => g k.succ) 0 = partialProd g 0 * g 0
      rw [pp_zero, pp_zero, mul_one, one_mul]
    | succ k =>
      have := pp_succ (fun k => g k.succ) k
      rw [← Fin.succ_castSucc]
      show g 0 * partialProd (fun k => g k.succ) k.succ =
        g 0 * partialProd (fun k => g k.succ) k.castSucc * g k.succ
      rw [this, mul_assoc]

theorem pp_cont {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {n : ℕ}
    (i : Fin (n + 1)) : Continuous fun g : Fin n → G => partialProd g i := by
  induction i using Fin.induction with
  | zero => simp only [pp_zero]; exact continuous_const
  | succ j ih => simp only [pp_succ]; exact ih.mul (continuous_apply j)

theorem pp_diff {G : Type} [Group G] {n : ℕ} (x : Fin (n + 1) → G) (i : Fin (n + 1)) :
    partialProd (fun j : Fin n => (x j.castSucc)⁻¹ * x j.succ) i = (x 0)⁻¹ * x i := by
  induction i using Fin.induction with
  | zero => rw [pp_zero, inv_mul_cancel]
  | succ j ih => rw [pp_succ, ih, mul_assoc, mul_inv_cancel_left]

theorem hom_inhom {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A] {n : ℕ}
    (F : (Fin (n + 1) → G) → A) (hF : ∀ g x, F (fun i => g * x i) = g • F x) :
    toHom (toInhom F) = F := by
  funext x
  simp only [toHom, toInhom]
  rw [funext (pp_diff x), hF, smul_inv_smul]

theorem inhom_hom {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A] {n : ℕ}
    (f : (Fin n → G) → A) : toInhom (toHom f) = f := by
  funext g
  simp only [toInhom, toHom]
  rw [pp_zero, one_smul]
  congr 1
  funext j
  rw [pp_succ, inv_mul_cancel_left]

theorem sa_val {m : ℕ} (p : Fin (m + 1)) (i : Fin m) :
    (p.succAbove i : ℕ) = if (i : ℕ) < (p : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def]

theorem dcomm {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A] {n : ℕ}
    (f : (Fin n → G) → A) : dHom (toHom f) = toHom (dInhom f) := by
  funext x
  have hx : ∀ a b : Fin (n + 2), (a : ℕ) = b → x a = x b := fun a b h => congrArg x (Fin.ext h)
  simp only [dHom, toHom, dInhom, smul_add, Finset.smul_sum]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, ← add_assoc]
  congr 1
  congr 1
  · simp only [Fin.succAbove_zero, Fin.val_zero, pow_zero, one_smul, smul_smul, Fin.castSucc_zero]
    rw [mul_inv_cancel_left]
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm (x 0)]
    have hv : ((j.castSucc.succ : Fin (n + 2)) : ℕ) = j + 1 := by simp
    rw [hv]
    congr 1
    rw [hx _ 0 (by rw [sa_val]; simp)]
    refine congrArg (x 0 • ·) (congrArg f (funext fun k => ?_))
    simp only [mulFace]
    split_ifs with h1 h2
    · rw [hx (j.castSucc.succ.succAbove k.castSucc) k.castSucc.castSucc (by rw [sa_val]; simp only [Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega),
        hx (j.castSucc.succ.succAbove k.succ) k.succ.castSucc (by rw [sa_val]; simp only [Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega)]
      rfl
    · rw [hx (j.castSucc.succ.succAbove k.castSucc) j.castSucc.castSucc (by rw [sa_val]; simp only [Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega),
        hx (j.castSucc.succ.succAbove k.succ) j.succ.succ (by rw [sa_val]; simp only [Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega)]
      rw [hx j.succ.castSucc j.castSucc.succ (by simp), mul_assoc, mul_inv_cancel_left]
    · rw [hx (j.castSucc.succ.succAbove k.castSucc) k.succ.castSucc (by rw [sa_val]; simp only [Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega),
        hx (j.castSucc.succ.succAbove k.succ) k.succ.succ (by rw [sa_val]; simp only [Fin.val_castSucc, Fin.val_succ]; split_ifs <;> omega)]
  · rw [smul_comm (x 0)]
    simp only [Fin.succ_last, Fin.succAbove_last, Fin.val_last, Fin.castSucc_zero]
    congr 2

theorem sol_aux :
    ∀ {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
      [DistribMulAction G A] [ContinuousSMul G A] (n : ℕ),
      (∀ F : (Fin (n + 1) → G) → A,
        Continuous F → (∀ g x, F (fun i => g * x i) = g • F x) →
          Continuous (toInhom F) ∧ toHom (toInhom F) = F) ∧
      (∀ f : (Fin n → G) → A,
        Continuous f →
          Continuous (toHom f) ∧
          (∀ g x, toHom f (fun i => g * x i) = g • toHom f x) ∧
          toInhom (toHom f) = f) ∧
      (∀ f : (Fin n → G) → A, dHom (toHom f) = toHom (dInhom f)) ∧
      (∀ F : (Fin (n + 1) → G) → A,
        (∀ g x, F (fun i => g * x i) = g • F x) →
          toInhom (dHom F) = dInhom (toInhom F))
 := by
  intro G A _ _ _ _ _ _ _ _ n
  refine ⟨fun F hc hF => ⟨?_, hom_inhom F hF⟩, fun f hc => ⟨?_, ?_, inhom_hom f⟩, dcomm, ?_⟩
  · exact hc.comp (continuous_pi fun i => pp_cont i)
  · exact (continuous_apply 0).smul
      (hc.comp (continuous_pi fun j => ((continuous_apply _).inv).mul (continuous_apply _)))
  · intro g x
    simp only [toHom, mul_inv_rev, mul_assoc, inv_mul_cancel_left, mul_smul]
  · intro F hF
    rw [← hom_inhom F hF, dcomm, inhom_hom, hom_inhom F hF]

end OMA.S_mo_229941_c2

theorem OMA.solution : type_of% @OMA.S_mo_229941_c2.main := OMA.S_mo_229941_c2.sol_aux
