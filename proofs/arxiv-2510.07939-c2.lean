import OMAStatements.S_arxiv_2510_07939_c2
import Mathlib
-- ID: arxiv-2510.07939-c2
-- UTC: 2027-01-02T16:53:53Z
-- SHA: 45b46248b7c2bf9f7c7a2919707b8225ad068550
-- Model: GPT-6
open Finset OMA.S_arxiv_2510_07939_c2
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2510_07939_c2.main := by
  intro p hp k K ck G
  let B (x : k) (f : ℕ → k) (n : ℕ) := ∑ i ∈ range (n+1), (n.choose i : k) * x^(n-i) * f i
  have B0 (x : k) (f) : B x f 0 = f 0 := by simp [B]
  have Bs (x : k) (f) (n : ℕ) : B x f (n+1) =
      B x (fun i => f (i+1)) n + x * B x f n := by
    let A (i : ℕ) := (n.choose i : k) * x^(n-i) * f i
    have ext : B x f n = ∑ i ∈ range (n+2), A i := by
      rw [sum_range_succ]
      simp [A,B,Nat.choose_eq_zero_of_lt]
    rw [ext]
    unfold B
    rw [sum_range_succ',sum_range_succ' A,mul_add,← add_assoc,mul_sum,← sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      simp only [A,Nat.choose_succ_succ,Nat.cast_add,Nat.add_sub_add_right]
      by_cases e : i = n
      · subst i; simp [Nat.choose_eq_zero_of_lt]
      rw [show n-i = n-(i+1)+1 by omega,pow_succ]
      ring
    · simp [A,pow_succ]; ring
  have add (x : k) (f g : ℕ → k) (n) :
      B x (fun i => f i + g i) n = B x f n + B x g n := by simp [B,mul_add,sum_add_distrib]
  have scale (x c : k) (f : ℕ → k) (n) :
      B x (fun i => c * f i) n = c * B x f n := by
    simp only [B,mul_sum]
    apply sum_congr rfl
    intros; ring
  have comp (x y : k) (f : ℕ → k) (n) :
      B (x+y) f n = B x (B y f) n := by
    induction n generalizing f with
    | zero => simp [B0]
    | succ n ih =>
      rw [Bs,Bs x,ih,ih]
      simp_rw [Bs y]
      rw [add,scale]
      ring
  let D (f : ℕ → k) (i : ℕ) := (i : k) * f (i-1)
  have der (x : k) (f : ℕ → k) (n) : B x (D f) n = D (B x f) n := by
    induction n generalizing f with
    | zero => simp [B0,D]
    | succ n ih =>
      rw [Bs,show (fun i => D f (i+1)) = (fun i => D (fun j => f (j+1)) i + f i) by
        funext i; cases i <;> simp [D] <;> ring,add,ih f,ih (fun j => f (j+1))]
      cases n <;> simp only [D,Nat.add_sub_cancel,Nat.cast_succ,Nat.cast_zero,zero_mul]
      · ring
      rw [Bs x f]
      ring
  let Z {m : ℕ} (a : Fin m → k) (i : ℕ) := if h : i < m then a ⟨i,h⟩ else 0
  have evalB {m : ℕ} (a : Fin m → k) (f : ℕ → k) (hf : ∀ i : Fin m, a i = f i)
      (x : k) (r : Fin m) : actV m x a r = B (-x) f r := by
    unfold actV B
    rw [sum_fin_eq_sum_range]
    refine Eq.trans (sum_congr (s₂ := range m) rfl (g := fun i => (r.val.choose i : k) * (-x)^(r.val-i) * f i) ?_) ?_
    · intro i hi
      have h := mem_range.mp hi
      simp only [dif_pos h,hf]
      split
      · rfl
      next l => simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge l)]
    symm
    apply sum_subset (range_mono (by omega))
    intro i _ hi
    simp only [mem_range] at hi
    simp [Nat.choose_eq_zero_of_lt (show r.val < i by omega)]
  have ev {m : ℕ} (a : Fin m → k) (x : k) (r : Fin m) :
      actV m x a r = B (-x) (Z a) r := evalB a _ (by intro i; simp [Z]) x r
  have row {m : ℕ} (t : Fin 2 × Fin m → k) (x : k) (r : Fin 2) (j : Fin m) :
      actTensor 2 m x t (r,j) =
        if r.val = 0 then actV m x (fun i => t (0,i)) j else
          actV m x (fun i => t (1,i)) j + (-x) * actV m x (fun i => t (0,i)) j := by
    fin_cases r <;> simp [actTensor,Fin.sum_univ_two,actV,mul_sum,ite_mul,mul_ite,mul_assoc,add_comm]
  have Y {m : ℕ} (x : k) (b : Fin (m+1) → k) :
      actTensor 2 m x (embedY m b) = embedY m (actV (m+1) x b) := by
    funext ⟨r,j⟩
    rw [row,evalB _ (Z b) (by intro i; simp [embedY,Z]),
      evalB (fun i => embedY m b (1,i)) (fun i => Z b (i+1)) (by intro i; simp [embedY,Z])]
    unfold embedY
    split <;> rw [ev]
    · exact (Bs (-x) (Z b) j.val).symm
  have X {m : ℕ} (x : k) (a : Fin (m-1) → k) :
      actTensor 2 m x (embedX m a) = embedX m (actV (m-1) x a) := by
    funext ⟨r,j⟩
    have top (i : Fin m) : embedX m a (0,i) = D (Z a) i := by
      simp only [embedX,Fin.val_zero,↓reduceIte,D,Z]
      split
      next h => rw [dif_pos (by omega)]
      next h => simp [show i.val = 0 by omega]
    have bot (i : Fin m) : embedX m a (1,i) = D (Z a) (i.val+1) + (-(m : k)) * Z a i := by
      simp [embedX,D,Z]
      split <;> ring
    rw [row,evalB _ _ top,evalB _ (fun i => D (Z a) (i+1) + (-(m : k)) * Z a i) bot,add,scale,der]
    conv => rhs; unfold embedX
    split
    · simp only [D]
      split
      next h => rw [ev]
      next h => simp [show j.val = 0 by omega]
    · rw [add_right_comm,← der,← Bs (-x) (D (Z a)) j.val,der]
      simp only [D,Nat.add_sub_cancel]
      split
      next h => rw [ev]; push_cast; ring
      next h =>
        rw [show j.val+1 = m by omega]
        ring
  have iso (m : ℕ) (hm : 2 ≤ m) (nd : ¬ p ∣ m) :
      ∃ e : (Fin 2 × Fin m → k) ≃ₗ[k] (Fin (m-1) → k) × (Fin (m+1) → k),
        ∀ x : k, ∀ t, e (actTensor 2 m x t) = actProd (m-1) (m+1) x (e t) := by
    let L : ((Fin (m-1) → k) × (Fin (m+1) → k)) →ₗ[k] (Fin 2 × Fin m → k) :=
      { toFun := fun u => embedX m u.1 + embedY m u.2
        map_add' := by
          intro u v
          funext ⟨r,j⟩
          simp [embedX,embedY]
          split_ifs <;> ring
        map_smul' := by
          intro c u
          funext ⟨r,j⟩
          simp [embedX,embedY]
          split_ifs <;> ring }
    have inj : Function.Injective L := by
      apply (injective_iff_map_eq_zero L).mpr
      rintro ⟨a,b⟩ h
      have hh (r : Fin 2) (j : Fin m) : embedX m a (r,j) + embedY m b (r,j) = 0 :=
        congrFun h (r,j)
      have ha : a = 0 := by
        funext i
        have h1 := hh 0 ⟨i.val+1,by omega⟩
        have h2 := hh 1 ⟨i.val,by omega⟩
        simp [embedX,embedY,i.isLt] at h1 h2
        have nz : (m : k) ≠ 0 := fun e => nd ((CharP.cast_eq_zero_iff k p m).mp e)
        exact (mul_eq_zero.mp (show (m : k) * a i = 0 by linear_combination h1 - h2)).resolve_left nz
      subst a
      have hb : b = 0 := by
        funext i
        by_cases hi : i.val < m
        · simpa [embedX,embedY] using hh 0 ⟨i.val,hi⟩
        · have e : i = ⟨m-1+1,by omega⟩ := Fin.ext (by simp; omega)
          rw [e]
          simpa [embedX,embedY] using hh 1 ⟨m-1,by omega⟩
      subst b
      rfl
    have sur : Function.Surjective L := by
      apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp inj
      simp [Module.finrank_prod]
      omega
    let e := LinearEquiv.ofBijective L ⟨inj,sur⟩
    refine ⟨e.symm,fun x t => ?_⟩
    obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective t
    rw [e.symm_apply_apply,LinearEquiv.symm_apply_eq]
    change actTensor 2 m x (embedX m a + embedY m b) = embedX m (actV _ x a) + embedY m (actV _ x b)
    rw [← X,← Y]
    funext j
    simp [actTensor,mul_add,sum_add_distrib]
  refine ⟨?_,?_,?_,?_,fun x _ => X x,fun x _ => Y x,?_⟩
  · intro m c
    funext r
    rw [ev]
    have zero (n : ℕ) (f : ℕ → k) : B (-0) f n = f n := by
      induction n generalizing f with
      | zero => exact B0 _ _
      | succ n ih => rw [Bs,ih]; simp
    rw [zero]; simp [Z]
  · intro m x y c
    funext r
    rw [ev,neg_add,comp,evalB _ _ (ev c y)]
  · intro m hm nd
    obtain ⟨e,h⟩ := iso m hm nd
    exact ⟨e,fun x _ => h x⟩
  · intro a
    refine ⟨fun i => D (Z a) i,?_⟩
    funext ⟨r,j⟩
    simp only [embedX,embedY,D,Z]
    split
    · split
      next h => rw [dif_pos (by omega)]
      next h => simp [show j.val = 0 by omega]
    · simp [CharP.cast_eq_zero k p]
  · intro m hm nd nl nr
    obtain ⟨u,rfl⟩ : ∃ u, m = u + 1 := ⟨m-1,by omega⟩
    let m := u+1
    obtain ⟨e,h⟩ := iso m (by unfold m; omega) nd
    obtain ⟨l,hl⟩ := iso u (by omega) nl
    obtain ⟨r,hr⟩ := iso (m+1) (by omega) nr
    let T := Fin 2 × Fin 2 × Fin m → k
    let A := Fin 2 × Fin u → k
    let C := Fin 2 × Fin (m+1) → k
    let slice (t : T) (i : Fin 2) := fun j => t (i,j)
    let L : T ≃ₗ[k] A × C :=
      { toFun := fun t => (fun j => (e (slice t j.1)).1 j.2, fun j => (e (slice t j.1)).2 j.2)
        invFun := fun v j => e.symm (fun i => v.1 (j.1,i),fun i => v.2 (j.1,i)) j.2
        left_inv := by
          intro t
          funext ⟨i,j⟩
          exact congrFun (e.symm_apply_apply (slice t i)) j
        right_inv := by
          intro v
          apply Prod.ext
          · funext ⟨i,j⟩
            exact congrFun (congrArg Prod.fst (e.apply_symm_apply (fun a => v.1 (i,a),fun b => v.2 (i,b)))) j
          · funext ⟨i,j⟩
            exact congrFun (congrArg Prod.snd (e.apply_symm_apply (fun a => v.1 (i,a),fun b => v.2 (i,b)))) j
        map_add' := by
          intro s t
          have hs (i) : slice (s+t) i = slice s i + slice t i := rfl
          apply Prod.ext <;> funext j <;> simp [hs] <;> rfl
        map_smul' := by
          intro c t
          have hs (i) : slice (c • t) i = c • slice t i := rfl
          apply Prod.ext <;> funext j <;> simp [hs] <;> rfl }
    let E := L.trans ((l.prodCongr r).trans (LinearEquiv.prodAssoc k _ _ _))
    refine ⟨E,?_⟩
    intro x _ t
    have sl (i : Fin 2) : slice (actTensor3 2 2 m x t) i =
        if i.val = 0 then actTensor 2 m x (slice t 0) else
          actTensor 2 m x (slice t 1) + (-x) • actTensor 2 m x (slice t 0) := by
      funext ⟨a,b⟩
      unfold slice actTensor3
      rw [Fin.sum_univ_two]
      fin_cases i <;> norm_num only [Fin.val_zero,Fin.val_one,Nat.choose_zero_right,Nat.choose_self,Nat.cast_one,zero_le,one_mul,zero_mul,zero_add,pow_zero,pow_one,Nat.sub_zero,Nat.sub_self,↓reduceIte,not_false_eq_true,not_le,zero_lt_one,sum_const_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul] 
      all_goals simp only [if_true,if_false,one_mul,zero_mul,sum_const_zero,zero_add,add_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul,actTensor,mul_sum,mul_assoc]
      all_goals first | rfl | exact add_comm _ _
    have step : L (actTensor3 2 2 m x t) =
        (actTensor 2 u x (L t).1,actTensor 2 (m+1) x (L t).2) := by
      apply Prod.ext
      · funext ⟨i,j⟩
        change (e (slice (actTensor3 2 2 m x t) i)).1 j = actTensor 2 u x (L t).1 (i,j)
        rw [sl,row]
        split
        · rw [h]; rfl
        · rw [map_add,map_smul,h,h]; rfl
      · funext ⟨i,j⟩
        change (e (slice (actTensor3 2 2 m x t) i)).2 j = actTensor 2 (m+1) x (L t).2 (i,j)
        rw [sl,row]
        split
        · rw [h]; rfl
        · rw [map_add,map_smul,h,h]; rfl
    change (LinearEquiv.prodAssoc k _ _ _) ((l.prodCongr r) (L (actTensor3 2 2 m x t))) = _
    rw [step,LinearEquiv.prodCongr_apply,hl,hr]
    rfl
