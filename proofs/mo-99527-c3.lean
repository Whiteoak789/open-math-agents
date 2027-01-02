import OMAStatements.S_mo_99527_c3

namespace OMA.W99527

open Finset

section gen

variable {A : Type*} [CommRing A]

noncomputable def gs (a : A) : PowerSeries A := PowerSeries.mk fun n => a ^ n

noncomputable def lin (a : A) : PowerSeries A := 1 - PowerSeries.C a * PowerSeries.X

theorem coeff_zero_mul_lin (f : PowerSeries A) (a : A) :
    PowerSeries.coeff 0 (f * lin a) = PowerSeries.coeff 0 f := by
  have : f * lin a = f - PowerSeries.C a * (f * PowerSeries.X) := by unfold lin; ring
  rw [this, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_mul_X]
  ring

theorem coeff_succ_mul_lin (f : PowerSeries A) (a : A) (n : ℕ) :
    PowerSeries.coeff (n + 1) (f * lin a)
      = PowerSeries.coeff (n + 1) f - a * PowerSeries.coeff n f := by
  have : f * lin a = f - PowerSeries.C a * (f * PowerSeries.X) := by unfold lin; ring
  rw [this, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_mul_X]

theorem gs_mul_lin (a : A) : gs a * lin a = 1 := by
  ext n
  cases n with
  | zero => rw [coeff_zero_mul_lin]; simp [gs]
  | succ n =>
    rw [coeff_succ_mul_lin]
    simp [gs, PowerSeries.coeff_one, pow_succ']

theorem coeff_prod_lin {ι : Type*} [DecidableEq ι] (v : ι → A) (s : Finset ι) :
    ∀ k, s.card < k → PowerSeries.coeff k (∏ b ∈ s, lin (v b)) = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    intro k hk
    simp only [card_empty] at hk
    simp [PowerSeries.coeff_one, hk.ne']
  | insert a s ha ih =>
    intro k hk
    rw [card_insert_of_notMem ha] at hk
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [prod_insert ha, mul_comm, coeff_succ_mul_lin, ih _ (by omega), ih _ (by omega)]
    simp

noncomputable def H {ι : Type*} [Fintype ι] (w : ι → A) : PowerSeries A := ∏ i, gs (w i)

noncomputable def hz (S : PowerSeries A) (k : ℤ) : A :=
  if 0 ≤ k then PowerSeries.coeff k.toNat S else 0

theorem hz_neg (S : PowerSeries A) {k : ℤ} (h : k < 0) : hz S k = 0 := by
  simp [hz, not_le.mpr h]

theorem hz_zero (S : PowerSeries A) : hz S 0 = PowerSeries.coeff 0 S := by
  simp [hz]

theorem coeff_zero_gs (a : A) : PowerSeries.constantCoeff (gs a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [gs]

theorem coeff_zero_H {ι : Type*} [Fintype ι] (w : ι → A) : PowerSeries.coeff 0 (H w) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, H, map_prod]
  simp [coeff_zero_gs]

theorem conv (p S : PowerSeries A) (N : ℕ) (hp : ∀ k, N ≤ k → PowerSeries.coeff k p = 0)
    (d : ℕ) :
    PowerSeries.coeff d (p * S)
      = ∑ k : Fin N, PowerSeries.coeff k.val p * hz S ((d : ℤ) - k.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => PowerSeries.coeff k p * hz S ((d : ℤ) - k)) N]
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : ∑ k ∈ range (d + 1), PowerSeries.coeff k p * PowerSeries.coeff (d - k) S
      = ∑ k ∈ range (d + 1), PowerSeries.coeff k p * hz S ((d : ℤ) - k) := by
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ d := by simpa [Nat.lt_succ_iff] using hk
    have h2 : ((d : ℤ) - k) = ((d - k : ℕ) : ℤ) := by omega
    rw [h2, hz, if_pos (by omega), Int.toNat_natCast]
  refine h1.trans ?_
  have h3 : ∑ k ∈ range (d + 1), PowerSeries.coeff k p * hz S ((d : ℤ) - k)
      = ∑ k ∈ range (d + 1 + N), PowerSeries.coeff k p * hz S ((d : ℤ) - k) := by
    refine sum_subset (range_mono (by omega)) fun k _ hk => ?_
    rw [hz_neg, mul_zero]
    simp only [mem_range] at hk
    omega
  have h4 : ∑ k ∈ range N, PowerSeries.coeff k p * hz S ((d : ℤ) - k)
      = ∑ k ∈ range (d + 1 + N), PowerSeries.coeff k p * hz S ((d : ℤ) - k) := by
    refine sum_subset (range_mono (by omega)) fun k _ hk => ?_
    rw [hp, zero_mul]
    simpa using hk
  rw [h3, h4]

noncomputable def E {N : ℕ} (v : Fin N → A) (a : Fin N) : PowerSeries A :=
  ∏ b ∈ univ.erase a, lin (v b)

theorem E_coeff {N : ℕ} (v : Fin N → A) (a : Fin N) (k : ℕ) (hk : N ≤ k) :
    PowerSeries.coeff k (E v a) = 0 := by
  refine coeff_prod_lin v _ k ?_
  rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
  have := a.pos
  omega

theorem E_mul_H {N : ℕ} (v : Fin N → A) (a : Fin N) : E v a * H v = gs (v a) := by
  rw [H, ← mul_prod_erase univ (fun i => gs (v i)) (mem_univ a), E]
  calc _ = gs (v a) * ∏ b ∈ univ.erase a, (gs (v b) * lin (v b)) := by
        rw [prod_mul_distrib]; ring
    _ = _ := by simp [gs_mul_lin]

noncomputable def M {N : ℕ} (v : Fin N → A) : Matrix (Fin N) (Fin N) A :=
  Matrix.of fun a k => PowerSeries.coeff k.val (E v a)

theorem key {N : ℕ} (v : Fin N → A) (S : PowerSeries A) (a : Fin N) (d : ℕ) :
    PowerSeries.coeff d (gs (v a) * S) = ∑ k : Fin N, M v a k * hz (H v * S) ((d : ℤ) - k.val) := by
  rw [← E_mul_H, mul_assoc, conv _ _ N (E_coeff v a)]
  rfl

theorem key1 {N : ℕ} (v : Fin N → A) (a : Fin N) (d : ℕ) :
    v a ^ d = ∑ k : Fin N, M v a k * hz (H v) ((d : ℤ) - k.val) := by
  have := key v 1 a d
  simpa [gs] using this

theorem det_M {N : ℕ} (v : Fin N → A) :
    (M v).det = ∏ i : Fin N, ∏ j ∈ Ioi i, (v j - v i) := by
  have h : Matrix.vandermonde v
      = M v * Matrix.of (fun k j : Fin N => hz (H v) ((j.val : ℤ) - k.val)) := by
    ext a j
    rw [Matrix.mul_apply, Matrix.vandermonde_apply, key1 v a j.val]
    rfl
  have hT : (Matrix.of (fun k j : Fin N => hz (H v) ((j.val : ℤ) - k.val))).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [hz_zero, coeff_zero_H]
    · intro i j hij
      have hij' : j < i := hij
      exact hz_neg _ (by have : j.val < i.val := hij'; omega)
  rw [← Matrix.det_vandermonde, h, Matrix.det_mul, hT, mul_one]

theorem key2 {N : ℕ} (v : Fin N → A) (a : Fin N) (d : ℕ) :
    v a ^ d = ∑ k : Fin N, M v a k.rev * hz (H v) ((d : ℤ) - k.rev.val) := by
  rw [key1]
  exact (Equiv.sum_comp Fin.revPerm
    (fun k : Fin N => M v a k * hz (H v) ((d : ℤ) - k.val))).symm

theorem det_Mrev {N : ℕ} (v : Fin N → A) :
    (Matrix.of fun a k : Fin N => M v a k.rev).det
      = ∏ i : Fin N, ∏ j ∈ Ioi i, (v i - v j) := by
  have h : Matrix.projVandermonde (fun _ => 1) v
      = (Matrix.of fun a k : Fin N => M v a k.rev)
        * Matrix.of (fun k j : Fin N => hz (H v) ((j.rev.val : ℤ) - k.rev.val)) := by
    ext a j
    rw [Matrix.mul_apply, Matrix.projVandermonde_apply, one_pow, one_mul, key2 v a j.rev.val]
    rfl
  have hT : (Matrix.of (fun k j : Fin N => hz (H v) ((j.rev.val : ℤ) - k.rev.val))).det = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular]
    · simp [hz_zero, coeff_zero_H]
    · intro i j hij
      have hij' : j.val < i.val := hij
      have hi := i.isLt
      refine hz_neg _ ?_
      simp only [Fin.val_rev]
      omega
  have h2 := congrArg Matrix.det h
  rw [Matrix.det_mul, hT, mul_one, Matrix.det_projVandermonde] at h2
  rw [← h2]
  simp

theorem jt_pad (S : PowerSeries A) (hS : PowerSeries.coeff 0 S = 1) (m k : ℕ) (lam : Fin m → ℕ) :
    (Matrix.of fun r c : Fin (m + k) =>
        hz S ((((if h : r.val < m then lam ⟨r.val, h⟩ else 0 : ℕ)) : ℤ) - r.val + c.val)).det
      = (Matrix.of fun r c : Fin m => hz S ((lam r : ℤ) - r.val + c.val)).det := by
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv]
  have h : (Matrix.of fun r c : Fin (m + k) =>
        hz S ((((if h : r.val < m then lam ⟨r.val, h⟩ else 0 : ℕ)) : ℤ) - r.val + c.val)).submatrix
          finSumFinEquiv finSumFinEquiv
      = Matrix.fromBlocks (Matrix.of fun r c : Fin m => hz S ((lam r : ℤ) - r.val + c.val))
          (Matrix.of fun (r : Fin m) (c : Fin k) => hz S ((lam r : ℤ) - r.val + ((m + c.val : ℕ) : ℤ)))
          0 (Matrix.of fun r c : Fin k => hz S ((c.val : ℤ) - r.val)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp
    · simp
    · have := j.isLt
      simp only [Matrix.submatrix_apply, Matrix.of_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        Fin.val_natAdd, Fin.val_castAdd]
      refine hz_neg _ ?_
      rw [dif_neg (by omega)]
      omega
    · simp only [Matrix.submatrix_apply, Matrix.of_apply,
        finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₂₂,
        Fin.val_natAdd]
      rw [dif_neg (by omega)]
      congr 1
      omega
  rw [h, Matrix.det_fromBlocks_zero₂₁]
  have hT : (Matrix.of fun r c : Fin k => hz S ((c.val : ℤ) - r.val)).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [hz_zero, hS]
    · intro i j hij
      have hij' : j.val < i.val := hij
      exact hz_neg _ (by omega)
  rw [hT, mul_one]

theorem aeval_hsymm {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra R A]
    (w : ι → A) (k : ℕ) :
    MvPolynomial.aeval w (MvPolynomial.hsymm ι R k) = PowerSeries.coeff k (H w) := by
  rw [H, PowerSeries.coeff_prod, MvPolynomial.hsymm, map_sum]
  refine Finset.sum_bij (fun s _ => Multiset.toFinsupp s.1) ?_ ?_ ?_ ?_
  · intro s _
    rw [mem_finsuppAntidiag]
    refine ⟨?_, subset_univ _⟩
    have h1 : ∑ i : ι, Multiset.count i s.1 = Multiset.card s.1 :=
      Multiset.sum_count_eq_card (fun a _ => mem_univ a)
    exact (sum_congr rfl fun i _ => Multiset.toFinsupp_apply s.1 i).trans (h1.trans s.2)
  · intro s _ t _ h
    exact Subtype.ext (Multiset.toFinsupp.injective h)
  · intro l hl
    rw [mem_finsuppAntidiag] at hl
    refine ⟨⟨Multiset.toFinsupp.symm l, ?_⟩, mem_univ _, ?_⟩
    · have h1 : ∑ i : ι, Multiset.count i (Multiset.toFinsupp.symm l)
          = Multiset.card (Multiset.toFinsupp.symm l) :=
        Multiset.sum_count_eq_card (fun a _ => mem_univ a)
      rw [← h1, ← hl.1]
      refine sum_congr rfl fun i _ => ?_
      rw [← Multiset.toFinsupp_apply, AddEquiv.apply_symm_apply]
    · exact AddEquiv.apply_symm_apply _ _
  · intro s _
    rw [map_multiset_prod, Multiset.map_map, Finset.prod_multiset_map_count]
    simp only [Function.comp_apply, MvPolynomial.aeval_X, gs, PowerSeries.coeff_mk,
      Multiset.toFinsupp_apply]
    refine prod_subset (subset_univ _) fun i _ hi => ?_
    rw [Multiset.count_eq_zero.mpr (by simpa using hi), pow_zero]

theorem aeval_hsymmInt {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra R A]
    (w : ι → A) (k : ℤ) :
    MvPolynomial.aeval w (OMA.S_mo_99527_c3.hsymmInt ι R k) = hz (H w) k := by
  unfold OMA.S_mo_99527_c3.hsymmInt hz
  split_ifs
  · exact aeval_hsymm w _
  · simp

theorem aeval_schur {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra R A]
    (w : ι → A) {m : ℕ} (lam : Fin m → ℕ) :
    MvPolynomial.aeval w (OMA.S_mo_99527_c3.schurPoly ι R lam)
      = (Matrix.of fun r c : Fin m => hz (H w) ((lam r : ℤ) - r.val + c.val)).det := by
  unfold OMA.S_mo_99527_c3.schurPoly
  rw [AlgHom.map_det]
  congr 1
  ext r c
  simp [aeval_hsymmInt]

/-! Coefficientwise derivation. -/

variable {R : Type*} [CommRing R] [Algebra R A]

noncomputable def cD (D : Derivation R A A) (f : PowerSeries A) : PowerSeries A :=
  PowerSeries.mk fun n => D (PowerSeries.coeff n f)

theorem cD_mul (D : Derivation R A A) (f g : PowerSeries A) :
    cD D (f * g) = cD D f * g + f * cD D g := by
  ext n
  simp only [cD, PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_add, map_sum,
    Derivation.leibniz, smul_eq_mul]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  ring

theorem cD_one (D : Derivation R A A) : cD D 1 = 0 := by
  ext n
  simp only [cD, PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]
  split_ifs <;> simp

theorem cD_prod (D : Derivation R A A) {ι : Type*} [DecidableEq ι] (f : ι → PowerSeries A)
    (s : Finset ι) (h : ∀ i ∈ s, cD D (f i) = 0) : cD D (∏ i ∈ s, f i) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp [cD_one]
  | insert a s ha ih =>
    rw [prod_insert ha, cD_mul, h a (mem_insert_self _ _),
      ih fun i hi => h i (mem_insert_of_mem hi)]
    simp

theorem cD_gs_zero (D : Derivation R A A) (a : A) (h : D a = 0) : cD D (gs a) = 0 := by
  ext n
  simp [cD, gs, Derivation.leibniz_pow, h]

theorem cD_lin_one (D : Derivation R A A) (a : A) (h : D a = 1) :
    cD D (lin a) = - PowerSeries.X := by
  ext n
  simp only [cD, lin, PowerSeries.coeff_mk, map_sub, map_neg, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_one, PowerSeries.coeff_X]
  split_ifs <;> simp [h]

theorem cD_gs_one (D : Derivation R A A) (a : A) (h : D a = 1) :
    cD D (gs a) = gs a * gs a * PowerSeries.X := by
  have h1 := cD_mul D (gs a) (lin a)
  rw [gs_mul_lin, cD_one, cD_lin_one D a h] at h1
  have h2 := gs_mul_lin a
  linear_combination (-cD D (gs a)) * h2 - gs a * h1

theorem cD_H (D : Derivation R A A) {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → A) (i : ι)
    (h1 : D (w i) = 1) (h0 : ∀ j, j ≠ i → D (w j) = 0) :
    cD D (H w) = gs (w i) * H w * PowerSeries.X := by
  rw [H, ← mul_prod_erase univ (fun i => gs (w i)) (mem_univ i), cD_mul, cD_gs_one D _ h1,
    cD_prod D _ _ fun j hj => cD_gs_zero D _ (h0 j (ne_of_mem_erase hj))]
  ring

end gen

theorem pderiv_hsymm {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) (d : ℕ) :
    MvPolynomial.pderiv i (MvPolynomial.hsymm (Fin n) R (d + 1))
      = PowerSeries.coeff d (gs (MvPolynomial.X i) * H (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R)) := by
  have h := cD_H (MvPolynomial.pderiv (R := R) i) (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R) i
    (MvPolynomial.pderiv_X_self i) (fun j hj => MvPolynomial.pderiv_X_of_ne hj)
  have h2 := congrArg (PowerSeries.coeff (d + 1)) h
  rw [PowerSeries.coeff_succ_mul_X] at h2
  rw [← h2, cD, PowerSeries.coeff_mk, ← aeval_hsymm (R := R), MvPolynomial.aeval_X_left_apply]

theorem part1 (R : Type) [CommRing R] (n m : ℕ) (rows : Fin m → Fin n) (deg : Fin m → ℕ)
    (hmono : StrictMono deg) (hpos : ∀ c, 1 ≤ deg c) :
    (Matrix.of fun r c : Fin m =>
        MvPolynomial.pderiv (rows r) (MvPolynomial.hsymm (Fin n) R (deg c))).det
      = (∏ r : Fin m, ∏ s ∈ Finset.Ioi r,
          (MvPolynomial.X (rows s) - MvPolynomial.X (rows r))) *
        MvPolynomial.aeval (Sum.elim (fun r => MvPolynomial.X (rows r)) MvPolynomial.X)
          (OMA.S_mo_99527_c3.schurPoly (Fin m ⊕ Fin n) R
            (fun r => deg r.rev - (r.rev.val + 1))) := by
  have hdeg : ∀ k : ℕ, ∀ hk : k < m, k + 1 ≤ deg ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; exact hpos _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : deg ⟨k, by omega⟩ < deg ⟨k + 1, hk⟩ := hmono (by simp)
      omega
  rw [aeval_schur]
  set v : Fin m → MvPolynomial (Fin n) R := fun r => MvPolynomial.X (rows r) with hv
  have hH : H (Sum.elim v (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R))
      = H v * H (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R) := by
    simp [H, Fintype.prod_sum_type]
  rw [hH]
  set S := H v * H (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R) with hS
  have hfac : (Matrix.of fun r c : Fin m =>
        MvPolynomial.pderiv (rows r) (MvPolynomial.hsymm (Fin n) R (deg c)))
      = M v * Matrix.of (fun k c : Fin m => hz S (((deg c - 1 : ℕ) : ℤ) - k.val)) := by
    ext1 r c
    rw [Matrix.mul_apply, Matrix.of_apply]
    obtain ⟨d, hd⟩ : ∃ d, deg c = d + 1 := ⟨deg c - 1, by have := hpos c; omega⟩
    rw [hd, pderiv_hsymm, show (MvPolynomial.X (rows r) : MvPolynomial (Fin n) R) = v r from rfl,
      key v]
    simp [hd, hS]
  rw [hfac, Matrix.det_mul, det_M]
  congr 1
  rw [← Matrix.det_transpose, ← Matrix.det_submatrix_equiv_self Fin.revPerm]
  congr 1
  ext1 r c
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.revPerm_apply]
  congr 1
  have h1 := hdeg r.rev.val r.rev.isLt
  have h2 : deg ⟨r.rev.val, r.rev.isLt⟩ = deg r.rev := rfl
  rw [h2] at h1
  have h3 := r.isLt
  have h4 := c.isLt
  have h5 := Fin.val_rev r
  have h6 := Fin.val_rev c
  omega

theorem part2 (R : Type) [CommRing R] (N m : ℕ) (hm : m ≤ N) (lam : Fin m → ℕ) :
    (∏ a : Fin N, ∏ b ∈ Finset.Ioi a,
        (MvPolynomial.X a - MvPolynomial.X b : MvPolynomial (Fin N) R)) *
      OMA.S_mo_99527_c3.schurPoly (Fin N) R lam
      = (Matrix.of fun a b : Fin N =>
          (MvPolynomial.X a : MvPolynomial (Fin N) R) ^
            ((if h : b.val < m then lam ⟨b.val, h⟩ else 0) + (N - 1 - b.val))).det := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  set v : Fin (m + k) → MvPolynomial (Fin (m + k)) R := MvPolynomial.X with hv
  have hs : OMA.S_mo_99527_c3.schurPoly (Fin (m + k)) R lam
      = (Matrix.of fun r c : Fin m => hz (H v) ((lam r : ℤ) - r.val + c.val)).det := by
    rw [← aeval_schur (R := R), hv, MvPolynomial.aeval_X_left_apply]
  rw [hs, ← jt_pad (H v) (coeff_zero_H v) m k lam, ← det_Mrev v]
  rw [← Matrix.det_transpose (Matrix.of fun r c : Fin (m + k) => hz (H v) _), ← Matrix.det_mul]
  congr 1
  ext1 a b
  rw [Matrix.mul_apply, Matrix.of_apply, key2 v a]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  congr 2
  have h3 := b.isLt
  have h4 := j.isLt
  have h5 := Fin.val_rev j
  omega

end OMA.W99527

theorem OMA.solution : type_of% @OMA.S_mo_99527_c3.main :=
  ⟨OMA.W99527.part1, OMA.W99527.part2⟩
