import OMAStatements.S_mo_321864_c3

/-!
Complete proof of `OMA.S_mo_321864_c3.main`: exact composition factors (with multiplicities) of the
image `φ_{n, T_3}[B_n]` of the Artin braid group `B_n` on the transposition rack `T_3` of `S_3`
for every `n : ℕ`.
-/

open Matrix
open scoped Pointwise commutatorElement

namespace OMA.P_mo_321864_c3
open OMA.S_mo_321864_c3

abbrev V (m : ℕ) := Fin m ⊕ Fin m → ZMod 3
abbrev Sp (m : ℕ) := Matrix.symplecticGroup (Fin m) (ZMod 3)

/-- Standard symplectic form on `V m = Fin m ⊕ Fin m → ZMod 3`. -/
def omega (m : ℕ) (x y : V m) : ZMod 3 :=
  -(x ⬝ᵥ (Matrix.J (Fin m) (ZMod 3) *ᵥ y))

lemma J_mulVec_inl (m : ℕ) (y : V m) (i : Fin m) :
    (Matrix.J (Fin m) (ZMod 3) *ᵥ y) (Sum.inl i) = -y (Sum.inr i) := by
  simp [Matrix.J, Matrix.mulVec, dotProduct, Matrix.fromBlocks, Matrix.one_apply]

lemma J_mulVec_inr (m : ℕ) (y : V m) (i : Fin m) :
    (Matrix.J (Fin m) (ZMod 3) *ᵥ y) (Sum.inr i) = y (Sum.inl i) := by
  simp [Matrix.J, Matrix.mulVec, dotProduct, Matrix.fromBlocks, Matrix.one_apply]

lemma omega_eq_sum (m : ℕ) (x y : V m) :
    omega m x y = ∑ i : Fin m, (x (Sum.inl i) * y (Sum.inr i) - x (Sum.inr i) * y (Sum.inl i)) := by
  unfold omega
  rw [dotProduct, Fintype.sum_sum_type, neg_add, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [J_mulVec_inl, J_mulVec_inr]
  ring

lemma omega_self (m : ℕ) (x : V m) : omega m x x = 0 := by
  rw [omega_eq_sum]
  exact Finset.sum_eq_zero fun i _ => by ring

lemma omega_skew (m : ℕ) (x y : V m) : omega m x y = -omega m y x := by
  rw [omega_eq_sum, omega_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma omega_add_left (m : ℕ) (x y z : V m) : omega m (x + y) z = omega m x z + omega m y z := by
  unfold omega; rw [add_dotProduct]; ring

lemma omega_add_right (m : ℕ) (x y z : V m) : omega m x (y + z) = omega m x y + omega m x z := by
  unfold omega; rw [mulVec_add, dotProduct_add]; ring

lemma omega_sub_left (m : ℕ) (x y z : V m) : omega m (x - y) z = omega m x z - omega m y z := by
  unfold omega; rw [sub_dotProduct]; ring

lemma omega_sub_right (m : ℕ) (x y z : V m) : omega m x (y - z) = omega m x y - omega m x z := by
  unfold omega; rw [mulVec_sub, dotProduct_sub]; ring

lemma omega_smul_left (m : ℕ) (c : ZMod 3) (x y : V m) :
    omega m (c • x) y = c * omega m x y := by
  unfold omega; rw [smul_dotProduct, smul_eq_mul]; ring

lemma omega_smul_right (m : ℕ) (c : ZMod 3) (x y : V m) :
    omega m x (c • y) = c * omega m x y := by
  unfold omega; rw [mulVec_smul, dotProduct_smul, smul_eq_mul]; ring

lemma omega_neg_left (m : ℕ) (x y : V m) : omega m (-x) y = -omega m x y := by
  unfold omega; rw [neg_dotProduct]

lemma omega_neg_right (m : ℕ) (x y : V m) : omega m x (-y) = -omega m x y := by
  unfold omega; rw [mulVec_neg, dotProduct_neg]

lemma omega_zero_left (m : ℕ) (y : V m) : omega m 0 y = 0 := by
  simp [omega]

lemma omega_zero_right (m : ℕ) (x : V m) : omega m x 0 = 0 := by
  simp [omega]

lemma omega_nondeg (m : ℕ) {x : V m} (hx : x ≠ 0) : ∃ y : V m, omega m x y ≠ 0 := by
  have hne : ∃ a, x a ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  rcases hne with ⟨a | a, ha⟩
  · refine ⟨Pi.single (Sum.inr a) 1, ?_⟩
    rw [omega_eq_sum]
    have : ∑ i : Fin m, (x (Sum.inl i) * (Pi.single (Sum.inr a) (1 : ZMod 3) : V m) (Sum.inr i) -
        x (Sum.inr i) * (Pi.single (Sum.inr a) (1 : ZMod 3) : V m) (Sum.inl i)) = x (Sum.inl a) := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hia; simp [hia]
      · intro h; exact (h (Finset.mem_univ a)).elim
    rw [this]; exact ha
  · refine ⟨Pi.single (Sum.inl a) 1, ?_⟩
    rw [omega_eq_sum]
    have : ∑ i : Fin m, (x (Sum.inl i) * (Pi.single (Sum.inl a) (1 : ZMod 3) : V m) (Sum.inr i) -
        x (Sum.inr i) * (Pi.single (Sum.inl a) (1 : ZMod 3) : V m) (Sum.inl i)) = -x (Sum.inr a) := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hia; simp [hia]
      · intro h; exact (h (Finset.mem_univ a)).elim
    rw [this]
    exact neg_ne_zero.mpr ha

lemma sp_mem_iff_omega {m : ℕ} {A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 3)} :
    A ∈ Matrix.symplecticGroup (Fin m) (ZMod 3) ↔
      ∀ x y : V m, omega m (A *ᵥ x) (A *ᵥ y) = omega m x y := by
  rw [SymplecticGroup.mem_iff']
  have hdot : ∀ x y : V m, (A *ᵥ x) ⬝ᵥ (Matrix.J (Fin m) (ZMod 3) *ᵥ (A *ᵥ y)) =
      x ⬝ᵥ ((Aᵀ * Matrix.J (Fin m) (ZMod 3) * A) *ᵥ y) := by
    intro x y
    calc (A *ᵥ x) ⬝ᵥ (Matrix.J (Fin m) (ZMod 3) *ᵥ (A *ᵥ y))
        = (x ᵥ* Aᵀ) ⬝ᵥ ((Matrix.J (Fin m) (ZMod 3) * A) *ᵥ y) := by
            rw [← vecMul_transpose, mulVec_mulVec]
      _ = x ⬝ᵥ (Aᵀ *ᵥ ((Matrix.J (Fin m) (ZMod 3) * A) *ᵥ y)) := by
            rw [← dotProduct_mulVec]
      _ = x ⬝ᵥ ((Aᵀ * Matrix.J (Fin m) (ZMod 3) * A) *ᵥ y) := by
            rw [mulVec_mulVec, Matrix.mul_assoc]
  constructor
  · intro hA x y
    unfold omega
    rw [hdot, hA]
  · intro h
    ext a b
    have := h (Pi.single a 1) (Pi.single b 1)
    unfold omega at this
    rw [neg_inj, hdot] at this
    simpa [dotProduct_single, mulVec_single] using this

lemma sp_omega {m : ℕ} (A : Sp m) (x y : V m) :
    omega m (A.1 *ᵥ x) (A.1 *ᵥ y) = omega m x y :=
  sp_mem_iff_omega.mp A.2 x y

lemma sp_mul_mulVec {m : ℕ} (A B : Sp m) (x : V m) :
    (A * B).1 *ᵥ x = A.1 *ᵥ (B.1 *ᵥ x) := by
  change (A.1 * B.1) *ᵥ x = A.1 *ᵥ (B.1 *ᵥ x)
  rw [mulVec_mulVec]

lemma sp_one_mulVec {m : ℕ} (x : V m) : (1 : Sp m).1 *ᵥ x = x := by
  change (1 : Matrix _ _ _) *ᵥ x = x
  rw [one_mulVec]

lemma sp_inv_mul_mulVec {m : ℕ} (A : Sp m) (x : V m) :
    A⁻¹.1 *ᵥ (A.1 *ᵥ x) = x := by
  rw [← sp_mul_mulVec, inv_mul_cancel, sp_one_mulVec]

lemma sp_mul_inv_mulVec {m : ℕ} (A : Sp m) (x : V m) :
    A.1 *ᵥ (A⁻¹.1 *ᵥ x) = x := by
  rw [← sp_mul_mulVec, mul_inv_cancel, sp_one_mulVec]

lemma sp_ext_mulVec {m : ℕ} {A B : Sp m} (h : ∀ x : V m, A.1 *ᵥ x = B.1 *ᵥ x) : A = B := by
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro a
  simpa [mulVec_single] using h (Pi.single a 1)

lemma sp_mulVec_injective {m : ℕ} (A : Sp m) : Function.Injective (A.1 *ᵥ ·) := by
  intro x y hxy
  have h1 := congrArg (A⁻¹.1 *ᵥ ·) hxy
  rw [sp_inv_mul_mulVec, sp_inv_mul_mulVec] at h1
  exact h1

lemma sp_mulVec_ne_zero {m : ℕ} (A : Sp m) {x : V m} (hx : x ≠ 0) : A.1 *ᵥ x ≠ 0 := by
  intro h
  apply hx
  apply sp_mulVec_injective A
  simpa using h

/-- Symplectic transvection `T_v(x) = x + ω(x, v) v`. -/
def transvMat (m : ℕ) (v : V m) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 3) :=
  1 - Matrix.vecMulVec v (Matrix.J (Fin m) (ZMod 3) *ᵥ v)

lemma transvMat_mulVec (m : ℕ) (v x : V m) :
    transvMat m v *ᵥ x = x + omega m x v • v := by
  ext a
  simp only [transvMat, sub_mulVec, one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, omega, neg_mul]
  rw [sub_eq_add_neg]
  congr 1
  rw [neg_inj]
  simp only [mulVec, vecMulVec_apply, dotProduct]
  calc ∑ b, v a * (Matrix.J (Fin m) (ZMod 3) *ᵥ v) b * x b
      = v a * ∑ b, (Matrix.J (Fin m) (ZMod 3) *ᵥ v) b * x b := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
    _ = (∑ b, x b * (Matrix.J (Fin m) (ZMod 3) *ᵥ v) b) * v a := by
          rw [mul_comm]; congr 1; refine Finset.sum_congr rfl fun b _ => mul_comm _ _

def transv (m : ℕ) (v : V m) : Sp m :=
  ⟨transvMat m v, by
    rw [sp_mem_iff_omega]
    intro x y
    rw [transvMat_mulVec, transvMat_mulVec]
    rw [omega_add_left, omega_add_right, omega_add_right,
      omega_smul_left, omega_smul_right, omega_smul_left, omega_smul_right,
      omega_self, omega_skew m v y]
    ring⟩

lemma transv_mulVec (m : ℕ) (v x : V m) :
    (transv m v).1 *ᵥ x = x + omega m x v • v :=
  transvMat_mulVec m v x

lemma transv_neg (m : ℕ) (v : V m) : transv m (-v) = transv m v := by
  apply sp_ext_mulVec
  intro x
  rw [transv_mulVec, transv_mulVec, omega_neg_right, smul_neg, neg_smul, neg_neg]

lemma transv_zero (m : ℕ) : transv m 0 = 1 := by
  apply sp_ext_mulVec
  intro x
  rw [transv_mulVec, omega_zero_right, sp_one_mulVec]
  simp

lemma transv_inv_mulVec (m : ℕ) (v x : V m) :
    (transv m v)⁻¹.1 *ᵥ x = x - omega m x v • v := by
  have h : (transv m v).1 *ᵥ (x - omega m x v • v) = x := by
    rw [transv_mulVec, omega_sub_left, omega_smul_left, omega_self]
    simp
  have h2 := congrArg ((transv m v)⁻¹.1 *ᵥ ·) h
  rw [sp_inv_mul_mulVec] at h2
  exact h2.symm

lemma transv_conj (m : ℕ) (A : Sp m) (v : V m) :
    A * transv m v * A⁻¹ = transv m (A.1 *ᵥ v) := by
  apply sp_ext_mulVec
  intro x
  rw [sp_mul_mulVec, sp_mul_mulVec, transv_mulVec, transv_mulVec,
    mulVec_add, mulVec_smul, sp_mul_inv_mulVec]
  have hom : omega m (A⁻¹.1 *ᵥ x) v = omega m x (A.1 *ᵥ v) := by
    have := sp_omega A (A⁻¹.1 *ᵥ x) v
    rw [sp_mul_inv_mulVec] at this
    exact this.symm
  rw [hom]

lemma zmod3_sq_eq_one {c : ZMod 3} (hc : c ≠ 0) : c * c = 1 := by
  fin_cases c
  · exact (hc rfl).elim
  · rfl
  · rfl

lemma zmod3_eq_one_or_neg_one {c : ZMod 3} (hc : c ≠ 0) : c = 1 ∨ c = -1 := by
  fin_cases c
  · exact (hc rfl).elim
  · left; rfl
  · right; rfl

/-- Transvection subgroup `Htr m` of `Sp m`. -/
def Htr (m : ℕ) : Subgroup (Sp m) := Subgroup.closure (Set.range (transv m))

lemma transv_mem_Htr (m : ℕ) (v : V m) : transv m v ∈ Htr m :=
  Subgroup.subset_closure ⟨v, rfl⟩

/-- Lemma 1: `Htr m` acts transitively on nonzero vectors of `V m`. -/
lemma Htr_trans_nonzero (m : ℕ) {x y : V m} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g ∈ Htr m, g.1 *ᵥ x = y := by
  have step : ∀ {u w : V m}, omega m u w ≠ 0 → ∃ g ∈ Htr m, g.1 *ᵥ u = w := by
    intro u w huw
    rcases zmod3_eq_one_or_neg_one huw with h1 | h1
    · refine ⟨transv m (w - u), transv_mem_Htr m _, ?_⟩
      rw [transv_mulVec, omega_sub_right, omega_self, sub_zero, h1, one_smul]
      abel
    · refine ⟨(transv m (w - u))⁻¹, inv_mem (transv_mem_Htr m _), ?_⟩
      rw [transv_inv_mulVec, omega_sub_right, omega_self, sub_zero, h1, neg_one_smul, sub_neg_eq_add]
      abel
  by_cases hxy : omega m x y ≠ 0
  · exact step hxy
  · push Not at hxy
    rcases omega_nondeg m hx with ⟨a, hxa⟩
    rcases omega_nondeg m hy with ⟨b, hyb⟩
    have hz : ∃ z : V m, omega m x z ≠ 0 ∧ omega m z y ≠ 0 := by
      by_cases hya : omega m y a ≠ 0
      · exact ⟨a, hxa, by rw [omega_skew]; exact neg_ne_zero.mpr hya⟩
      · by_cases hxb : omega m x b ≠ 0
        · exact ⟨b, hxb, by rw [omega_skew]; exact neg_ne_zero.mpr hyb⟩
        · push Not at hya hxb
          refine ⟨a + b, ?_, ?_⟩
          · rw [omega_add_right, hxb, add_zero]; exact hxa
          · rw [omega_skew, omega_add_right, hya, zero_add]; exact neg_ne_zero.mpr hyb
    rcases hz with ⟨z, hxz, hzy⟩
    rcases step hxz with ⟨g1, hg1, h1⟩
    rcases step hzy with ⟨g2, hg2, h2⟩
    refine ⟨g2 * g1, mul_mem hg2 hg1, ?_⟩
    rw [sp_mul_mulVec, h1, h2]

/-- Lemma 2: Stabilizer of `u` in `Htr m` acts transitively on `{w | ω u w = 1}`. -/
lemma Htr_stab_trans_paired (m : ℕ) {u w1 w2 : V m}
    (hw1 : omega m u w1 = 1) (hw2 : omega m u w2 = 1) :
    ∃ g ∈ Htr m, g.1 *ᵥ u = u ∧ g.1 *ᵥ w1 = w2 := by
  have step : ∀ {a b : V m}, omega m u a = 1 → omega m u b = 1 → omega m a b ≠ 0 →
      ∃ g ∈ Htr m, g.1 *ᵥ u = u ∧ g.1 *ᵥ a = b := by
    intro a b ha hb hab
    have huv : omega m u (b - a) = 0 := by rw [omega_sub_right, hb, ha, sub_self]
    rcases zmod3_eq_one_or_neg_one hab with h1 | h1
    · refine ⟨transv m (b - a), transv_mem_Htr m _, ?_, ?_⟩
      · rw [transv_mulVec, huv, zero_smul, add_zero]
      · rw [transv_mulVec, omega_sub_right, omega_self, sub_zero, h1, one_smul]; abel
    · refine ⟨(transv m (b - a))⁻¹, inv_mem (transv_mem_Htr m _), ?_, ?_⟩
      · rw [transv_inv_mulVec, huv, zero_smul, sub_zero]
      · rw [transv_inv_mulVec, omega_sub_right, omega_self, sub_zero, h1, neg_one_smul, sub_neg_eq_add]; abel
  by_cases h12 : omega m w1 w2 ≠ 0
  · exact step hw1 hw2 h12
  · push Not at h12
    have hw3u : omega m u (w2 + u) = 1 := by rw [omega_add_right, hw2, omega_self, add_zero]
    have h13 : omega m w1 (w2 + u) ≠ 0 := by
      rw [omega_add_right, h12, zero_add, omega_skew, hw1]
      decide
    rcases step hw1 hw3u h13 with ⟨g1, hg1, hgu, hgw⟩
    refine ⟨transv m u * g1, mul_mem (transv_mem_Htr m u) hg1, ?_, ?_⟩
    · rw [sp_mul_mulVec, hgu, transv_mulVec, omega_self, zero_smul, add_zero]
    · rw [sp_mul_mulVec, hgw, transv_mulVec, omega_add_left, omega_self, add_zero,
        omega_skew, hw2, neg_one_smul]
      abel

/-- Embed `V m` into `V (m + 1)` on the first `m` coordinates. -/
def liftV (m : ℕ) (v : V m) : V (m + 1)
  | Sum.inl i => if h : i.1 < m then v (Sum.inl ⟨i.1, h⟩) else 0
  | Sum.inr i => if h : i.1 < m then v (Sum.inr ⟨i.1, h⟩) else 0

def projV (m : ℕ) (v : V (m + 1)) : V m
  | Sum.inl i => v (Sum.inl i.castSucc)
  | Sum.inr i => v (Sum.inr i.castSucc)

lemma omega_liftV (m : ℕ) (x y : V m) : omega (m + 1) (liftV m x) (liftV m y) = omega m x y := by
  rw [omega_eq_sum, omega_eq_sum, Fin.sum_univ_castSucc]
  simp [liftV]

/-- Embed `Sp m` into `Sp (m + 1)` acting on the first `m` pairs and fixing the last pair. -/
def liftSpMat (m : ℕ) (A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 3)) :
    Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) (ZMod 3)
  | Sum.inl i, Sum.inl j =>
      if hi : i.1 < m then
        if hj : j.1 < m then A (Sum.inl ⟨i.1, hi⟩) (Sum.inl ⟨j.1, hj⟩) else 0
      else if i = j then 1 else 0
  | Sum.inl i, Sum.inr j =>
      if hi : i.1 < m then
        if hj : j.1 < m then A (Sum.inl ⟨i.1, hi⟩) (Sum.inr ⟨j.1, hj⟩) else 0
      else 0
  | Sum.inr i, Sum.inl j =>
      if hi : i.1 < m then
        if hj : j.1 < m then A (Sum.inr ⟨i.1, hi⟩) (Sum.inl ⟨j.1, hj⟩) else 0
      else 0
  | Sum.inr i, Sum.inr j =>
      if hi : i.1 < m then
        if hj : j.1 < m then A (Sum.inr ⟨i.1, hi⟩) (Sum.inr ⟨j.1, hj⟩) else 0
      else if i = j then 1 else 0

lemma liftSpMat_mulVec_inl (m : ℕ) (A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 3))
    (x : V (m + 1)) (i : Fin (m + 1)) :
    (liftSpMat m A *ᵥ x) (Sum.inl i) =
      if hi : i.1 < m then (A *ᵥ projV m x) (Sum.inl ⟨i.1, hi⟩) else x (Sum.inl i) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_castSucc]
  by_cases hi : i.1 < m
  · simp [liftSpMat, hi, projV]
  · have hlast : i = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
    subst hlast
    have hne : ∀ j : Fin m, Fin.last m ≠ j.castSucc := fun j => (Fin.castSucc_lt_last j).ne'
    simp [liftSpMat, hne]

lemma liftSpMat_mulVec_inr (m : ℕ) (A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 3))
    (x : V (m + 1)) (i : Fin (m + 1)) :
    (liftSpMat m A *ᵥ x) (Sum.inr i) =
      if hi : i.1 < m then (A *ᵥ projV m x) (Sum.inr ⟨i.1, hi⟩) else x (Sum.inr i) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_castSucc]
  by_cases hi : i.1 < m
  · simp [liftSpMat, hi, projV]
  · have hlast : i = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
    subst hlast
    have hne : ∀ j : Fin m, Fin.last m ≠ j.castSucc := fun j => (Fin.castSucc_lt_last j).ne'
    simp [liftSpMat, hne]

def liftSp (m : ℕ) : Sp m →* Sp (m + 1) where
  toFun A := ⟨liftSpMat m A.1, by
    rw [sp_mem_iff_omega]
    intro x y
    rw [omega_eq_sum, omega_eq_sum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [liftSpMat_mulVec_inl, liftSpMat_mulVec_inr, Fin.coe_castSucc, Fin.is_lt,
      ↓reduceDIte, Fin.val_last, lt_self_iff_false]
    have h1 := sp_omega A (projV m x) (projV m y)
    rw [omega_eq_sum, omega_eq_sum] at h1
    simpa [projV] using congrArg (· + (x (Sum.inl (Fin.last m)) * y (Sum.inr (Fin.last m)) -
      x (Sum.inr (Fin.last m)) * y (Sum.inl (Fin.last m)))) h1⟩
  map_one' := by
    apply sp_ext_mulVec
    intro x
    ext (i | i)
    · change (liftSpMat m (1 : Matrix _ _ _) *ᵥ x) (Sum.inl i) = ((1 : Sp (m + 1)).1 *ᵥ x) (Sum.inl i)
      rw [liftSpMat_mulVec_inl, sp_one_mulVec, one_mulVec]
      split_ifs with hi
      · rfl
      · rfl
    · change (liftSpMat m (1 : Matrix _ _ _) *ᵥ x) (Sum.inr i) = ((1 : Sp (m + 1)).1 *ᵥ x) (Sum.inr i)
      rw [liftSpMat_mulVec_inr, sp_one_mulVec, one_mulVec]
      split_ifs with hi
      · rfl
      · rfl
  map_mul' A B := by
    apply sp_ext_mulVec
    intro x
    have hproj : projV m (liftSpMat m B.1 *ᵥ x) = B.1 *ᵥ projV m x := by
      ext (j | j) <;> simp [projV, liftSpMat_mulVec_inl, liftSpMat_mulVec_inr]
    ext (i | i)
    · change (liftSpMat m (A.1 * B.1) *ᵥ x) (Sum.inl i) =
        ((liftSpMat m A.1 * liftSpMat m B.1) *ᵥ x) (Sum.inl i)
      rw [← mulVec_mulVec, liftSpMat_mulVec_inl, liftSpMat_mulVec_inl]
      split_ifs with hi
      · rw [hproj, mulVec_mulVec]
      · rw [liftSpMat_mulVec_inl, dif_neg hi]
    · change (liftSpMat m (A.1 * B.1) *ᵥ x) (Sum.inr i) =
        ((liftSpMat m A.1 * liftSpMat m B.1) *ᵥ x) (Sum.inr i)
      rw [← mulVec_mulVec, liftSpMat_mulVec_inr, liftSpMat_mulVec_inr]
      split_ifs with hi
      · rw [hproj, mulVec_mulVec]
      · rw [liftSpMat_mulVec_inr, dif_neg hi]

lemma liftSp_transv (m : ℕ) (v : V m) :
    liftSp m (transv m v) = transv (m + 1) (liftV m v) := by
  apply sp_ext_mulVec
  intro x
  have hom : omega (m + 1) x (liftV m v) = omega m (projV m x) v := by
    rw [omega_eq_sum, omega_eq_sum, Fin.sum_univ_castSucc]
    simp [liftV, projV]
  ext (i | i)
  · change (liftSpMat m (transv m v).1 *ᵥ x) (Sum.inl i) =
      ((transv (m + 1) (liftV m v)).1 *ᵥ x) (Sum.inl i)
    rw [liftSpMat_mulVec_inl]
    conv_rhs => rw [transv_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hom]
    by_cases hi : i.1 < m
    · simp [hi, liftV, transv_mulVec, projV]
    · simp [hi, liftV]
  · change (liftSpMat m (transv m v).1 *ᵥ x) (Sum.inr i) =
      ((transv (m + 1) (liftV m v)).1 *ᵥ x) (Sum.inr i)
    rw [liftSpMat_mulVec_inr]
    conv_rhs => rw [transv_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hom]
    by_cases hi : i.1 < m
    · simp [hi, liftV, transv_mulVec, projV]
    · simp [hi, liftV]

lemma liftSp_mem_Htr (m : ℕ) (A : Sp m) (hA : A ∈ Htr m) : liftSp m A ∈ Htr (m + 1) := by
  induction hA using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨v, rfl⟩
    rw [liftSp_transv]
    exact transv_mem_Htr (m + 1) (liftV m v)
  | one => rw [map_one]; exact one_mem _
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  | inv x _ hx => rw [map_inv]; exact inv_mem hx

/-- Theorem 3: `Htr m = ⊤`, i.e., `Sp m` is generated by symplectic transvections. -/
theorem Htr_eq_top : ∀ m : ℕ, Htr m = ⊤
  | 0 => by
    rw [eq_top_iff]
    intro A _
    have hA : A = 1 := by
      apply Subtype.ext; ext (i | i) <;> exact Fin.elim0 i
    rw [hA]; exact one_mem _
  | m + 1 => by
    rw [eq_top_iff]
    intro A _
    let pm : V (m + 1) := Pi.single (Sum.inl (Fin.last m)) 1
    let qm : V (m + 1) := Pi.single (Sum.inr (Fin.last m)) 1
    have hpm : pm ≠ 0 := by
      intro h
      exact (by decide : (1 : ZMod 3) ≠ 0) (by simpa [pm] using congrFun h (Sum.inl (Fin.last m)))
    have hAp : A.1 *ᵥ pm ≠ 0 := sp_mulVec_ne_zero A hpm
    rcases Htr_trans_nonzero (m + 1) hAp hpm with ⟨g1, hg1, h1⟩
    have hom_pq : omega (m + 1) pm qm = 1 := by
      rw [omega_eq_sum, Fin.sum_univ_castSucc]
      simp [pm, qm, Fin.ne_of_lt]
    have hom1 : omega (m + 1) pm ((g1 * A).1 *ᵥ qm) = 1 := by
      have := sp_omega (g1 * A) pm qm
      rw [sp_mul_mulVec, h1, hom_pq] at this
      exact this
    rcases Htr_stab_trans_paired (m + 1) hom1 hom_pq with ⟨g2, hg2, h2p, h2q⟩
    set B : Sp (m + 1) := g2 * g1 * A
    have hBp : B.1 *ᵥ pm = pm := by
      rw [show B = g2 * (g1 * A) from mul_assoc g2 g1 A, sp_mul_mulVec, sp_mul_mulVec, h1, h2p]
    have hBq : B.1 *ᵥ qm = qm := by
      rw [show B = g2 * (g1 * A) from mul_assoc g2 g1 A, sp_mul_mulVec, h2q]
    let B'Mat : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 3) :=
      fun a b => B.1 (Sum.map Fin.castSucc Fin.castSucc a) (Sum.map Fin.castSucc Fin.castSucc b)
    have hB_last_inl : ∀ x : V (m + 1), (B.1 *ᵥ x) (Sum.inl (Fin.last m)) = x (Sum.inl (Fin.last m)) := by
      intro x
      have := sp_omega B x qm
      rw [hBq] at this
      have h_eq : ∀ z : V (m + 1), omega (m + 1) z qm = z (Sum.inl (Fin.last m)) := by
        intro z
        rw [omega_eq_sum, Fin.sum_univ_castSucc]
        simp [qm, Fin.ne_of_lt]
      simpa [h_eq] using this
    have hB_last_inr : ∀ x : V (m + 1), (B.1 *ᵥ x) (Sum.inr (Fin.last m)) = x (Sum.inr (Fin.last m)) := by
      intro x
      have := sp_omega B pm x
      rw [hBp] at this
      have h_eq : ∀ z : V (m + 1), omega (m + 1) pm z = z (Sum.inr (Fin.last m)) := by
        intro z
        rw [omega_eq_sum, Fin.sum_univ_castSucc]
        simp [pm, Fin.ne_of_lt]
      simpa [h_eq] using this
    have hB_col_last : ∀ a : Fin m ⊕ Fin m,
        B.1 (Sum.map Fin.castSucc Fin.castSucc a) (Sum.inl (Fin.last m)) = 0 ∧
        B.1 (Sum.map Fin.castSucc Fin.castSucc a) (Sum.inr (Fin.last m)) = 0 := by
      intro a
      constructor
      · have := congrFun hBp (Sum.map Fin.castSucc Fin.castSucc a)
        cases a <;> simpa [pm, mulVec_single, Fin.ne_of_lt] using this
      · have := congrFun hBq (Sum.map Fin.castSucc Fin.castSucc a)
        cases a <;> simpa [qm, mulVec_single, Fin.ne_of_lt] using this
    have hB_eq_lift : B.1 = liftSpMat m B'Mat := by
      apply Matrix.ext_of_mulVec_single
      intro b
      change B.1 *ᵥ Pi.single b 1 = liftSpMat m B'Mat *ᵥ Pi.single b 1
      ext (i | i)
      · rw [liftSpMat_mulVec_inl]
        by_cases hi : i.1 < m
        · simp only [hi, ↓reduceDIte]
          have hi' : (⟨i.1, hi⟩ : Fin m).castSucc = i := Fin.ext rfl
          have hc := hB_col_last (Sum.inl ⟨i.1, hi⟩)
          simp only [Sum.map_inl, hi'] at hc
          simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_castSucc,
            hc.1, hc.2, zero_mul, add_zero, B'Mat, projV, Sum.map_inl, Sum.map_inr, hi']
        · simp only [hi, ↓reduceDIte]
          have hlast : i = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
          rw [hlast, hB_last_inl]
      · rw [liftSpMat_mulVec_inr]
        by_cases hi : i.1 < m
        · simp only [hi, ↓reduceDIte]
          have hi' : (⟨i.1, hi⟩ : Fin m).castSucc = i := Fin.ext rfl
          have hc := hB_col_last (Sum.inr ⟨i.1, hi⟩)
          simp only [Sum.map_inr, hi'] at hc
          simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_castSucc,
            hc.1, hc.2, zero_mul, add_zero, B'Mat, projV, Sum.map_inl, Sum.map_inr, hi']
        · simp only [hi, ↓reduceDIte]
          have hlast : i = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
          rw [hlast, hB_last_inr]
    have hB'_sp : B'Mat ∈ Matrix.symplecticGroup (Fin m) (ZMod 3) := by
      rw [sp_mem_iff_omega]
      intro x y
      have h1 := sp_omega B (liftV m x) (liftV m y)
      rw [hB_eq_lift] at h1
      have h2 : ∀ z : V m, liftSpMat m B'Mat *ᵥ liftV m z = liftV m (B'Mat *ᵥ z) := by
        intro z
        ext (i | i)
        · rw [liftSpMat_mulVec_inl]
          by_cases hi : i.1 < m
          · have hp : projV m (liftV m z) = z := by ext (j | j) <;> simp [projV, liftV]
            simp [hi, liftV, hp]
          · simp [hi, liftV]
        · rw [liftSpMat_mulVec_inr]
          by_cases hi : i.1 < m
          · have hp : projV m (liftV m z) = z := by ext (j | j) <;> simp [projV, liftV]
            simp [hi, liftV, hp]
          · simp [hi, liftV]
      rw [h2 x, h2 y, omega_liftV, omega_liftV] at h1
      exact h1
    let B' : Sp m := ⟨B'Mat, hB'_sp⟩
    have hB_lift : B = liftSp m B' := Subtype.ext hB_eq_lift
    have hB'_mem : B' ∈ Htr m := by rw [Htr_eq_top m]; trivial
    have hB_mem : B ∈ Htr (m + 1) := by rw [hB_lift]; exact liftSp_mem_Htr m B' hB'_mem
    have hA_eq : A = (g2 * g1)⁻¹ * B := by
      rw [show B = g2 * g1 * A from rfl, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [hA_eq]
    exact mul_mem (inv_mem (mul_mem hg2 hg1)) hB_mem

/-- Standard symplectic basis vectors `p_k` and `q_k`. -/
def pVec (m : ℕ) (k : Fin m) : V m := Pi.single (Sum.inl k) 1
def qVec (m : ℕ) (k : Fin m) : V m := Pi.single (Sum.inr k) 1

lemma omega_p_p (m : ℕ) (j k : Fin m) : omega m (pVec m j) (pVec m k) = 0 := by
  rw [omega_eq_sum]
  exact Finset.sum_eq_zero fun i _ => by simp [pVec]

lemma omega_q_q (m : ℕ) (j k : Fin m) : omega m (qVec m j) (qVec m k) = 0 := by
  rw [omega_eq_sum]
  exact Finset.sum_eq_zero fun i _ => by simp [qVec]

lemma omega_p_q (m : ℕ) (j k : Fin m) : omega m (pVec m j) (qVec m k) = if j = k then 1 else 0 := by
  rw [omega_eq_sum]
  by_cases hjk : j = k
  · subst hjk
    rw [Finset.sum_eq_single j]
    · simp [pVec, qVec]
    · intro i _ hij; simp [pVec, qVec, hij]
    · intro h; exact (h (Finset.mem_univ j)).elim
  · simp only [hjk, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hij : i = j
    · subst hij; simp [pVec, qVec, hjk]
    · simp [pVec, qVec, hij]

lemma pVec_ne_zero (m : ℕ) (k : Fin m) : pVec m k ≠ 0 := by
  intro h
  exact (by decide : (1 : ZMod 3) ≠ 0) (by simpa [pVec] using congrFun h (Sum.inl k))

lemma qVec_ne_zero (m : ℕ) (k : Fin m) : qVec m k ≠ 0 := by
  intro h
  exact (by decide : (1 : ZMod 3) ≠ 0) (by simpa [qVec] using congrFun h (Sum.inr k))

/-- `-1` as an element of `Sp m`. -/
def negOne (m : ℕ) : Sp m :=
  ⟨-1, SymplecticGroup.neg_mem (Matrix.symplecticGroup (Fin m) (ZMod 3)).one_mem⟩

lemma negOne_mulVec (m : ℕ) (x : V m) : (negOne m).1 *ᵥ x = -x := by
  change (-1 : Matrix _ _ _) *ᵥ x = -x
  rw [neg_mulVec, one_mulVec]

lemma negOne_mem_center (m : ℕ) : negOne m ∈ Subgroup.center (Sp m) := by
  rw [Subgroup.mem_center_iff]
  intro A
  apply Subtype.ext
  change A.1 * (-1 : Matrix _ _ _) = (-1 : Matrix _ _ _) * A.1
  simp

/-- If `A ∈ Sp m` fixes every line `±v`, then `A = 1` or `A = -1`. -/
lemma eq_one_or_negOne_of_fixes_lines (m : ℕ) (A : Sp m)
    (hA : ∀ v : V m, v ≠ 0 → A.1 *ᵥ v = v ∨ A.1 *ᵥ v = -v) :
    A = 1 ∨ A = negOne m := by
  rcases m with _ | m
  · left; apply Subtype.ext; ext (i | i) <;> exact Fin.elim0 i
  · let v0 := pVec (m + 1) ⟨0, Nat.zero_lt_succ m⟩
    have hv0 : v0 ≠ 0 := pVec_ne_zero (m + 1) _
    have hstep : ∀ (ε : ZMod 3), (ε = 1 ∨ ε = -1) → A.1 *ᵥ v0 = ε • v0 →
        ∀ v : V (m + 1), A.1 *ᵥ v = ε • v := by
      intro ε hε hv0_eq v
      by_cases hv : v = 0
      · simp [hv]
      · by_cases h1 : v = v0
        · rw [h1, hv0_eq]
        · by_cases h2 : v = -v0
          · rw [h2, mulVec_neg, hv0_eq, smul_neg]
          · have hsum : v + v0 ≠ 0 := by
              intro hs; apply h2; exact eq_neg_of_add_eq_zero_left hs
            have hAv := hA v hv
            have hAs := hA (v + v0) hsum
            have hAv_c : ∃ δ : ZMod 3, (δ = 1 ∨ δ = -1) ∧ A.1 *ᵥ v = δ • v := by
              rcases hAv with h | h
              · exact ⟨1, Or.inl rfl, by simpa using h⟩
              · exact ⟨-1, Or.inr rfl, by simpa using h⟩
            have hAs_c : ∃ γ : ZMod 3, (γ = 1 ∨ γ = -1) ∧ A.1 *ᵥ (v + v0) = γ • (v + v0) := by
              rcases hAs with h | h
              · exact ⟨1, Or.inl rfl, by simpa using h⟩
              · exact ⟨-1, Or.inr rfl, by rw [neg_one_smul]; exact h⟩
            rcases hAv_c with ⟨δ, hδ, hAv'⟩
            rcases hAs_c with ⟨γ, hγ, hAs'⟩
            have hlin : (δ - γ) • v + (ε - γ) • v0 = 0 := by
              have := hAs'
              rw [mulVec_add, hAv', hv0_eq, smul_add] at this
              calc (δ - γ) • v + (ε - γ) • v0
                  = (δ • v + ε • v0) - (γ • v + γ • v0) := by module
                _ = 0 := sub_eq_zero.mpr this
            have hδε : δ = ε := by
              rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> rcases hγ with rfl | rfl
              · rfl
              · rfl
              · exfalso
                have hzero : (-1 - 1 : ZMod 3) • v = 0 := by simpa using hlin
                have hne : (-1 - 1 : ZMod 3) ≠ 0 := by decide
                exact hv ((smul_eq_zero.mp hzero).resolve_left hne)
              · exfalso
                have hzero : (1 - (-1) : ZMod 3) • v0 = 0 := by simpa using hlin
                have hne : (1 - (-1) : ZMod 3) ≠ 0 := by decide
                exact hv0 ((smul_eq_zero.mp hzero).resolve_left hne)
              · exfalso
                have hzero : (-1 - 1 : ZMod 3) • v0 = 0 := by simpa using hlin
                have hne : (-1 - 1 : ZMod 3) ≠ 0 := by decide
                exact hv0 ((smul_eq_zero.mp hzero).resolve_left hne)
              · exfalso
                have hzero : (1 - (-1) : ZMod 3) • v = 0 := by simpa using hlin
                have hne : (1 - (-1) : ZMod 3) ≠ 0 := by decide
                exact hv ((smul_eq_zero.mp hzero).resolve_left hne)
              · rfl
              · rfl
            rw [hAv', hδε]
    rcases hA v0 hv0 with h | h
    · left
      apply sp_ext_mulVec
      intro x
      rw [sp_one_mulVec]
      simpa using hstep 1 (Or.inl rfl) (by simpa using h) x
    · right
      apply sp_ext_mulVec
      intro x
      rw [negOne_mulVec]
      simpa using hstep (-1) (Or.inr rfl) (by simpa using h) x

lemma center_eq_one_or_negOne (m : ℕ) (A : Sp m) (hA : A ∈ Subgroup.center (Sp m)) :
    A = 1 ∨ A = negOne m := by
  apply eq_one_or_negOne_of_fixes_lines
  intro v hv
  have hcomm : A * transv m v * A⁻¹ = transv m v := by
    rw [← Subgroup.mem_center_iff.mp hA (transv m v), mul_inv_cancel_right]
  rw [transv_conj] at hcomm
  rcases omega_nondeg m hv with ⟨x, hvx⟩
  have hxv : omega m x v ≠ 0 := by rw [omega_skew]; exact neg_ne_zero.mpr hvx
  have hval := congrArg (fun M : Sp m => M.1 *ᵥ x) hcomm
  simp only [transv_mulVec] at hval
  have heq : omega m x (A.1 *ᵥ v) • (A.1 *ᵥ v) = omega m x v • v := add_left_cancel hval
  have hne : omega m x (A.1 *ᵥ v) ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at heq
    exact hv ((smul_eq_zero.mp heq.symm).resolve_left hxv)
  have hsc : A.1 *ᵥ v = ((omega m x (A.1 *ᵥ v))⁻¹ * omega m x v) • v := by
    have h1 := congrArg ((omega m x (A.1 *ᵥ v))⁻¹ • ·) heq
    simpa [smul_smul, inv_mul_cancel₀ hne] using h1
  have hprod : (omega m x (A.1 *ᵥ v))⁻¹ * omega m x v ≠ 0 :=
    mul_ne_zero (inv_ne_zero hne) hxv
  rcases zmod3_eq_one_or_neg_one hprod with h1 | h1
  · left; simpa [h1] using hsc
  · right; simpa [h1] using hsc

lemma negOne_ne_one (m : ℕ) (hm : 1 ≤ m) : negOne m ≠ 1 := by
  intro h
  have h1 := congrArg (fun A : Sp m => (A.1 *ᵥ pVec m ⟨0, hm⟩) (Sum.inl ⟨0, hm⟩)) h
  rw [negOne_mulVec, sp_one_mulVec] at h1
  simp [pVec] at h1
  exact (by decide : (-1 : ZMod 3) ≠ 1) h1

/-- `Z(Sp m) ≃* Multiplicative (ZMod 2)` for `m ≥ 1`. -/
noncomputable def centerEquivC2 (m : ℕ) (hm : 1 ≤ m) :
    Subgroup.center (Sp m) ≃* Multiplicative (ZMod 2) := by
  have h10 : Multiplicative.ofAdd (1 : ZMod 2) ≠ Multiplicative.ofAdd (0 : ZMod 2) := by
    intro h; exact (by decide : (1 : ZMod 2) ≠ 0) (Multiplicative.ofAdd.injective h)
  have hdecomp : ∀ x : Multiplicative (ZMod 2),
      x = Multiplicative.ofAdd 0 ∨ x = Multiplicative.ofAdd 1 := by
    intro x
    obtain ⟨a, rfl⟩ : ∃ a : ZMod 2, Multiplicative.ofAdd a = x := ⟨Multiplicative.toAdd x, rfl⟩
    fin_cases a
    · left; rfl
    · right; rfl
  let f : Multiplicative (ZMod 2) →* Subgroup.center (Sp m) :=
    { toFun := fun x => if x = Multiplicative.ofAdd (0 : ZMod 2) then 1
        else ⟨negOne m, negOne_mem_center m⟩
      map_one' := by simp [ofAdd_zero]
      map_mul' := fun x y => by
        have hsq : negOne m * negOne m = 1 := by
          apply Subtype.ext; change (-1 : Matrix _ _ _) * (-1) = 1; simp
        rcases hdecomp x with rfl | rfl <;> rcases hdecomp y with rfl | rfl
        · simp [← ofAdd_add]
        · simp [← ofAdd_add, h10]
        · simp [← ofAdd_add, h10]
        · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          simp only [← ofAdd_add, h11, ↓reduceIte, h10]
          apply Subtype.ext
          exact hsq.symm }
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      rcases hdecomp x with rfl | rfl <;> rcases hdecomp y with rfl | rfl
      · rfl
      · exfalso
        simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, ↓reduceIte, h10] at hxy
        exact negOne_ne_one m hm (congrArg Subtype.val hxy.symm)
      · exfalso
        simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, ↓reduceIte, h10] at hxy
        exact negOne_ne_one m hm (congrArg Subtype.val hxy)
      · rfl
    · intro z
      rcases center_eq_one_or_negOne m z.1 z.2 with h | h
      · refine ⟨Multiplicative.ofAdd 0, Subtype.ext ?_⟩
        simp [f, h]
      · refine ⟨Multiplicative.ofAdd 1, Subtype.ext ?_⟩
        simp [f, h10, h]
  exact (MulEquiv.ofBijective f hbij).symm

/-- Projective space of lines `{±v}` in `V m \ {0}`. -/
def lineSetoid (m : ℕ) : Setoid {v : V m // v ≠ 0} where
  r u v := u.1 = v.1 ∨ u.1 = -v.1
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr (neg_eq_iff_eq_neg.mp h.symm))
      trans := fun h1 h2 => by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · left; exact h1.trans h2
        · right; exact h1.trans h2
        · right; exact h1.trans (congrArg Neg.neg h2)
        · left; rw [h1, h2, neg_neg] }

abbrev ProjVec (m : ℕ) := Quotient (lineSetoid m)

def projMk (m : ℕ) (v : V m) (hv : v ≠ 0) : ProjVec m := Quotient.mk (lineSetoid m) ⟨v, hv⟩

lemma projMk_eq_iff (m : ℕ) {u v : V m} (hu : u ≠ 0) (hv : v ≠ 0) :
    projMk m u hu = projMk m v hv ↔ u = v ∨ u = -v :=
  Quotient.eq (r := lineSetoid m)

/-- Action of `Sp m` on `ProjVec m`. -/
def spActProj (m : ℕ) (A : Sp m) : ProjVec m → ProjVec m :=
  Quotient.lift (fun v => projMk m (A.1 *ᵥ v.1) (sp_mulVec_ne_zero A v.2)) <| by
    intro u v huv
    rw [projMk_eq_iff]
    rcases huv with h | h
    · left; rw [h]
    · right; rw [h, mulVec_neg]

lemma spActProj_mk (m : ℕ) (A : Sp m) (v : V m) (hv : v ≠ 0) :
    spActProj m A (projMk m v hv) = projMk m (A.1 *ᵥ v) (sp_mulVec_ne_zero A hv) := rfl

lemma spActProj_one (m : ℕ) (x : ProjVec m) : spActProj m 1 x = x := by
  refine Quotient.inductionOn x fun v => ?_
  rw [show Quotient.mk _ v = projMk m v.1 v.2 from rfl, spActProj_mk, projMk_eq_iff]
  left; exact sp_one_mulVec v.1

lemma spActProj_mul (m : ℕ) (A B : Sp m) (x : ProjVec m) :
    spActProj m (A * B) x = spActProj m A (spActProj m B x) := by
  refine Quotient.inductionOn x fun v => ?_
  rw [show Quotient.mk _ v = projMk m v.1 v.2 from rfl, spActProj_mk, spActProj_mk, spActProj_mk,
    projMk_eq_iff]
  left; exact sp_mul_mulVec A B v.1

lemma spActProj_center (m : ℕ) (A : Sp m) (hA : A ∈ Subgroup.center (Sp m)) (x : ProjVec m) :
    spActProj m A x = x := by
  rcases center_eq_one_or_negOne m A hA with rfl | rfl
  · exact spActProj_one m x
  · refine Quotient.inductionOn x fun v => ?_
    rw [show Quotient.mk _ v = projMk m v.1 v.2 from rfl, spActProj_mk, projMk_eq_iff]
    right; exact negOne_mulVec m v.1

def spActPerm (m : ℕ) : Sp m →* Equiv.Perm (ProjVec m) where
  toFun A :=
    { toFun := spActProj m A
      invFun := spActProj m A⁻¹
      left_inv := fun y => by rw [← spActProj_mul, inv_mul_cancel, spActProj_one]
      right_inv := fun y => by rw [← spActProj_mul, mul_inv_cancel, spActProj_one] }
  map_one' := Equiv.ext fun y => spActProj_one m y
  map_mul' A B := Equiv.ext fun y => spActProj_mul m A B y

def pspActPerm (m : ℕ) : PSp m →* Equiv.Perm (ProjVec m) :=
  QuotientGroup.lift (Subgroup.center (Sp m)) (spActPerm m) fun A hA =>
    Equiv.ext fun y => spActProj_center m A hA y

instance instMulActionPSpProj (m : ℕ) : MulAction (PSp m) (ProjVec m) where
  smul g x := pspActPerm m g x
  one_smul x := by change pspActPerm m 1 x = x; rw [map_one]; rfl
  mul_smul g h x := by
    change pspActPerm m (g * h) x = pspActPerm m g (pspActPerm m h x)
    rw [map_mul]; rfl

lemma psp_smul_mk (m : ℕ) (A : Sp m) (v : V m) (hv : v ≠ 0) :
    (QuotientGroup.mk A : PSp m) • projMk m v hv = projMk m (A.1 *ᵥ v) (sp_mulVec_ne_zero A hv) :=
  rfl

/-- Faithfulness of `PSp m` on `ProjVec m`. -/
lemma psp_faithful (m : ℕ) : FaithfulSMul (PSp m) (ProjVec m) where
  eq_of_smul_eq_smul {g1 g2} h := by
    induction g1 using QuotientGroup.induction_on with | H A =>
    induction g2 using QuotientGroup.induction_on with | H B =>
    rw [QuotientGroup.eq]
    have hfix : ∀ v : V m, v ≠ 0 → (A⁻¹ * B).1 *ᵥ v = v ∨ (A⁻¹ * B).1 *ᵥ v = -v := by
      intro v hv
      have h1 := h (projMk m v hv)
      rw [psp_smul_mk, psp_smul_mk] at h1
      have h2 := congrArg (spActProj m A⁻¹) h1
      rw [spActProj_mk, spActProj_mk, projMk_eq_iff, sp_inv_mul_mulVec, ← sp_mul_mulVec] at h2
      rcases h2 with h2 | h2
      · left; exact h2.symm
      · right; exact neg_eq_iff_eq_neg.mp h2.symm
    rcases eq_one_or_negOne_of_fixes_lines m (A⁻¹ * B) hfix with h1 | h1
    · rw [h1]; exact one_mem _
    · rw [h1]; exact negOne_mem_center m

/-- Transitivity of `PSp m` on `ProjVec m`. -/
instance psp_isPretransitive (m : ℕ) : MulAction.IsPretransitive (PSp m) (ProjVec m) where
  exists_smul_eq x y := by
    refine Quotient.inductionOn₂ x y fun u v => ?_
    rcases Htr_trans_nonzero m u.2 v.2 with ⟨g, _, hg⟩
    refine ⟨QuotientGroup.mk g, ?_⟩
    rw [show Quotient.mk _ u = projMk m u.1 u.2 from rfl,
      show Quotient.mk _ v = projMk m v.1 v.2 from rfl, psp_smul_mk, projMk_eq_iff]
    left; exact hg

/-- Heisenberg element `E_{p0}(u) = T_{u + p0} * T_u⁻¹` for `u` orthogonal to `p0`. -/
def heisElem (m : ℕ) (p0 u : V m) : Sp m :=
  transv m (u + p0) * (transv m u)⁻¹

lemma heisElem_mulVec (m : ℕ) {p0 u : V m} (hpu : omega m u p0 = 0) (x : V m) :
    (heisElem m p0 u).1 *ᵥ x =
      x + omega m x p0 • u + (omega m x u + omega m x p0) • p0 := by
  rw [heisElem, sp_mul_mulVec, transv_inv_mulVec, transv_mulVec]
  have hom : omega m (x - omega m x u • u) (u + p0) = omega m x u + omega m x p0 := by
    rw [omega_sub_left, omega_add_right, omega_add_right, omega_smul_left, omega_smul_left,
      omega_self, hpu]
    ring
  rw [hom, smul_add, add_smul]
  module

/-- Perfectness of `Sp m` (and hence `PSp m`) for `m ≥ 2` via `[E_{p1}, E_{q1}] = T_{p0}`. -/
lemma commutator_Sp_eq_top (m : ℕ) (hm : 2 ≤ m) : commutator (Sp m) = ⊤ := by
  let p0 := pVec m ⟨0, by omega⟩
  let p1 := pVec m ⟨1, by omega⟩
  let q1 := qVec m ⟨1, by omega⟩
  have hp0 : p0 ≠ 0 := pVec_ne_zero m _
  have hp10 : omega m p1 p0 = 0 := omega_p_p m _ _
  have hq10 : omega m q1 p0 = 0 := by
    rw [omega_skew, omega_p_q]
    have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by
      intro h; exact (by decide : 0 ≠ 1) (congrArg Fin.val h)
    simp [h01]
  have hp1q1 : omega m p1 q1 = 1 := by rw [omega_p_q]; simp
  let Ep1 := heisElem m p0 p1
  let Eq1 := heisElem m p0 q1
  have hcomm : ⁅Ep1, Eq1⁆ = transv m p0 := by
    rw [commutatorElement_def]
    suffices h : Ep1 * Eq1 = transv m p0 * (Eq1 * Ep1) by
      calc Ep1 * Eq1 * Ep1⁻¹ * Eq1⁻¹ = (transv m p0 * (Eq1 * Ep1)) * Ep1⁻¹ * Eq1⁻¹ := by rw [h]
        _ = transv m p0 := by group
    apply sp_ext_mulVec
    intro x
    rw [sp_mul_mulVec, sp_mul_mulVec, sp_mul_mulVec]
    rw [heisElem_mulVec m hq10, heisElem_mulVec m hp10,
      heisElem_mulVec m hp10, heisElem_mulVec m hq10, transv_mulVec]
    have h1 : omega m (x + omega m x p0 • q1 + (omega m x q1 + omega m x p0) • p0) p0 = omega m x p0 := by
      rw [omega_add_left, omega_add_left, omega_smul_left, omega_smul_left, hq10, omega_self]
      ring
    have h2 : omega m (x + omega m x p0 • q1 + (omega m x q1 + omega m x p0) • p0) p1 =
        omega m x p1 - omega m x p0 := by
      rw [omega_add_left, omega_add_left, omega_smul_left, omega_smul_left,
        omega_skew m q1 p1, hp1q1, omega_skew m p0 p1, hp10]
      ring
    have h3 : omega m (x + omega m x p0 • p1 + (omega m x p1 + omega m x p0) • p0) p0 = omega m x p0 := by
      rw [omega_add_left, omega_add_left, omega_smul_left, omega_smul_left, hp10, omega_self]
      ring
    have h4 : omega m (x + omega m x p0 • p1 + (omega m x p1 + omega m x p0) • p0) q1 =
        omega m x q1 + omega m x p0 := by
      rw [omega_add_left, omega_add_left, omega_smul_left, omega_smul_left,
        hp1q1, omega_skew m p0 q1, hq10]
      ring
    rw [h1, h2, h3, h4]
    have h5 : omega m
        (x + omega m x p0 • p1 + (omega m x p1 + omega m x p0) • p0 +
          omega m x p0 • q1 + (omega m x q1 + omega m x p0 + omega m x p0) • p0) p0 = omega m x p0 := by
      simp only [omega_add_left, omega_smul_left, hp10, hq10, omega_self, mul_zero, add_zero]
    rw [h5]
    ext b
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h30 : (3 : ZMod 3) = 0 := rfl
    linear_combination -(omega m x p0 * p0 b) * h30
  have hp0_mem : transv m p0 ∈ commutator (Sp m) := by
    rw [← hcomm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top Ep1) (Subgroup.mem_top Eq1)
  suffices hle : Htr m ≤ commutator (Sp m) by
    rw [Htr_eq_top m] at hle; exact le_antisymm le_top hle
  unfold Htr
  rw [Subgroup.closure_le]
  rintro _ ⟨v, rfl⟩
  by_cases hv : v = 0
  · rw [hv, transv_zero]; exact one_mem _
  · rcases Htr_trans_nonzero m hp0 hv with ⟨g, _, hg⟩
    have hconj : transv m v = g * transv m p0 * g⁻¹ := by
      rw [transv_conj, hg]
    rw [hconj]
    exact Subgroup.Normal.conj_mem inferInstance _ hp0_mem g

lemma commutator_PSp_eq_top (m : ℕ) (hm : 2 ≤ m) : commutator (PSp m) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  induction g using QuotientGroup.induction_on with | H A =>
  have hA : A ∈ commutator (Sp m) := by rw [commutator_Sp_eq_top m hm]; trivial
  have hmem : ∀ B ∈ commutator (Sp m), (QuotientGroup.mk B : PSp m) ∈ commutator (PSp m) := by
    intro B hB
    rw [commutator_eq_closure] at hB
    induction hB using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨a, b, rfl⟩
      rw [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv, QuotientGroup.mk_inv, ← commutatorElement_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    | one => rw [QuotientGroup.mk_one]; exact one_mem _
    | mul x y _ _ hx hy => rw [QuotientGroup.mk_mul]; exact mul_mem hx hy
    | inv x _ hx => rw [QuotientGroup.mk_inv]; exact inv_mem hx
  exact hmem A hA

/-- Primitivity of `PSp m` on `ProjVec m` for `m ≥ 2`. -/
lemma psp_isPreprimitive (m : ℕ) (hm : 2 ≤ m) : MulAction.IsPreprimitive (PSp m) (ProjVec m) := by
  let p0 := pVec m ⟨0, by omega⟩
  let q0 := qVec m ⟨0, by omega⟩
  let p1 := pVec m ⟨1, by omega⟩
  have hp0 : p0 ≠ 0 := pVec_ne_zero m _
  have hp1 : p1 ≠ 0 := pVec_ne_zero m _
  have hp0q0 : omega m p0 q0 = 1 := by rw [omega_p_q]; simp
  have hp0p1 : omega m p0 p1 = 0 := omega_p_p m _ _
  have hq0p1 : omega m q0 p1 = 0 := by
    rw [omega_skew, omega_p_q]
    have h10 : (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by
      intro h; exact (by decide : 1 ≠ 0) (congrArg Fin.val h)
    simp [h10]
  have stab_trans_orth : ∀ {v w : V m},
      omega m p0 v = 0 → v ≠ 0 → v ≠ p0 → v ≠ -p0 →
      omega m p0 w = 0 → w ≠ 0 → w ≠ p0 → w ≠ -p0 →
      ∃ g : Sp m, g.1 *ᵥ p0 = p0 ∧ g.1 *ᵥ v = w := by
    suffices h_to_p1 : ∀ {v : V m}, omega m p0 v = 0 → v ≠ 0 → v ≠ p0 → v ≠ -p0 →
        ∃ g : Sp m, g.1 *ᵥ p0 = p0 ∧ g.1 *ᵥ v = p1 by
      intro v w hv0 hv hv1 hv2 hw0 hw hw1 hw2
      rcases h_to_p1 hv0 hv hv1 hv2 with ⟨g1, hg1p, hg1v⟩
      rcases h_to_p1 hw0 hw hw1 hw2 with ⟨g2, hg2p, hg2w⟩
      refine ⟨g2⁻¹ * g1, ?_, ?_⟩
      · rw [sp_mul_mulVec, hg1p]
        have := congrArg (g2⁻¹.1 *ᵥ ·) hg2p
        rw [sp_inv_mul_mulVec] at this; exact this.symm
      · rw [sp_mul_mulVec, hg1v]
        have := congrArg (g2⁻¹.1 *ᵥ ·) hg2w
        rw [sp_inv_mul_mulVec] at this; exact this.symm
    intro v hv0 hv hv1 hv2
    have hvinr0 : v (Sum.inr ⟨0, by omega⟩) = 0 := by
      have : omega m p0 v = v (Sum.inr ⟨0, by omega⟩) := by
        rw [omega_eq_sum, Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [p0, pVec]
        · intro i _ hi; simp [p0, pVec, hi]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [← this, hv0]
    set a : ZMod 3 := v (Sum.inl ⟨0, by omega⟩)
    let v' : V m := v - a • p0
    have hv'_p0 : omega m p0 v' = 0 := by rw [omega_sub_right, hv0, omega_smul_right, omega_self]; simp
    have hv'_q0 : omega m q0 v' = 0 := by
      have : omega m q0 v' = -v' (Sum.inl ⟨0, by omega⟩) := by
        rw [omega_eq_sum, Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [q0, qVec]
        · intro i _ hi; simp [q0, qVec, hi]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [this]; simp [v', a, p0, pVec]
    have hv'_ne : v' ≠ 0 := by
      intro h0
      have hv_eq : v = a • p0 := sub_eq_zero.mp h0
      have ha_cases : a = 0 ∨ a = 1 ∨ a = -1 := by
        by_cases h0 : a = 0
        · exact Or.inl h0
        · exact Or.inr (zmod3_eq_one_or_neg_one h0)
      rcases ha_cases with h | h | h
      · exact hv (by rw [hv_eq, h, zero_smul])
      · exact hv1 (by rw [hv_eq, h, one_smul])
      · exact hv2 (by rw [hv_eq, h, neg_one_smul])
    have hne_coord : ∃ b : Fin m ⊕ Fin m, v' b ≠ 0 ∧
        b ≠ Sum.inl ⟨0, by omega⟩ ∧ b ≠ Sum.inr ⟨0, by omega⟩ := by
      by_contra h
      push Not at h
      apply hv'_ne
      ext b
      by_cases h1 : b = Sum.inl ⟨0, by omega⟩
      · subst h1; simp [v', a, p0, pVec]
      · by_cases h2 : b = Sum.inr ⟨0, by omega⟩
        · subst h2; simp [v', hvinr0, p0, pVec]
        · by_contra hvb; exact h2 (h b hvb h1)
    have h_exists_u : ∃ u : V m, omega m u p0 = 0 ∧ omega m v' u = -a := by
      rcases hne_coord with ⟨(i | i), hvi, hne1, hne2⟩
      · have hi0 : i ≠ ⟨0, by omega⟩ := fun h => hne1 (congrArg Sum.inl h)
        let c : ZMod 3 := (-a) * (v' (Sum.inl i))⁻¹
        refine ⟨c • qVec m i, ?_, ?_⟩
        · rw [omega_smul_left, omega_skew, omega_p_q]; simp [hi0.symm]
        · rw [omega_smul_right]
          have hom : omega m v' (qVec m i) = v' (Sum.inl i) := by
            rw [omega_eq_sum, Finset.sum_eq_single i]
            · simp [qVec]
            · intro j _ hj; simp [qVec, hj]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hom]
          calc c * v' (Sum.inl i) = (-a) * ((v' (Sum.inl i))⁻¹ * v' (Sum.inl i)) := by ring
            _ = -a := by rw [inv_mul_cancel₀ hvi, mul_one]
      · have hi0 : i ≠ ⟨0, by omega⟩ := fun h => hne2 (congrArg Sum.inr h)
        let c : ZMod 3 := a * (v' (Sum.inr i))⁻¹
        refine ⟨c • pVec m i, ?_, ?_⟩
        · rw [omega_smul_left, omega_p_p]; simp
        · rw [omega_smul_right]
          have hom : omega m v' (pVec m i) = -v' (Sum.inr i) := by
            rw [omega_eq_sum, Finset.sum_eq_single i]
            · simp [pVec]
            · intro j _ hj; simp [pVec, hj]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hom]
          calc c * -v' (Sum.inr i) = -(a * ((v' (Sum.inr i))⁻¹ * v' (Sum.inr i))) := by ring
            _ = -a := by rw [inv_mul_cancel₀ hvi, mul_one]
    rcases h_exists_u with ⟨u, hup0, hv'u⟩
    let g1 := heisElem m p0 u
    have hg1_p0 : g1.1 *ᵥ p0 = p0 := by
      rw [heisElem_mulVec m hup0, omega_self, zero_smul, add_zero, omega_skew, hup0]
      simp
    have hg1_v : g1.1 *ᵥ v = v' := by
      rw [heisElem_mulVec m hup0, omega_skew m v p0, hv0, neg_zero, zero_smul, add_zero, add_zero]
      have hvu : omega m v u = -a := by
        have hv_eq : v = v' + a • p0 := by simp [v']
        rw [hv_eq, omega_add_left, omega_smul_left, omega_skew m p0 u, hup0, neg_zero, mul_zero,
          add_zero, hv'u]
      rw [hvu]; simp [v', neg_smul, sub_eq_add_neg]
    have hstep_orth : ∀ {x y : V m},
        omega m p0 x = 0 → omega m q0 x = 0 →
        omega m p0 y = 0 → omega m q0 y = 0 →
        omega m x y ≠ 0 →
        ∃ g : Sp m, g.1 *ᵥ p0 = p0 ∧ g.1 *ᵥ x = y := by
      intro x y hpx hqx hpy hqy hxy
      have hp_yx : omega m p0 (y - x) = 0 := by rw [omega_sub_right, hpy, hpx, sub_self]
      rcases zmod3_eq_one_or_neg_one hxy with h1 | h1
      · refine ⟨transv m (y - x), ?_, ?_⟩
        · rw [transv_mulVec, hp_yx, zero_smul, add_zero]
        · rw [transv_mulVec, omega_sub_right, omega_self, sub_zero, h1, one_smul]; abel
      · refine ⟨(transv m (y - x))⁻¹, ?_, ?_⟩
        · rw [transv_inv_mulVec, hp_yx, zero_smul, sub_zero]
        · rw [transv_inv_mulVec, omega_sub_right, omega_self, sub_zero, h1, neg_one_smul, sub_neg_eq_add]; abel
    have h_v'_to_p1 : ∃ g2 : Sp m, g2.1 *ᵥ p0 = p0 ∧ g2.1 *ᵥ v' = p1 := by
      by_cases hvp : omega m v' p1 ≠ 0
      · exact hstep_orth hv'_p0 hv'_q0 hp0p1 hq0p1 hvp
      · push Not at hvp
        have ha : ∃ w0 : V m, omega m p0 w0 = 0 ∧ omega m q0 w0 = 0 ∧ omega m v' w0 ≠ 0 := by
          rcases hne_coord with ⟨(i | i), hvi, hne1, hne2⟩
          · have hi0 : i ≠ ⟨0, by omega⟩ := fun h => hne1 (congrArg Sum.inl h)
            refine ⟨qVec m i, ?_, ?_, ?_⟩
            · rw [omega_p_q]; simp [hi0.symm]
            · exact omega_q_q m _ _
            · have hom : omega m v' (qVec m i) = v' (Sum.inl i) := by
                rw [omega_eq_sum, Finset.sum_eq_single i]
                · simp [qVec]
                · intro j _ hj; simp [qVec, hj]
                · intro h; exact (h (Finset.mem_univ _)).elim
              rw [hom]; exact hvi
          · have hi0 : i ≠ ⟨0, by omega⟩ := fun h => hne2 (congrArg Sum.inr h)
            refine ⟨pVec m i, ?_, ?_, ?_⟩
            · exact omega_p_p m _ _
            · rw [omega_skew, omega_p_q]; simp [hi0]
            · have hom : omega m v' (pVec m i) = -v' (Sum.inr i) := by
                rw [omega_eq_sum, Finset.sum_eq_single i]
                · simp [pVec]
                · intro j _ hj; simp [pVec, hj]
                · intro h; exact (h (Finset.mem_univ _)).elim
              rw [hom]; exact neg_ne_zero.mpr hvi
        rcases ha with ⟨w0, hpw0, hqw0, hv'w0⟩
        let q1 := qVec m ⟨1, by omega⟩
        have hpq1 : omega m p0 q1 = 0 := by
          rw [omega_p_q]
          have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by
            intro h; exact (by decide : 0 ≠ 1) (congrArg Fin.val h)
          simp [h01]
        have hqq1 : omega m q0 q1 = 0 := omega_q_q m _ _
        have hp1q1 : omega m p1 q1 = 1 := by rw [omega_p_q]; simp
        have hz : ∃ z : V m, omega m p0 z = 0 ∧ omega m q0 z = 0 ∧ omega m v' z ≠ 0 ∧ omega m z p1 ≠ 0 := by
          by_cases h1 : omega m p1 w0 ≠ 0
          · exact ⟨w0, hpw0, hqw0, hv'w0, by rw [omega_skew]; exact neg_ne_zero.mpr h1⟩
          · by_cases h2 : omega m v' q1 ≠ 0
            · exact ⟨q1, hpq1, hqq1, h2, by rw [omega_skew, hp1q1]; decide⟩
            · push Not at h1 h2
              refine ⟨w0 + q1, ?_, ?_, ?_, ?_⟩
              · rw [omega_add_right, hpw0, hpq1, add_zero]
              · rw [omega_add_right, hqw0, hqq1, add_zero]
              · rw [omega_add_right, h2, add_zero]; exact hv'w0
              · rw [omega_skew, omega_add_right, h1, zero_add, hp1q1]; decide
        rcases hz with ⟨z, hpz, hqz, hvz, hzp⟩
        rcases hstep_orth hv'_p0 hv'_q0 hpz hqz hvz with ⟨ga, hgap, hgav⟩
        rcases hstep_orth hpz hqz hp0p1 hq0p1 hzp with ⟨gb, hgbp, hgbz⟩
        refine ⟨gb * ga, ?_, ?_⟩
        · rw [sp_mul_mulVec, hgap, hgbp]
        · rw [sp_mul_mulVec, hgav, hgbz]
    rcases h_v'_to_p1 with ⟨g2, hg2p, hg2v'⟩
    refine ⟨g2 * g1, ?_, ?_⟩
    · rw [sp_mul_mulVec, hg1_p0, hg2p]
    · rw [sp_mul_mulVec, hg1_v, hg2v']
  refine MulAction.IsPreprimitive.of_isTrivialBlock_base (projMk m p0 hp0) fun {B} hp0B hB => ?_
  by_cases hsub : B.Subsingleton
  · exact Or.inl hsub
  · right
    rw [Set.eq_univ_iff_forall]
    have hex : ∃ y ∈ B, y ≠ projMk m p0 hp0 := by
      by_contra h
      push Not at h
      apply hsub
      intro x hx y hy
      rw [h x hx, h y hy]
    rcases hex with ⟨y, hyB, hyne⟩
    refine Quotient.inductionOn y (fun v hvB hvne => ?_) hyB hyne
    have hvne' : v.1 ≠ p0 ∧ v.1 ≠ -p0 := by
      constructor <;> intro h <;> apply hvne <;>
        rw [show Quotient.mk _ v = projMk m v.1 v.2 from rfl, projMk_eq_iff]
      · exact Or.inl h
      · exact Or.inr h
    have block_move : ∀ (g : Sp m) (a b : ProjVec m),
        a ∈ B → b ∈ B → (QuotientGroup.mk g : PSp m) • a = a →
        (QuotientGroup.mk g : PSp m) • b ∈ B := by
      intro g a b haB hbB hga
      have hsame : (QuotientGroup.mk g : PSp m) • B = B := by
        by_contra hne
        have hdisj := hB (g₁ := QuotientGroup.mk g) (g₂ := 1) (by simpa [one_smul] using hne)
        exact Set.disjoint_left.mp hdisj ⟨a, haB, hga⟩ (by simpa [one_smul] using haB)
      rw [← hsame]
      exact ⟨b, hbB, rfl⟩
    by_cases hv_orth : omega m p0 v.1 ≠ 0
    · have hall_nonorth : ∀ (w : V m) (hw : w ≠ 0), omega m p0 w ≠ 0 → projMk m w hw ∈ B := by
        intro w hw hpw
        let cv : ZMod 3 := omega m p0 v.1
        let cw : ZMod 3 := omega m p0 w
        have hv1 : omega m p0 (cv • v.1) = 1 := by
          rw [omega_smul_right]; exact zmod3_sq_eq_one hv_orth
        have hw1 : omega m p0 (cw • w) = 1 := by
          rw [omega_smul_right]; exact zmod3_sq_eq_one hpw
        rcases Htr_stab_trans_paired m hv1 hw1 with ⟨g, _, hgp, hgv⟩
        have hcv_ne : cv • v.1 ≠ 0 := smul_ne_zero hv_orth v.2
        have hmv : projMk m (cv • v.1) hcv_ne ∈ B := by
          have : projMk m (cv • v.1) hcv_ne = projMk m v.1 v.2 := by
            rw [projMk_eq_iff]
            rcases zmod3_eq_one_or_neg_one hv_orth with h | h <;> simp [cv, h]
          rw [this]; exact hvB
        have hres := block_move g (projMk m p0 hp0) (projMk m (cv • v.1) hcv_ne) hp0B hmv
          (by rw [psp_smul_mk, projMk_eq_iff]; left; exact hgp)
        rw [psp_smul_mk] at hres
        have : projMk m (g.1 *ᵥ (cv • v.1)) (sp_mulVec_ne_zero g hcv_ne) = projMk m w hw := by
          rw [projMk_eq_iff, hgv]
          rcases zmod3_eq_one_or_neg_one hpw with h | h <;> simp [cw, h]
        rwa [this] at hres
      intro z
      refine Quotient.inductionOn z fun w => ?_
      rw [show Quotient.mk _ w = projMk m w.1 w.2 from rfl]
      by_cases hpw : omega m p0 w.1 ≠ 0
      · exact hall_nonorth w.1 w.2 hpw
      · push Not at hpw
        by_cases hwp0 : w.1 = p0 ∨ w.1 = -p0
        · have : projMk m w.1 w.2 = projMk m p0 hp0 := (projMk_eq_iff m _ _).mpr hwp0
          rw [this]; exact hp0B
        · rcases omega_nondeg m w.2 with ⟨b, hwb⟩
          have hu : ∃ u : V m, omega m p0 u ≠ 0 ∧ omega m w.1 u ≠ 0 := by
            by_cases hpb : omega m p0 b ≠ 0
            · exact ⟨b, hpb, hwb⟩
            · by_cases hwq : omega m w.1 q0 ≠ 0
              · exact ⟨q0, by rw [hp0q0]; decide, hwq⟩
              · push Not at hpb hwq
                refine ⟨q0 + b, ?_, ?_⟩
                · rw [omega_add_right, hp0q0, hpb, add_zero]; decide
                · rw [omega_add_right, hwq, zero_add]; exact hwb
          rcases hu with ⟨u, hpu, hwu⟩
          have hu_ne : u ≠ 0 := fun h => hpu (by rw [h, omega_zero_right])
          have huB : projMk m u hu_ne ∈ B := hall_nonorth u hu_ne hpu
          let cp : ZMod 3 := omega m u p0
          let cw : ZMod 3 := omega m u w.1
          have hcp : cp ≠ 0 := by rw [show cp = -omega m p0 u from omega_skew m u p0]; exact neg_ne_zero.mpr hpu
          have hcw : cw ≠ 0 := by rw [show cw = -omega m w.1 u from omega_skew m u w.1]; exact neg_ne_zero.mpr hwu
          have h1 : omega m u (cp • p0) = 1 := by rw [omega_smul_right]; exact zmod3_sq_eq_one hcp
          have h2 : omega m u (cw • w.1) = 1 := by rw [omega_smul_right]; exact zmod3_sq_eq_one hcw
          rcases Htr_stab_trans_paired m h1 h2 with ⟨g, _, hgu, hgp⟩
          have hcp_ne : cp • p0 ≠ 0 := smul_ne_zero hcp hp0
          have hmp : projMk m (cp • p0) hcp_ne ∈ B := by
            have : projMk m (cp • p0) hcp_ne = projMk m p0 hp0 := by
              rw [projMk_eq_iff]; rcases zmod3_eq_one_or_neg_one hcp with h | h <;> simp [h]
            rw [this]; exact hp0B
          have hres := block_move g (projMk m u hu_ne) (projMk m (cp • p0) hcp_ne) huB hmp
            (by rw [psp_smul_mk, projMk_eq_iff]; left; exact hgu)
          rw [psp_smul_mk] at hres
          have : projMk m (g.1 *ᵥ (cp • p0)) (sp_mulVec_ne_zero g hcp_ne) = projMk m w.1 w.2 := by
            rw [projMk_eq_iff, hgp]; rcases zmod3_eq_one_or_neg_one hcw with h | h <;> simp [h]
          rwa [this] at hres
    · push Not at hv_orth
      have hall_orth : ∀ (w : V m) (hw : w ≠ 0), omega m p0 w = 0 → projMk m w hw ∈ B := by
        intro w hw hpw
        by_cases hwp0 : w = p0 ∨ w = -p0
        · have : projMk m w hw = projMk m p0 hp0 := (projMk_eq_iff m _ _).mpr hwp0
          rw [this]; exact hp0B
        · push Not at hwp0
          rcases stab_trans_orth hv_orth v.2 hvne'.1 hvne'.2 hpw hw hwp0.1 hwp0.2 with ⟨g, hgp, hgv⟩
          have hres := block_move g (projMk m p0 hp0) (projMk m v.1 v.2) hp0B hvB
            (by rw [psp_smul_mk, projMk_eq_iff]; left; exact hgp)
          rw [psp_smul_mk] at hres
          have : projMk m (g.1 *ᵥ v.1) (sp_mulVec_ne_zero g v.2) = projMk m w hw := by
            rw [projMk_eq_iff]; left; exact hgv
          rwa [this] at hres
      intro z
      refine Quotient.inductionOn z fun w => ?_
      rw [show Quotient.mk _ w = projMk m w.1 w.2 from rfl]
      by_cases hpw : omega m p0 w.1 = 0
      · exact hall_orth w.1 w.2 hpw
      · let cw : ZMod 3 := omega m p0 w.1
        have hw1 : omega m p0 (cw • w.1) = 1 := by
          rw [omega_smul_right]; exact zmod3_sq_eq_one hpw
        rcases Htr_stab_trans_paired m hp0q0 hw1 with ⟨h, _, hhp, hhq⟩
        let u : V m := h.1 *ᵥ p1
        have hu_ne : u ≠ 0 := sp_mulVec_ne_zero h hp1
        have hpu : omega m p0 u = 0 := by
          have := sp_omega h p0 p1
          rw [hhp, hp0p1] at this; exact this
        have huB : projMk m u hu_ne ∈ B := hall_orth u hu_ne hpu
        let sw : Sp m := transv m p0 * transv m q0 * transv m p0
        have hsw_p1 : sw.1 *ᵥ p1 = p1 := by
          have ht1 : (transv m p0).1 *ᵥ p1 = p1 := by
            rw [transv_mulVec, omega_skew m p1 p0, hp0p1, neg_zero, zero_smul, add_zero]
          have ht2 : (transv m q0).1 *ᵥ p1 = p1 := by
            rw [transv_mulVec, omega_skew m p1 q0, hq0p1, neg_zero, zero_smul, add_zero]
          rw [show sw = transv m p0 * (transv m q0 * transv m p0) from mul_assoc _ _ _,
            sp_mul_mulVec, sp_mul_mulVec, ht1, ht2, ht1]
        have hsw_p0 : sw.1 *ᵥ p0 = q0 := by
          have ht1 : (transv m p0).1 *ᵥ p0 = p0 := by
            rw [transv_mulVec, omega_self, zero_smul, add_zero]
          have ht2 : (transv m q0).1 *ᵥ p0 = p0 + q0 := by
            rw [transv_mulVec, hp0q0, one_smul]
          have ht3 : (transv m p0).1 *ᵥ (p0 + q0) = q0 := by
            rw [transv_mulVec, omega_add_left, omega_self, zero_add, omega_skew, hp0q0, neg_one_smul]
            abel
          rw [show sw = transv m p0 * (transv m q0 * transv m p0) from mul_assoc _ _ _,
            sp_mul_mulVec, sp_mul_mulVec, ht1, ht2, ht3]
        let g : Sp m := h * sw * h⁻¹
        have hgu : g.1 *ᵥ u = u := by
          rw [show g = h * (sw * h⁻¹) from mul_assoc _ _ _, sp_mul_mulVec, sp_mul_mulVec,
            sp_inv_mul_mulVec, hsw_p1]
        have hgp0 : g.1 *ᵥ p0 = cw • w.1 := by
          have hinv_p0 : h⁻¹.1 *ᵥ p0 = p0 := by
            have := congrArg (h⁻¹.1 *ᵥ ·) hhp
            rw [sp_inv_mul_mulVec] at this; exact this.symm
          rw [show g = h * (sw * h⁻¹) from mul_assoc _ _ _, sp_mul_mulVec, sp_mul_mulVec,
            hinv_p0, hsw_p0, hhq]
        have hres := block_move g (projMk m u hu_ne) (projMk m p0 hp0) huB hp0B
          (by rw [psp_smul_mk, projMk_eq_iff]; left; exact hgu)
        rw [psp_smul_mk] at hres
        have : projMk m (g.1 *ᵥ p0) (sp_mulVec_ne_zero g hp0) = projMk m w.1 w.2 := by
          rw [projMk_eq_iff, hgp0]
          rcases zmod3_eq_one_or_neg_one hpw with hc | hc <;> simp [cw, hc]
        rwa [this] at hres

/-- Iwasawa structure on `PSp m` acting on `ProjVec m`. -/
def pspIwasawa (m : ℕ) : MulAction.IwasawaStructure (PSp m) (ProjVec m) where
  T := Quotient.lift (fun v => Subgroup.zpowers (QuotientGroup.mk (transv m v.1) : PSp m)) <| by
    intro u v huv
    rcases huv with h | h
    · rw [h]
    · rw [h, transv_neg]
  is_comm x := by
    refine Quotient.inductionOn x fun v => ?_
    change IsMulCommutative ↥(Subgroup.zpowers (QuotientGroup.mk (transv m v.1) : PSp m))
    refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
    rcases Subgroup.mem_zpowers_iff.mp a.2 with ⟨k, hk⟩
    rcases Subgroup.mem_zpowers_iff.mp b.2 with ⟨l, hl⟩
    change a.1 * b.1 = b.1 * a.1
    rw [← hk, ← hl, ← _root_.zpow_add, ← _root_.zpow_add, add_comm]
  is_conj g x := by
    induction g using QuotientGroup.induction_on with | H A =>
    refine Quotient.inductionOn x fun v => ?_
    rw [show Quotient.mk _ v = projMk m v.1 v.2 from rfl, psp_smul_mk]
    change Subgroup.zpowers (QuotientGroup.mk (transv m (A.1 *ᵥ v.1)) : PSp m) =
      MulAut.conj (QuotientGroup.mk A) • Subgroup.zpowers (QuotientGroup.mk (transv m v.1) : PSp m)
    have hq : (QuotientGroup.mk A : PSp m) * QuotientGroup.mk (transv m v.1) * (QuotientGroup.mk A)⁻¹ =
        QuotientGroup.mk (transv m (A.1 *ᵥ v.1)) := by
      rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, transv_conj]
    ext z
    simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_zpowers_iff,
      MulAut.smul_def, MulAut.conj_apply]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨k, ?_⟩
      rw [← map_inv, MulAut.conj_apply, inv_inv, ← hq, conj_zpow]
      group
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [← map_inv, MulAut.conj_apply, inv_inv] at hk
      have hk' : (QuotientGroup.mk A : PSp m)⁻¹ * z * QuotientGroup.mk A =
          (QuotientGroup.mk (transv m v.1) : PSp m) ^ k := hk.symm
      rw [← hq, conj_zpow, ← hk']
      group
  is_generator := by
    rw [eq_top_iff]
    intro g hg
    clear hg
    induction g using QuotientGroup.induction_on with | H A =>
    have hA : A ∈ Htr m := by rw [Htr_eq_top m]; trivial
    induction hA using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨v, rfl⟩
      by_cases hv : v = 0
      · rw [hv, transv_zero, QuotientGroup.mk_one]; exact one_mem _
      · refine le_iSup (fun y : ProjVec m =>
          Quotient.lift (fun u : {v : V m // v ≠ 0} =>
            Subgroup.zpowers (QuotientGroup.mk (transv m u.1) : PSp m)) _ y) (projMk m v hv) ?_
        exact Subgroup.mem_zpowers _
    | one => rw [QuotientGroup.mk_one]; exact one_mem _
    | mul x y _ _ hx hy => rw [QuotientGroup.mk_mul]; exact mul_mem hx hy
    | inv x _ hx => rw [QuotientGroup.mk_inv]; exact inv_mem hx

/-- `PSp m` is a simple group for all `m ≥ 2`. -/
theorem isSimpleGroup_PSp (m : ℕ) (hm : 2 ≤ m) : IsSimpleGroup (PSp m) := by
  have : Nontrivial (PSp m) := by
    refine ⟨⟨QuotientGroup.mk (transv m (pVec m ⟨0, by omega⟩)), 1, ?_⟩⟩
    intro h
    rw [QuotientGroup.eq_one_iff] at h
    rcases center_eq_one_or_negOne m _ h with h1 | h1
    · have := congrArg (fun A : Sp m => (A.1 *ᵥ qVec m ⟨0, by omega⟩) (Sum.inl ⟨0, by omega⟩)) h1
      rw [transv_mulVec, sp_one_mulVec, omega_skew, omega_p_q] at this
      simp [pVec, qVec] at this
    · have := congrArg (fun A : Sp m => (A.1 *ᵥ qVec m ⟨0, by omega⟩) (Sum.inl ⟨0, by omega⟩)) h1
      rw [transv_mulVec, negOne_mulVec, omega_skew, omega_p_q] at this
      simp [pVec, qVec] at this
  have : MulAction.IsPreprimitive (PSp m) (ProjVec m) := psp_isPreprimitive m hm
  have : MulAction.IsQuasiPreprimitive (PSp m) (ProjVec m) := inferInstance
  have : FaithfulSMul (PSp m) (ProjVec m) := psp_faithful m
  exact (pspIwasawa m).isSimpleGroup (commutator_PSp_eq_top m hm) inferInstance



lemma isSimpleGroup_C2 : IsSimpleGroup (Multiplicative (ZMod 2)) :=
  isSimpleGroup_of_prime_card (p := 2) (by simp [Nat.card_eq_fintype_card])

lemma isSimpleGroup_C3 : IsSimpleGroup (Multiplicative (ZMod 3)) :=
  isSimpleGroup_of_prime_card (p := 3) (by simp [Nat.card_eq_fintype_card])

lemma hasCompositionFactors_of_subsingleton {G : Type*} [Group G] [Subsingleton G] :
    HasCompositionFactors G [] := by
  refine ⟨fun _ => ⊥, rfl, ?_, fun i => Fin.elim0 i⟩
  rw [eq_top_iff]
  intro x _
  rw [Subsingleton.elim x 1]
  exact one_mem _

lemma hasCompositionFactors_simple {G : Type*} [Group G] (f : SimpleFactor)
    (hf : IsSimpleGroup f.toGroup) (e : G ≃* f.toGroup) :
    HasCompositionFactors G [f] := by
  refine ⟨fun i => if i.1 = 0 then ⊥ else ⊤, rfl, by simp [Fin.last], fun i => ?_⟩
  have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.2)
  subst hi
  have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin [f].length).castSucc.1 = 0 := rfl
  have h1 : (⟨0, Nat.zero_lt_one⟩ : Fin [f].length).succ.1 = 1 := rfl
  simp only [h0, h1, ↓reduceIte, one_ne_zero]
  refine ⟨bot_le, inferInstance, ?_, ?_⟩
  · have hq : ((⊤ : Subgroup G) ⧸ (⊥ : Subgroup G).subgroupOf ⊤) ≃* f.toGroup := by
      let φ : (⊤ : Subgroup G) →* f.toGroup := e.toMonoidHom.comp (⊤ : Subgroup G).subtype
      have hsurj : Function.Surjective φ := fun y => ⟨⟨e.symm y, trivial⟩, e.apply_symm_apply y⟩
      have hker : φ.ker = (⊥ : Subgroup G).subgroupOf ⊤ := by
        ext x
        simp [φ, MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
      exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
    exact hq.isSimpleGroup
  · refine ⟨?_⟩
    let φ : (⊤ : Subgroup G) →* f.toGroup := e.toMonoidHom.comp (⊤ : Subgroup G).subtype
    have hsurj : Function.Surjective φ := fun y => ⟨⟨e.symm y, trivial⟩, e.apply_symm_apply y⟩
    have hker : φ.ker = (⊥ : Subgroup G).subgroupOf ⊤ := by
      ext x
      simp [φ, MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)

/-- Transport `HasCompositionFactors` along a group isomorphism `e : G ≃* H`. -/
lemma hasCompositionFactors_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {fs : List SimpleFactor} (h : HasCompositionFactors H fs) :
    HasCompositionFactors G fs := by
  rcases h with ⟨K, h0, hlast, hstep⟩
  refine ⟨fun i => (K i).comap e.toMonoidHom, ?_, ?_, fun i => ?_⟩
  · dsimp only; rw [h0]
    ext x
    simp [Subgroup.mem_comap]
  · dsimp only; rw [hlast]
    ext x
    simp [Subgroup.mem_comap]
  · dsimp only
    rcases hstep i with ⟨hle, hnorm, hsimp, ⟨heq⟩⟩
    refine ⟨Subgroup.comap_mono hle, ?_⟩
    let φ : (K i.succ).comap e.toMonoidHom →*
        (K i.succ ⧸ (K i.castSucc).subgroupOf (K i.succ)) :=
      (QuotientGroup.mk' ((K i.castSucc).subgroupOf (K i.succ))).comp
        { toFun := fun x => ⟨e x.1, x.2⟩
          map_one' := Subtype.ext (map_one e)
          map_mul' := fun x y => Subtype.ext (map_mul e x.1 y.1) }
    have hsurj : Function.Surjective φ := by
      intro q
      induction q using QuotientGroup.induction_on with | H y =>
      refine ⟨⟨e.symm y.1, by simp [Subgroup.mem_comap, y.2]⟩, ?_⟩
      change QuotientGroup.mk ⟨e (e.symm y.1), _⟩ = QuotientGroup.mk y
      congr 1
      exact Subtype.ext (e.apply_symm_apply y.1)
    have hker : φ.ker = ((K i.castSucc).comap e.toMonoidHom).subgroupOf ((K i.succ).comap e.toMonoidHom) := by
      ext x
      simp only [φ, MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Subgroup.mem_comap]
      rfl
    have hnorm' : (((K i.castSucc).comap e.toMonoidHom).subgroupOf ((K i.succ).comap e.toMonoidHom)).Normal := by
      rw [← hker]; exact MonoidHom.normal_ker φ
    have iso : ((K i.succ).comap e.toMonoidHom ⧸
        ((K i.castSucc).comap e.toMonoidHom).subgroupOf ((K i.succ).comap e.toMonoidHom)) ≃*
        (fs[i]).toGroup :=
      (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        ((QuotientGroup.quotientKerEquivOfSurjective φ hsurj).trans heq)
    have : IsSimpleGroup (fs[i]).toGroup := heq.symm.isSimpleGroup
    exact ⟨hnorm', iso.isSimpleGroup, ⟨iso⟩⟩

/-- Composition series of an extension `1 → N → G → Q → 1` concatenates factors `fs1 ++ fs2`. -/
lemma hasCompositionFactors_of_exact {G Q : Type*} [Group G] [Group Q]
    (π : G →* Q) (hπ : Function.Surjective π)
    {fs1 fs2 : List SimpleFactor}
    (h1 : HasCompositionFactors π.ker fs1)
    (h2 : HasCompositionFactors Q fs2) :
    HasCompositionFactors G (fs1 ++ fs2) := by
  rcases h1 with ⟨A, hA0, hAlast, hAstep⟩
  rcases h2 with ⟨B, hB0, hBlast, hBstep⟩
  let C : Fin ((fs1 ++ fs2).length + 1) → Subgroup G := fun k =>
    if hk : k.1 ≤ fs1.length then
      (A ⟨k.1, by omega⟩).map π.ker.subtype
    else
      (B ⟨k.1 - fs1.length, by have hk2 := k.2; simp only [List.length_append] at hk2; omega⟩).comap π
  have hC_mid : C ⟨fs1.length, by simp⟩ = π.ker := by
    simp only [C, le_refl, ↓reduceDIte]
    have : (⟨fs1.length, Nat.lt_succ_self fs1.length⟩ : Fin (fs1.length + 1)) = Fin.last fs1.length :=
      Fin.ext rfl
    rw [this, hAlast]
    ext x
    simp [Subgroup.mem_map]
  have hC_mid_eq : (B 0).comap π = π.ker := by
    rw [hB0]; ext x; simp [Subgroup.mem_comap, MonoidHom.mem_ker]
  refine ⟨C, ?_, ?_, fun i => ?_⟩
  · simp only [C, Fin.val_zero, Nat.zero_le, ↓reduceDIte]
    have : (⟨0, Nat.zero_lt_succ fs1.length⟩ : Fin (fs1.length + 1)) = 0 := rfl
    rw [this, hA0]
    ext x; simp [Subgroup.mem_map]
  · simp only [C, Fin.val_last, List.length_append]
    by_cases h2z : fs2.length = 0
    · have hle : fs1.length + fs2.length ≤ fs1.length := by omega
      simp only [hle, ↓reduceDIte]
      have hB_triv : (⊥ : Subgroup Q) = ⊤ := by
        rw [← hB0, ← hBlast]
        congr 1; exact Fin.ext (by simp [h2z])
      have hker_top : π.ker = ⊤ := by
        ext x; simp only [MonoidHom.mem_ker, Subgroup.mem_top, iff_true]
        have : π x ∈ (⊥ : Subgroup Q) := by rw [hB_triv]; trivial
        exact Subgroup.mem_bot.mp this
      have hlastA : (⟨fs1.length + fs2.length, by omega⟩ : Fin (fs1.length + 1)) = Fin.last fs1.length :=
        Fin.ext (by simp [h2z])
      rw [hlastA, hAlast]
      ext x; simp [Subgroup.mem_map, hker_top]
    · have hgt : ¬ fs1.length + fs2.length ≤ fs1.length := by omega
      simp only [hgt, ↓reduceDIte]
      have hlastB : (⟨fs1.length + fs2.length - fs1.length, by omega⟩ : Fin (fs2.length + 1)) =
          Fin.last fs2.length := Fin.ext (by simp)
      rw [hlastB, hBlast]
      ext x; simp [Subgroup.mem_comap]
  · by_cases hi : i.1 < fs1.length
    · let i1 : Fin fs1.length := ⟨i.1, hi⟩
      have hc1 : C i.castSucc = (A i1.castSucc).map π.ker.subtype := by
        simp only [C, Fin.val_castSucc, le_of_lt hi, ↓reduceDIte]; rfl
      have hc2 : C i.succ = (A i1.succ).map π.ker.subtype := by
        simp only [C, Fin.val_succ, show i.1 + 1 ≤ fs1.length by omega, ↓reduceDIte]; rfl
      rcases hAstep i1 with ⟨hle, hnorm, hsimp, ⟨heq⟩⟩
      rw [hc1, hc2]
      refine ⟨Subgroup.map_mono hle, ?_⟩
      let φ : (A i1.succ).map π.ker.subtype →*
          (A i1.succ ⧸ (A i1.castSucc).subgroupOf (A i1.succ)) :=
        (QuotientGroup.mk' ((A i1.castSucc).subgroupOf (A i1.succ))).comp
          { toFun := fun x =>
              ⟨⟨x.1, by rcases x.2 with ⟨y, _, hy⟩; rw [← hy]; exact y.2⟩,
               by
                rcases x.2 with ⟨y, hyA, hy⟩
                have hsub : (⟨x.1, by rw [← hy]; exact y.2⟩ : π.ker) = y := Subtype.ext hy.symm
                rwa [hsub]⟩
            map_one' := Subtype.ext (Subtype.ext rfl)
            map_mul' := fun x y => Subtype.ext (Subtype.ext rfl) }
      have hsurj : Function.Surjective φ := by
        intro q
        induction q using QuotientGroup.induction_on with | H y =>
        refine ⟨⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩, rfl⟩
      have hker : φ.ker = ((A i1.castSucc).map π.ker.subtype).subgroupOf
          ((A i1.succ).map π.ker.subtype) := by
        ext x
        simp only [φ, MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk,
          QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Subgroup.mem_map]
        constructor
        · intro hx
          exact ⟨⟨x.1, by rcases x.2 with ⟨y, _, hy⟩; rw [← hy]; exact y.2⟩, hx, rfl⟩
        · rintro ⟨y, hy, hyx⟩
          have hmem : x.1 ∈ π.ker := by rw [← hyx]; exact y.2
          have : (⟨x.1, hmem⟩ : π.ker) = y := Subtype.ext hyx.symm
          rwa [this]
      have hnorm' : (((A i1.castSucc).map π.ker.subtype).subgroupOf
          ((A i1.succ).map π.ker.subtype)).Normal := by
        rw [← hker]; exact MonoidHom.normal_ker φ
      have hf_eq : (fs1 ++ fs2)[i] = fs1[i1] := List.getElem_append_left hi
      have iso : ((A i1.succ).map π.ker.subtype ⧸
          ((A i1.castSucc).map π.ker.subtype).subgroupOf ((A i1.succ).map π.ker.subtype)) ≃*
          (fs1[i1]).toGroup :=
        (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
          ((QuotientGroup.quotientKerEquivOfSurjective φ hsurj).trans heq)
      have : IsSimpleGroup (fs1[i1]).toGroup := heq.symm.isSimpleGroup
      have hsimp' : IsSimpleGroup ((A i1.succ).map π.ker.subtype ⧸
          ((A i1.castSucc).map π.ker.subtype).subgroupOf ((A i1.succ).map π.ker.subtype)) :=
        iso.isSimpleGroup
      refine ⟨hnorm', hsimp', ?_⟩
      rw [hf_eq]
      exact ⟨iso⟩
    · let i2 : Fin fs2.length := ⟨i.1 - fs1.length, by
        have := i.2; simp only [List.length_append] at this; omega⟩
      have hc1 : C i.castSucc = (B i2.castSucc).comap π := by
        by_cases heq_len : i.1 = fs1.length
        · have hi2 : i2.castSucc = 0 := Fin.ext (by simp [i2, heq_len])
          rw [hi2, hC_mid_eq]
          have : i.castSucc = ⟨fs1.length, by simp⟩ := Fin.ext (by simp [heq_len])
          rw [this, hC_mid]
        · have hgt : ¬ i.1 ≤ fs1.length := by omega
          simp only [C, Fin.val_castSucc, hgt, ↓reduceDIte]
          rfl
      have hc2 : C i.succ = (B i2.succ).comap π := by
        have hgt : ¬ i.1 + 1 ≤ fs1.length := by omega
        simp only [C, Fin.val_succ, hgt, ↓reduceDIte]
        exact congrArg (fun idx => Subgroup.comap π (B idx)) (Fin.ext (by dsimp [i2]; omega))
      rcases hBstep i2 with ⟨hle, hnorm, hsimp, ⟨heq⟩⟩
      rw [hc1, hc2]
      refine ⟨Subgroup.comap_mono hle, ?_⟩
      let φ : (B i2.succ).comap π →* (B i2.succ ⧸ (B i2.castSucc).subgroupOf (B i2.succ)) :=
        (QuotientGroup.mk' ((B i2.castSucc).subgroupOf (B i2.succ))).comp
          { toFun := fun x => ⟨π x.1, x.2⟩
            map_one' := Subtype.ext (map_one π)
            map_mul' := fun x y => Subtype.ext (map_mul π x.1 y.1) }
      have hsurj : Function.Surjective φ := by
        intro q
        induction q using QuotientGroup.induction_on with | H y =>
        rcases hπ y.1 with ⟨x, hx⟩
        refine ⟨⟨x, by simpa [Subgroup.mem_comap, hx] using y.2⟩, ?_⟩
        change QuotientGroup.mk ⟨π x, _⟩ = QuotientGroup.mk y
        congr 1
        exact Subtype.ext hx
      have hker : φ.ker = ((B i2.castSucc).comap π).subgroupOf ((B i2.succ).comap π) := by
        ext x
        simp only [φ, MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk,
          QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Subgroup.mem_comap]
      have hnorm' : (((B i2.castSucc).comap π).subgroupOf ((B i2.succ).comap π)).Normal := by
        rw [← hker]; exact MonoidHom.normal_ker φ
      have hf_eq : (fs1 ++ fs2)[i] = fs2[i2] := List.getElem_append_right (by omega)
      have iso : ((B i2.succ).comap π ⧸
          ((B i2.castSucc).comap π).subgroupOf ((B i2.succ).comap π)) ≃*
          (fs2[i2]).toGroup :=
        (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
          ((QuotientGroup.quotientKerEquivOfSurjective φ hsurj).trans heq)
      have : IsSimpleGroup (fs2[i2]).toGroup := heq.symm.isSimpleGroup
      have hsimp' : IsSimpleGroup ((B i2.succ).comap π ⧸
          ((B i2.castSucc).comap π).subgroupOf ((B i2.succ).comap π)) :=
        iso.isSimpleGroup
      refine ⟨hnorm', hsimp', ?_⟩
      rw [hf_eq]
      exact ⟨iso⟩

/-- `(Fin k → Multiplicative (ZMod 3))` has `k` copies of `C3` as composition factors. -/
lemma hasCompositionFactors_fin_C3 : ∀ k : ℕ,
    HasCompositionFactors (Fin k → Multiplicative (ZMod 3)) (List.replicate k .C3)
  | 0 => hasCompositionFactors_of_subsingleton
  | k + 1 => by
    let π : (Fin (k + 1) → Multiplicative (ZMod 3)) →* (Fin k → Multiplicative (ZMod 3)) :=
      { toFun := fun f i => f i.castSucc
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hπ : Function.Surjective π := by
      intro g
      refine ⟨Fin.snoc g 1, ?_⟩
      ext i
      simp [π]
    have hker : π.ker ≃* Multiplicative (ZMod 3) :=
      { toFun := fun f => f.1 (Fin.last k)
        invFun := fun c => ⟨fun i => if h : i.1 < k then 1 else c, by
          ext j; simp [π]⟩
        left_inv := fun f => by
          apply Subtype.ext
          ext i
          by_cases hi : i.1 < k
          · simp only [hi, ↓reduceDIte]
            have hf := congrFun (MonoidHom.mem_ker.mp f.2) ⟨i.1, hi⟩
            change 1 = f.1 i
            have hi' : (⟨i.1, hi⟩ : Fin k).castSucc = i := Fin.ext rfl
            rw [← hi']
            exact hf.symm
          · have hlast : i = Fin.last k := Fin.ext (by simp [Fin.val_last]; omega)
            dsimp only; rw [dif_neg hi, hlast]
        right_inv := fun c => by simp
        map_mul' := fun _ _ => rfl }
    have h1 : HasCompositionFactors π.ker [SimpleFactor.C3] :=
      hasCompositionFactors_simple .C3 isSimpleGroup_C3 hker
    have h2 := hasCompositionFactors_fin_C3 k
    have hrep : [SimpleFactor.C3] ++ List.replicate k SimpleFactor.C3 =
        List.replicate (k + 1) SimpleFactor.C3 := rfl
    rw [← hrep]
    exact hasCompositionFactors_of_exact π hπ h1 h2



-- ============================================================================
-- PART 4: braidOddSubgroup = Sp m, SL2(F3) composition series,
--         braidEvenSubgroup = evenStab, evenStab composition series
-- ============================================================================

def braidOddVec (m : ℕ) (i : Fin (2 * m)) : V m :=
  if h : i.1 % 2 = 0 then
    if h0 : i.1 / 2 = 0 then pVec m ⟨0, by omega⟩
    else pVec m ⟨i.1 / 2, by omega⟩ - pVec m ⟨i.1 / 2 - 1, by omega⟩
  else qVec m ⟨i.1 / 2, by omega⟩

def braidOddSubgroup (m : ℕ) : Subgroup (Sp m) :=
  Subgroup.closure (Set.range (fun i : Fin (2 * m) => transv m (braidOddVec m i)))

lemma transv_braidOddVec_mem (m : ℕ) (i : Fin (2 * m)) :
    transv m (braidOddVec m i) ∈ braidOddSubgroup m :=
  Subgroup.subset_closure ⟨i, rfl⟩

lemma transv_p0_mem_braidOdd (m : ℕ) (hm : 0 < m) :
    transv m (pVec m ⟨0, hm⟩) ∈ braidOddSubgroup m := by
  have h := transv_braidOddVec_mem m ⟨0, by omega⟩
  have heq : braidOddVec m ⟨0, by omega⟩ = pVec m ⟨0, hm⟩ := by
    unfold braidOddVec; simp
  rwa [heq] at h

lemma transv_q_mem_braidOdd (m : ℕ) (k : Fin m) :
    transv m (qVec m k) ∈ braidOddSubgroup m := by
  have h := transv_braidOddVec_mem m ⟨2 * k.1 + 1, by omega⟩
  have hodd : ¬ (2 * k.1 + 1) % 2 = 0 := by omega
  have hdiv : (2 * k.1 + 1) / 2 = k.1 := by omega
  have heq : braidOddVec m ⟨2 * k.1 + 1, by omega⟩ = qVec m k := by
    unfold braidOddVec
    simp only [hodd, ↓reduceDIte]
    exact congrArg (qVec m) (Fin.ext hdiv)
  rwa [heq] at h

lemma transv_pdiff_mem_braidOdd (m : ℕ) (k : Fin m) (hk : 0 < k.1) :
    transv m (pVec m k - pVec m ⟨k.1 - 1, by omega⟩) ∈ braidOddSubgroup m := by
  have h := transv_braidOddVec_mem m ⟨2 * k.1, by omega⟩
  have hev : (2 * k.1) % 2 = 0 := by omega
  have hdiv : (2 * k.1) / 2 = k.1 := by omega
  have hne : (2 * k.1) / 2 ≠ 0 := by omega
  have heq : braidOddVec m ⟨2 * k.1, by omega⟩ = pVec m k - pVec m ⟨k.1 - 1, by omega⟩ := by
    unfold braidOddVec
    simp only [hev, hne, ↓reduceDIte]
    congr 1
    · exact congrArg (pVec m) (Fin.ext hdiv)
    · exact congrArg (pVec m) (Fin.ext (by dsimp; omega))
  rwa [heq] at h

lemma liftV_braidOddVec (m : ℕ) (i : Fin (2 * m)) :
    liftV m (braidOddVec m i) = braidOddVec (m + 1) ⟨i.1, by omega⟩ := by
  ext (j | j)
  · unfold liftV braidOddVec
    by_cases hev : i.1 % 2 = 0
    · simp only [hev, ↓reduceDIte]
      by_cases h0 : i.1 / 2 = 0
      · simp only [h0, ↓reduceDIte, pVec, Pi.single_apply]
        by_cases hj : j.1 < m
        · simp only [hj, ↓reduceDIte]
          by_cases hj0 : j.1 = 0
          · have h1 : (Sum.inl (⟨j.1, hj⟩ : Fin m) : Fin m ⊕ Fin m) = Sum.inl ⟨0, by omega⟩ := congrArg Sum.inl (Fin.ext hj0)
            have h2 : (Sum.inl j : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inl ⟨0, by omega⟩ := congrArg Sum.inl (Fin.ext hj0)
            rw [if_pos h1, if_pos h2]
          · have h1 : (Sum.inl (⟨j.1, hj⟩ : Fin m) : Fin m ⊕ Fin m) ≠ Sum.inl ⟨0, by omega⟩ := fun h => hj0 (congrArg Fin.val (Sum.inl.inj h))
            have h2 : (Sum.inl j : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inl ⟨0, by omega⟩ := fun h => hj0 (congrArg Fin.val (Sum.inl.inj h))
            rw [if_neg h1, if_neg h2]
        · simp only [hj, ↓reduceDIte]
          have h2 : (Sum.inl j : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inl ⟨0, by omega⟩ := fun h => by
            have := congrArg Fin.val (Sum.inl.inj h); dsimp only at this; omega
          rw [if_neg h2]
      · simp only [h0, ↓reduceDIte, Pi.sub_apply, pVec, Pi.single_apply]
        by_cases hj : j.1 < m
        · simp only [hj, ↓reduceDIte]
          congr 1
          · by_cases hje : j.1 = i.1 / 2
            · have h1 : (Sum.inl (⟨j.1, hj⟩ : Fin m) : Fin m ⊕ Fin m) = Sum.inl ⟨i.1 / 2, by omega⟩ := congrArg Sum.inl (Fin.ext hje)
              have h2 : (Sum.inl j : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inl ⟨i.1 / 2, by omega⟩ := congrArg Sum.inl (Fin.ext hje)
              simp [h1, h2]
            · have h1 : (Sum.inl (⟨j.1, hj⟩ : Fin m) : Fin m ⊕ Fin m) ≠ Sum.inl ⟨i.1 / 2, by omega⟩ := fun h => hje (congrArg Fin.val (Sum.inl.inj h))
              have h2 : (Sum.inl j : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inl ⟨i.1 / 2, by omega⟩ := fun h => hje (congrArg Fin.val (Sum.inl.inj h))
              simp [h1, h2]
          · by_cases hje : j.1 = i.1 / 2 - 1
            · have h1 : (Sum.inl (⟨j.1, hj⟩ : Fin m) : Fin m ⊕ Fin m) = Sum.inl ⟨i.1 / 2 - 1, by omega⟩ := congrArg Sum.inl (Fin.ext hje)
              have h2 : (Sum.inl j : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inl ⟨i.1 / 2 - 1, by omega⟩ := congrArg Sum.inl (Fin.ext hje)
              simp [h1, h2]
            · have h1 : (Sum.inl (⟨j.1, hj⟩ : Fin m) : Fin m ⊕ Fin m) ≠ Sum.inl ⟨i.1 / 2 - 1, by omega⟩ := fun h => hje (congrArg Fin.val (Sum.inl.inj h))
              have h2 : (Sum.inl j : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inl ⟨i.1 / 2 - 1, by omega⟩ := fun h => hje (congrArg Fin.val (Sum.inl.inj h))
              simp [h1, h2]
        · simp only [hj, ↓reduceDIte]
          have h1 : (Sum.inl j : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inl ⟨i.1 / 2, by omega⟩ := fun h => by
            have := congrArg Fin.val (Sum.inl.inj h); dsimp only at this; omega
          have h2 : (Sum.inl j : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inl ⟨i.1 / 2 - 1, by omega⟩ := fun h => by
            have := congrArg Fin.val (Sum.inl.inj h); dsimp only at this; omega
          simp [h1, h2]
    · simp only [hev, ↓reduceDIte]
      by_cases hj : j.1 < m <;> simp [hj, qVec]
  · unfold liftV braidOddVec
    by_cases hev : i.1 % 2 = 0
    · simp only [hev, ↓reduceDIte]
      by_cases h0 : i.1 / 2 = 0 <;> (by_cases hj : j.1 < m <;> simp [h0, hj, pVec])
    · simp only [hev, ↓reduceDIte, qVec, Pi.single_apply]
      by_cases hj : j.1 < m
      · simp only [hj, ↓reduceDIte]
        by_cases hje : j.1 = i.1 / 2
        · have h1 : (Sum.inr (⟨j.1, hj⟩ : Fin m) : Fin m ⊕ Fin m) = Sum.inr ⟨i.1 / 2, by omega⟩ := congrArg Sum.inr (Fin.ext hje)
          have h2 : (Sum.inr j : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inr ⟨i.1 / 2, by omega⟩ := congrArg Sum.inr (Fin.ext hje)
          simp [h1, h2]
        · have h1 : (Sum.inr (⟨j.1, hj⟩ : Fin m) : Fin m ⊕ Fin m) ≠ Sum.inr ⟨i.1 / 2, by omega⟩ := fun h => hje (congrArg Fin.val (Sum.inr.inj h))
          have h2 : (Sum.inr j : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inr ⟨i.1 / 2, by omega⟩ := fun h => hje (congrArg Fin.val (Sum.inr.inj h))
          simp [h1, h2]
      · simp only [hj, ↓reduceDIte]
        have h2 : (Sum.inr j : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inr ⟨i.1 / 2, by omega⟩ := fun h => by
          have := congrArg Fin.val (Sum.inr.inj h); dsimp only at this; omega
        simp [h2]

lemma projV_liftV_add_pm (m : ℕ) (u : V m) (α β : ZMod 3) :
    projV m (liftV m u + α • pVec (m + 1) (Fin.last m) + β • qVec (m + 1) (Fin.last m)) = u := by
  ext (i | i)
  · simp only [projV, Pi.add_apply, Pi.smul_apply, smul_eq_mul, liftV, Fin.val_castSucc, Fin.is_lt,
      ↓reduceDIte, pVec, qVec, Pi.single_apply, reduceCtorEq, ↓reduceIte, mul_zero, add_zero]
    have hne : (Sum.inl i.castSucc : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inl (Fin.last m) := fun h =>
      (Fin.castSucc_lt_last i).ne (Sum.inl.inj h)
    simp [hne]
  · simp only [projV, Pi.add_apply, Pi.smul_apply, smul_eq_mul, liftV, Fin.val_castSucc, Fin.is_lt,
      ↓reduceDIte, pVec, qVec, Pi.single_apply, reduceCtorEq, ↓reduceIte, mul_zero, add_zero]
    have hne : (Sum.inr i.castSucc : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inr (Fin.last m) := fun h =>
      (Fin.castSucc_lt_last i).ne (Sum.inr.inj h)
    simp [hne]

lemma liftSp_mulVec_liftV_add_pm (m : ℕ) (A : Sp m) (u : V m) (α β : ZMod 3) :
    (liftSp m A).1 *ᵥ (liftV m u + α • pVec (m + 1) (Fin.last m) + β • qVec (m + 1) (Fin.last m)) =
    liftV m (A.1 *ᵥ u) + α • pVec (m + 1) (Fin.last m) + β • qVec (m + 1) (Fin.last m) := by
  have hp := projV_liftV_add_pm m u α β
  ext (j | j)
  · change (liftSpMat m A.1 *ᵥ _) (Sum.inl j) = _
    rw [liftSpMat_mulVec_inl, hp]
    by_cases hj : j.1 < m
    · have hne : (Sum.inl j : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inl (Fin.last m) := fun h => by
        have := congrArg Fin.val (Sum.inl.inj h); simp [Fin.val_last] at this; omega
      simp [hj, liftV, pVec, qVec, hne]
    · simp [hj, liftV]
  · change (liftSpMat m A.1 *ᵥ _) (Sum.inr j) = _
    rw [liftSpMat_mulVec_inr, hp]
    by_cases hj : j.1 < m
    · have hne : (Sum.inr j : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inr (Fin.last m) := fun h => by
        have := congrArg Fin.val (Sum.inr.inj h); simp [Fin.val_last] at this; omega
      simp [hj, liftV, pVec, qVec, hne]
    · simp [hj, liftV]

lemma liftSp_braidOdd_le (m : ℕ) :
    Subgroup.map (liftSp m) (braidOddSubgroup m) ≤ braidOddSubgroup (m + 1) := by
  rw [Subgroup.map_le_iff_le_comap]
  unfold braidOddSubgroup
  rw [Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  change liftSp m (transv m (braidOddVec m i)) ∈ braidOddSubgroup (m + 1)
  rw [liftSp_transv, liftV_braidOddVec]
  exact transv_braidOddVec_mem (m + 1) ⟨i.1, by omega⟩

/-- The `2m` braid transvections generate all of `Sp m`. -/
theorem braidOddSubgroup_eq_top : ∀ m : ℕ, braidOddSubgroup m = ⊤
  | 0 => by
    rw [eq_top_iff]
    intro A _
    have hA : A = 1 := by apply Subtype.ext; ext (i | i) <;> exact Fin.elim0 i
    rw [hA]; exact one_mem _
  | 1 => by
    rw [eq_top_iff, ← Htr_eq_top 1]
    intro A hA
    have hle : Htr 1 ≤ braidOddSubgroup 1 := by
      unfold Htr
      rw [Subgroup.closure_le]
      rintro _ ⟨v, rfl⟩
      let p0 := pVec 1 0
      let q0 := qVec 1 0
      have hp0 : transv 1 p0 ∈ braidOddSubgroup 1 := transv_p0_mem_braidOdd 1 (by omega)
      have hq0 : transv 1 q0 ∈ braidOddSubgroup 1 := transv_q_mem_braidOdd 1 0
      have hpq : transv 1 (p0 + q0) ∈ braidOddSubgroup 1 := by
        have h1 : (transv 1 q0).1 *ᵥ p0 = p0 + q0 := by
          rw [transv_mulVec, omega_p_q]; simp [p0, q0]
        rw [← h1, ← transv_conj]
        exact mul_mem (mul_mem hq0 hp0) (inv_mem hq0)
      have hpmq : transv 1 (p0 - q0) ∈ braidOddSubgroup 1 := by
        have h1 : (transv 1 q0)⁻¹.1 *ᵥ p0 = p0 - q0 := by
          rw [transv_inv_mulVec, omega_p_q]; simp [p0, q0]
        rw [← h1, ← transv_conj]
        exact mul_mem (mul_mem (inv_mem hq0) hp0) (inv_mem (inv_mem hq0))
      have hv_cases : v = 0 ∨ v = p0 ∨ v = -p0 ∨ v = q0 ∨ v = -q0 ∨
          v = p0 + q0 ∨ v = -(p0 + q0) ∨ v = p0 - q0 ∨ v = -(p0 - q0) := by
        have hveq : v = v (Sum.inl 0) • p0 + v (Sum.inr 0) • q0 := by
          ext (i | i) <;> fin_cases i <;> simp [p0, q0, pVec, qVec]
        have hz3 : ∀ c : ZMod 3, c = 0 ∨ c = 1 ∨ c = -1 := fun c =>
          if h : c = 0 then Or.inl h else Or.inr (zmod3_eq_one_or_neg_one h)
        rw [hveq]
        rcases hz3 (v (Sum.inl 0)) with ha | ha | ha <;>
        rcases hz3 (v (Sum.inr 0)) with hb | hb | hb <;>
        rw [ha, hb]
        · left; simp
        · right; right; right; left; simp
        · right; right; right; right; left; simp
        · right; left; simp
        · right; right; right; right; right; left; simp
        · right; right; right; right; right; right; right; left; simp [sub_eq_add_neg]
        · right; right; left; simp
        · right; right; right; right; right; right; right; right; simp [sub_eq_add_neg, add_comm]
        · right; right; right; right; right; right; left; simp [add_comm]
      rcases hv_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [transv_zero]; exact one_mem _
      · exact hp0
      · rw [transv_neg]; exact hp0
      · exact hq0
      · rw [transv_neg]; exact hq0
      · exact hpq
      · rw [transv_neg]; exact hpq
      · exact hpmq
      · rw [transv_neg]; exact hpmq
    exact hle hA
  | m + 2 => by
    have ih := braidOddSubgroup_eq_top (m + 1)
    have hlift : ∀ A : Sp (m + 1), liftSp (m + 1) A ∈ braidOddSubgroup (m + 2) := by
      intro A
      have hA : A ∈ braidOddSubgroup (m + 1) := by rw [ih]; trivial
      exact liftSp_braidOdd_le (m + 1) ⟨A, hA, rfl⟩
    let pm : V (m + 2) := pVec (m + 2) (Fin.last (m + 1))
    let qm : V (m + 2) := qVec (m + 2) (Fin.last (m + 1))
    let u0 : V (m + 1) := -(pVec (m + 1) (Fin.last m))
    have hu0_ne : u0 ≠ 0 := neg_ne_zero.mpr (pVec_ne_zero (m + 1) _)
    have h_a_eq : liftV (m + 1) u0 + pm =
        pVec (m + 2) (Fin.last (m + 1)) - pVec (m + 2) ⟨m, by omega⟩ := by
      ext (j | j)
      · unfold liftV u0 pm pVec
        by_cases hj : j.1 < m + 1
        · simp only [hj, ↓reduceDIte, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.single_apply]
          have hlast : (Sum.inl j : Fin (m + 2) ⊕ Fin (m + 2)) ≠ Sum.inl (Fin.last (m + 1)) := fun h => by
            have := congrArg Fin.val (Sum.inl.inj h); simp [Fin.val_last] at this; omega
          have hiff : (Sum.inl (⟨j.1, hj⟩ : Fin (m + 1)) : Fin (m + 1) ⊕ Fin (m + 1)) =
              Sum.inl (Fin.last m) ↔ (Sum.inl j : Fin (m + 2) ⊕ Fin (m + 2)) = Sum.inl ⟨m, by omega⟩ := by
            simp [Fin.ext_iff, Fin.val_last]
          simp [hlast, hiff]
        · have hjlast : j = Fin.last (m + 1) := Fin.ext (by simp [Fin.val_last]; omega)
          have hne : (Sum.inl (Fin.last (m + 1)) : Fin (m + 2) ⊕ Fin (m + 2)) ≠ Sum.inl ⟨m, by omega⟩ := fun h => by
            have := congrArg Fin.val (Sum.inl.inj h); simp [Fin.val_last] at this
          simp [hj, hjlast, hne]
      · simp [liftV, u0, pm, pVec]
    have hTa : transv (m + 2) (liftV (m + 1) u0 + pm) ∈ braidOddSubgroup (m + 2) := by
      rw [h_a_eq]
      have hsub := transv_pdiff_mem_braidOdd (m + 2) (Fin.last (m + 1)) (by simp [Fin.val_last])
      have hidx : (⟨(Fin.last (m + 1)).1 - 1, by simp [Fin.val_last]⟩ : Fin (m + 2)) = ⟨m, by omega⟩ :=
        Fin.ext (by simp [Fin.val_last])
      simpa [hidx] using hsub
    have hTqm : transv (m + 2) qm ∈ braidOddSubgroup (m + 2) :=
      transv_q_mem_braidOdd (m + 2) (Fin.last (m + 1))
    -- Magic 3-line cancellation to get T_{pm} ∈ braidOddSubgroup (m + 2)
    have hlift_neg : (liftSp (m + 1) (negOne (m + 1))).1 *ᵥ (liftV (m + 1) u0 + pm) =
        -(liftV (m + 1) u0) + pm := by
      have h1 := liftSp_mulVec_liftV_add_pm (m + 1) (negOne (m + 1)) u0 1 0
      simp only [one_smul, zero_smul, add_zero, negOne_mulVec] at h1
      have hneg : liftV (m + 1) (-u0) = -liftV (m + 1) u0 := by
        ext (i | i) <;> by_cases hi : i.1 < m + 1 <;> simp [liftV, hi]
      simpa [pm, hneg] using h1
    let a := liftV (m + 1) u0 + pm
    let b := -(liftV (m + 1) u0) + pm
    let c := liftV (m + 1) u0 + pm + qm
    have hTb : transv (m + 2) b ∈ braidOddSubgroup (m + 2) := by
      have : b = (liftSp (m + 1) (negOne (m + 1))).1 *ᵥ a := hlift_neg.symm
      rw [this, ← transv_conj]
      exact mul_mem (mul_mem (hlift _) hTa) (inv_mem (hlift _))
    have hom_u_pm : omega (m + 2) (liftV (m + 1) u0) pm = 0 := by
      rw [omega_eq_sum, Fin.sum_univ_castSucc]; simp [liftV, pm, pVec, (Fin.castSucc_lt_last _).ne]
    have hom_u_qm : omega (m + 2) (liftV (m + 1) u0) qm = 0 := by
      rw [omega_eq_sum, Fin.sum_univ_castSucc]; simp [liftV, qm, qVec, (Fin.castSucc_lt_last _).ne]
    have hom_pm_qm : omega (m + 2) pm qm = 1 := by rw [omega_p_q]; simp
    have hTc : transv (m + 2) c ∈ braidOddSubgroup (m + 2) := by
      have hca : (transv (m + 2) qm).1 *ᵥ a = c := by
        rw [transv_mulVec, omega_add_left, hom_u_qm, hom_pm_qm, zero_add, one_smul]
      rw [← hca, ← transv_conj]
      exact mul_mem (mul_mem hTqm hTa) (inv_mem hTqm)
    have hT_res1 : transv (m + 2) (-pm + qm) ∈ braidOddSubgroup (m + 2) := by
      have hcb : (transv (m + 2) c).1 *ᵥ b = -pm + qm := by
        rw [transv_mulVec]
        have hom_bc : omega (m + 2) b c = 1 := by
          simp only [b, c, omega_add_left, omega_add_right, omega_neg_left, omega_self,
            hom_u_pm, hom_u_qm, hom_pm_qm, omega_skew (m + 2) pm (liftV (m + 1) u0)]
          ring
        rw [hom_bc, one_smul]
        ext idx
        simp only [b, c, Pi.add_apply, Pi.neg_apply]
        have h3 : (3 : ZMod 3) = 0 := rfl
        linear_combination (pm idx) * h3
      rw [← hcb, ← transv_conj]
      exact mul_mem (mul_mem hTc hTb) (inv_mem hTc)
    have hTpm : transv (m + 2) pm ∈ braidOddSubgroup (m + 2) := by
      have hqres : (transv (m + 2) qm).1 *ᵥ (-pm + qm) = -pm := by
        rw [transv_mulVec, omega_add_left, omega_neg_left, hom_pm_qm, omega_self, add_zero,
          neg_one_smul]
        abel
      rw [← transv_neg, ← hqres, ← transv_conj]
      exact mul_mem (mul_mem hTqm hT_res1) (inv_mem hTqm)
    -- Helper: liftSp acts on liftV u + h as liftV (A u) + h
    have hlift_act : ∀ (A : Sp (m + 1)) (u : V (m + 1)) (α β : ZMod 3),
        (liftSp (m + 1) A).1 *ᵥ (liftV (m + 1) u + α • pm + β • qm) =
        liftV (m + 1) (A.1 *ᵥ u) + α • pm + β • qm :=
      liftSp_mulVec_liftV_add_pm (m + 1)
    -- Also T_{pm} and T_{qm} fix liftV u for all u and act transitively on nonzero span{pm, qm}!
    have hlast_trans : ∀ (α β : ZMod 3), (α ≠ 0 ∨ β ≠ 0) →
        ∃ g ∈ braidOddSubgroup (m + 2),
          (∀ u : V (m + 1), g.1 *ᵥ liftV (m + 1) u = liftV (m + 1) u) ∧
          g.1 *ᵥ pm = α • pm + β • qm := by
      have hTp_fix : ∀ u : V (m + 1), (transv (m + 2) pm).1 *ᵥ liftV (m + 1) u = liftV (m + 1) u := by
        intro u
        rw [transv_mulVec]
        have : omega (m + 2) (liftV (m + 1) u) pm = 0 := by
          rw [omega_eq_sum, Fin.sum_univ_castSucc]; simp [liftV, pm, pVec, (Fin.castSucc_lt_last _).ne]
        rw [this, zero_smul, add_zero]
      have hTq_fix : ∀ u : V (m + 1), (transv (m + 2) qm).1 *ᵥ liftV (m + 1) u = liftV (m + 1) u := by
        intro u
        rw [transv_mulVec]
        have : omega (m + 2) (liftV (m + 1) u) qm = 0 := by
          rw [omega_eq_sum, Fin.sum_univ_castSucc]; simp [liftV, qm, qVec, (Fin.castSucc_lt_last _).ne]
        rw [this, zero_smul, add_zero]
      have hTq_inv_fix : ∀ u : V (m + 1), (transv (m + 2) qm)⁻¹.1 *ᵥ liftV (m + 1) u = liftV (m + 1) u := by
        intro u
        have := congrArg ((transv (m + 2) qm)⁻¹.1 *ᵥ ·) (hTq_fix u)
        rw [sp_inv_mul_mulVec] at this; exact this.symm
      let sw := transv (m + 2) pm * transv (m + 2) qm * transv (m + 2) pm
      have hsw_mem : sw ∈ braidOddSubgroup (m + 2) := mul_mem (mul_mem hTpm hTqm) hTpm
      have hsw_fix : ∀ u : V (m + 1), sw.1 *ᵥ liftV (m + 1) u = liftV (m + 1) u := by
        intro u
        rw [show sw = transv (m + 2) pm * (transv (m + 2) qm * transv (m + 2) pm) from mul_assoc _ _ _,
          sp_mul_mulVec, sp_mul_mulVec, hTp_fix, hTq_fix, hTp_fix]
      have hsw_pm : sw.1 *ᵥ pm = qm := by
        have ht1 : (transv (m + 2) pm).1 *ᵥ pm = pm := by rw [transv_mulVec, omega_self, zero_smul, add_zero]
        have ht2 : (transv (m + 2) qm).1 *ᵥ pm = pm + qm := by rw [transv_mulVec, hom_pm_qm, one_smul]
        have ht3 : (transv (m + 2) pm).1 *ᵥ (pm + qm) = qm := by
          rw [transv_mulVec, omega_add_left, omega_self, zero_add, omega_skew, hom_pm_qm, neg_one_smul]; abel
        rw [show sw = transv (m + 2) pm * (transv (m + 2) qm * transv (m + 2) pm) from mul_assoc _ _ _,
          sp_mul_mulVec, sp_mul_mulVec, ht1, ht2, ht3]
      have hsw_qm : sw.1 *ᵥ qm = -pm := by
        have ht1 : (transv (m + 2) pm).1 *ᵥ qm = qm - pm := by
          rw [transv_mulVec, omega_skew, hom_pm_qm, neg_one_smul, sub_eq_add_neg]
        have ht2 : (transv (m + 2) qm).1 *ᵥ (qm - pm) = -pm := by
          rw [transv_mulVec, omega_sub_left, omega_self, zero_sub, hom_pm_qm, neg_one_smul]; abel
        have ht3 : (transv (m + 2) pm).1 *ᵥ (-pm) = -pm := by
          rw [transv_mulVec, omega_neg_left, omega_self, neg_zero, zero_smul, add_zero]
        rw [show sw = transv (m + 2) pm * (transv (m + 2) qm * transv (m + 2) pm) from mul_assoc _ _ _,
          sp_mul_mulVec, sp_mul_mulVec, ht1, ht2, ht3]
      have hsw2_mem : sw * sw ∈ braidOddSubgroup (m + 2) := mul_mem hsw_mem hsw_mem
      have hsw2_fix : ∀ u : V (m + 1), (sw * sw).1 *ᵥ liftV (m + 1) u = liftV (m + 1) u := by
        intro u; rw [sp_mul_mulVec, hsw_fix, hsw_fix]
      have hsw2_pm : (sw * sw).1 *ᵥ pm = -pm := by rw [sp_mul_mulVec, hsw_pm, hsw_qm]
      have hsw2_qm : (sw * sw).1 *ᵥ qm = -qm := by
        rw [sp_mul_mulVec, hsw_qm, mulVec_neg, hsw_pm]
      intro α β hab
      have hz3 : ∀ c : ZMod 3, c = 0 ∨ c = 1 ∨ c = -1 := fun c =>
        if h : c = 0 then Or.inl h else Or.inr (zmod3_eq_one_or_neg_one h)
      rcases hz3 α with rfl | rfl | rfl <;> rcases hz3 β with rfl | rfl | rfl
      · exfalso; rcases hab with h | h <;> exact h rfl
      · exact ⟨sw, hsw_mem, hsw_fix, by simp [hsw_pm]⟩
      · refine ⟨sw * sw * sw, mul_mem hsw2_mem hsw_mem,
          fun u => by rw [sp_mul_mulVec, hsw_fix, hsw2_fix], ?_⟩
        rw [sp_mul_mulVec, hsw_pm, hsw2_qm]; simp
      · exact ⟨1, one_mem _, fun u => sp_one_mulVec _, by simp [sp_one_mulVec]⟩
      · refine ⟨transv (m + 2) qm, hTqm, hTq_fix, ?_⟩
        rw [transv_mulVec, hom_pm_qm]; simp
      · refine ⟨(transv (m + 2) qm)⁻¹, inv_mem hTqm, hTq_inv_fix, ?_⟩
        rw [transv_inv_mulVec, hom_pm_qm]; simp [sub_eq_add_neg]
      · exact ⟨sw * sw, hsw2_mem, hsw2_fix, by rw [hsw2_pm]; ext idx; simp⟩
      · refine ⟨(transv (m + 2) qm)⁻¹ * (sw * sw), mul_mem (inv_mem hTqm) hsw2_mem,
          fun u => by rw [sp_mul_mulVec, hsw2_fix, hTq_inv_fix], ?_⟩
        rw [sp_mul_mulVec, hsw2_pm, transv_inv_mulVec, omega_neg_left, hom_pm_qm]
        ext idx; simp
      · refine ⟨transv (m + 2) qm * (sw * sw), mul_mem hTqm hsw2_mem,
          fun u => by rw [sp_mul_mulVec, hsw2_fix, hTq_fix], ?_⟩
        rw [sp_mul_mulVec, hsw2_pm, transv_mulVec, omega_neg_left, hom_pm_qm]
        ext idx; simp
    -- Now show Htr (m + 2) ≤ braidOddSubgroup (m + 2)
    rw [eq_top_iff, ← Htr_eq_top (m + 2)]
    intro A hA
    have hle : Htr (m + 2) ≤ braidOddSubgroup (m + 2) := by
      unfold Htr
      rw [Subgroup.closure_le]
      rintro _ ⟨w, rfl⟩
      let u : V (m + 1) := projV (m + 1) w
      let α : ZMod 3 := w (Sum.inl (Fin.last (m + 1)))
      let β : ZMod 3 := w (Sum.inr (Fin.last (m + 1)))
      have hw_decomp : w = liftV (m + 1) u + α • pm + β • qm := by
        ext (j | j)
        · by_cases hj : j.1 < m + 1
          · have hne : (Sum.inl j : Fin (m + 2) ⊕ Fin (m + 2)) ≠ Sum.inl (Fin.last (m + 1)) := fun h => by
              have := congrArg Fin.val (Sum.inl.inj h); simp [Fin.val_last] at this; omega
            simp [liftV, u, projV, pm, qm, pVec, qVec, hj, hne]
          · have hlast : j = Fin.last (m + 1) := Fin.ext (by simp [Fin.val_last]; omega)
            rw [hlast]; simp [liftV, α, pm, qm, pVec, qVec]
        · by_cases hj : j.1 < m + 1
          · have hne : (Sum.inr j : Fin (m + 2) ⊕ Fin (m + 2)) ≠ Sum.inr (Fin.last (m + 1)) := fun h => by
              have := congrArg Fin.val (Sum.inr.inj h); simp [Fin.val_last] at this; omega
            simp [liftV, u, projV, pm, qm, pVec, qVec, hj, hne]
          · have hlast : j = Fin.last (m + 1) := Fin.ext (by simp [Fin.val_last]; omega)
            rw [hlast]; simp [liftV, β, pm, qm, pVec, qVec]
      rw [hw_decomp]
      by_cases hab : α = 0 ∧ β = 0
      · rw [hab.1, hab.2, zero_smul, zero_smul, add_zero, add_zero, ← liftSp_transv]
        exact hlift (transv (m + 1) u)
      · have hab' : α ≠ 0 ∨ β ≠ 0 := not_and_or.mp hab
        rcases hlast_trans α β hab' with ⟨g2, hg2, hg2_fix, hg2_pm⟩
        by_cases hu : u = 0
        · have hl0 : liftV (m + 1) (0 : V (m + 1)) = 0 := by ext (j | j) <;> simp [liftV]
          rw [hu, hl0, zero_add, ← hg2_pm, ← transv_conj]
          exact mul_mem (mul_mem hg2 hTpm) (inv_mem hg2)
        · rcases Htr_trans_nonzero (m + 1) hu0_ne hu with ⟨g1, _, hg1⟩
          have hg_act : (g2 * liftSp (m + 1) g1).1 *ᵥ (liftV (m + 1) u0 + pm) =
              liftV (m + 1) u + α • pm + β • qm := by
            rw [sp_mul_mulVec]
            have h1 := hlift_act g1 u0 1 0
            simp only [one_smul, zero_smul, add_zero] at h1
            rw [h1, hg1, mulVec_add, hg2_fix, hg2_pm, add_assoc]
          rw [← hg_act, ← transv_conj]
          have hg12 : g2 * liftSp (m + 1) g1 ∈ braidOddSubgroup (m + 2) := mul_mem hg2 (hlift g1)
          exact mul_mem (mul_mem hg12 hTa) (inv_mem hg12)
    exact hle hA

-- ============================================================================
-- PART 4B: SL_2(F_3) composition factors & evenStab = braidEvenSubgroup
-- ============================================================================

def a0 : Fin 1 ⊕ Fin 1 := Sum.inl 0
def b0 : Fin 1 ⊕ Fin 1 := Sum.inr 0

lemma sp1_det (A : Sp 1) : A.1 a0 a0 * A.1 b0 b0 - A.1 a0 b0 * A.1 b0 a0 = 1 := by
  have h := sp_omega A (pVec 1 0) (qVec 1 0)
  rw [omega_p_q] at h
  simp only [↓reduceIte, omega_eq_sum, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton] at h
  have hp : ∀ idx, (A.1 *ᵥ pVec 1 0) idx = A.1 idx a0 := fun idx => by
    simp [pVec, a0, mulVec_single]
  have hq : ∀ idx, (A.1 *ᵥ qVec 1 0) idx = A.1 idx b0 := fun idx => by
    simp [qVec, b0, mulVec_single]
  rw [hp, hp, hq, hq] at h
  unfold a0 b0 at h ⊢
  linear_combination h

def J1 : Sp 1 := ⟨Matrix.J (Fin 1) (ZMod 3), SymplecticGroup.J_mem (Fin 1) (ZMod 3)⟩

def K1Mat : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (ZMod 3)
  | Sum.inl _, Sum.inl _ => 1
  | Sum.inl _, Sum.inr _ => 1
  | Sum.inr _, Sum.inl _ => 1
  | Sum.inr _, Sum.inr _ => -1

def K1 : Sp 1 := ⟨K1Mat, by
  rw [sp_mem_iff_omega]
  intro x y
  simp only [omega_eq_sum, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    mulVec, dotProduct, Fintype.sum_sum_type, K1Mat]
  have h3 : (3 : ZMod 3) = 0 := rfl
  linear_combination -(x (Sum.inl 0) * y (Sum.inr 0) - x (Sum.inr 0) * y (Sum.inl 0)) * h3⟩

def L1 : Sp 1 := J1 * K1

lemma sp1_ext {A B : Sp 1}
    (h1 : A.1 a0 a0 = B.1 a0 a0) (h2 : A.1 a0 b0 = B.1 a0 b0)
    (h3 : A.1 b0 a0 = B.1 b0 a0) (h4 : A.1 b0 b0 = B.1 b0 b0) : A = B := by
  apply Subtype.ext
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> assumption

lemma negOne1_mul_negOne1 : negOne 1 * negOne 1 = 1 := by
  apply Subtype.ext; change (-1 : Matrix _ _ _) * (-1) = 1; simp

lemma J1_mul_J1 : J1 * J1 = negOne 1 := by
  apply sp1_ext <;>
    simp [J1, negOne, a0, b0, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.J, Matrix.fromBlocks]

lemma K1_mul_K1 : K1 * K1 = negOne 1 := by
  apply sp1_ext <;>
    simp [K1, K1Mat, negOne, a0, b0, Matrix.mul_apply, Fintype.sum_sum_type] <;> decide

lemma K1_mul_J1 : K1 * J1 = negOne 1 * L1 := by
  apply sp1_ext <;>
    simp [L1, J1, K1, K1Mat, negOne, a0, b0, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.J, Matrix.fromBlocks] <;> decide

lemma J1_entries : J1.1 a0 a0 = 0 ∧ J1.1 a0 b0 = -1 ∧ J1.1 b0 a0 = 1 ∧ J1.1 b0 b0 = 0 := by
  simp [J1, a0, b0, Matrix.J, Matrix.fromBlocks]

lemma K1_entries : K1.1 a0 a0 = 1 ∧ K1.1 a0 b0 = 1 ∧ K1.1 b0 a0 = 1 ∧ K1.1 b0 b0 = -1 := by
  simp [K1, K1Mat, a0, b0]

lemma L1_entries : L1.1 a0 a0 = -1 ∧ L1.1 a0 b0 = 1 ∧ L1.1 b0 a0 = 1 ∧ L1.1 b0 b0 = 1 := by
  simp [L1, J1, K1, K1Mat, a0, b0, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.J, Matrix.fromBlocks]

lemma negOne_mul_entries (A : Sp 1) :
    (negOne 1 * A).1 a0 a0 = -A.1 a0 a0 ∧ (negOne 1 * A).1 a0 b0 = -A.1 a0 b0 ∧
    (negOne 1 * A).1 b0 a0 = -A.1 b0 a0 ∧ (negOne 1 * A).1 b0 b0 = -A.1 b0 b0 := by
  have h : (negOne 1 * A).1 = -A.1 := by change (-1 : Matrix _ _ _) * A.1 = -A.1; simp
  simp [h]

lemma sp1_trace_zero_cases (A : Sp 1) (htr : A.1 a0 a0 + A.1 b0 b0 = 0) :
    A = J1 ∨ A = negOne 1 * J1 ∨ A = K1 ∨ A = negOne 1 * K1 ∨ A = L1 ∨ A = negOne 1 * L1 := by
  have hdet := sp1_det A
  have hd : A.1 b0 b0 = -A.1 a0 a0 := eq_neg_of_add_eq_zero_right htr
  rw [hd] at hdet
  have hJ := J1_entries
  have hK := K1_entries
  have hL := L1_entries
  have hnJ := negOne_mul_entries J1
  have hnK := negOne_mul_entries K1
  have hnL := negOne_mul_entries L1
  have hz3 : ∀ c : ZMod 3, c = 0 ∨ c = 1 ∨ c = -1 := fun c =>
    if h : c = 0 then Or.inl h else Or.inr (zmod3_eq_one_or_neg_one h)
  rcases hz3 (A.1 a0 a0) with ha | ha | ha <;>
  rcases hz3 (A.1 a0 b0) with hb | hb | hb <;>
  rcases hz3 (A.1 b0 a0) with hc | hc | hc
  all_goals
    rw [ha, hb, hc] at hdet
    first
    | (exfalso; revert hdet; decide)
    | (left; apply sp1_ext <;> simp [hJ, hd, ha, hb, hc] <;> decide)
    | (right; left; apply sp1_ext <;> simp [hnJ, hJ, hd, ha, hb, hc] <;> decide)
    | (right; right; left; apply sp1_ext <;> simp [hK, hd, ha, hb, hc] <;> decide)
    | (right; right; right; left; apply sp1_ext <;> simp [hnK, hK, hd, ha, hb, hc] <;> decide)
    | (right; right; right; right; left; apply sp1_ext <;> simp [hL, hd, ha, hb, hc] <;> decide)
    | (right; right; right; right; right; apply sp1_ext <;> simp [hnL, hL, hd, ha, hb, hc] <;> decide)

lemma mem_Q8_iff_eight (A : Sp 1) :
    (A = 1 ∨ A = negOne 1 ∨ A.1 a0 a0 + A.1 b0 b0 = 0) ↔
    (A = 1 ∨ A = negOne 1 ∨ A = J1 ∨ A = negOne 1 * J1 ∨
      A = K1 ∨ A = negOne 1 * K1 ∨ A = L1 ∨ A = negOne 1 * L1) := by
  constructor
  · rintro (rfl | rfl | htr)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (sp1_trace_zero_cases A htr))
  · have hJ := J1_entries
    have hK := K1_entries
    have hL := L1_entries
    have hnJ := negOne_mul_entries J1
    have hnK := negOne_mul_entries K1
    have hnL := negOne_mul_entries L1
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · right; right; rw [hJ.1, hJ.2.2.2]; simp
    · right; right; rw [hnJ.1, hnJ.2.2.2, hJ.1, hJ.2.2.2]; simp
    · right; right; rw [hK.1, hK.2.2.2]; simp
    · right; right; rw [hnK.1, hnK.2.2.2, hK.1, hK.2.2.2]; simp
    · right; right; rw [hL.1, hL.2.2.2]; simp
    · right; right; rw [hnL.1, hnL.2.2.2, hL.1, hL.2.2.2]; simp

lemma negOne1_comm (A : Sp 1) : A * negOne 1 = negOne 1 * A :=
  Subgroup.mem_center_iff.mp (negOne_mem_center 1) A

lemma L1_mul_L1 : L1 * L1 = negOne 1 := by
  calc L1 * L1 = J1 * (K1 * J1) * K1 := by simp only [L1, mul_assoc]
    _ = J1 * (negOne 1 * (J1 * K1)) * K1 := by rw [K1_mul_J1]; rfl
    _ = negOne 1 * (J1 * J1) * (K1 * K1) := by
        rw [← mul_assoc J1 (negOne 1), negOne1_comm J1]; group
    _ = negOne 1 * negOne 1 * negOne 1 := by rw [J1_mul_J1, K1_mul_K1]
    _ = negOne 1 := by rw [negOne1_mul_negOne1, one_mul]

lemma J1_mul_L1 : J1 * L1 = negOne 1 * K1 := by
  calc J1 * L1 = (J1 * J1) * K1 := by simp only [L1, mul_assoc]
    _ = negOne 1 * K1 := by rw [J1_mul_J1]

lemma L1_mul_J1 : L1 * J1 = K1 := by
  calc L1 * J1 = J1 * (K1 * J1) := by simp only [L1, mul_assoc]
    _ = J1 * (negOne 1 * (J1 * K1)) := by rw [K1_mul_J1]; rfl
    _ = negOne 1 * ((J1 * J1) * K1) := by rw [← mul_assoc J1 (negOne 1), negOne1_comm J1]; group
    _ = negOne 1 * (negOne 1 * K1) := by rw [J1_mul_J1]
    _ = K1 := by rw [← mul_assoc, negOne1_mul_negOne1, one_mul]

lemma L1_mul_K1 : L1 * K1 = negOne 1 * J1 := by
  calc L1 * K1 = J1 * (K1 * K1) := by simp only [L1, mul_assoc]
    _ = J1 * negOne 1 := by rw [K1_mul_K1]
    _ = negOne 1 * J1 := negOne1_comm J1

lemma K1_mul_L1 : K1 * L1 = J1 := by
  calc K1 * L1 = (K1 * J1) * K1 := by simp only [L1, mul_assoc]
    _ = (negOne 1 * (J1 * K1)) * K1 := by rw [K1_mul_J1]; rfl
    _ = negOne 1 * (J1 * (K1 * K1)) := by group
    _ = negOne 1 * (J1 * negOne 1) := by rw [K1_mul_K1]
    _ = negOne 1 * (negOne 1 * J1) := by rw [negOne1_comm J1]
    _ = J1 := by rw [← mul_assoc, negOne1_mul_negOne1, one_mul]

def Q8 : Subgroup (Sp 1) where
  carrier := {A : Sp 1 | A = 1 ∨ A = negOne 1 ∨ A.1 a0 a0 + A.1 b0 b0 = 0}
  one_mem' := Or.inl rfl
  mul_mem' {x y} hx hy := by
    rw [Set.mem_setOf_eq, mem_Q8_iff_eight] at hx hy ⊢
    -- Helper: multiplying by negOne 1 preserves the 8-element set
    have hmul_neg : ∀ z, (z = 1 ∨ z = negOne 1 ∨ z = J1 ∨ z = negOne 1 * J1 ∨
        z = K1 ∨ z = negOne 1 * K1 ∨ z = L1 ∨ z = negOne 1 * L1) →
        (negOne 1 * z = 1 ∨ negOne 1 * z = negOne 1 ∨ negOne 1 * z = J1 ∨
          negOne 1 * z = negOne 1 * J1 ∨ negOne 1 * z = K1 ∨ negOne 1 * z = negOne 1 * K1 ∨
          negOne 1 * z = L1 ∨ negOne 1 * z = negOne 1 * L1) := by
      rintro z (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inl (mul_one _))
      · exact Or.inl negOne1_mul_negOne1
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inl (by rw [← mul_assoc, negOne1_mul_negOne1, one_mul])))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← mul_assoc, negOne1_mul_negOne1, one_mul])))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← mul_assoc, negOne1_mul_negOne1, one_mul])))))))
    have hmul_gen : ∀ g ∈ ({J1, K1, L1} : Set (Sp 1)), ∀ z,
        (z = 1 ∨ z = negOne 1 ∨ z = J1 ∨ z = negOne 1 * J1 ∨
          z = K1 ∨ z = negOne 1 * K1 ∨ z = L1 ∨ z = negOne 1 * L1) →
        (g * z = 1 ∨ g * z = negOne 1 ∨ g * z = J1 ∨ g * z = negOne 1 * J1 ∨
          g * z = K1 ∨ g * z = negOne 1 * K1 ∨ g * z = L1 ∨ g * z = negOne 1 * L1) := by
      rintro g (rfl | rfl | rfl) z (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · simp
      · rw [negOne1_comm]; simp
      · rw [J1_mul_J1]; simp
      · rw [← mul_assoc, negOne1_comm, mul_assoc, J1_mul_J1, negOne1_mul_negOne1]; simp
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · rw [← mul_assoc, negOne1_comm, mul_assoc]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      · rw [J1_mul_L1]; simp
      · rw [← mul_assoc, negOne1_comm, mul_assoc, J1_mul_L1, ← mul_assoc, negOne1_mul_negOne1, one_mul]; simp
      · simp
      · rw [negOne1_comm]; simp
      · rw [K1_mul_J1]; simp
      · rw [← mul_assoc, negOne1_comm, mul_assoc, K1_mul_J1, ← mul_assoc, negOne1_mul_negOne1, one_mul]; simp
      · rw [K1_mul_K1]; simp
      · rw [← mul_assoc, negOne1_comm, mul_assoc, K1_mul_K1, negOne1_mul_negOne1]; simp
      · rw [K1_mul_L1]; simp
      · rw [← mul_assoc, negOne1_comm, mul_assoc, K1_mul_L1]; simp
      · simp
      · rw [negOne1_comm]; simp
      · rw [L1_mul_J1]; simp
      · rw [← mul_assoc, negOne1_comm, mul_assoc, L1_mul_J1]; simp
      · rw [L1_mul_K1]; simp
      · rw [← mul_assoc, negOne1_comm, mul_assoc, L1_mul_K1, ← mul_assoc, negOne1_mul_negOne1, one_mul]; simp
      · rw [L1_mul_L1]; simp
      · rw [← mul_assoc, negOne1_comm, mul_assoc, L1_mul_L1, negOne1_mul_negOne1]; simp
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa using hy
    · exact hmul_neg y hy
    · exact hmul_gen J1 (Or.inl rfl) y hy
    · rw [mul_assoc]; exact hmul_neg _ (hmul_gen J1 (Or.inl rfl) y hy)
    · exact hmul_gen K1 (Or.inr (Or.inl rfl)) y hy
    · rw [mul_assoc]; exact hmul_neg _ (hmul_gen K1 (Or.inr (Or.inl rfl)) y hy)
    · exact hmul_gen L1 (Or.inr (Or.inr rfl)) y hy
    · rw [mul_assoc]; exact hmul_neg _ (hmul_gen L1 (Or.inr (Or.inr rfl)) y hy)
  inv_mem' {x} hx := by
    rw [Set.mem_setOf_eq, mem_Q8_iff_eight] at hx ⊢
    have hinv_neg : (negOne 1)⁻¹ = negOne 1 := inv_eq_of_mul_eq_one_right negOne1_mul_negOne1
    have hinv_J : J1⁻¹ = negOne 1 * J1 :=
      inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, negOne1_comm, mul_assoc, J1_mul_J1, negOne1_mul_negOne1])
    have hinv_K : K1⁻¹ = negOne 1 * K1 :=
      inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, negOne1_comm, mul_assoc, K1_mul_K1, negOne1_mul_negOne1])
    have hinv_L : L1⁻¹ = negOne 1 * L1 :=
      inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, negOne1_comm, mul_assoc, L1_mul_L1, negOne1_mul_negOne1])
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · rw [hinv_neg]; simp
    · rw [hinv_J]; simp
    · rw [_root_.mul_inv_rev, hinv_J, hinv_neg, mul_assoc, negOne1_comm, ← mul_assoc, negOne1_mul_negOne1, one_mul]; simp
    · rw [hinv_K]; simp
    · rw [_root_.mul_inv_rev, hinv_K, hinv_neg, mul_assoc, negOne1_comm, ← mul_assoc, negOne1_mul_negOne1, one_mul]; simp
    · rw [hinv_L]; simp
    · rw [_root_.mul_inv_rev, hinv_L, hinv_neg, mul_assoc, negOne1_comm, ← mul_assoc, negOne1_mul_negOne1, one_mul]; simp

instance Q8_normal : Q8.Normal where
  conj_mem x hx g := by
    change g * x * g⁻¹ = 1 ∨ g * x * g⁻¹ = negOne 1 ∨ (g * x * g⁻¹).1 a0 a0 + (g * x * g⁻¹).1 b0 b0 = 0
    rcases hx with rfl | rfl | htr
    · left; group
    · right; left; rw [negOne1_comm, mul_assoc, mul_inv_cancel, mul_one]
    · right; right
      have htr_eq : ∀ M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (ZMod 3),
          M a0 a0 + M b0 b0 = M.trace := fun M => by
        simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, a0, b0]
      rw [htr_eq]
      change (g.1 * x.1 * g⁻¹.1).trace = 0
      rw [Matrix.trace_mul_cycle]
      have hgg : g⁻¹.1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
      rw [hgg, Matrix.one_mul, ← htr_eq, htr]

/-- Helper: a group generated by one element `t ≠ 1` with `t^2 = 1` is isomorphic to `C2`. -/
noncomputable def equivC2_of_gen {G : Type*} [Group G] (t : G) (ht1 : t ≠ 1) (ht2 : t * t = 1)
    (hall : ∀ g : G, g = 1 ∨ g = t) : G ≃* Multiplicative (ZMod 2) := by
  have hdec : ∀ x : Multiplicative (ZMod 2),
      x = Multiplicative.ofAdd 0 ∨ x = Multiplicative.ofAdd 1 := by
    intro x
    obtain ⟨a, rfl⟩ : ∃ a : ZMod 2, Multiplicative.ofAdd a = x := ⟨Multiplicative.toAdd x, rfl⟩
    fin_cases a <;> [left; right] <;> rfl
  let f : Multiplicative (ZMod 2) →* G :=
    { toFun := fun x => if (Multiplicative.toAdd x).val = 0 then 1 else t
      map_one' := by simp
      map_mul' := fun x y => by
        rcases hdec x with rfl | rfl <;> rcases hdec y with rfl | rfl
        · simp [← ofAdd_add]
        · simp [← ofAdd_add]
        · simp [← ofAdd_add]
        · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          simp [← ofAdd_add, h11, ht2] }
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      rcases hdec x with rfl | rfl <;> rcases hdec y with rfl | rfl
      · rfl
      · exfalso; simp [f] at hxy; exact ht1 hxy.symm
      · exfalso; simp [f] at hxy; exact ht1 hxy
      · rfl
    · intro g
      rcases hall g with rfl | rfl
      · exact ⟨Multiplicative.ofAdd 0, by simp [f]⟩
      · exact ⟨Multiplicative.ofAdd 1, by simp [f]⟩
  exact (MulEquiv.ofBijective f hbij).symm

/-- Helper: a group generated by one element `t ≠ 1` with `t^3 = 1` is isomorphic to `C3`. -/
noncomputable def equivC3_of_gen {G : Type*} [Group G] (t : G) (ht1 : t ≠ 1) (ht3 : t ^ 3 = 1)
    (hall : ∀ g : G, g = 1 ∨ g = t ∨ g = t * t) : G ≃* Multiplicative (ZMod 3) := by
  have ht2 : t * t ≠ 1 := by
    intro h
    have h3 : t * t * t = 1 := by simpa [_root_.pow_succ] using ht3
    rw [h, one_mul] at h3
    exact ht1 h3
  have ht12 : t ≠ t * t := by
    intro h
    have : 1 * t = t * t := by simpa using h
    exact ht1 (mul_right_cancel this).symm
  have hdec : ∀ x : Multiplicative (ZMod 3),
      x = Multiplicative.ofAdd 0 ∨ x = Multiplicative.ofAdd 1 ∨ x = Multiplicative.ofAdd 2 := by
    intro x
    obtain ⟨a, rfl⟩ : ∃ a : ZMod 3, Multiplicative.ofAdd a = x := ⟨Multiplicative.toAdd x, rfl⟩
    fin_cases a
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  let f : Multiplicative (ZMod 3) →* G :=
    { toFun := fun x =>
        match (Multiplicative.toAdd x).val with
        | 0 => 1
        | 1 => t
        | _ => t * t
      map_one' := by simp
      map_mul' := fun x y => by
        have h3 : t * t * t = 1 := by simpa [_root_.pow_succ] using ht3
        have h4 : (t * t) * (t * t) = t := by
          calc (t * t) * (t * t) = (t * t * t) * t := by group
            _ = t := by rw [h3, one_mul]
        have hv0 : (0 : ZMod 3).val = 0 := rfl
        have hv1 : (1 : ZMod 3).val = 1 := rfl
        have hv2 : (2 : ZMod 3).val = 2 := rfl
        rcases hdec x with rfl | rfl | rfl <;> rcases hdec y with rfl | rfl | rfl
        · simp [← ofAdd_add, toAdd_ofAdd, hv0]
        · simp [← ofAdd_add, toAdd_ofAdd, hv0, hv1]
        · simp [← ofAdd_add, toAdd_ofAdd, hv0, hv2]
        · simp [← ofAdd_add, toAdd_ofAdd, hv0, hv1]
        · have : (1 : ZMod 3) + 1 = 2 := by decide
          simp [← ofAdd_add, this, toAdd_ofAdd, hv1, hv2]
        · have : (1 : ZMod 3) + 2 = 0 := by decide
          simp [← ofAdd_add, this, toAdd_ofAdd, hv0, hv1, hv2, ← mul_assoc, h3]
        · simp [← ofAdd_add, toAdd_ofAdd, hv0, hv2]
        · have : (2 : ZMod 3) + 1 = 0 := by decide
          simp [← ofAdd_add, this, toAdd_ofAdd, hv0, hv1, hv2, h3]
        · have : (2 : ZMod 3) + 2 = 1 := by decide
          simp [← ofAdd_add, this, toAdd_ofAdd, hv1, hv2, h4] }
  have hf0 : f (Multiplicative.ofAdd 0) = 1 := rfl
  have hf1 : f (Multiplicative.ofAdd 1) = t := rfl
  have hf2 : f (Multiplicative.ofAdd 2) = t * t := rfl
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      rcases hdec x with rfl | rfl | rfl <;> rcases hdec y with rfl | rfl | rfl
      · rfl
      · exfalso; rw [hf0, hf1] at hxy; exact ht1 hxy.symm
      · exfalso; rw [hf0, hf2] at hxy; exact ht2 hxy.symm
      · exfalso; rw [hf1, hf0] at hxy; exact ht1 hxy
      · rfl
      · exfalso; rw [hf1, hf2] at hxy; exact ht12 hxy
      · exfalso; rw [hf2, hf0] at hxy; exact ht2 hxy
      · exfalso; rw [hf2, hf1] at hxy; exact ht12 hxy.symm
      · rfl
    · intro g
      rcases hall g with rfl | rfl | rfl
      · exact ⟨Multiplicative.ofAdd 0, hf0⟩
      · exact ⟨Multiplicative.ofAdd 1, hf1⟩
      · exact ⟨Multiplicative.ofAdd 2, hf2⟩
  exact (MulEquiv.ofBijective f hbij).symm

/-- Composition factors of `Sp 1 = SL_2(F_3)`: `[C2, C2, C2, C3]`. -/
theorem hasCompositionFactors_Sp1 :
    HasCompositionFactors (Sp 1) [.C2, .C2, .C2, .C3] := by
  -- Step 1: Q8 has composition factors `[C2, C2, C2]`
  have hJ1_mem : J1 ∈ Q8 := (mem_Q8_iff_eight J1).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hK1_mem : K1 ∈ Q8 := (mem_Q8_iff_eight K1).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hn1_mem : negOne 1 ∈ Q8 := Or.inr (Or.inl rfl)
  let H4 : Subgroup Q8 :=
    { carrier := {x : Q8 | x.1 = 1 ∨ x.1 = negOne 1 ∨ x.1 = J1 ∨ x.1 = negOne 1 * J1}
      one_mem' := Or.inl rfl
      mul_mem' := fun {x y} hx hy => by
        rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy
        all_goals change x.1 * y.1 = 1 ∨ x.1 * y.1 = negOne 1 ∨ x.1 * y.1 = J1 ∨ x.1 * y.1 = negOne 1 * J1; rw [hx, hy]
        · simp
        · simp
        · simp
        · simp
        · simp
        · rw [negOne1_mul_negOne1]; simp
        · simp
        · rw [← mul_assoc, negOne1_mul_negOne1, one_mul]; simp
        · simp
        · rw [negOne1_comm]; simp
        · rw [J1_mul_J1]; simp
        · rw [← mul_assoc, negOne1_comm, mul_assoc, J1_mul_J1, negOne1_mul_negOne1]; simp
        · simp
        · rw [mul_assoc, negOne1_comm, ← mul_assoc, negOne1_mul_negOne1, one_mul]; simp
        · rw [mul_assoc, J1_mul_J1, negOne1_mul_negOne1]; simp
        · rw [mul_assoc, ← mul_assoc J1 (negOne 1), negOne1_comm J1, mul_assoc (negOne 1) J1,
            J1_mul_J1, ← mul_assoc, negOne1_mul_negOne1, one_mul]; simp
      inv_mem' := fun {x} hx => by
        have hinv_neg : (negOne 1)⁻¹ = negOne 1 := inv_eq_of_mul_eq_one_right negOne1_mul_negOne1
        have hinv_J : J1⁻¹ = negOne 1 * J1 :=
          inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, negOne1_comm, mul_assoc, J1_mul_J1, negOne1_mul_negOne1])
        change x.1⁻¹ = 1 ∨ x.1⁻¹ = negOne 1 ∨ x.1⁻¹ = J1 ∨ x.1⁻¹ = negOne 1 * J1
        rcases hx with hx | hx | hx | hx
        · rw [hx]; simp
        · rw [hx, hinv_neg]; simp
        · rw [hx, hinv_J]; simp
        · rw [hx, _root_.mul_inv_rev, hinv_J, hinv_neg, mul_assoc, negOne1_comm, ← mul_assoc,
            negOne1_mul_negOne1, one_mul]; simp }
  have hH4_norm : H4.Normal := ⟨fun x hx g => by
    have hg := (mem_Q8_iff_eight g.1).mp g.2
    have hinv_neg : (negOne 1)⁻¹ = negOne 1 := inv_eq_of_mul_eq_one_right negOne1_mul_negOne1
    have hinv_J : J1⁻¹ = negOne 1 * J1 :=
      inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, negOne1_comm, mul_assoc, J1_mul_J1, negOne1_mul_negOne1])
    have hinv_K : K1⁻¹ = negOne 1 * K1 :=
      inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, negOne1_comm, mul_assoc, K1_mul_K1, negOne1_mul_negOne1])
    have hinv_L : L1⁻¹ = negOne 1 * L1 :=
      inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, negOne1_comm, mul_assoc, L1_mul_L1, negOne1_mul_negOne1])
    change g.1 * x.1 * g.1⁻¹ = 1 ∨ g.1 * x.1 * g.1⁻¹ = negOne 1 ∨
      g.1 * x.1 * g.1⁻¹ = J1 ∨ g.1 * x.1 * g.1⁻¹ = negOne 1 * J1
    have hconj_J : ∀ u : Sp 1, (u = 1 ∨ u = negOne 1 ∨ u = J1 ∨ u = negOne 1 * J1 ∨
        u = K1 ∨ u = negOne 1 * K1 ∨ u = L1 ∨ u = negOne 1 * L1) →
        u * J1 * u⁻¹ = J1 ∨ u * J1 * u⁻¹ = negOne 1 * J1 := by
      rintro u (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · left; group
      · left; rw [← negOne1_comm, mul_assoc, mul_inv_cancel, mul_one]
      · left; group
      · left
        rw [_root_.mul_inv_rev, hinv_neg]
        calc negOne 1 * J1 * J1 * (J1⁻¹ * negOne 1)
            = (negOne 1 * J1) * (J1 * J1⁻¹) * negOne 1 := by group
          _ = (negOne 1 * J1) * negOne 1 := by rw [mul_inv_cancel, mul_one]
          _ = (negOne 1 * negOne 1) * J1 := by rw [mul_assoc, negOne1_comm J1, ← mul_assoc]
          _ = J1 := by rw [negOne1_mul_negOne1, one_mul]
      · right
        calc K1 * J1 * K1⁻¹ = (negOne 1 * L1) * (negOne 1 * K1) := by rw [K1_mul_J1, hinv_K]
          _ = (negOne 1 * negOne 1) * (L1 * K1) := by
              rw [mul_assoc (negOne 1) L1, ← mul_assoc L1 (negOne 1), negOne1_comm L1, mul_assoc (negOne 1) L1, ← mul_assoc]
          _ = negOne 1 * J1 := by rw [negOne1_mul_negOne1, one_mul, L1_mul_K1]
      · right
        calc (negOne 1 * K1) * J1 * (negOne 1 * K1)⁻¹
            = (negOne 1 * negOne 1) * (K1 * J1 * K1⁻¹) := by
                rw [_root_.mul_inv_rev, hinv_neg]
                calc negOne 1 * K1 * J1 * (K1⁻¹ * negOne 1)
                    = negOne 1 * (K1 * J1 * K1⁻¹ * negOne 1) := by group
                  _ = negOne 1 * (negOne 1 * (K1 * J1 * K1⁻¹)) := by rw [negOne1_comm]
                  _ = (negOne 1 * negOne 1) * (K1 * J1 * K1⁻¹) := by group
          _ = K1 * J1 * K1⁻¹ := by rw [negOne1_mul_negOne1, one_mul]
          _ = (negOne 1 * L1) * (negOne 1 * K1) := by rw [K1_mul_J1, hinv_K]
          _ = (negOne 1 * negOne 1) * (L1 * K1) := by
              rw [mul_assoc (negOne 1) L1, ← mul_assoc L1 (negOne 1), negOne1_comm L1, mul_assoc (negOne 1) L1, ← mul_assoc]
          _ = negOne 1 * J1 := by rw [negOne1_mul_negOne1, one_mul, L1_mul_K1]
      · right
        calc L1 * J1 * L1⁻¹ = K1 * (negOne 1 * L1) := by rw [L1_mul_J1, hinv_L]
          _ = negOne 1 * (K1 * L1) := by rw [← mul_assoc, negOne1_comm K1, mul_assoc]
          _ = negOne 1 * J1 := by rw [K1_mul_L1]
      · right
        calc (negOne 1 * L1) * J1 * (negOne 1 * L1)⁻¹
            = (negOne 1 * negOne 1) * (L1 * J1 * L1⁻¹) := by
                rw [_root_.mul_inv_rev, hinv_neg]
                calc negOne 1 * L1 * J1 * (L1⁻¹ * negOne 1)
                    = negOne 1 * (L1 * J1 * L1⁻¹ * negOne 1) := by group
                  _ = negOne 1 * (negOne 1 * (L1 * J1 * L1⁻¹)) := by rw [negOne1_comm]
                  _ = (negOne 1 * negOne 1) * (L1 * J1 * L1⁻¹) := by group
          _ = L1 * J1 * L1⁻¹ := by rw [negOne1_mul_negOne1, one_mul]
          _ = K1 * (negOne 1 * L1) := by rw [L1_mul_J1, hinv_L]
          _ = negOne 1 * (K1 * L1) := by rw [← mul_assoc, negOne1_comm K1, mul_assoc]
          _ = negOne 1 * J1 := by rw [K1_mul_L1]
    rcases hx with hx | hx | hx | hx
    · left; rw [hx]; group
    · right; left; rw [hx, negOne1_comm, mul_assoc, mul_inv_cancel, mul_one]
    · rw [hx]; rcases hconj_J g.1 hg with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rw [hx]
      have hcomm : g.1 * (negOne 1 * J1) * g.1⁻¹ = negOne 1 * (g.1 * J1 * g.1⁻¹) := by
        calc g.1 * (negOne 1 * J1) * g.1⁻¹ = (g.1 * negOne 1) * (J1 * g.1⁻¹) := by group
          _ = (negOne 1 * g.1) * (J1 * g.1⁻¹) := by rw [negOne1_comm]
          _ = negOne 1 * (g.1 * J1 * g.1⁻¹) := by group
      rw [hcomm]
      rcases hconj_J g.1 hg with h | h
      · rw [h]; exact Or.inr (Or.inr (Or.inr rfl))
      · rw [h, ← mul_assoc, negOne1_mul_negOne1, one_mul]; exact Or.inr (Or.inr (Or.inl rfl))⟩
  let Z4 : Subgroup H4 :=
    { carrier := {x : H4 | x.1.1 = 1 ∨ x.1.1 = negOne 1}
      one_mem' := Or.inl rfl
      mul_mem' := fun {x y} hx hy => by
        change x.1.1 * y.1.1 = 1 ∨ x.1.1 * y.1.1 = negOne 1
        rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy]
        · left; simp
        · right; simp
        · right; simp
        · left; exact negOne1_mul_negOne1
      inv_mem' := fun {x} hx => by
        have hinv_neg : (negOne 1)⁻¹ = negOne 1 := inv_eq_of_mul_eq_one_right negOne1_mul_negOne1
        change x.1.1⁻¹ = 1 ∨ x.1.1⁻¹ = negOne 1
        rcases hx with hx | hx <;> rw [hx]
        · left; simp
        · right; exact hinv_neg }
  have hZ4_norm : Z4.Normal := ⟨fun x hx g => by
    change g.1.1 * x.1.1 * g.1.1⁻¹ = 1 ∨ g.1.1 * x.1.1 * g.1.1⁻¹ = negOne 1
    rcases hx with hx | hx
    · left; rw [hx]; group
    · right; rw [hx, negOne1_comm, mul_assoc, mul_inv_cancel, mul_one]⟩
  -- Z4 ≃* C2
  have hZ4_iso : Z4 ≃* Multiplicative (ZMod 2) := by
    let t : Z4 := ⟨⟨⟨negOne 1, hn1_mem⟩, Or.inr (Or.inl rfl)⟩, Or.inr rfl⟩
    refine equivC2_of_gen t ?_ ?_ ?_
    · intro h; exact negOne_ne_one 1 (by omega) (congrArg (fun z : Z4 => z.1.1.1) h)
    · apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; exact negOne1_mul_negOne1
    · intro g; rcases g.2 with h | h
      · left; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; exact h
      · right; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; exact h
  -- H4 ⧸ Z4 ≃* C2
  have hH4_quot : (H4 ⧸ Z4) ≃* Multiplicative (ZMod 2) := by
    let jH4 : H4 := ⟨⟨J1, hJ1_mem⟩, Or.inr (Or.inr (Or.inl rfl))⟩
    let t : H4 ⧸ Z4 := QuotientGroup.mk jH4
    refine equivC2_of_gen t ?_ ?_ ?_
    · intro h
      rw [QuotientGroup.eq_one_iff] at h
      rcases h with h | h
      · have := congrArg (fun A : Sp 1 => A.1 a0 a0) h
        change J1.1 a0 a0 = (1 : Sp 1).1 a0 a0 at this
        have hJ := J1_entries
        rw [hJ.1] at this
        exact (by decide : (0 : ZMod 3) ≠ 1) (by simpa [a0] using this)
      · have := congrArg (fun A : Sp 1 => A.1 a0 a0) h
        change J1.1 a0 a0 = (negOne 1).1 a0 a0 at this
        have hJ := J1_entries
        rw [hJ.1] at this
        exact (by decide : (0 : ZMod 3) ≠ -1) (by simpa [negOne, a0] using this)
    · rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
      right; exact J1_mul_J1
    · intro q
      induction q using QuotientGroup.induction_on with | H x =>
      rcases x.2 with hx | hx | hx | hx
      · left; rw [QuotientGroup.eq_one_iff]; exact Or.inl hx
      · left; rw [QuotientGroup.eq_one_iff]; exact Or.inr hx
      · right; congr 1; apply Subtype.ext; apply Subtype.ext; exact hx
      · right; rw [QuotientGroup.eq]; change x.1.1⁻¹ * J1 = 1 ∨ x.1.1⁻¹ * J1 = negOne 1
        right
        have hinv : (negOne 1 * J1)⁻¹ = J1 := by
          apply inv_eq_of_mul_eq_one_right
          rw [mul_assoc, J1_mul_J1, negOne1_mul_negOne1]
        rw [hx, hinv, J1_mul_J1]
  -- Q8 ⧸ H4 ≃* C2
  have hQ8_quot : (Q8 ⧸ H4) ≃* Multiplicative (ZMod 2) := by
    let kQ8 : Q8 := ⟨K1, hK1_mem⟩
    let t : Q8 ⧸ H4 := QuotientGroup.mk kQ8
    refine equivC2_of_gen t ?_ ?_ ?_
    · intro h
      rw [QuotientGroup.eq_one_iff] at h
      have hK := K1_entries
      have hJ := J1_entries
      have hnJ := negOne_mul_entries J1
      rcases h with h | h | h | h
      · have := congrArg (fun A : Sp 1 => A.1 a0 b0) h
        change K1.1 a0 b0 = (1 : Sp 1).1 a0 b0 at this
        rw [hK.2.1] at this
        exact (by decide : (1 : ZMod 3) ≠ 0) (by simpa [a0, b0] using this)
      · have := congrArg (fun A : Sp 1 => A.1 a0 b0) h
        change K1.1 a0 b0 = (negOne 1).1 a0 b0 at this
        rw [hK.2.1] at this
        exact (by decide : (1 : ZMod 3) ≠ 0) (by simpa [negOne, a0, b0] using this)
      · have := congrArg (fun A : Sp 1 => A.1 a0 a0) h
        change K1.1 a0 a0 = J1.1 a0 a0 at this
        rw [hK.1, hJ.1] at this
        exact (by decide : (1 : ZMod 3) ≠ 0) this
      · have := congrArg (fun A : Sp 1 => A.1 a0 a0) h
        change K1.1 a0 a0 = (negOne 1 * J1).1 a0 a0 at this
        rw [hK.1, hnJ.1, hJ.1] at this
        exact (by decide : (1 : ZMod 3) ≠ -0) this
    · rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
      right; left; exact K1_mul_K1
    · intro q
      induction q using QuotientGroup.induction_on with | H x =>
      rcases (mem_Q8_iff_eight x.1).mp x.2 with hx | hx | hx | hx | hx | hx | hx | hx
      · left; rw [QuotientGroup.eq_one_iff]; exact Or.inl hx
      · left; rw [QuotientGroup.eq_one_iff]; exact Or.inr (Or.inl hx)
      · left; rw [QuotientGroup.eq_one_iff]; exact Or.inr (Or.inr (Or.inl hx))
      · left; rw [QuotientGroup.eq_one_iff]; exact Or.inr (Or.inr (Or.inr hx))
      · right; congr 1; apply Subtype.ext; exact hx
      · right; rw [QuotientGroup.eq]
        change x.1⁻¹ * K1 = 1 ∨ x.1⁻¹ * K1 = negOne 1 ∨ x.1⁻¹ * K1 = J1 ∨ x.1⁻¹ * K1 = negOne 1 * J1
        right; left
        have hinv : (negOne 1 * K1)⁻¹ = K1 := by
          apply inv_eq_of_mul_eq_one_right
          rw [mul_assoc, K1_mul_K1, negOne1_mul_negOne1]
        rw [hx, hinv, K1_mul_K1]
      · right; rw [QuotientGroup.eq]
        change x.1⁻¹ * K1 = 1 ∨ x.1⁻¹ * K1 = negOne 1 ∨ x.1⁻¹ * K1 = J1 ∨ x.1⁻¹ * K1 = negOne 1 * J1
        right; right; left
        have hinv : L1⁻¹ = negOne 1 * L1 :=
          inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, negOne1_comm, mul_assoc, L1_mul_L1, negOne1_mul_negOne1])
        rw [hx, hinv, mul_assoc, L1_mul_K1, ← mul_assoc, negOne1_mul_negOne1, one_mul]
      · right; rw [QuotientGroup.eq]
        change x.1⁻¹ * K1 = 1 ∨ x.1⁻¹ * K1 = negOne 1 ∨ x.1⁻¹ * K1 = J1 ∨ x.1⁻¹ * K1 = negOne 1 * J1
        right; right; right
        have hinv : (negOne 1 * L1)⁻¹ = L1 := by
          apply inv_eq_of_mul_eq_one_right
          rw [mul_assoc, L1_mul_L1, negOne1_mul_negOne1]
        rw [hx, hinv, L1_mul_K1]
  -- Sp 1 ⧸ Q8 ≃* C3
  have hSp1_quot : (Sp 1 ⧸ Q8) ≃* Multiplicative (ZMod 3) := by
    let tp := transv 1 (pVec 1 0)
    let tq := transv 1 (qVec 1 0)
    let t : Sp 1 ⧸ Q8 := QuotientGroup.mk tp
    have htp3 : tp ^ 3 = 1 := by
      rw [_root_.pow_succ, _root_.pow_succ, pow_one]
      apply sp_ext_mulVec
      intro x
      rw [sp_mul_mulVec, sp_mul_mulVec, sp_one_mulVec, transv_mulVec, transv_mulVec, transv_mulVec]
      have h1 : omega 1 (x + omega 1 x (pVec 1 0) • pVec 1 0) (pVec 1 0) = omega 1 x (pVec 1 0) := by
        rw [omega_add_left, omega_smul_left, omega_self]; ring
      rw [h1]
      have h2 : omega 1 (x + omega 1 x (pVec 1 0) • pVec 1 0 + omega 1 x (pVec 1 0) • pVec 1 0) (pVec 1 0) =
          omega 1 x (pVec 1 0) := by
        rw [omega_add_left, omega_add_left, omega_smul_left, omega_self]; ring
      rw [h2]
      ext idx
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h3 : (3 : ZMod 3) = 0 := rfl
      linear_combination (omega 1 x (pVec 1 0) * pVec 1 0 idx) * h3
    have ht3 : t ^ 3 = 1 := by
      change (QuotientGroup.mk tp : Sp 1 ⧸ Q8) ^ 3 = 1
      rw [← QuotientGroup.mk_pow, htp3, QuotientGroup.mk_one]
    have ht1 : t ≠ 1 := by
      intro h
      rw [QuotientGroup.eq_one_iff] at h
      rcases h with h | h | htr
      · have := congrArg (fun A : Sp 1 => (A.1 *ᵥ qVec 1 0) a0) h
        rw [transv_mulVec, sp_one_mulVec, omega_skew, omega_p_q] at this
        simp [pVec, qVec, a0] at this
      · have := congrArg (fun A : Sp 1 => (A.1 *ᵥ qVec 1 0) a0) h
        rw [transv_mulVec, negOne_mulVec, omega_skew, omega_p_q] at this
        simp [pVec, qVec, a0] at this
      · have haa : tp.1 a0 a0 = 1 := by
          have := congrFun (transv_mulVec 1 (pVec 1 0) (pVec 1 0)) a0
          rw [omega_self] at this
          simpa [tp, pVec, a0, mulVec_single] using this
        have hbb : tp.1 b0 b0 = 1 := by
          have := congrFun (transv_mulVec 1 (pVec 1 0) (qVec 1 0)) b0
          rw [omega_skew, omega_p_q] at this
          simpa [tp, pVec, qVec, a0, b0, mulVec_single] using this
        rw [haa, hbb] at htr
        exact (by decide : (1 : ZMod 3) + 1 ≠ 0) htr
    have hq_eq_p : (QuotientGroup.mk tq : Sp 1 ⧸ Q8) = t := by
      rw [QuotientGroup.eq]
      right; right
      -- Show (tq⁻¹ * tp).1 has trace 0!
      have haa : (tq⁻¹ * tp).1 a0 a0 = 1 := by
        have h1 : (tq⁻¹ * tp).1 *ᵥ pVec 1 0 = pVec 1 0 - qVec 1 0 := by
          rw [sp_mul_mulVec, transv_mulVec, omega_self, zero_smul, add_zero,
            transv_inv_mulVec, omega_p_q]; simp
        have h2 := congrFun h1 a0
        simpa [pVec, qVec, a0, mulVec_single] using h2
      have hbb : (tq⁻¹ * tp).1 b0 b0 = -1 := by
        have h1 : (tq⁻¹ * tp).1 *ᵥ qVec 1 0 = -pVec 1 0 + 2 • qVec 1 0 := by
          rw [sp_mul_mulVec, transv_mulVec, omega_skew, omega_p_q]
          simp only [↓reduceIte, neg_one_smul]
          rw [transv_inv_mulVec, omega_add_left, omega_self, zero_add, omega_neg_left, omega_p_q]
          simp only [↓reduceIte, neg_one_smul, sub_neg_eq_add]
          ext idx; simp; ring
        have h2 := congrFun h1 b0
        have h2' : (tq⁻¹ * tp).1 b0 b0 = 2 := by
          simpa [pVec, qVec, b0, mulVec_single] using h2
        rw [h2']; decide
      rw [haa, hbb]; simp
    have hall : ∀ g : Sp 1 ⧸ Q8, g = 1 ∨ g = t ∨ g = t * t := by
      intro q
      induction q using QuotientGroup.induction_on with | H A =>
      have hA : A ∈ braidOddSubgroup 1 := by rw [braidOddSubgroup_eq_top 1]; trivial
      have hsub : ∀ B ∈ braidOddSubgroup 1,
          (QuotientGroup.mk B : Sp 1 ⧸ Q8) = 1 ∨
          (QuotientGroup.mk B : Sp 1 ⧸ Q8) = t ∨
          (QuotientGroup.mk B : Sp 1 ⧸ Q8) = t * t := by
        intro B hB
        unfold braidOddSubgroup at hB
        induction hB using Subgroup.closure_induction with
        | mem x hx =>
          rcases hx with ⟨i, rfl⟩
          fin_cases i
          · right; left; rfl
          · right; left; exact hq_eq_p
        | one => left; exact QuotientGroup.mk_one _
        | mul x y _ _ hx hy =>
          rw [QuotientGroup.mk_mul]
          have h3 : t * t * t = 1 := by simpa [_root_.pow_succ] using ht3
          rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy]
          · left; simp
          · right; left; simp
          · right; right; simp
          · right; left; simp
          · right; right; rfl
          · left; rw [← mul_assoc, h3]
          · right; right; simp
          · left; exact h3
          · right; left; calc (t * t) * (t * t) = (t * t * t) * t := by group
              _ = t := by rw [h3, one_mul]
        | inv x _ hx =>
          rw [QuotientGroup.mk_inv]
          have h3 : t * t * t = 1 := by simpa [_root_.pow_succ] using ht3
          rcases hx with hx | hx | hx <;> rw [hx]
          · left; simp
          · right; right; exact inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, h3])
          · right; left; exact inv_eq_of_mul_eq_one_right h3
      exact hsub A hA
    exact equivC3_of_gen t ht1 ht3 hall
  -- Combine: Z4 -> H4 -> Q8 -> Sp 1
  have h1 : HasCompositionFactors (QuotientGroup.mk' Z4).ker [SimpleFactor.C2] := by
    have hker : (QuotientGroup.mk' Z4).ker ≃* Z4 :=
      MulEquiv.subgroupCongr (QuotientGroup.ker_mk' Z4)
    exact hasCompositionFactors_simple .C2 isSimpleGroup_C2 (hker.trans hZ4_iso)
  have h2 : HasCompositionFactors (H4 ⧸ Z4) [SimpleFactor.C2] :=
    hasCompositionFactors_simple .C2 isSimpleGroup_C2 hH4_quot
  have hH4_cf : HasCompositionFactors H4 [.C2, .C2] :=
    hasCompositionFactors_of_exact (QuotientGroup.mk' Z4) (QuotientGroup.mk'_surjective Z4) h1 h2
  have hH4_ker : HasCompositionFactors (QuotientGroup.mk' H4).ker [.C2, .C2] :=
    hasCompositionFactors_of_mulEquiv (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' H4)) hH4_cf
  have hQ8_q_cf : HasCompositionFactors (Q8 ⧸ H4) [SimpleFactor.C2] :=
    hasCompositionFactors_simple .C2 isSimpleGroup_C2 hQ8_quot
  have hQ8_cf : HasCompositionFactors Q8 [.C2, .C2, .C2] :=
    hasCompositionFactors_of_exact (QuotientGroup.mk' H4) (QuotientGroup.mk'_surjective H4) hH4_ker hQ8_q_cf
  have hQ8_ker : HasCompositionFactors (QuotientGroup.mk' Q8).ker [.C2, .C2, .C2] :=
    hasCompositionFactors_of_mulEquiv (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' Q8)) hQ8_cf
  have hSp1_q_cf : HasCompositionFactors (Sp 1 ⧸ Q8) [SimpleFactor.C3] :=
    hasCompositionFactors_simple .C3 isSimpleGroup_C3 hSp1_quot
  exact hasCompositionFactors_of_exact (QuotientGroup.mk' Q8) (QuotientGroup.mk'_surjective Q8) hQ8_ker hSp1_q_cf

/-- Composition factors of `Sp m` for `m ≥ 2`: `[C2, psp m]`. -/
theorem hasCompositionFactors_Sp_ge2 (m : ℕ) (hm : 2 ≤ m) :
    HasCompositionFactors (Sp m) [.C2, .psp m] := by
  have hker : HasCompositionFactors (QuotientGroup.mk' (Subgroup.center (Sp m))).ker [SimpleFactor.C2] := by
    have e := (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' (Subgroup.center (Sp m)))).trans
      (centerEquivC2 m (by omega))
    exact hasCompositionFactors_simple .C2 isSimpleGroup_C2 e
  have hq : HasCompositionFactors (PSp m) [SimpleFactor.psp m] :=
    hasCompositionFactors_simple (.psp m) (isSimpleGroup_PSp m hm) (MulEquiv.refl (PSp m))
  exact hasCompositionFactors_of_exact (QuotientGroup.mk' (Subgroup.center (Sp m)))
    (QuotientGroup.mk'_surjective _) hker hq

-- ============================================================================
-- PART 4C: Even case: braidEvenSubgroup (m + 1) = evenStab (m + 1)
--          and its composition factors
-- ============================================================================

def evenStab (m : ℕ) : Subgroup (Sp (m + 1)) where
  carrier := {A : Sp (m + 1) | A.1 *ᵥ pVec (m + 1) (Fin.last m) = pVec (m + 1) (Fin.last m)}
  one_mem' := sp_one_mulVec _
  mul_mem' {A B} hA hB := by
    change (A * B).1 *ᵥ pVec (m + 1) (Fin.last m) = _
    rw [sp_mul_mulVec, hB, hA]
  inv_mem' {A} hA := by
    change A⁻¹.1 *ᵥ pVec (m + 1) (Fin.last m) = _
    have := congrArg (A⁻¹.1 *ᵥ ·) hA
    rw [sp_inv_mul_mulVec] at this
    exact this.symm

def braidEvenSubgroup (m : ℕ) : Subgroup (Sp (m + 1)) :=
  Subgroup.closure (Set.range (fun i : Fin (2 * m + 1) =>
    transv (m + 1) (braidOddVec (m + 1) ⟨i.1, by omega⟩)))

lemma evenStab_row_last_inr {m : ℕ} (A : evenStab m) (x : V (m + 1)) :
    (A.1.1 *ᵥ x) (Sum.inr (Fin.last m)) = x (Sum.inr (Fin.last m)) := by
  have h := sp_omega A.1 (pVec (m + 1) (Fin.last m)) x
  rw [A.2] at h
  have hval : ∀ z : V (m + 1), omega (m + 1) (pVec (m + 1) (Fin.last m)) z = z (Sum.inr (Fin.last m)) := by
    intro z
    rw [omega_eq_sum, Fin.sum_univ_castSucc]
    simp [pVec, (Fin.castSucc_lt_last _).ne]
  simpa [hval] using h

lemma evenStab_projV {m : ℕ} (A : evenStab m) (x : V m) :
    projV m (A.1.1 *ᵥ liftV m x) =
      (fun a b => A.1.1 (Sum.map Fin.castSucc Fin.castSucc a) (Sum.map Fin.castSucc Fin.castSucc b)) *ᵥ x := by
  ext (i | i) <;>
    simp [projV, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_castSucc, liftV]

lemma evenStab_liftV_inr_last {m : ℕ} (A : evenStab m) (x : V m) :
    (A.1.1 *ᵥ liftV m x) (Sum.inr (Fin.last m)) = 0 := by
  rw [evenStab_row_last_inr]
  simp [liftV]

def projEvenStab (m : ℕ) : evenStab m →* Sp m where
  toFun A :=
    ⟨Matrix.of (fun a b => A.1.1 (Sum.map Fin.castSucc Fin.castSucc a) (Sum.map Fin.castSucc Fin.castSucc b)), by
      rw [sp_mem_iff_omega]
      intro x y
      have h1 := sp_omega A.1 (liftV m x) (liftV m y)
      rw [omega_liftV] at h1
      rw [← h1, omega_eq_sum, omega_eq_sum, Fin.sum_univ_castSucc]
      rw [evenStab_liftV_inr_last A x, evenStab_liftV_inr_last A y]
      simp only [mul_zero, zero_mul, sub_self, add_zero]
      have hMx : (Matrix.of fun a b => A.1.1 (Sum.map Fin.castSucc Fin.castSucc a)
          (Sum.map Fin.castSucc Fin.castSucc b)) *ᵥ x = projV m (A.1.1 *ᵥ liftV m x) :=
        (evenStab_projV A x).symm
      have hMy : (Matrix.of fun a b => A.1.1 (Sum.map Fin.castSucc Fin.castSucc a)
          (Sum.map Fin.castSucc Fin.castSucc b)) *ᵥ y = projV m (A.1.1 *ᵥ liftV m y) :=
        (evenStab_projV A y).symm
      rw [hMx, hMy]
      rfl⟩
  map_one' := by
    apply Subtype.ext
    ext (i | i) (j | j) <;> simp [Matrix.one_apply, Fin.castSucc_inj]
  map_mul' A B := by
    apply sp_ext_mulVec
    intro x
    let MA : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 3) :=
      Matrix.of fun a b => A.1.1 (Sum.map Fin.castSucc Fin.castSucc a) (Sum.map Fin.castSucc Fin.castSucc b)
    let MB : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 3) :=
      Matrix.of fun a b => B.1.1 (Sum.map Fin.castSucc Fin.castSucc a) (Sum.map Fin.castSucc Fin.castSucc b)
    let MAB : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 3) :=
      Matrix.of fun a b => (A * B).1.1 (Sum.map Fin.castSucc Fin.castSucc a) (Sum.map Fin.castSucc Fin.castSucc b)
    have hAB : MAB *ᵥ x = projV m ((A * B).1.1 *ᵥ liftV m x) := (evenStab_projV (A * B) x).symm
    have hA : ∀ z, projV m (A.1.1 *ᵥ liftV m z) = MA *ᵥ z := evenStab_projV A
    have hB : ∀ z, projV m (B.1.1 *ᵥ liftV m z) = MB *ᵥ z := evenStab_projV B
    change MAB *ᵥ x = (MA * MB) *ᵥ x
    rw [← Matrix.mulVec_mulVec, hAB, show (A * B).1 = A.1 * B.1 from rfl, sp_mul_mulVec]
    have hBx : B.1.1 *ᵥ liftV m x =
        liftV m (projV m (B.1.1 *ᵥ liftV m x)) +
          ((B.1.1 *ᵥ liftV m x) (Sum.inl (Fin.last m))) • pVec (m + 1) (Fin.last m) := by
      ext (j | j)
      · by_cases hj : j.1 < m
        · have hne : (Sum.inl j : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inl (Fin.last m) := fun h => by
            have := congrArg Fin.val (Sum.inl.inj h); simp [Fin.val_last] at this; omega
          simp [liftV, projV, pVec, hj, hne]
        · have hlast : j = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
          rw [hlast]; simp [liftV, pVec]
      · by_cases hj : j.1 < m
        · simp [liftV, projV, pVec, hj]
        · have hlast : j = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
          rw [hlast, evenStab_liftV_inr_last B x]; simp [liftV, pVec]
    rw [hBx, mulVec_add, mulVec_smul, A.2]
    have hproj_add : projV m (A.1.1 *ᵥ liftV m (projV m (B.1.1 *ᵥ liftV m x)) +
        ((B.1.1 *ᵥ liftV m x) (Sum.inl (Fin.last m))) • pVec (m + 1) (Fin.last m)) =
        projV m (A.1.1 *ᵥ liftV m (projV m (B.1.1 *ᵥ liftV m x))) := by
      ext (i | i) <;> simp [projV, pVec, (Fin.castSucc_lt_last _).ne]
    rw [hproj_add, hA, hB]

lemma liftSp_mem_evenStab (m : ℕ) (A : Sp m) : liftSp m A ∈ evenStab m := by
  change (liftSp m A).1 *ᵥ pVec (m + 1) (Fin.last m) = pVec (m + 1) (Fin.last m)
  have hp : projV m (pVec (m + 1) (Fin.last m)) = 0 := by
    ext (j | j) <;> simp [projV, pVec, (Fin.castSucc_lt_last _).ne]
  ext (i | i)
  · change (liftSpMat m A.1 *ᵥ pVec (m + 1) (Fin.last m)) (Sum.inl i) = _
    rw [liftSpMat_mulVec_inl]
    by_cases hi : i.1 < m
    · have hne : (Sum.inl i : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inl (Fin.last m) := fun h => by
        have := congrArg Fin.val (Sum.inl.inj h); simp [Fin.val_last] at this; omega
      rw [dif_pos hi, hp, mulVec_zero, Pi.zero_apply]
      simp [pVec, hne]
    · rw [dif_neg hi]
  · change (liftSpMat m A.1 *ᵥ pVec (m + 1) (Fin.last m)) (Sum.inr i) = _
    rw [liftSpMat_mulVec_inr]
    by_cases hi : i.1 < m
    · rw [dif_pos hi, hp, mulVec_zero, Pi.zero_apply]
      simp [pVec]
    · rw [dif_neg hi]

lemma projEvenStab_surjective (m : ℕ) : Function.Surjective (projEvenStab m) := by
  intro A
  refine ⟨⟨liftSp m A, liftSp_mem_evenStab m A⟩, ?_⟩
  apply Subtype.ext
  ext (i | i) (j | j) <;> simp [projEvenStab, liftSp, liftSpMat]

/-- Exact formula for every element of `(projEvenStab m).ker`. -/
lemma ker_projEvenStab_mulVec {m : ℕ} (A : (projEvenStab m).ker) (x : V (m + 1)) :
    let pm := pVec (m + 1) (Fin.last m)
    let qm := qVec (m + 1) (Fin.last m)
    let w := projV m (A.1.1.1 *ᵥ qm)
    let c := (A.1.1.1 *ᵥ qm) (Sum.inl (Fin.last m))
    A.1.1.1 *ᵥ x = x + (-omega (m + 1) x pm) • liftV m w +
      (-omega (m + 1) x (liftV m w) - c * omega (m + 1) x pm) • pm := by
  intro pm qm w c
  have hker : projEvenStab m A.1 = 1 := MonoidHom.mem_ker.mp A.2
  have hA_pm : A.1.1.1 *ᵥ pm = pm := A.1.2
  have hA_qm_inr : (A.1.1.1 *ᵥ qm) (Sum.inr (Fin.last m)) = 1 := by
    rw [evenStab_row_last_inr A.1 qm]; simp [qm, qVec]
  have hA_qm : A.1.1.1 *ᵥ qm = qm + liftV m w + c • pm := by
    ext (i | i)
    · by_cases hi : i.1 < m
      · have hne : (Sum.inl i : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inl (Fin.last m) := fun h => by
          have := congrArg Fin.val (Sum.inl.inj h); simp [Fin.val_last] at this; omega
        simp [qm, qVec, liftV, w, projV, pm, pVec, hi, hne]
      · have hlast : i = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
        rw [hlast]; simp [qm, qVec, liftV, c, pm, pVec]
    · by_cases hi : i.1 < m
      · have hne : (Sum.inr i : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inr (Fin.last m) := fun h => by
          have := congrArg Fin.val (Sum.inr.inj h); simp [Fin.val_last] at this; omega
        simp [qm, qVec, liftV, w, projV, pm, pVec, hi, hne]
      · have hlast : i = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
        rw [hlast, hA_qm_inr]; simp [qm, qVec, liftV, pm, pVec]
  have hA_lift : ∀ u : V m, A.1.1.1 *ᵥ liftV m u =
      liftV m u + (-omega (m + 1) (liftV m u) (liftV m w)) • pm := by
    intro u
    have hproj : projV m (A.1.1.1 *ᵥ liftV m u) = u := by
      rw [evenStab_projV A.1 u]
      have h1 : (projEvenStab m A.1).1 = 1 := congrArg Subtype.val hker
      change (projEvenStab m A.1).1 *ᵥ u = u
      rw [h1, one_mulVec]
    have hcoef : (A.1.1.1 *ᵥ liftV m u) (Sum.inl (Fin.last m)) = -omega (m + 1) (liftV m u) (liftV m w) := by
      have h1 := sp_omega A.1.1 (liftV m u) qm
      have h0 : omega (m + 1) (liftV m u) qm = 0 := by
        rw [omega_eq_sum, Fin.sum_univ_castSucc]; simp [liftV, qm, qVec, (Fin.castSucc_lt_last _).ne]
      rw [h0, hA_qm] at h1
      have hdec : A.1.1.1 *ᵥ liftV m u =
          liftV m u + ((A.1.1.1 *ᵥ liftV m u) (Sum.inl (Fin.last m))) • pm := by
        ext (i | i)
        · by_cases hi : i.1 < m
          · have hne : (Sum.inl i : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inl (Fin.last m) := fun h => by
              have := congrArg Fin.val (Sum.inl.inj h); simp [Fin.val_last] at this; omega
            have hu := congrFun hproj (Sum.inl ⟨i.1, hi⟩)
            simp only [projV] at hu
            simpa [liftV, pm, pVec, hi, hne] using hu
          · have hlast : i = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
            rw [hlast]; simp [liftV, pm, pVec]
        · by_cases hi : i.1 < m
          · have hu := congrFun hproj (Sum.inr ⟨i.1, hi⟩)
            simp only [projV] at hu
            simpa [liftV, pm, pVec, hi] using hu
          · have hlast : i = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
            rw [hlast, evenStab_liftV_inr_last A.1 u]; simp [liftV, pm, pVec]
      rw [hdec] at h1
      have hom_pm_qm : omega (m + 1) pm qm = 1 := by rw [omega_p_q]; simp
      have hom_pm_w : omega (m + 1) pm (liftV m w) = 0 := by
        rw [omega_eq_sum, Fin.sum_univ_castSucc]; simp [liftV, pm, pVec, (Fin.castSucc_lt_last _).ne]
      have hom_u_pm : omega (m + 1) (liftV m u) pm = 0 := by
        rw [omega_eq_sum, Fin.sum_univ_castSucc]; simp [liftV, pm, pVec, (Fin.castSucc_lt_last _).ne]
      simp only [omega_add_left, omega_add_right, omega_smul_left, omega_smul_right,
        h0, hom_pm_qm, hom_pm_w, hom_u_pm, omega_self, mul_zero, mul_one, add_zero, zero_add] at h1
      linear_combination h1
    ext (i | i)
    · by_cases hi : i.1 < m
      · have hne : (Sum.inl i : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inl (Fin.last m) := fun h => by
          have := congrArg Fin.val (Sum.inl.inj h); simp [Fin.val_last] at this; omega
        have hu := congrFun hproj (Sum.inl ⟨i.1, hi⟩)
        simp only [projV] at hu
        simpa [liftV, pm, pVec, hi, hne] using hu
      · have hlast : i = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
        rw [hlast, hcoef]; simp [liftV, pm, pVec]
    · by_cases hi : i.1 < m
      · have hu := congrFun hproj (Sum.inr ⟨i.1, hi⟩)
        simp only [projV] at hu
        simpa [liftV, pm, pVec, hi] using hu
      · have hlast : i = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
        rw [hlast, evenStab_liftV_inr_last A.1 u]; simp [liftV, pm, pVec]
  let u := projV m x
  let α := x (Sum.inl (Fin.last m))
  let β := x (Sum.inr (Fin.last m))
  have hx_dec : x = liftV m u + α • pm + β • qm := by
    ext (i | i)
    · by_cases hi : i.1 < m
      · have hne : (Sum.inl i : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inl (Fin.last m) := fun h => by
          have := congrArg Fin.val (Sum.inl.inj h); simp [Fin.val_last] at this; omega
        simp [liftV, u, projV, pm, qm, pVec, qVec, hi, hne]
      · have hlast : i = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
        rw [hlast]; simp [liftV, α, pm, qm, pVec, qVec]
    · by_cases hi : i.1 < m
      · have hne : (Sum.inr i : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inr (Fin.last m) := fun h => by
          have := congrArg Fin.val (Sum.inr.inj h); simp [Fin.val_last] at this; omega
        simp [liftV, u, projV, pm, qm, pVec, qVec, hi, hne]
      · have hlast : i = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
        rw [hlast]; simp [liftV, β, pm, qm, pVec, qVec]
  have hom_x_pm : omega (m + 1) x pm = -β := by
    rw [omega_eq_sum, Fin.sum_univ_castSucc]; simp [pm, pVec, β, (Fin.castSucc_lt_last _).ne]
  have hom_x_w : omega (m + 1) x (liftV m w) = omega (m + 1) (liftV m u) (liftV m w) := by
    rw [omega_eq_sum, omega_eq_sum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp [liftV, u, projV]
  rw [hom_x_pm, hom_x_w, neg_neg]
  conv_lhs => rw [hx_dec]
  rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, hA_lift u, hA_pm, hA_qm]
  conv_rhs => rw [hx_dec]
  ext idx
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Every `A ∈ (projEvenStab m).ker` is of the form `T_{pm}^k * heisElem pm (liftV w)`. -/
lemma transv_pm_pow_mulVec (m : ℕ) (k : ZMod 3) (x : V (m + 1)) :
    let pm := pVec (m + 1) (Fin.last m)
    ((transv (m + 1) pm) ^ k.val).1 *ᵥ x = x + (k * omega (m + 1) x pm) • pm := by
  intro pm
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by
    by_cases h0 : k = 0
    · exact Or.inl h0
    · rcases zmod3_eq_one_or_neg_one h0 with h1 | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
  rcases hk with rfl | rfl | rfl
  · rw [show (0 : ZMod 3).val = 0 from rfl, pow_zero, sp_one_mulVec]; simp
  · rw [show (1 : ZMod 3).val = 1 from rfl, pow_one, transv_mulVec]; simp
  · rw [show (2 : ZMod 3).val = 2 from rfl, _root_.pow_succ, pow_one, sp_mul_mulVec,
      transv_mulVec, transv_mulVec, omega_add_left, omega_smul_left, omega_self]
    ext idx; simp; ring

lemma ker_projEvenStab_eq_heis {m : ℕ} (A : (projEvenStab m).ker) :
    let pm := pVec (m + 1) (Fin.last m)
    let qm := qVec (m + 1) (Fin.last m)
    let w := projV m (A.1.1.1 *ᵥ qm)
    let c := (A.1.1.1 *ᵥ qm) (Sum.inl (Fin.last m))
    A.1.1 = (transv (m + 1) pm) ^ ((-c - 1 : ZMod 3).val) *
      heisElem (m + 1) pm (liftV m (-w)) := by
  intro pm qm w c
  apply sp_ext_mulVec
  intro x
  have h1 := ker_projEvenStab_mulVec A x
  dsimp only at h1
  rw [h1, sp_mul_mulVec, transv_pm_pow_mulVec]
  have hw_pm : omega (m + 1) (liftV m (-w)) pm = 0 := by
    rw [omega_eq_sum, Fin.sum_univ_castSucc]; simp [liftV, pm, pVec, (Fin.castSucc_lt_last _).ne]
  rw [heisElem_mulVec (m + 1) hw_pm x]
  have hlift_neg : liftV m (-w) = -liftV m w := by
    ext (i | i) <;> by_cases hi : i.1 < m <;> simp [liftV, hi]
  rw [hlift_neg]
  have hom_y : omega (m + 1) (x + omega (m + 1) x pm • -liftV m w +
      (omega (m + 1) x (-liftV m w) + omega (m + 1) x pm) • pm) pm = omega (m + 1) x pm := by
    rw [omega_add_left, omega_add_left, omega_smul_left, omega_smul_left, omega_neg_left,
      omega_self]
    have hwp : omega (m + 1) (liftV m w) pm = 0 := by
      rw [omega_eq_sum, Fin.sum_univ_castSucc]; simp [liftV, pm, pVec, (Fin.castSucc_lt_last _).ne]
    rw [hwp]; ring
  rw [hom_y, omega_neg_right]
  ext idx
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

/-- `braidEvenSubgroup m = evenStab m` for all `m : ℕ`. -/
theorem braidEvenSubgroup_eq_evenStab (m : ℕ) :
    braidEvenSubgroup m = evenStab m := by
  have hle : braidEvenSubgroup m ≤ evenStab m := by
    unfold braidEvenSubgroup
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    change (transv (m + 1) (braidOddVec (m + 1) ⟨i.1, by omega⟩)).1 *ᵥ pVec (m + 1) (Fin.last m) =
      pVec (m + 1) (Fin.last m)
    rw [transv_mulVec]
    have hom : omega (m + 1) (pVec (m + 1) (Fin.last m)) (braidOddVec (m + 1) ⟨i.1, by omega⟩) = 0 := by
      unfold braidOddVec
      by_cases hev : i.1 % 2 = 0
      · simp only [hev, ↓reduceDIte]
        by_cases h0 : i.1 / 2 = 0
        · simp only [h0, ↓reduceDIte]; exact omega_p_p (m + 1) _ _
        · simp only [h0, ↓reduceDIte, omega_sub_right, omega_p_p, sub_self]
      · simp only [hev, ↓reduceDIte]
        rw [omega_p_q]
        have hne : Fin.last m ≠ (⟨i.1 / 2, by omega⟩ : Fin (m + 1)) := fun h => by
          have := congrArg Fin.val h; simp [Fin.val_last] at this; omega
        simp [hne]
    rw [hom, zero_smul, add_zero]
  apply le_antisymm hle
  intro A hA
  let pm := pVec (m + 1) (Fin.last m)
  let qm := qVec (m + 1) (Fin.last m)
  -- First, liftSp m (Sp m) ≤ braidEvenSubgroup m!
  have hlift_mem : ∀ B : Sp m, liftSp m B ∈ braidEvenSubgroup m := by
    intro B
    have hB : B ∈ braidOddSubgroup m := by rw [braidOddSubgroup_eq_top m]; trivial
    unfold braidOddSubgroup at hB
    induction hB using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      rw [liftSp_transv, liftV_braidOddVec]
      exact Subgroup.subset_closure ⟨⟨i.1, by omega⟩, rfl⟩
    | one => rw [map_one]; exact one_mem _
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    | inv x _ hx => rw [map_inv]; exact inv_mem hx
  -- Next, show transv (m + 1) pm ∈ braidEvenSubgroup m AND heisElem (m + 1) pm (liftV m w) ∈ braidEvenSubgroup m!
  have hTpm_mem : transv (m + 1) pm ∈ braidEvenSubgroup m := by
    cases m with
    | zero =>
      have h0 : transv 1 (braidOddVec 1 ⟨0, by omega⟩) ∈ braidEvenSubgroup 0 :=
        Subgroup.subset_closure ⟨⟨0, by omega⟩, rfl⟩
      simpa [braidOddVec, pm] using h0
    | succ k =>
      let u0 : V (k + 1) := -(pVec (k + 1) (Fin.last k))
      have h_a_eq : liftV (k + 1) u0 + pm = braidOddVec (k + 2) ⟨2 * (k + 1), by omega⟩ := by
        unfold braidOddVec
        have hev : (2 * (k + 1)) % 2 = 0 := by omega
        have hne : ¬ (2 * (k + 1)) / 2 = 0 := by omega
        simp only [hev, hne, ↓reduceDIte]
        ext (j | j)
        · unfold liftV u0 pm pVec
          by_cases hj : j.1 < k + 1
          · simp only [hj, ↓reduceDIte, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.single_apply]
            have hlast : (Sum.inl j : Fin (k + 2) ⊕ Fin (k + 2)) ≠ Sum.inl (Fin.last (k + 1)) := fun h => by
              have := congrArg Fin.val (Sum.inl.inj h); simp [Fin.val_last] at this; omega
            have hlast' : (Sum.inl j : Fin (k + 2) ⊕ Fin (k + 2)) ≠ Sum.inl ⟨(2 * (k + 1)) / 2, by omega⟩ := fun h => by
              have := congrArg Fin.val (Sum.inl.inj h); dsimp only at this; omega
            have hiff : (Sum.inl (⟨j.1, hj⟩ : Fin (k + 1)) : Fin (k + 1) ⊕ Fin (k + 1)) =
                Sum.inl (Fin.last k) ↔
                (Sum.inl j : Fin (k + 2) ⊕ Fin (k + 2)) = Sum.inl ⟨(2 * (k + 1)) / 2 - 1, by omega⟩ := by
              simp [Fin.ext_iff, Fin.val_last]
            simp only [hlast, hlast', hiff, ↓reduceIte, add_zero, zero_sub]
          · have hjlast : j = Fin.last (k + 1) := Fin.ext (by simp [Fin.val_last]; omega)
            have h1 : (Sum.inl j : Fin (k + 2) ⊕ Fin (k + 2)) = Sum.inl ⟨(2 * (k + 1)) / 2, by omega⟩ :=
              congrArg Sum.inl (Fin.ext (by simp [hjlast, Fin.val_last]))
            have h2 : (Sum.inl j : Fin (k + 2) ⊕ Fin (k + 2)) ≠ Sum.inl ⟨(2 * (k + 1)) / 2 - 1, by omega⟩ := fun h => by
              have := congrArg Fin.val (Sum.inl.inj h); dsimp only at this; omega
            simp only [Pi.add_apply, Pi.sub_apply, pVec, Pi.single_apply]
            rw [dif_neg hj, if_pos (congrArg Sum.inl hjlast), if_pos h1, if_neg h2]
            ring
        · simp [liftV, u0, pm, pVec]
      have hTa : transv (k + 2) (liftV (k + 1) u0 + pm) ∈ braidEvenSubgroup (k + 1) := by
        rw [h_a_eq]
        exact Subgroup.subset_closure ⟨⟨2 * (k + 1), by omega⟩, rfl⟩
      have hTb : transv (k + 2) (liftV (k + 1) (-u0) + pm) ∈ braidEvenSubgroup (k + 1) := by
        have heq : (liftSp (k + 1) (negOne (k + 1))).1 *ᵥ (liftV (k + 1) u0 + pm) =
            liftV (k + 1) (-u0) + pm := by
          have h1 := liftSp_mulVec_liftV_add_pm (k + 1) (negOne (k + 1)) u0 1 0
          simp only [one_smul, zero_smul, add_zero, negOne_mulVec] at h1
          exact h1
        rw [← heq, ← transv_conj]
        exact mul_mem (mul_mem (hlift_mem _) hTa) (inv_mem (hlift_mem _))
      have hEu : heisElem (k + 2) pm (liftV (k + 1) u0) ∈ braidEvenSubgroup (k + 1) := by
        unfold heisElem
        refine mul_mem hTa (inv_mem ?_)
        rw [← liftSp_transv]
        exact hlift_mem (transv (k + 1) u0)
      have hEmu : heisElem (k + 2) pm (liftV (k + 1) (-u0)) ∈ braidEvenSubgroup (k + 1) := by
        unfold heisElem
        refine mul_mem hTb (inv_mem ?_)
        rw [← liftSp_transv]
        exact hlift_mem (transv (k + 1) (-u0))
      have hprod : heisElem (k + 2) pm (liftV (k + 1) u0) *
          heisElem (k + 2) pm (liftV (k + 1) (-u0)) = (transv (k + 2) pm)⁻¹ := by
        apply sp_ext_mulVec
        intro x
        have hu_pm : omega (k + 2) (liftV (k + 1) u0) pm = 0 := by
          rw [omega_eq_sum, Fin.sum_univ_castSucc]; simp [liftV, pm, pVec, (Fin.castSucc_lt_last _).ne]
        have hmu_pm : omega (k + 2) (liftV (k + 1) (-u0)) pm = 0 := by
          rw [omega_eq_sum, Fin.sum_univ_castSucc]; simp [liftV, pm, pVec, (Fin.castSucc_lt_last _).ne]
        rw [sp_mul_mulVec, heisElem_mulVec (k + 2) hmu_pm, heisElem_mulVec (k + 2) hu_pm,
          transv_inv_mulVec]
        have hlneg : liftV (k + 1) (-u0) = -liftV (k + 1) u0 := by ext (i | i) <;> by_cases hi : i.1 < k + 1 <;> simp [liftV, hi]
        rw [hlneg]
        have h1 : omega (k + 2) (x + omega (k + 2) x pm • -liftV (k + 1) u0 +
            (omega (k + 2) x (-liftV (k + 1) u0) + omega (k + 2) x pm) • pm) pm = omega (k + 2) x pm := by
          rw [omega_add_left, omega_add_left, omega_smul_left, omega_smul_left, omega_neg_left,
            hu_pm, omega_self]; ring
        have h2 : omega (k + 2) (x + omega (k + 2) x pm • -liftV (k + 1) u0 +
            (omega (k + 2) x (-liftV (k + 1) u0) + omega (k + 2) x pm) • pm) (liftV (k + 1) u0) =
            omega (k + 2) x (liftV (k + 1) u0) := by
          rw [omega_add_left, omega_add_left, omega_smul_left, omega_smul_left, omega_neg_left,
            omega_self, omega_skew (k + 2) pm, hu_pm]; ring
        rw [h1, h2, omega_neg_right]
        ext idx
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        have h3 : (3 : ZMod 3) = 0 := rfl
        linear_combination (omega (k + 2) x pm * pm idx) * h3
      have hinv_mem : (transv (k + 2) pm)⁻¹ ∈ braidEvenSubgroup (k + 1) := by
        rw [← hprod]; exact mul_mem hEu hEmu
      simpa using inv_mem hinv_mem
  have hheis_mem : ∀ w : V m, heisElem (m + 1) pm (liftV m w) ∈ braidEvenSubgroup m := by
    intro w
    by_cases hw : w = 0
    · have hl0 : liftV m (0 : V m) = 0 := by ext (i | i) <;> simp [liftV]
      rw [hw, hl0]
      unfold heisElem
      rw [zero_add, transv_zero, inv_one, mul_one]
      exact hTpm_mem
    · cases m with
      | zero => exfalso; apply hw; ext (i | i) <;> exact Fin.elim0 i
      | succ k =>
        let u0 : V (k + 1) := -(pVec (k + 1) (Fin.last k))
        have hu0_ne : u0 ≠ 0 := neg_ne_zero.mpr (pVec_ne_zero (k + 1) _)
        rcases Htr_trans_nonzero (k + 1) hu0_ne hw with ⟨g, _, hg⟩
        have h_a_eq : liftV (k + 1) u0 + pm = braidOddVec (k + 2) ⟨2 * (k + 1), by omega⟩ := by
          unfold braidOddVec
          have hev : (2 * (k + 1)) % 2 = 0 := by omega
          have hne : ¬ (2 * (k + 1)) / 2 = 0 := by omega
          simp only [hev, hne, ↓reduceDIte]
          ext (j | j)
          · unfold liftV u0 pm pVec
            by_cases hj : j.1 < k + 1
            · simp only [hj, ↓reduceDIte, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.single_apply]
              have hlast : (Sum.inl j : Fin (k + 2) ⊕ Fin (k + 2)) ≠ Sum.inl (Fin.last (k + 1)) := fun h => by
                have := congrArg Fin.val (Sum.inl.inj h); simp [Fin.val_last] at this; omega
              have hlast' : (Sum.inl j : Fin (k + 2) ⊕ Fin (k + 2)) ≠ Sum.inl ⟨(2 * (k + 1)) / 2, by omega⟩ := fun h => by
                have := congrArg Fin.val (Sum.inl.inj h); dsimp only at this; omega
              have hiff : (Sum.inl (⟨j.1, hj⟩ : Fin (k + 1)) : Fin (k + 1) ⊕ Fin (k + 1)) =
                  Sum.inl (Fin.last k) ↔
                  (Sum.inl j : Fin (k + 2) ⊕ Fin (k + 2)) = Sum.inl ⟨(2 * (k + 1)) / 2 - 1, by omega⟩ := by
                simp [Fin.ext_iff, Fin.val_last]
              simp only [hlast, hlast', hiff, ↓reduceIte, add_zero, zero_sub]
            · have hjlast : j = Fin.last (k + 1) := Fin.ext (by simp [Fin.val_last]; omega)
              have h1 : (Sum.inl j : Fin (k + 2) ⊕ Fin (k + 2)) = Sum.inl ⟨(2 * (k + 1)) / 2, by omega⟩ :=
                congrArg Sum.inl (Fin.ext (by simp [hjlast, Fin.val_last]))
              have h2 : (Sum.inl j : Fin (k + 2) ⊕ Fin (k + 2)) ≠ Sum.inl ⟨(2 * (k + 1)) / 2 - 1, by omega⟩ := fun h => by
                have := congrArg Fin.val (Sum.inl.inj h); dsimp only at this; omega
              simp only [Pi.add_apply, Pi.sub_apply, pVec, Pi.single_apply]
              rw [dif_neg hj, if_pos (congrArg Sum.inl hjlast), if_pos h1, if_neg h2]
              ring
          · simp [liftV, u0, pm, pVec]
        have hTa : transv (k + 2) (liftV (k + 1) u0 + pm) ∈ braidEvenSubgroup (k + 1) := by
          rw [h_a_eq]
          exact Subgroup.subset_closure ⟨⟨2 * (k + 1), by omega⟩, rfl⟩
        have hg_act : (liftSp (k + 1) g).1 *ᵥ (liftV (k + 1) u0 + pm) = liftV (k + 1) w + pm := by
          have h1 := liftSp_mulVec_liftV_add_pm (k + 1) g u0 1 0
          simp only [one_smul, zero_smul, add_zero, hg] at h1
          exact h1
        have hTw : transv (k + 2) (liftV (k + 1) w + pm) ∈ braidEvenSubgroup (k + 1) := by
          rw [← hg_act, ← transv_conj]
          exact mul_mem (mul_mem (hlift_mem g) hTa) (inv_mem (hlift_mem g))
        unfold heisElem
        refine mul_mem hTw (inv_mem ?_)
        rw [← liftSp_transv]
        exact hlift_mem (transv (k + 1) w)
  -- Finally, decompose A = K_part * liftSp (projEvenStab A)
  let B : Sp m := projEvenStab m ⟨A, hA⟩
  let K_part : evenStab m := ⟨A, hA⟩ * ⟨liftSp m B, liftSp_mem_evenStab m B⟩⁻¹
  have hK_ker : K_part ∈ (projEvenStab m).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv]
    have hsec : projEvenStab m ⟨liftSp m B, liftSp_mem_evenStab m B⟩ = B := by
      apply Subtype.ext
      ext (i | i) (j | j) <;> simp [projEvenStab, liftSp, liftSpMat]
    rw [hsec, mul_inv_cancel]
  have hK_eq := ker_projEvenStab_eq_heis ⟨K_part, hK_ker⟩
  have hK_mem : K_part.1 ∈ braidEvenSubgroup m := by
    rw [hK_eq]
    exact mul_mem (pow_mem hTpm_mem _) (hheis_mem _)
  have hA_eq : A = K_part.1 * liftSp m B := by
    have : (⟨A, hA⟩ : evenStab m) = K_part * ⟨liftSp m B, liftSp_mem_evenStab m B⟩ := by
      simp [K_part]
    exact congrArg Subtype.val this
  rw [hA_eq]
  exact mul_mem hK_mem (hlift_mem B)

/-- Composition factors of `(projEvenStab m).ker`: `2*m + 1` copies of `C3`. -/
lemma heisElem_zero (m : ℕ) (p0 : V m) : heisElem m p0 0 = transv m p0 := by
  unfold heisElem; rw [zero_add, transv_zero, inv_one, mul_one]

noncomputable def kerProjToVec (m : ℕ) :
    (projEvenStab m).ker →* (Fin m ⊕ Fin m → Multiplicative (ZMod 3)) where
  toFun A a := Multiplicative.ofAdd (projV m (A.1.1.1 *ᵥ qVec (m + 1) (Fin.last m)) a)
  map_one' := by
    ext a
    have : projV m ((1 : Sp (m + 1)).1 *ᵥ qVec (m + 1) (Fin.last m)) a = 0 := by
      rw [sp_one_mulVec]; cases a <;> simp [projV, qVec, (Fin.castSucc_lt_last _).ne]
    change Multiplicative.ofAdd (projV m ((1 : Sp (m + 1)).1 *ᵥ qVec (m + 1) (Fin.last m)) a) = 1
    rw [this, ofAdd_zero]
  map_mul' A B := by
    ext a
    let pm := pVec (m + 1) (Fin.last m)
    let qm := qVec (m + 1) (Fin.last m)
    change Multiplicative.ofAdd (projV m ((A.1.1 * B.1.1).1 *ᵥ qm) a) =
      Multiplicative.ofAdd (projV m (A.1.1.1 *ᵥ qm) a) *
      Multiplicative.ofAdd (projV m (B.1.1.1 *ᵥ qm) a)
    rw [← ofAdd_add]
    congr 1
    rw [sp_mul_mulVec]
    have hB := ker_projEvenStab_mulVec B qm
    have hA := ker_projEvenStab_mulVec A (B.1.1.1 *ᵥ qm)
    dsimp only at hA hB
    have hom_q_p : omega (m + 1) qm pm = -1 := by rw [omega_skew, omega_p_q]; simp
    have hom_Bq_p : omega (m + 1) (B.1.1.1 *ᵥ qm) pm = -1 := by
      have := sp_omega B.1.1 qm pm
      rw [B.1.2, hom_q_p] at this; exact this
    rw [hA, hom_Bq_p]
    have hproj : projV m (B.1.1.1 *ᵥ qm + (- -1 : ZMod 3) • liftV m (projV m (A.1.1.1 *ᵥ qm)) +
        (-omega (m + 1) (B.1.1.1 *ᵥ qm) (liftV m (projV m (A.1.1.1 *ᵥ qm))) -
          (A.1.1.1 *ᵥ qm) (Sum.inl (Fin.last m)) * -1) • pm) a =
        projV m (B.1.1.1 *ᵥ qm) a + projV m (A.1.1.1 *ᵥ qm) a := by
      cases a with
      | inl i => simp [projV, liftV, pm, pVec, Fin.is_lt, (Fin.castSucc_lt_last _).ne]
      | inr i => simp [projV, liftV, pm, pVec, Fin.is_lt, (Fin.castSucc_lt_last _).ne]
    rw [hproj, add_comm]

lemma kerProjToVec_surjective (m : ℕ) : Function.Surjective (kerProjToVec m) := by
  intro f
  let pm := pVec (m + 1) (Fin.last m)
  let qm := qVec (m + 1) (Fin.last m)
  let w : V m := fun a => Multiplicative.toAdd (f a)
  let E : Sp (m + 1) := heisElem (m + 1) pm (liftV m (-w))
  have hw_pm : omega (m + 1) (liftV m (-w)) pm = 0 := by
    rw [omega_eq_sum, Fin.sum_univ_castSucc]; simp [liftV, pm, pVec, (Fin.castSucc_lt_last _).ne]
  have hE_stab : E ∈ evenStab m := by
    change E.1 *ᵥ pm = pm
    rw [heisElem_mulVec (m + 1) hw_pm, omega_self, omega_skew (m + 1) pm, hw_pm]
    simp
  have hE_ker : ⟨E, hE_stab⟩ ∈ (projEvenStab m).ker := by
    rw [MonoidHom.mem_ker]
    apply sp_ext_mulVec
    intro u
    rw [sp_one_mulVec]
    change (fun a b => E.1 (Sum.map Fin.castSucc Fin.castSucc a) (Sum.map Fin.castSucc Fin.castSucc b)) *ᵥ u = u
    rw [← evenStab_projV ⟨E, hE_stab⟩ u]
    rw [heisElem_mulVec (m + 1) hw_pm]
    have hu_pm : omega (m + 1) (liftV m u) pm = 0 := by
      rw [omega_eq_sum, Fin.sum_univ_castSucc]; simp [liftV, pm, pVec, (Fin.castSucc_lt_last _).ne]
    rw [hu_pm, zero_smul, add_zero, add_zero]
    ext (i | i) <;> simp [projV, liftV, pm, pVec, Fin.is_lt, (Fin.castSucc_lt_last _).ne]
  refine ⟨⟨⟨E, hE_stab⟩, hE_ker⟩, ?_⟩
  ext a
  change Multiplicative.ofAdd (projV m (E.1 *ᵥ qm) a) = f a
  rw [heisElem_mulVec (m + 1) hw_pm]
  have hom_q_p : omega (m + 1) qm pm = -1 := by rw [omega_skew, omega_p_q]; simp
  rw [hom_q_p]
  have hval : projV m (qm + (-1 : ZMod 3) • liftV m (-w) +
      (omega (m + 1) qm (liftV m (-w)) + -1) • pm) a = w a := by
    cases a with
    | inl i => simp [projV, liftV, pm, qm, pVec, qVec, Fin.is_lt, (Fin.castSucc_lt_last _).ne]
    | inr i => simp [projV, liftV, pm, qm, pVec, qVec, Fin.is_lt, (Fin.castSucc_lt_last _).ne]
  rw [hval]
  rfl

noncomputable def kerProjToVec_ker_equiv_C3 (m : ℕ) :
    (kerProjToVec m).ker ≃* Multiplicative (ZMod 3) := by
  let pm := pVec (m + 1) (Fin.last m)
  let qm := qVec (m + 1) (Fin.last m)
  have hTpm_stab : transv (m + 1) pm ∈ evenStab m := by
    change (transv (m + 1) pm).1 *ᵥ pm = pm
    rw [transv_mulVec, omega_self, zero_smul, add_zero]
  have hTpm_ker : ⟨transv (m + 1) pm, hTpm_stab⟩ ∈ (projEvenStab m).ker := by
    rw [MonoidHom.mem_ker]
    apply sp_ext_mulVec
    intro u
    rw [sp_one_mulVec]
    change (fun a b => (transv (m + 1) pm).1 (Sum.map Fin.castSucc Fin.castSucc a) (Sum.map Fin.castSucc Fin.castSucc b)) *ᵥ u = u
    rw [← evenStab_projV ⟨transv (m + 1) pm, hTpm_stab⟩ u]
    rw [transv_mulVec]
    have hu_pm : omega (m + 1) (liftV m u) pm = 0 := by
      rw [omega_eq_sum, Fin.sum_univ_castSucc]; simp [liftV, pm, pVec, (Fin.castSucc_lt_last _).ne]
    rw [hu_pm, zero_smul, add_zero]
    ext (i | i) <;> simp [projV, liftV]
  have hTpm_ker2 : ⟨⟨transv (m + 1) pm, hTpm_stab⟩, hTpm_ker⟩ ∈ (kerProjToVec m).ker := by
    rw [MonoidHom.mem_ker]
    ext a
    change Multiplicative.ofAdd (projV m ((transv (m + 1) pm).1 *ᵥ qm) a) = 1
    rw [transv_mulVec]
    have : projV m (qm + omega (m + 1) qm pm • pm) a = 0 := by
      cases a <;> simp [projV, pm, qm, pVec, qVec, (Fin.castSucc_lt_last _).ne]
    rw [this, ofAdd_zero]
  let t : (kerProjToVec m).ker := ⟨⟨⟨transv (m + 1) pm, hTpm_stab⟩, hTpm_ker⟩, hTpm_ker2⟩
  have hval_inj : Function.Injective (fun z : (kerProjToVec m).ker => z.1.1.1) :=
    fun a b h => Subtype.ext (Subtype.ext (Subtype.ext h))
  have ht_val : t.1.1.1 = transv (m + 1) pm := rfl
  have ht2_val : (t * t).1.1.1 = transv (m + 1) pm * transv (m + 1) pm := rfl
  have h1_val : (1 : (kerProjToVec m).ker).1.1.1 = 1 := rfl
  have hTpm3 : (transv (m + 1) pm) ^ 3 = 1 := by
    apply sp_ext_mulVec; intro x
    rw [_root_.pow_succ, _root_.pow_succ, pow_one, sp_mul_mulVec, sp_mul_mulVec, sp_one_mulVec,
      transv_mulVec, transv_mulVec, transv_mulVec]
    have h1 : omega (m + 1) (x + omega (m + 1) x pm • pm) pm = omega (m + 1) x pm := by
      rw [omega_add_left, omega_smul_left, omega_self]; ring
    rw [h1]
    have h2 : omega (m + 1) (x + omega (m + 1) x pm • pm + omega (m + 1) x pm • pm) pm =
        omega (m + 1) x pm := by
      rw [omega_add_left, omega_add_left, omega_smul_left, omega_self]; ring
    rw [h2]
    ext idx; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h30 : (3 : ZMod 3) = 0 := rfl
    linear_combination (omega (m + 1) x pm * pm idx) * h30
  refine equivC3_of_gen t ?_ ?_ ?_
  · intro h
    have h1 := congrArg (fun z : (kerProjToVec m).ker => (z.1.1.1.1 *ᵥ qm) (Sum.inl (Fin.last m))) h
    change ((transv (m + 1) pm).1 *ᵥ qm) (Sum.inl (Fin.last m)) =
      ((1 : Sp (m + 1)).1 *ᵥ qm) (Sum.inl (Fin.last m)) at h1
    rw [transv_mulVec, sp_one_mulVec, omega_skew, omega_p_q] at h1
    simp [pm, qm, pVec, qVec] at h1
  · exact hval_inj hTpm3
  · intro g
    have hw0 : projV m (g.1.1.1.1 *ᵥ qm) = 0 := by
      ext a
      have h1 := congrFun (MonoidHom.mem_ker.mp g.2) a
      change Multiplicative.ofAdd (projV m (g.1.1.1.1 *ᵥ qm) a) = Multiplicative.ofAdd 0 at h1
      exact Multiplicative.ofAdd.injective h1
    have hge := ker_projEvenStab_eq_heis g.1
    dsimp only at hge
    rw [hw0] at hge
    have hl0 : liftV m (-(0 : V m)) = 0 := by ext (i | i) <;> simp [liftV]
    rw [hl0, heisElem_zero] at hge
    have hpow : ∀ c : ZMod 3,
        (transv (m + 1) pm) ^ c.val * transv (m + 1) pm = 1 ∨
        (transv (m + 1) pm) ^ c.val * transv (m + 1) pm = transv (m + 1) pm ∨
        (transv (m + 1) pm) ^ c.val * transv (m + 1) pm = transv (m + 1) pm * transv (m + 1) pm := by
      intro c
      have hv : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 := by have := c.val_lt; omega
      rcases hv with h | h | h
      · rw [h, pow_zero, one_mul]; exact Or.inr (Or.inl rfl)
      · rw [h, pow_one]; exact Or.inr (Or.inr rfl)
      · rw [h, show (transv (m + 1) pm) ^ 2 * transv (m + 1) pm = (transv (m + 1) pm) ^ 3 from (_root_.pow_succ _ 2).symm, hTpm3]
        exact Or.inl rfl
    rcases hpow (-(g.1.1.1.1 *ᵥ qm) (Sum.inl (Fin.last m)) - 1) with h1 | h1 | h1
    · left; exact hval_inj ((hge.trans h1).trans h1_val.symm)
    · right; left; exact hval_inj ((hge.trans h1).trans ht_val.symm)
    · right; right; exact hval_inj ((hge.trans h1).trans ht2_val.symm)

lemma hasCompositionFactors_ker_projEvenStab (m : ℕ) :
    HasCompositionFactors (projEvenStab m).ker (List.replicate (2 * m + 1) .C3) := by
  have h1 : HasCompositionFactors (kerProjToVec m).ker [SimpleFactor.C3] :=
    hasCompositionFactors_simple .C3 isSimpleGroup_C3 (kerProjToVec_ker_equiv_C3 m)
  have h2 : HasCompositionFactors (Fin m ⊕ Fin m → Multiplicative (ZMod 3))
      (List.replicate (2 * m) .C3) := by
    let eIdx : (Fin m ⊕ Fin m) ≃ Fin (2 * m) :=
      { toFun := fun a => match a with
          | Sum.inl i => ⟨i.1, by omega⟩
          | Sum.inr i => ⟨m + i.1, by omega⟩
        invFun := fun k => if h : k.1 < m then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - m, by omega⟩
        left_inv := fun a => by
          cases a with
          | inl i => simp
          | inr i =>
            have h : ¬ m + i.1 < m := by omega
            simp only [h, ↓reduceDIte]
            congr 1; exact Fin.ext (by simp)
        right_inv := fun k => by
          by_cases h : k.1 < m
          · simp [h]
          · simp only [h, ↓reduceDIte]
            exact Fin.ext (by dsimp only; omega) }
    let eGrp : (Fin m ⊕ Fin m → Multiplicative (ZMod 3)) ≃* (Fin (2 * m) → Multiplicative (ZMod 3)) :=
      { toFun := fun f k => f (eIdx.symm k)
        invFun := fun g a => g (eIdx a)
        left_inv := fun f => by ext a; simp
        right_inv := fun g => by ext k; simp
        map_mul' := fun _ _ => rfl }
    exact hasCompositionFactors_of_mulEquiv eGrp (hasCompositionFactors_fin_C3 (2 * m))
  have hrep : [SimpleFactor.C3] ++ List.replicate (2 * m) SimpleFactor.C3 =
      List.replicate (2 * m + 1) SimpleFactor.C3 := by
    rw [show 2 * m + 1 = (2 * m) + 1 from rfl]; rfl
  rw [← hrep]
  exact hasCompositionFactors_of_exact (kerProjToVec m) (kerProjToVec_surjective m) h1 h2

theorem hasCompositionFactors_evenStab (m : ℕ) {fs : List SimpleFactor}
    (hSp : HasCompositionFactors (Sp m) fs) :
    HasCompositionFactors (evenStab m) (List.replicate (2 * m + 1) .C3 ++ fs) :=
  hasCompositionFactors_of_exact (projEvenStab m) (projEvenStab_surjective m)
    (hasCompositionFactors_ker_projEvenStab m) hSp

def t3OfZMod (c : ZMod 3) : T3 :=
  if c = 0 then ⟨Equiv.swap 1 2, ⟨1, 2, by decide, rfl⟩⟩
  else if c = 1 then ⟨Equiv.swap 0 2, ⟨0, 2, by decide, rfl⟩⟩
  else ⟨Equiv.swap 0 1, ⟨0, 1, by decide, rfl⟩⟩

def zModOfT3 (x : T3) : ZMod 3 :=
  if x.1 0 = 0 then 0
  else if x.1 1 = 1 then 1
  else 2

lemma t3_cases (x : T3) :
    x = t3OfZMod 0 ∨ x = t3OfZMod 1 ∨ x = t3OfZMod 2 := by
  rcases x with ⟨σ, a, b, hab, rfl⟩
  fin_cases a <;> fin_cases b
  · exact (hab rfl).elim
  · right; right; apply Subtype.ext; change Equiv.swap (0 : Fin 3) 1 = Equiv.swap 0 1; rfl
  · right; left; apply Subtype.ext; change Equiv.swap (0 : Fin 3) 2 = Equiv.swap 0 2; rfl
  · right; right; apply Subtype.ext; change Equiv.swap (1 : Fin 3) 0 = Equiv.swap 0 1; exact Equiv.swap_comm 1 0
  · exact (hab rfl).elim
  · left; apply Subtype.ext; change Equiv.swap (1 : Fin 3) 2 = Equiv.swap 1 2; rfl
  · right; left; apply Subtype.ext; change Equiv.swap (2 : Fin 3) 0 = Equiv.swap 0 2; exact Equiv.swap_comm 2 0
  · left; apply Subtype.ext; change Equiv.swap (2 : Fin 3) 1 = Equiv.swap 1 2; exact Equiv.swap_comm 2 1
  · exact (hab rfl).elim

def t3Equiv : T3 ≃ ZMod 3 where
  toFun := zModOfT3
  invFun := t3OfZMod
  left_inv x := by
    rcases t3_cases x with rfl | rfl | rfl <;> apply Subtype.ext <;> decide
  right_inv c := by
    fin_cases c
    · change zModOfT3 (t3OfZMod 0) = 0; decide
    · change zModOfT3 (t3OfZMod 1) = 1; decide
    · change zModOfT3 (t3OfZMod 2) = 2; decide

lemma t3Equiv_rackMul (x y : T3) :
    t3Equiv (rackMul x y) = 2 * t3Equiv x - t3Equiv y := by
  rcases t3_cases x with rfl | rfl | rfl <;>
  rcases t3_cases y with rfl | rfl | rfl <;>
  decide


lemma omega_pVec (m : ℕ) (v : V m) (k : Fin m) :
    omega m v (pVec m k) = -v (Sum.inr k) := by
  rw [omega_eq_sum, Finset.sum_eq_single k]
  · simp [pVec]
  · intro i _ hi; simp [pVec, hi]
  · intro h; exact (h (Finset.mem_univ k)).elim

lemma omega_qVec (m : ℕ) (v : V m) (k : Fin m) :
    omega m v (qVec m k) = v (Sum.inl k) := by
  rw [omega_eq_sum, Finset.sum_eq_single k]
  · simp [qVec]
  · intro i _ hi; simp [qVec, hi]
  · intro h; exact (h (Finset.mem_univ k)).elim

def linSigma (n i : ℕ) (hi : i + 1 < n) (x : Fin n → ZMod 3) : Fin n → ZMod 3 :=
  fun j =>
    if j.1 = i then 2 * x ⟨i, by omega⟩ - x ⟨i + 1, hi⟩
    else if j.1 = i + 1 then x ⟨i, by omega⟩
    else x j

def diffOf (n : ℕ) (x : Fin n → ZMod 3) (s : ℕ) (hs : s + 1 < n) : ZMod 3 :=
  x ⟨s, by omega⟩ - x ⟨s + 1, hs⟩

lemma diffOf_linSigma (n i : ℕ) (hi : i + 1 < n) (x : Fin n → ZMod 3)
    (s : ℕ) (hs : s + 1 < n) :
    diffOf n (linSigma n i hi x) s hs =
      if s + 1 = i then diffOf n x s hs - diffOf n x i hi
      else if s = i + 1 then diffOf n x s hs + diffOf n x i hi
      else diffOf n x s hs := by
  unfold diffOf linSigma
  by_cases h1 : s + 1 = i
  · have ha : s ≠ i := by omega
    have hb : s ≠ i + 1 := by omega
    have hs1 : (⟨s + 1, hs⟩ : Fin n) = ⟨i, by omega⟩ := Fin.ext h1
    rw [if_neg ha, if_neg hb, if_pos h1, if_pos h1, hs1]
    ring
  · by_cases h2 : s = i + 1
    · have ha : s ≠ i := by omega
      have hb : s + 1 ≠ i := by omega
      have hc : s + 1 ≠ i + 1 := by omega
      have hs0 : (⟨s, by omega⟩ : Fin n) = ⟨i + 1, hi⟩ := Fin.ext h2
      rw [if_neg ha, if_pos h2, if_neg hb, if_neg hc, if_neg h1, if_pos h2, hs0]
      ring
    · by_cases h3 : s = i
      · have ha : s + 1 = i + 1 := by omega
        have hb : s + 1 ≠ i := by omega
        have hs0 : (⟨s, by omega⟩ : Fin n) = ⟨i, by omega⟩ := Fin.ext h3
        have hs1 : (⟨s + 1, hs⟩ : Fin n) = ⟨i + 1, hi⟩ := Fin.ext ha
        rw [if_pos h3, if_neg hb, if_pos ha, if_neg h1, if_neg h2, hs0, hs1]
        ring
      · have hb : s + 1 ≠ i + 1 := by omega
        rw [if_neg h3, if_neg h2, if_neg h1, if_neg hb, if_neg h1, if_neg h2]

lemma sum_diff_tail (n : ℕ) (x : Fin (n + 1) → ZMod 3) (j : Fin (n + 1)) :
    x ⟨n, by omega⟩ + ∑ s : Fin n, (if j.1 ≤ s.1 then x ⟨s.1, by omega⟩ - x ⟨s.1 + 1, by omega⟩ else 0) = x j := by
  induction n with
  | zero =>
    have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
    rw [hj]; simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    by_cases hlast : j.1 = n + 1
    · have hj : j = ⟨n + 1, by omega⟩ := Fin.ext hlast
      rw [hj]
      have h0 : ∀ s : Fin n, ¬ n + 1 ≤ (s.castSucc : Fin (n + 1)).1 := fun s => by
        simp only [Fin.val_castSucc]; omega
      have h1 : ¬ n + 1 ≤ (Fin.last n : Fin (n + 1)).1 := by simp [Fin.val_last]
      simp only [h0, h1, ↓reduceIte, Finset.sum_const_zero, add_zero]
    · have hj_lt : j.1 < n + 1 := by omega
      have hle_n : j.1 ≤ (Fin.last n : Fin (n + 1)).1 := by simp [Fin.val_last]; omega
      simp only [hle_n, ↓reduceIte]
      have hih := ih (fun k : Fin (n + 1) => x k.castSucc) ⟨j.1, hj_lt⟩
      have hcast : ∀ s : Fin n, (s.castSucc : Fin (n + 1)).1 = s.1 := fun _ => rfl
      have hlast_val : (Fin.last n : Fin (n + 1)).1 = n := Fin.val_last n
      calc x ⟨n + 1, by omega⟩ +
            ((∑ s : Fin n, if j.1 ≤ (s.castSucc : Fin (n + 1)).1 then
                x ⟨(s.castSucc : Fin (n + 1)).1, by omega⟩ - x ⟨(s.castSucc : Fin (n + 1)).1 + 1, by omega⟩ else 0) +
              (x ⟨(Fin.last n : Fin (n + 1)).1, by omega⟩ - x ⟨(Fin.last n : Fin (n + 1)).1 + 1, by omega⟩))
          = (x ⟨n, by omega⟩ + ∑ s : Fin n, if j.1 ≤ s.1 then
              x ⟨s.1, by omega⟩ - x ⟨s.1 + 1, by omega⟩ else 0) := by
              simp only [hcast, hlast_val]; ring
        _ = x ⟨j.1, by omega⟩ := by simpa using hih
        _ = x j := congrArg x (Fin.ext rfl)

/-- Helper: telescoping sum of even differences. -/
lemma sum_le_succ_sub {m : ℕ} (f : Fin m → ZMod 3) (t : ℕ) (ht : t + 1 < m) :
    (∑ r : Fin m, if r.1 ≤ t + 1 then f r else 0) -
      (∑ r : Fin m, if r.1 ≤ t then f r else 0) = f ⟨t + 1, ht⟩ := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (⟨t + 1, ht⟩ : Fin m)]
  · have h1 : ¬ t + 1 ≤ t := by omega
    simp [h1]
  · intro r _ hr
    have hne : r.1 ≠ t + 1 := fun he => hr (Fin.ext he)
    by_cases hle : r.1 ≤ t
    · have hle' : r.1 ≤ t + 1 := by omega
      simp [hle, hle']
    · have hgt : ¬ r.1 ≤ t + 1 := by omega
      simp [hle, hgt]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma sum_le_zero {m : ℕ} (hm : 0 < m) (f : Fin m → ZMod 3) :
    (∑ r : Fin m, if r.1 ≤ 0 then f r else 0) = f ⟨0, hm⟩ := by
  rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
  · simp
  · intro r _ hr
    have hr0 : r.1 ≠ 0 := fun h => hr (Fin.ext h)
    have : ¬ r.1 ≤ 0 := by omega
    simp [this]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma sum_tele_fin {m : ℕ} (g : Fin m → ZMod 3) (t : ℕ) (ht : t < m) :
    ∑ r : Fin m, (if r.1 ≤ t then
      (if h0 : r.1 = 0 then -g ⟨0, by omega⟩ else g ⟨r.1 - 1, by omega⟩ - g r) else 0) =
      -g ⟨t, ht⟩ := by
  induction t with
  | zero =>
    rw [sum_le_zero ht]
    simp
  | succ t ih =>
    have h1 := sum_le_succ_sub (fun r : Fin m =>
      if h0 : r.1 = 0 then -g ⟨0, by omega⟩ else g ⟨r.1 - 1, by omega⟩ - g r) t ht
    have h2 := eq_add_of_sub_eq h1
    rw [h2, ih (by omega)]
    simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    ring

def fOddTo (m : ℕ) (x : Fin (2 * m + 1) → ZMod 3) : V m × ZMod 3 :=
  (fun a => match a with
    | Sum.inl k => x ⟨2 * k.1 + 1, by omega⟩ - x ⟨2 * k.1 + 2, by omega⟩
    | Sum.inr k => -∑ r : Fin m, if r.1 ≤ k.1 then x ⟨2 * r.1, by omega⟩ - x ⟨2 * r.1 + 1, by omega⟩ else 0,
   x ⟨2 * m, by omega⟩ + ∑ r : Fin m, (x ⟨2 * r.1, by omega⟩ - x ⟨2 * r.1 + 1, by omega⟩))

def fOddDiff (m : ℕ) (v : V m) (s : Fin (2 * m)) : ZMod 3 :=
  if h : s.1 % 2 = 1 then v (Sum.inl ⟨s.1 / 2, by omega⟩)
  else if h0 : s.1 / 2 = 0 then -v (Sum.inr ⟨0, by omega⟩)
  else v (Sum.inr ⟨s.1 / 2 - 1, by omega⟩) - v (Sum.inr ⟨s.1 / 2, by omega⟩)

def fOddInv (m : ℕ) (p : V m × ZMod 3) : Fin (2 * m + 1) → ZMod 3 :=
  fun j =>
    (p.2 + if hm : 0 < m then p.1 (Sum.inr ⟨m - 1, by omega⟩) else 0) +
      ∑ s : Fin (2 * m), if j.1 ≤ s.1 then fOddDiff m p.1 s else 0

lemma fOddDiff_eq_diff (m : ℕ) (x : Fin (2 * m + 1) → ZMod 3) (s : Fin (2 * m)) :
    fOddDiff m (fOddTo m x).1 s = x ⟨s.1, by omega⟩ - x ⟨s.1 + 1, by omega⟩ := by
  unfold fOddDiff fOddTo
  dsimp only
  by_cases hodd : s.1 % 2 = 1
  · simp only [hodd, ↓reduceDIte]
    have h1 : 2 * (s.1 / 2) + 1 = s.1 := by omega
    have h2 : 2 * (s.1 / 2) + 2 = s.1 + 1 := by omega
    congr 1 <;> exact congrArg x (Fin.ext (by omega))
  · simp only [hodd, ↓reduceDIte]
    by_cases h0 : s.1 / 2 = 0
    · simp only [h0, ↓reduceDIte]
      rw [sum_le_zero (by omega : 0 < m), neg_neg]
      have h1 : (⟨2 * 0, by omega⟩ : Fin (2 * m + 1)) = ⟨s.1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have h2 : (⟨2 * 0 + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨s.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [h1, h2]
    · simp only [h0, ↓reduceDIte]
      have hk : s.1 / 2 - 1 + 1 = s.1 / 2 := by omega
      have hsub := sum_le_succ_sub (fun r : Fin m => x ⟨2 * r.1, by omega⟩ - x ⟨2 * r.1 + 1, by omega⟩)
        (s.1 / 2 - 1) (by omega)
      have hsub' : (∑ r : Fin m, if r.1 ≤ s.1 / 2 then x ⟨2 * r.1, by omega⟩ - x ⟨2 * r.1 + 1, by omega⟩ else 0) -
          (∑ r : Fin m, if r.1 ≤ s.1 / 2 - 1 then x ⟨2 * r.1, by omega⟩ - x ⟨2 * r.1 + 1, by omega⟩ else 0) =
          x ⟨2 * (s.1 / 2), by omega⟩ - x ⟨2 * (s.1 / 2) + 1, by omega⟩ := by
        simpa [hk] using hsub
      calc -(∑ r : Fin m, if r.1 ≤ s.1 / 2 - 1 then x ⟨2 * r.1, by omega⟩ - x ⟨2 * r.1 + 1, by omega⟩ else 0) -
            (-(∑ r : Fin m, if r.1 ≤ s.1 / 2 then x ⟨2 * r.1, by omega⟩ - x ⟨2 * r.1 + 1, by omega⟩ else 0))
          = (∑ r : Fin m, if r.1 ≤ s.1 / 2 then x ⟨2 * r.1, by omega⟩ - x ⟨2 * r.1 + 1, by omega⟩ else 0) -
            (∑ r : Fin m, if r.1 ≤ s.1 / 2 - 1 then x ⟨2 * r.1, by omega⟩ - x ⟨2 * r.1 + 1, by omega⟩ else 0) := by ring
        _ = x ⟨2 * (s.1 / 2), by omega⟩ - x ⟨2 * (s.1 / 2) + 1, by omega⟩ := hsub'
        _ = x ⟨s.1, by omega⟩ - x ⟨s.1 + 1, by omega⟩ := by
            have h1 : (⟨2 * (s.1 / 2), by omega⟩ : Fin (2 * m + 1)) = ⟨s.1, by omega⟩ := Fin.ext (by dsimp only; omega)
            have h2 : (⟨2 * (s.1 / 2) + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨s.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [h1, h2]

def fOddEquiv (m : ℕ) : (Fin (2 * m + 1) → ZMod 3) ≃ (V m × ZMod 3) where
  toFun := fOddTo m
  invFun := fOddInv m
  left_inv x := by
    ext j
    unfold fOddInv
    have hlast_eq : (fOddTo m x).2 +
        (if hm : 0 < m then (fOddTo m x).1 (Sum.inr ⟨m - 1, by omega⟩) else 0) =
        x ⟨2 * m, by omega⟩ := by
      unfold fOddTo; dsimp only
      by_cases hm : 0 < m
      · simp only [hm, ↓reduceDIte]
        have hle : ∀ r : Fin m, r.1 ≤ m - 1 := fun r => by omega
        simp [hle]; ring
      · have hm0 : m = 0 := by omega
        subst hm0; simp
    rw [hlast_eq]
    have hsum : (∑ s : Fin (2 * m), if j.1 ≤ s.1 then fOddDiff m (fOddTo m x).1 s else 0) =
        ∑ s : Fin (2 * m), if j.1 ≤ s.1 then x ⟨s.1, by omega⟩ - x ⟨s.1 + 1, by omega⟩ else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> [exact fOddDiff_eq_diff m x s; rfl]
    rw [hsum]
    exact sum_diff_tail (2 * m) x j
  right_inv p := by
    have hstep : ∀ s : Fin (2 * m),
        fOddInv m p ⟨s.1, by omega⟩ - fOddInv m p ⟨s.1 + 1, by omega⟩ = fOddDiff m p.1 s := by
      intro s
      unfold fOddInv; dsimp only
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single s]
      · have h1 : ¬ s.1 + 1 ≤ s.1 := by omega
        simp [h1]
      · intro r _ hrs
        have hne : r.1 ≠ s.1 := fun he => hrs (Fin.ext he)
        by_cases hle : s.1 + 1 ≤ r.1
        · have hle' : s.1 ≤ r.1 := by omega
          simp [hle, hle']
        · have hgt : ¬ s.1 ≤ r.1 := by omega
          simp [hle, hgt]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rcases p with ⟨v, c⟩
    have heven_step : ∀ r : Fin m,
        fOddInv m (v, c) ⟨2 * r.1, by omega⟩ - fOddInv m (v, c) ⟨2 * r.1 + 1, by omega⟩ =
        if h0 : r.1 = 0 then -v (Sum.inr ⟨0, by omega⟩)
        else v (Sum.inr ⟨r.1 - 1, by omega⟩) - v (Sum.inr r) := by
      intro r
      rw [hstep ⟨2 * r.1, by omega⟩]
      unfold fOddDiff
      have hne : ¬ (2 * r.1) % 2 = 1 := by omega
      simp only [hne, ↓reduceDIte]
      have hdiv : (2 * r.1) / 2 = r.1 := by omega
      by_cases h0 : r.1 = 0
      · simp [hdiv, h0]
      · simp only [hdiv, h0, ↓reduceDIte]
    ext (k | k)
    · change fOddInv m (v, c) ⟨2 * k.1 + 1, by omega⟩ - fOddInv m (v, c) ⟨2 * k.1 + 2, by omega⟩ = v (Sum.inl k)
      rw [hstep ⟨2 * k.1 + 1, by omega⟩]
      unfold fOddDiff
      have hodd : (2 * k.1 + 1) % 2 = 1 := by omega
      simp only [hodd, ↓reduceDIte]
      exact congrArg (fun idx => v (Sum.inl idx)) (Fin.ext (by dsimp; omega))
    · change -∑ r : Fin m, (if r.1 ≤ k.1 then fOddInv m (v, c) ⟨2 * r.1, by omega⟩ - fOddInv m (v, c) ⟨2 * r.1 + 1, by omega⟩ else 0) = v (Sum.inr k)
      have hcongr : ∑ r : Fin m, (if r.1 ≤ k.1 then fOddInv m (v, c) ⟨2 * r.1, by omega⟩ - fOddInv m (v, c) ⟨2 * r.1 + 1, by omega⟩ else 0) =
          ∑ r : Fin m, (if r.1 ≤ k.1 then (if h0 : r.1 = 0 then -v (Sum.inr ⟨0, by omega⟩) else v (Sum.inr ⟨r.1 - 1, by omega⟩) - v (Sum.inr r)) else 0) :=
        Finset.sum_congr rfl fun r _ => by
          by_cases hr : r.1 ≤ k.1
          · simp only [hr, ↓reduceIte]; exact heven_step r
          · simp only [hr, ↓reduceIte]
      rw [hcongr, sum_tele_fin (fun r => v (Sum.inr r)) k.1 k.2, neg_neg]
    · change fOddInv m (v, c) ⟨2 * m, by omega⟩ +
        ∑ r : Fin m, (fOddInv m (v, c) ⟨2 * r.1, by omega⟩ - fOddInv m (v, c) ⟨2 * r.1 + 1, by omega⟩) = c
      have hlast : fOddInv m (v, c) ⟨2 * m, by omega⟩ =
          c + if hm : 0 < m then v (Sum.inr ⟨m - 1, by omega⟩) else 0 := by
        unfold fOddInv; dsimp only
        have h0 : ∀ s : Fin (2 * m), ¬ 2 * m ≤ s.1 := fun s => by omega
        simp [h0]
      rw [hlast]
      by_cases hm : 0 < m
      · simp only [hm, ↓reduceDIte]
        have hsum : ∑ r : Fin m, (fOddInv m (v, c) ⟨2 * r.1, by omega⟩ - fOddInv m (v, c) ⟨2 * r.1 + 1, by omega⟩) =
            ∑ r : Fin m, (if r.1 ≤ m - 1 then (if h0 : r.1 = 0 then -v (Sum.inr ⟨0, by omega⟩) else v (Sum.inr ⟨r.1 - 1, by omega⟩) - v (Sum.inr r)) else 0) :=
          Finset.sum_congr rfl fun r _ => by
            have hle : r.1 ≤ m - 1 := by omega
            simp only [hle, ↓reduceIte]
            exact heven_step r
        rw [hsum, sum_tele_fin (fun r => v (Sum.inr r)) (m - 1) (by omega)]
        ring
      · have hm0 : m = 0 := by omega
        subst hm0; simp

/-- Action of `linSigma` under `fOddTo`: exact symplectic transvection on `V m` and identity on `ZMod 3`. -/
lemma fOddTo_linSigma (m i : ℕ) (hi : i + 1 < 2 * m + 1) (x : Fin (2 * m + 1) → ZMod 3) :
    fOddTo m (linSigma (2 * m + 1) i hi x) =
      ((fOddTo m x).1 + omega m (fOddTo m x).1 (braidOddVec m ⟨i, by omega⟩) • braidOddVec m ⟨i, by omega⟩,
       (fOddTo m x).2) := by
  have hom_val : omega m (fOddTo m x).1 (braidOddVec m ⟨i, by omega⟩) = diffOf (2 * m + 1) x i hi := by
    have hd := fOddDiff_eq_diff m x ⟨i, by omega⟩
    unfold braidOddVec
    by_cases hev : i % 2 = 0
    · simp only [hev, ↓reduceDIte]
      have hodd : ¬ i % 2 = 1 := by omega
      unfold fOddDiff at hd
      simp only [hodd, ↓reduceDIte] at hd
      by_cases h0 : i / 2 = 0
      · simp only [h0, ↓reduceDIte] at hd ⊢
        rw [omega_pVec]
        exact hd
      · simp only [h0, ↓reduceDIte] at hd ⊢
        have hsub : omega m (fOddTo m x).1 (pVec m ⟨i / 2, by omega⟩ - pVec m ⟨i / 2 - 1, by omega⟩) =
            omega m (fOddTo m x).1 (pVec m ⟨i / 2, by omega⟩) -
            omega m (fOddTo m x).1 (pVec m ⟨i / 2 - 1, by omega⟩) := by
          unfold omega; rw [mulVec_sub, dotProduct_sub]; ring
        rw [hsub, omega_pVec, omega_pVec]
        calc -(fOddTo m x).1 (Sum.inr ⟨i / 2, by omega⟩) - -(fOddTo m x).1 (Sum.inr ⟨i / 2 - 1, by omega⟩)
            = (fOddTo m x).1 (Sum.inr ⟨i / 2 - 1, by omega⟩) - (fOddTo m x).1 (Sum.inr ⟨i / 2, by omega⟩) := by ring
          _ = x ⟨i, by omega⟩ - x ⟨i + 1, hi⟩ := hd
    · simp only [hev, ↓reduceDIte]
      have hodd : i % 2 = 1 := by omega
      unfold fOddDiff at hd
      simp only [hodd, ↓reduceDIte] at hd
      rw [omega_qVec]
      exact hd
  rw [hom_val]
  ext (k | k)
  · -- Sum.inl k
    change diffOf (2 * m + 1) (linSigma (2 * m + 1) i hi x) (2 * k.1 + 1) (by omega) =
      (fOddTo m x).1 (Sum.inl k) + diffOf (2 * m + 1) x i hi * braidOddVec m ⟨i, by omega⟩ (Sum.inl k)
    rw [diffOf_linSigma]
    change (if 2 * k.1 + 1 + 1 = i then diffOf (2 * m + 1) x (2 * k.1 + 1) (by omega) - diffOf (2 * m + 1) x i hi
        else if 2 * k.1 + 1 = i + 1 then diffOf (2 * m + 1) x (2 * k.1 + 1) (by omega) + diffOf (2 * m + 1) x i hi
        else diffOf (2 * m + 1) x (2 * k.1 + 1) (by omega)) =
      diffOf (2 * m + 1) x (2 * k.1 + 1) (by omega) + diffOf (2 * m + 1) x i hi * braidOddVec m ⟨i, by omega⟩ (Sum.inl k)
    unfold braidOddVec
    by_cases hev : i % 2 = 0
    · simp only [hev, ↓reduceDIte]
      by_cases h0 : i / 2 = 0
      · simp only [h0, ↓reduceDIte, pVec, Pi.single_apply]
        have hi0 : i = 0 := by omega
        by_cases hk0 : k.1 = 0
        · have hk : (Sum.inl k : Fin m ⊕ Fin m) = Sum.inl ⟨0, by omega⟩ := congrArg Sum.inl (Fin.ext hk0)
          have h1 : ¬ 2 * k.1 + 1 + 1 = i := by omega
          have h2 : 2 * k.1 + 1 = i + 1 := by omega
          rw [if_neg h1, if_pos h2, if_pos hk]; ring
        · have h1 : ¬ 2 * k.1 + 1 + 1 = i := by omega
          have h2 : ¬ 2 * k.1 + 1 = i + 1 := by omega
          have hne : (Sum.inl k : Fin m ⊕ Fin m) ≠ Sum.inl ⟨0, by omega⟩ := fun h => hk0 (congrArg Fin.val (Sum.inl.inj h))
          rw [if_neg h1, if_neg h2, if_neg hne]; ring
      · simp only [h0, ↓reduceDIte, Pi.sub_apply, pVec, Pi.single_apply]
        by_cases hk1 : k.1 = i / 2
        · have h1 : ¬ 2 * k.1 + 1 + 1 = i := by omega
          have h2 : 2 * k.1 + 1 = i + 1 := by omega
          have ha : (Sum.inl k : Fin m ⊕ Fin m) = Sum.inl ⟨i / 2, by omega⟩ := congrArg Sum.inl (Fin.ext hk1)
          have hb : (Sum.inl k : Fin m ⊕ Fin m) ≠ Sum.inl ⟨i / 2 - 1, by omega⟩ := fun h => by
            have := congrArg Fin.val (Sum.inl.inj h); dsimp only at this; omega
          rw [if_neg h1, if_pos h2, if_pos ha, if_neg hb]; ring
        · by_cases hk2 : k.1 = i / 2 - 1
          · have h1 : 2 * k.1 + 1 + 1 = i := by omega
            have ha : (Sum.inl k : Fin m ⊕ Fin m) ≠ Sum.inl ⟨i / 2, by omega⟩ := fun h => hk1 (congrArg Fin.val (Sum.inl.inj h))
            have hb : (Sum.inl k : Fin m ⊕ Fin m) = Sum.inl ⟨i / 2 - 1, by omega⟩ := congrArg Sum.inl (Fin.ext hk2)
            rw [if_pos h1, if_neg ha, if_pos hb]; ring
          · have h1 : ¬ 2 * k.1 + 1 + 1 = i := by omega
            have h2 : ¬ 2 * k.1 + 1 = i + 1 := by omega
            have ha : (Sum.inl k : Fin m ⊕ Fin m) ≠ Sum.inl ⟨i / 2, by omega⟩ := fun h => hk1 (congrArg Fin.val (Sum.inl.inj h))
            have hb : (Sum.inl k : Fin m ⊕ Fin m) ≠ Sum.inl ⟨i / 2 - 1, by omega⟩ := fun h => hk2 (congrArg Fin.val (Sum.inl.inj h))
            rw [if_neg h1, if_neg h2, if_neg ha, if_neg hb]; ring
    · simp only [hev, ↓reduceDIte, qVec, Pi.single_apply]
      have h1 : ¬ 2 * k.1 + 1 + 1 = i := by omega
      have h2 : ¬ 2 * k.1 + 1 = i + 1 := by omega
      rw [if_neg h1, if_neg h2]; simp
  · -- Sum.inr k
    change -∑ r : Fin m, (if r.1 ≤ k.1 then diffOf (2 * m + 1) (linSigma (2 * m + 1) i hi x) (2 * r.1) (by omega) else 0) =
      (-∑ r : Fin m, if r.1 ≤ k.1 then diffOf (2 * m + 1) x (2 * r.1) (by omega) else 0) +
      diffOf (2 * m + 1) x i hi * braidOddVec m ⟨i, by omega⟩ (Sum.inr k)
    have hsum_diff : (∑ r : Fin m, if r.1 ≤ k.1 then diffOf (2 * m + 1) (linSigma (2 * m + 1) i hi x) (2 * r.1) (by omega) else 0) -
        (∑ r : Fin m, if r.1 ≤ k.1 then diffOf (2 * m + 1) x (2 * r.1) (by omega) else 0) =
        -(diffOf (2 * m + 1) x i hi * braidOddVec m ⟨i, by omega⟩ (Sum.inr k)) := by
      rw [← Finset.sum_sub_distrib]
      unfold braidOddVec
      by_cases hev : i % 2 = 0
      · simp only [hev, ↓reduceDIte]
        have hzero : (if h0 : i / 2 = 0 then pVec m ⟨0, by omega⟩
            else pVec m ⟨i / 2, by omega⟩ - pVec m ⟨i / 2 - 1, by omega⟩) (Sum.inr k) = 0 := by
          split_ifs <;> simp [pVec]
        rw [hzero, mul_zero, neg_zero]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hle : r.1 ≤ k.1
        · simp only [hle, ↓reduceIte]
          rw [diffOf_linSigma]
          have h1 : ¬ 2 * r.1 + 1 = i := by omega
          have h2 : ¬ 2 * r.1 = i + 1 := by omega
          rw [if_neg h1, if_neg h2]; exact sub_self _
        · simp [hle]
      · simp only [hev, ↓reduceDIte, qVec, Pi.single_apply]
        have hterm : ∀ r : Fin m,
            (if r.1 ≤ k.1 then diffOf (2 * m + 1) (linSigma (2 * m + 1) i hi x) (2 * r.1) (by omega) else 0) -
            (if r.1 ≤ k.1 then diffOf (2 * m + 1) x (2 * r.1) (by omega) else 0) =
            (if r.1 ≤ k.1 ∧ r.1 = i / 2 then -diffOf (2 * m + 1) x i hi else 0) +
            (if r.1 ≤ k.1 ∧ r.1 = i / 2 + 1 then diffOf (2 * m + 1) x i hi else 0) := by
          intro r
          by_cases hle : r.1 ≤ k.1
          · simp only [hle, true_and, ↓reduceIte]
            rw [diffOf_linSigma]
            by_cases hr1 : r.1 = i / 2
            · have h1 : 2 * r.1 + 1 = i := by omega
              have hr2 : r.1 ≠ i / 2 + 1 := by omega
              rw [if_pos h1, if_pos hr1, if_neg hr2]; ring
            · by_cases hr2 : r.1 = i / 2 + 1
              · have h1 : ¬ 2 * r.1 + 1 = i := by omega
                have h2 : 2 * r.1 = i + 1 := by omega
                rw [if_neg h1, if_pos h2, if_neg hr1, if_pos hr2]; ring
              · have h1 : ¬ 2 * r.1 + 1 = i := by omega
                have h2 : ¬ 2 * r.1 = i + 1 := by omega
                rw [if_neg h1, if_neg h2, if_neg hr1, if_neg hr2]; ring
          · simp [hle]
        rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_add_distrib]
        have hs1 : ∑ r : Fin m, (if r.1 ≤ k.1 ∧ r.1 = i / 2 then -diffOf (2 * m + 1) x i hi else 0) =
            if i / 2 ≤ k.1 then -diffOf (2 * m + 1) x i hi else 0 := by
          rw [Finset.sum_eq_single (⟨i / 2, by omega⟩ : Fin m)]
          · simp
          · intro r _ hr
            have : r.1 ≠ i / 2 := fun h => hr (Fin.ext h)
            simp [this]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hs2 : ∑ r : Fin m, (if r.1 ≤ k.1 ∧ r.1 = i / 2 + 1 then diffOf (2 * m + 1) x i hi else 0) =
            if i / 2 + 1 ≤ k.1 then diffOf (2 * m + 1) x i hi else 0 := by
          by_cases hlt : i / 2 + 1 < m
          · rw [Finset.sum_eq_single (⟨i / 2 + 1, hlt⟩ : Fin m)]
            · simp
            · intro r _ hr
              have : r.1 ≠ i / 2 + 1 := fun h => hr (Fin.ext h)
              simp [this]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · have hfalse : ¬ i / 2 + 1 ≤ k.1 := by omega
            simp only [hfalse, ↓reduceIte]
            refine Finset.sum_eq_zero fun r _ => ?_
            have : ¬ r.1 = i / 2 + 1 := by omega
            simp [this]
        rw [hs1, hs2]
        by_cases hkeq : k.1 = i / 2
        · have h1 : i / 2 ≤ k.1 := by omega
          have h2 : ¬ i / 2 + 1 ≤ k.1 := by omega
          have hk' : (Sum.inr k : Fin m ⊕ Fin m) = Sum.inr ⟨i / 2, by omega⟩ := congrArg Sum.inr (Fin.ext hkeq)
          simp [h1, h2, hk']
        · have hk' : (Sum.inr k : Fin m ⊕ Fin m) ≠ Sum.inr ⟨i / 2, by omega⟩ := fun h => hkeq (congrArg Fin.val (Sum.inr.inj h))
          by_cases hlt : i / 2 < k.1
          · have h1 : i / 2 ≤ k.1 := by omega
            have h2 : i / 2 + 1 ≤ k.1 := by omega
            simp [h1, h2, hk']
          · have h1 : ¬ i / 2 ≤ k.1 := by omega
            have h2 : ¬ i / 2 + 1 ≤ k.1 := by omega
            simp [h1, h2, hk']
    linear_combination -hsum_diff
  · -- second component c (invariant)
    change linSigma (2 * m + 1) i hi x ⟨2 * m, by omega⟩ +
        ∑ r : Fin m, diffOf (2 * m + 1) (linSigma (2 * m + 1) i hi x) (2 * r.1) (by omega) =
      x ⟨2 * m, by omega⟩ + ∑ r : Fin m, diffOf (2 * m + 1) x (2 * r.1) (by omega)
    by_cases hev : i % 2 = 0
    · have hlast : linSigma (2 * m + 1) i hi x ⟨2 * m, by omega⟩ = x ⟨2 * m, by omega⟩ := by
        unfold linSigma
        have h1 : 2 * m ≠ i := by omega
        have h2 : 2 * m ≠ i + 1 := by omega
        simp only [h1, h2, ↓reduceIte]
      rw [hlast]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [diffOf_linSigma]
      have h1 : ¬ 2 * r.1 + 1 = i := by omega
      have h2 : ¬ 2 * r.1 = i + 1 := by omega
      simp only [h1, h2, ↓reduceIte]
    · have hsum_diff : (∑ r : Fin m, diffOf (2 * m + 1) (linSigma (2 * m + 1) i hi x) (2 * r.1) (by omega)) -
          (∑ r : Fin m, diffOf (2 * m + 1) x (2 * r.1) (by omega)) =
          (if i / 2 + 1 < m then 0 else -diffOf (2 * m + 1) x i hi) := by
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ r : Fin m,
            diffOf (2 * m + 1) (linSigma (2 * m + 1) i hi x) (2 * r.1) (by omega) -
            diffOf (2 * m + 1) x (2 * r.1) (by omega) =
            (if r.1 = i / 2 then -diffOf (2 * m + 1) x i hi else 0) +
            (if r.1 = i / 2 + 1 then diffOf (2 * m + 1) x i hi else 0) := by
          intro r
          rw [diffOf_linSigma]
          by_cases hr1 : r.1 = i / 2
          · have h1 : 2 * r.1 + 1 = i := by omega
            have hr2 : r.1 ≠ i / 2 + 1 := by omega
            rw [if_pos h1, if_pos hr1, if_neg hr2]; ring
          · by_cases hr2 : r.1 = i / 2 + 1
            · have h1 : ¬ 2 * r.1 + 1 = i := by omega
              have h2 : 2 * r.1 = i + 1 := by omega
              rw [if_neg h1, if_pos h2, if_neg hr1, if_pos hr2]; ring
            · have h1 : ¬ 2 * r.1 + 1 = i := by omega
              have h2 : ¬ 2 * r.1 = i + 1 := by omega
              rw [if_neg h1, if_neg h2, if_neg hr1, if_neg hr2]; ring
        rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_add_distrib]
        have hs1 : ∑ r : Fin m, (if r.1 = i / 2 then -diffOf (2 * m + 1) x i hi else 0) =
            -diffOf (2 * m + 1) x i hi := by
          rw [Finset.sum_eq_single (⟨i / 2, by omega⟩ : Fin m)]
          · simp
          · intro r _ hr; simp [show r.1 ≠ i / 2 from fun h => hr (Fin.ext h)]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hs1]
        by_cases hlt : i / 2 + 1 < m
        · simp only [hlt, ↓reduceIte]
          have hs2 : ∑ r : Fin m, (if r.1 = i / 2 + 1 then diffOf (2 * m + 1) x i hi else 0) =
              diffOf (2 * m + 1) x i hi := by
            rw [Finset.sum_eq_single (⟨i / 2 + 1, hlt⟩ : Fin m)]
            · simp
            · intro r _ hr; simp [show r.1 ≠ i / 2 + 1 from fun h => hr (Fin.ext h)]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hs2]; ring
        · simp only [hlt, ↓reduceIte]
          have hs2 : ∑ r : Fin m, (if r.1 = i / 2 + 1 then diffOf (2 * m + 1) x i hi else 0) = 0 :=
            Finset.sum_eq_zero fun r _ => by simp [show r.1 ≠ i / 2 + 1 by omega]
          rw [hs2, add_zero]
      by_cases hlt : i / 2 + 1 < m
      · have hlast : linSigma (2 * m + 1) i hi x ⟨2 * m, by omega⟩ = x ⟨2 * m, by omega⟩ := by
          unfold linSigma
          have h1 : 2 * m ≠ i := by omega
          have h2 : 2 * m ≠ i + 1 := by omega
          simp only [h1, h2, ↓reduceIte]
        simp only [hlt, ↓reduceIte] at hsum_diff
        rw [hlast]
        linear_combination hsum_diff
      · have hi_last : i + 1 = 2 * m := by omega
        have hlast : linSigma (2 * m + 1) i hi x ⟨2 * m, by omega⟩ =
            x ⟨2 * m, by omega⟩ + diffOf (2 * m + 1) x i hi := by
          unfold linSigma diffOf
          have h1 : 2 * m ≠ i := by omega
          have h2 : 2 * m = i + 1 := by omega
          have hfin : (⟨2 * m, by omega⟩ : Fin (2 * m + 1)) = ⟨i + 1, hi⟩ := Fin.ext h2
          rw [if_neg h1, if_pos h2, hfin]; ring
        simp only [hlt, ↓reduceIte] at hsum_diff
        rw [hlast]
        linear_combination hsum_diff

/-- Even telescoping bijection `(Fin (2 * m + 2) → ZMod 3) ≃ V (m + 1)`. -/
def fEvenTo (m : ℕ) (x : Fin (2 * m + 2) → ZMod 3) : V (m + 1)
  | Sum.inl k =>
      if hk : k.1 < m then x ⟨2 * k.1 + 1, by omega⟩ - x ⟨2 * k.1 + 2, by omega⟩
      else x ⟨2 * m + 1, by omega⟩
  | Sum.inr k =>
      -∑ r : Fin (m + 1), if r.1 ≤ k.1 then x ⟨2 * r.1, by omega⟩ - x ⟨2 * r.1 + 1, by omega⟩ else 0

def fEvenDiff (m : ℕ) (v : V (m + 1)) (s : Fin (2 * m + 1)) : ZMod 3 :=
  if h : s.1 % 2 = 1 then v (Sum.inl ⟨s.1 / 2, by omega⟩)
  else if h0 : s.1 / 2 = 0 then -v (Sum.inr ⟨0, by omega⟩)
  else v (Sum.inr ⟨s.1 / 2 - 1, by omega⟩) - v (Sum.inr ⟨s.1 / 2, by omega⟩)

def fEvenInv (m : ℕ) (v : V (m + 1)) : Fin (2 * m + 2) → ZMod 3 :=
  fun j => v (Sum.inl (Fin.last m)) +
    ∑ s : Fin (2 * m + 1), if j.1 ≤ s.1 then fEvenDiff m v s else 0

lemma fEvenDiff_eq_diff (m : ℕ) (x : Fin (2 * m + 2) → ZMod 3) (s : Fin (2 * m + 1)) :
    fEvenDiff m (fEvenTo m x) s = x ⟨s.1, by omega⟩ - x ⟨s.1 + 1, by omega⟩ := by
  unfold fEvenDiff fEvenTo
  by_cases hodd : s.1 % 2 = 1
  · simp only [hodd, ↓reduceDIte]
    have hlt : s.1 / 2 < m := by omega
    simp only [hlt, ↓reduceDIte]
    congr 1 <;> exact congrArg x (Fin.ext (by dsimp only; omega))
  · simp only [hodd, ↓reduceDIte]
    by_cases h0 : s.1 / 2 = 0
    · simp only [h0, ↓reduceDIte]
      rw [sum_le_zero (Nat.zero_lt_succ m), neg_neg]
      have h1 : (⟨2 * 0, by omega⟩ : Fin (2 * m + 2)) = ⟨s.1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have h2 : (⟨2 * 0 + 1, by omega⟩ : Fin (2 * m + 2)) = ⟨s.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [h1, h2]
    · simp only [h0, ↓reduceDIte]
      have hk : s.1 / 2 - 1 + 1 = s.1 / 2 := by omega
      have hsub := sum_le_succ_sub (fun r : Fin (m + 1) => x ⟨2 * r.1, by omega⟩ - x ⟨2 * r.1 + 1, by omega⟩)
        (s.1 / 2 - 1) (by omega)
      have hsub' : (∑ r : Fin (m + 1), if r.1 ≤ s.1 / 2 then x ⟨2 * r.1, by omega⟩ - x ⟨2 * r.1 + 1, by omega⟩ else 0) -
          (∑ r : Fin (m + 1), if r.1 ≤ s.1 / 2 - 1 then x ⟨2 * r.1, by omega⟩ - x ⟨2 * r.1 + 1, by omega⟩ else 0) =
          x ⟨2 * (s.1 / 2), by omega⟩ - x ⟨2 * (s.1 / 2) + 1, by omega⟩ := by
        simpa [hk] using hsub
      calc -(∑ r : Fin (m + 1), if r.1 ≤ s.1 / 2 - 1 then x ⟨2 * r.1, by omega⟩ - x ⟨2 * r.1 + 1, by omega⟩ else 0) -
            (-(∑ r : Fin (m + 1), if r.1 ≤ s.1 / 2 then x ⟨2 * r.1, by omega⟩ - x ⟨2 * r.1 + 1, by omega⟩ else 0))
          = (∑ r : Fin (m + 1), if r.1 ≤ s.1 / 2 then x ⟨2 * r.1, by omega⟩ - x ⟨2 * r.1 + 1, by omega⟩ else 0) -
            (∑ r : Fin (m + 1), if r.1 ≤ s.1 / 2 - 1 then x ⟨2 * r.1, by omega⟩ - x ⟨2 * r.1 + 1, by omega⟩ else 0) := by ring
        _ = x ⟨2 * (s.1 / 2), by omega⟩ - x ⟨2 * (s.1 / 2) + 1, by omega⟩ := hsub'
        _ = x ⟨s.1, by omega⟩ - x ⟨s.1 + 1, by omega⟩ := by
            have h1 : (⟨2 * (s.1 / 2), by omega⟩ : Fin (2 * m + 2)) = ⟨s.1, by omega⟩ := Fin.ext (by dsimp only; omega)
            have h2 : (⟨2 * (s.1 / 2) + 1, by omega⟩ : Fin (2 * m + 2)) = ⟨s.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [h1, h2]

def fEvenEquiv (m : ℕ) : (Fin (2 * m + 2) → ZMod 3) ≃ V (m + 1) where
  toFun := fEvenTo m
  invFun := fEvenInv m
  left_inv x := by
    ext j
    unfold fEvenInv
    have hlast : fEvenTo m x (Sum.inl (Fin.last m)) = x ⟨2 * m + 1, by omega⟩ := by
      simp [fEvenTo]
    rw [hlast]
    have hsum : (∑ s : Fin (2 * m + 1), if j.1 ≤ s.1 then fEvenDiff m (fEvenTo m x) s else 0) =
        ∑ s : Fin (2 * m + 1), if j.1 ≤ s.1 then x ⟨s.1, by omega⟩ - x ⟨s.1 + 1, by omega⟩ else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> [exact fEvenDiff_eq_diff m x s; rfl]
    rw [hsum]
    exact sum_diff_tail (2 * m + 1) x j
  right_inv v := by
    have hstep : ∀ s : Fin (2 * m + 1),
        fEvenInv m v ⟨s.1, by omega⟩ - fEvenInv m v ⟨s.1 + 1, by omega⟩ = fEvenDiff m v s := by
      intro s
      unfold fEvenInv
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single s]
      · have h1 : ¬ s.1 + 1 ≤ s.1 := by omega
        simp [h1]
      · intro r _ hrs
        have hne : r.1 ≠ s.1 := fun he => hrs (Fin.ext he)
        by_cases hle : s.1 + 1 ≤ r.1
        · have hle' : s.1 ≤ r.1 := by omega
          simp [hle, hle']
        · have hgt : ¬ s.1 ≤ r.1 := by omega
          simp [hle, hgt]
      · intro h; exact (h (Finset.mem_univ _)).elim
    ext (k | k)
    · unfold fEvenTo
      by_cases hk : k.1 < m
      · simp only [hk, ↓reduceDIte]
        rw [hstep ⟨2 * k.1 + 1, by omega⟩]
        unfold fEvenDiff
        have hodd : (2 * k.1 + 1) % 2 = 1 := by omega
        simp only [hodd, ↓reduceDIte]
        exact congrArg (fun idx => v (Sum.inl idx)) (Fin.ext (by dsimp; omega))
      · simp only [hk, ↓reduceDIte]
        have hlast : k = Fin.last m := Fin.ext (by simp [Fin.val_last]; omega)
        rw [hlast]
        unfold fEvenInv
        have h0 : ∀ s : Fin (2 * m + 1), ¬ 2 * m + 1 ≤ s.1 := fun s => by omega
        simp [h0]
    · unfold fEvenTo
      have heven_step : ∀ r : Fin (m + 1),
          fEvenInv m v ⟨2 * r.1, by omega⟩ - fEvenInv m v ⟨2 * r.1 + 1, by omega⟩ =
          if h0 : r.1 = 0 then -v (Sum.inr ⟨0, by omega⟩)
          else v (Sum.inr ⟨r.1 - 1, by omega⟩) - v (Sum.inr r) := by
        intro r
        rw [hstep ⟨2 * r.1, by omega⟩]
        unfold fEvenDiff
        have hne : ¬ (2 * r.1) % 2 = 1 := by omega
        simp only [hne, ↓reduceDIte]
        have hdiv : (2 * r.1) / 2 = r.1 := by omega
        by_cases h0 : r.1 = 0
        · simp [hdiv, h0]
        · simp only [hdiv, h0, ↓reduceDIte]
      have hcongr : ∑ r : Fin (m + 1), (if r.1 ≤ k.1 then fEvenInv m v ⟨2 * r.1, by omega⟩ - fEvenInv m v ⟨2 * r.1 + 1, by omega⟩ else 0) =
          ∑ r : Fin (m + 1), (if r.1 ≤ k.1 then (if h0 : r.1 = 0 then -v (Sum.inr ⟨0, by omega⟩) else v (Sum.inr ⟨r.1 - 1, by omega⟩) - v (Sum.inr r)) else 0) :=
        Finset.sum_congr rfl fun r _ => by
          by_cases hr : r.1 ≤ k.1
          · simp only [hr, ↓reduceIte]; exact heven_step r
          · simp only [hr, ↓reduceIte]
      dsimp only
      rw [hcongr, sum_tele_fin (fun r => v (Sum.inr r)) k.1 k.2, neg_neg]

lemma fEvenTo_linSigma (m i : ℕ) (hi : i + 1 < 2 * m + 2) (x : Fin (2 * m + 2) → ZMod 3) :
    fEvenTo m (linSigma (2 * m + 2) i hi x) =
      fEvenTo m x + omega (m + 1) (fEvenTo m x) (braidOddVec (m + 1) ⟨i, by omega⟩) •
        braidOddVec (m + 1) ⟨i, by omega⟩ := by
  have hom_val : omega (m + 1) (fEvenTo m x) (braidOddVec (m + 1) ⟨i, by omega⟩) =
      diffOf (2 * m + 2) x i hi := by
    have hd := fEvenDiff_eq_diff m x ⟨i, by omega⟩
    unfold braidOddVec
    by_cases hev : i % 2 = 0
    · simp only [hev, ↓reduceDIte]
      have hodd : ¬ i % 2 = 1 := by omega
      unfold fEvenDiff at hd
      simp only [hodd, ↓reduceDIte] at hd
      by_cases h0 : i / 2 = 0
      · simp only [h0, ↓reduceDIte] at hd ⊢
        rw [omega_pVec]; exact hd
      · simp only [h0, ↓reduceDIte] at hd ⊢
        have hsub : omega (m + 1) (fEvenTo m x) (pVec (m + 1) ⟨i / 2, by omega⟩ - pVec (m + 1) ⟨i / 2 - 1, by omega⟩) =
            omega (m + 1) (fEvenTo m x) (pVec (m + 1) ⟨i / 2, by omega⟩) -
            omega (m + 1) (fEvenTo m x) (pVec (m + 1) ⟨i / 2 - 1, by omega⟩) := by
          unfold omega; rw [mulVec_sub, dotProduct_sub]; ring
        rw [hsub, omega_pVec, omega_pVec]
        calc -(fEvenTo m x) (Sum.inr ⟨i / 2, by omega⟩) - -(fEvenTo m x) (Sum.inr ⟨i / 2 - 1, by omega⟩)
            = (fEvenTo m x) (Sum.inr ⟨i / 2 - 1, by omega⟩) - (fEvenTo m x) (Sum.inr ⟨i / 2, by omega⟩) := by ring
          _ = x ⟨i, by omega⟩ - x ⟨i + 1, hi⟩ := hd
    · simp only [hev, ↓reduceDIte]
      have hodd : i % 2 = 1 := by omega
      unfold fEvenDiff at hd
      simp only [hodd, ↓reduceDIte] at hd
      rw [omega_qVec]; exact hd
  rw [hom_val]
  ext (k | k)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k.1 < m
    · simp only [fEvenTo, hk, ↓reduceDIte]
      change diffOf (2 * m + 2) (linSigma (2 * m + 2) i hi x) (2 * k.1 + 1) (by omega) =
        diffOf (2 * m + 2) x (2 * k.1 + 1) (by omega) +
        diffOf (2 * m + 2) x i hi * braidOddVec (m + 1) ⟨i, by omega⟩ (Sum.inl k)
      rw [diffOf_linSigma]
      unfold braidOddVec
      by_cases hev : i % 2 = 0
      · simp only [hev, ↓reduceDIte]
        by_cases h0 : i / 2 = 0
        · simp only [h0, ↓reduceDIte, pVec, Pi.single_apply]
          have hi0 : i = 0 := by omega
          by_cases hk0 : k.1 = 0
          · have hk' : (Sum.inl k : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inl ⟨0, by omega⟩ := congrArg Sum.inl (Fin.ext hk0)
            have h1 : ¬ 2 * k.1 + 1 + 1 = i := by omega
            have h2 : 2 * k.1 + 1 = i + 1 := by omega
            rw [if_neg h1, if_pos h2, if_pos hk']; ring
          · have h1 : ¬ 2 * k.1 + 1 + 1 = i := by omega
            have h2 : ¬ 2 * k.1 + 1 = i + 1 := by omega
            have hne : (Sum.inl k : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inl ⟨0, by omega⟩ :=
              fun h => hk0 (congrArg Fin.val (Sum.inl.inj h))
            rw [if_neg h1, if_neg h2, if_neg hne]; ring
        · simp only [h0, ↓reduceDIte, Pi.sub_apply, pVec, Pi.single_apply]
          by_cases hk1 : k.1 = i / 2
          · have h1 : ¬ 2 * k.1 + 1 + 1 = i := by omega
            have h2 : 2 * k.1 + 1 = i + 1 := by omega
            have ha : (Sum.inl k : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inl ⟨i / 2, by omega⟩ :=
              congrArg Sum.inl (Fin.ext hk1)
            have hb : (Sum.inl k : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inl ⟨i / 2 - 1, by omega⟩ := fun h => by
              have := congrArg Fin.val (Sum.inl.inj h); dsimp only at this; omega
            rw [if_neg h1, if_pos h2, if_pos ha, if_neg hb]; ring
          · by_cases hk2 : k.1 = i / 2 - 1
            · have h1 : 2 * k.1 + 1 + 1 = i := by omega
              have ha : (Sum.inl k : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inl ⟨i / 2, by omega⟩ :=
                fun h => hk1 (congrArg Fin.val (Sum.inl.inj h))
              have hb : (Sum.inl k : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inl ⟨i / 2 - 1, by omega⟩ :=
                congrArg Sum.inl (Fin.ext hk2)
              rw [if_pos h1, if_neg ha, if_pos hb]; ring
            · have h1 : ¬ 2 * k.1 + 1 + 1 = i := by omega
              have h2 : ¬ 2 * k.1 + 1 = i + 1 := by omega
              have ha : (Sum.inl k : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inl ⟨i / 2, by omega⟩ :=
                fun h => hk1 (congrArg Fin.val (Sum.inl.inj h))
              have hb : (Sum.inl k : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inl ⟨i / 2 - 1, by omega⟩ :=
                fun h => hk2 (congrArg Fin.val (Sum.inl.inj h))
              rw [if_neg h1, if_neg h2, if_neg ha, if_neg hb]; ring
      · simp only [hev, ↓reduceDIte, qVec, Pi.single_apply]
        have h1 : ¬ 2 * k.1 + 1 + 1 = i := by omega
        have h2 : ¬ 2 * k.1 + 1 = i + 1 := by omega
        rw [if_neg h1, if_neg h2]; simp
    · have hkm : k.1 = m := by omega
      simp only [fEvenTo, hk, ↓reduceDIte]
      change linSigma (2 * m + 2) i hi x ⟨2 * m + 1, by omega⟩ =
        x ⟨2 * m + 1, by omega⟩ + diffOf (2 * m + 2) x i hi * braidOddVec (m + 1) ⟨i, by omega⟩ (Sum.inl k)
      unfold linSigma diffOf braidOddVec
      by_cases hi_last : i = 2 * m
      · have h1 : 2 * m + 1 ≠ i := by omega
        have h2 : 2 * m + 1 = i + 1 := by omega
        have hev : i % 2 = 0 := by omega
        have hfin : (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 2)) = ⟨i + 1, hi⟩ := Fin.ext h2
        rw [if_neg h1, if_pos h2, dif_pos hev, hfin]
        by_cases h0 : i / 2 = 0
        · have hk' : (Sum.inl k : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inl ⟨0, by omega⟩ :=
            congrArg Sum.inl (Fin.ext (by dsimp only; omega))
          rw [dif_pos h0]; simp only [pVec, Pi.single_apply]; rw [if_pos hk']; ring
        · have ha : (Sum.inl k : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inl ⟨i / 2, by omega⟩ :=
            congrArg Sum.inl (Fin.ext (by dsimp only; omega))
          have hb : (Sum.inl k : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inl ⟨i / 2 - 1, by omega⟩ := fun h => by
            have := congrArg Fin.val (Sum.inl.inj h); dsimp only at this; omega
          rw [dif_neg h0]; simp only [Pi.sub_apply, pVec, Pi.single_apply]; rw [if_pos ha, if_neg hb]; ring
      · have h1 : 2 * m + 1 ≠ i := by omega
        have h2 : 2 * m + 1 ≠ i + 1 := by omega
        rw [if_neg h1, if_neg h2]
        have hzero : (if h : i % 2 = 0 then
            if h0 : i / 2 = 0 then pVec (m + 1) ⟨0, by omega⟩
            else pVec (m + 1) ⟨i / 2, by omega⟩ - pVec (m + 1) ⟨i / 2 - 1, by omega⟩
          else qVec (m + 1) ⟨i / 2, by omega⟩) (Sum.inl k) = 0 := by
          by_cases hev : i % 2 = 0
          · rw [dif_pos hev]
            by_cases h0 : i / 2 = 0
            · have hne : (Sum.inl k : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inl ⟨0, by omega⟩ := fun h => by
                have := congrArg Fin.val (Sum.inl.inj h); dsimp only at this; omega
              rw [dif_pos h0]; simp only [pVec, Pi.single_apply]; rw [if_neg hne]
            · have ha : (Sum.inl k : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inl ⟨i / 2, by omega⟩ := fun h => by
                have := congrArg Fin.val (Sum.inl.inj h); dsimp only at this; omega
              have hb : (Sum.inl k : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inl ⟨i / 2 - 1, by omega⟩ := fun h => by
                have := congrArg Fin.val (Sum.inl.inj h); dsimp only at this; omega
              rw [dif_neg h0]; simp only [Pi.sub_apply, pVec, Pi.single_apply]; rw [if_neg ha, if_neg hb]; ring
          · rw [dif_neg hev]; simp [qVec]
        rw [hzero, mul_zero, add_zero]
  · -- Sum.inr k
    change -∑ r : Fin (m + 1), (if r.1 ≤ k.1 then diffOf (2 * m + 2) (linSigma (2 * m + 2) i hi x) (2 * r.1) (by omega) else 0) =
      (-∑ r : Fin (m + 1), if r.1 ≤ k.1 then diffOf (2 * m + 2) x (2 * r.1) (by omega) else 0) +
      diffOf (2 * m + 2) x i hi * braidOddVec (m + 1) ⟨i, by omega⟩ (Sum.inr k)
    have hsum_diff : (∑ r : Fin (m + 1), if r.1 ≤ k.1 then diffOf (2 * m + 2) (linSigma (2 * m + 2) i hi x) (2 * r.1) (by omega) else 0) -
        (∑ r : Fin (m + 1), if r.1 ≤ k.1 then diffOf (2 * m + 2) x (2 * r.1) (by omega) else 0) =
        -(diffOf (2 * m + 2) x i hi * braidOddVec (m + 1) ⟨i, by omega⟩ (Sum.inr k)) := by
      rw [← Finset.sum_sub_distrib]
      unfold braidOddVec
      by_cases hev : i % 2 = 0
      · simp only [hev, ↓reduceDIte]
        have hzero : (if h0 : i / 2 = 0 then pVec (m + 1) ⟨0, by omega⟩
            else pVec (m + 1) ⟨i / 2, by omega⟩ - pVec (m + 1) ⟨i / 2 - 1, by omega⟩) (Sum.inr k) = 0 := by
          split_ifs <;> simp [pVec]
        rw [hzero, mul_zero, neg_zero]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hle : r.1 ≤ k.1
        · simp only [hle, ↓reduceIte]
          rw [diffOf_linSigma]
          have h1 : ¬ 2 * r.1 + 1 = i := by omega
          have h2 : ¬ 2 * r.1 = i + 1 := by omega
          rw [if_neg h1, if_neg h2]; exact sub_self _
        · simp [hle]
      · simp only [hev, ↓reduceDIte, qVec, Pi.single_apply]
        have hterm : ∀ r : Fin (m + 1),
            (if r.1 ≤ k.1 then diffOf (2 * m + 2) (linSigma (2 * m + 2) i hi x) (2 * r.1) (by omega) else 0) -
            (if r.1 ≤ k.1 then diffOf (2 * m + 2) x (2 * r.1) (by omega) else 0) =
            (if r.1 ≤ k.1 ∧ r.1 = i / 2 then -diffOf (2 * m + 2) x i hi else 0) +
            (if r.1 ≤ k.1 ∧ r.1 = i / 2 + 1 then diffOf (2 * m + 2) x i hi else 0) := by
          intro r
          by_cases hle : r.1 ≤ k.1
          · simp only [hle, true_and, ↓reduceIte]
            rw [diffOf_linSigma]
            by_cases hr1 : r.1 = i / 2
            · have h1 : 2 * r.1 + 1 = i := by omega
              have hr2 : r.1 ≠ i / 2 + 1 := by omega
              rw [if_pos h1, if_pos hr1, if_neg hr2]; ring
            · by_cases hr2 : r.1 = i / 2 + 1
              · have h1 : ¬ 2 * r.1 + 1 = i := by omega
                have h2 : 2 * r.1 = i + 1 := by omega
                rw [if_neg h1, if_pos h2, if_neg hr1, if_pos hr2]; ring
              · have h1 : ¬ 2 * r.1 + 1 = i := by omega
                have h2 : ¬ 2 * r.1 = i + 1 := by omega
                rw [if_neg h1, if_neg h2, if_neg hr1, if_neg hr2]; ring
          · simp [hle]
        rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_add_distrib]
        have hs1 : ∑ r : Fin (m + 1), (if r.1 ≤ k.1 ∧ r.1 = i / 2 then -diffOf (2 * m + 2) x i hi else 0) =
            if i / 2 ≤ k.1 then -diffOf (2 * m + 2) x i hi else 0 := by
          rw [Finset.sum_eq_single (⟨i / 2, by omega⟩ : Fin (m + 1))]
          · simp
          · intro r _ hr; simp [show r.1 ≠ i / 2 from fun h => hr (Fin.ext h)]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hs2 : ∑ r : Fin (m + 1), (if r.1 ≤ k.1 ∧ r.1 = i / 2 + 1 then diffOf (2 * m + 2) x i hi else 0) =
            if i / 2 + 1 ≤ k.1 then diffOf (2 * m + 2) x i hi else 0 := by
          rw [Finset.sum_eq_single (⟨i / 2 + 1, by omega⟩ : Fin (m + 1))]
          · simp
          · intro r _ hr; simp [show r.1 ≠ i / 2 + 1 from fun h => hr (Fin.ext h)]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hs1, hs2]
        by_cases hkeq : k.1 = i / 2
        · have h1 : i / 2 ≤ k.1 := by omega
          have h2 : ¬ i / 2 + 1 ≤ k.1 := by omega
          have hk' : (Sum.inr k : Fin (m + 1) ⊕ Fin (m + 1)) = Sum.inr ⟨i / 2, by omega⟩ :=
            congrArg Sum.inr (Fin.ext hkeq)
          simp [h1, h2, hk']
        · have hk' : (Sum.inr k : Fin (m + 1) ⊕ Fin (m + 1)) ≠ Sum.inr ⟨i / 2, by omega⟩ :=
            fun h => hkeq (congrArg Fin.val (Sum.inr.inj h))
          by_cases hlt : i / 2 < k.1
          · have h1 : i / 2 ≤ k.1 := by omega
            have h2 : i / 2 + 1 ≤ k.1 := by omega
            simp [h1, h2, hk']
          · have h1 : ¬ i / 2 ≤ k.1 := by omega
            have h2 : ¬ i / 2 + 1 ≤ k.1 := by omega
            simp [h1, h2, hk']
    linear_combination -hsum_diff



-- ============================================================================
-- PART 5: Bridge from `braidImage n` to `Sp m` / `evenStab m`, and `main`
-- ============================================================================

def linSigmaPerm (n i : ℕ) (hi : i + 1 < n) : Equiv.Perm (Fin n → ZMod 3) where
  toFun := linSigma n i hi
  invFun x j :=
    if j.1 = i then x ⟨i + 1, hi⟩
    else if j.1 = i + 1 then 2 * x ⟨i + 1, hi⟩ - x ⟨i, by omega⟩
    else x j
  left_inv x := by
    funext j
    have hne : i + 1 ≠ i := by omega
    by_cases h1 : j.1 = i
    · simp only [linSigma, h1, hne, ↓reduceIte]
      exact congrArg x (Fin.ext h1.symm)
    · by_cases h2 : j.1 = i + 1
      · simp only [linSigma, h1, h2, hne, ↓reduceIte]
        have hj : (⟨i + 1, hi⟩ : Fin n) = j := Fin.ext h2.symm
        rw [← hj]
        ring
      · simp [linSigma, h1, h2]
  right_inv x := by
    funext j
    have hne : i + 1 ≠ i := by omega
    by_cases h1 : j.1 = i
    · simp only [linSigma, h1, hne, ↓reduceIte]
      have hj : (⟨i, by omega⟩ : Fin n) = j := Fin.ext h1.symm
      rw [← hj]
      ring
    · by_cases h2 : j.1 = i + 1
      · simp only [linSigma, h1, h2, hne, ↓reduceIte]
        exact congrArg x (Fin.ext h2.symm)
      · simp [linSigma, h1, h2]

lemma braidImage_eq_closure (n : ℕ) :
    braidImage n = Subgroup.closure (Set.range (fun i : {i : ℕ // i + 1 < n} => sigmaPerm n i.1 i.2)) := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    induction g using QuotientGroup.induction_on with | H w =>
    induction w using FreeGroup.induction_on with
    | C1 =>
      have : phi n 1 = 1 := map_one (phi n)
      exact one_mem _
    | of i =>
      change phi n (PresentedGroup.of i) ∈ _
      unfold phi
      rw [PresentedGroup.toGroup.of]
      exact Subgroup.subset_closure ⟨i, rfl⟩
    | inv_of i _ =>
      change phi n (PresentedGroup.of i)⁻¹ ∈ _
      rw [map_inv]
      unfold phi
      rw [PresentedGroup.toGroup.of]
      exact inv_mem (Subgroup.subset_closure ⟨i, rfl⟩)
    | mul x y hx hy =>
      have hpm : phi n (QuotientGroup.mk (x * y) : BraidGroup n) =
          phi n (QuotientGroup.mk x : BraidGroup n) * phi n (QuotientGroup.mk y : BraidGroup n) :=
        (phi n).map_mul (QuotientGroup.mk x : BraidGroup n) (QuotientGroup.mk y : BraidGroup n)
      change phi n (QuotientGroup.mk (x * y) : BraidGroup n) ∈ _
      rw [hpm]
      exact mul_mem hx hy
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨PresentedGroup.of i, PresentedGroup.toGroup.of _⟩

def linBraidSubgroup (n : ℕ) : Subgroup (Equiv.Perm (Fin n → ZMod 3)) :=
  Subgroup.closure (Set.range (fun i : {i : ℕ // i + 1 < n} => linSigmaPerm n i.1 i.2))

/-- Conjugating `sigmaPerm` by `t3Equiv` gives `linSigmaPerm`. -/
noncomputable def braidImageEquivLin (n : ℕ) : braidImage n ≃* linBraidSubgroup n := by
  let eVec : (Fin n → T3) ≃ (Fin n → ZMod 3) :=
    Equiv.arrowCongr (Equiv.refl (Fin n)) t3Equiv
  let ePerm : Equiv.Perm (Fin n → T3) ≃* Equiv.Perm (Fin n → ZMod 3) :=
    { toEquiv := eVec.permCongr
      map_mul' := fun f g => Equiv.ext fun x => by simp [Equiv.permCongr_apply] }
  have hgen : ∀ i : {i : ℕ // i + 1 < n},
      ePerm (sigmaPerm n i.1 i.2) = linSigmaPerm n i.1 i.2 := by
    intro i
    refine Equiv.ext fun x => funext fun j => ?_
    change t3Equiv (if j.1 = i.1 then rackMul (t3Equiv.symm (x ⟨i.1, by omega⟩)) (t3Equiv.symm (x ⟨i.1 + 1, i.2⟩))
      else if j.1 = i.1 + 1 then t3Equiv.symm (x ⟨i.1, by omega⟩) else t3Equiv.symm (x j)) =
      (if j.1 = i.1 then 2 * x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, i.2⟩
       else if j.1 = i.1 + 1 then x ⟨i.1, by omega⟩ else x j)
    by_cases h1 : j.1 = i.1
    · rw [if_pos h1, if_pos h1, t3Equiv_rackMul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · by_cases h2 : j.1 = i.1 + 1
      · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, Equiv.apply_symm_apply]
      · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, Equiv.apply_symm_apply]
  have hmap : Subgroup.map ePerm.toMonoidHom (braidImage n) = linBraidSubgroup n := by
    rw [braidImage_eq_closure, MonoidHom.map_closure]
    unfold linBraidSubgroup
    congr 1
    ext g
    simp only [Set.mem_image, Set.mem_range, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (hgen i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨sigmaPerm n i.1 i.2, ⟨i, rfl⟩, hgen i⟩
  exact (Subgroup.equivMapOfInjective (braidImage n) ePerm.toMonoidHom ePerm.injective).trans
    (MulEquiv.subgroupCongr hmap)

def embedSpOdd (m : ℕ) : Sp m →* Equiv.Perm (V m × ZMod 3) where
  toFun A :=
    { toFun := fun p => (A.1 *ᵥ p.1, p.2)
      invFun := fun p => (A⁻¹.1 *ᵥ p.1, p.2)
      left_inv := fun p => Prod.ext (sp_inv_mul_mulVec A p.1) rfl
      right_inv := fun p => Prod.ext (sp_mul_inv_mulVec A p.1) rfl }
  map_one' := Equiv.ext fun p => Prod.ext (sp_one_mulVec p.1) rfl
  map_mul' A B := Equiv.ext fun p => Prod.ext (sp_mul_mulVec A B p.1) rfl

lemma embedSpOdd_injective (m : ℕ) : Function.Injective (embedSpOdd m) := by
  intro A B h
  apply sp_ext_mulVec
  intro x
  have h1 := congrArg (fun σ : Equiv.Perm (V m × ZMod 3) => (σ (x, 0)).1) h
  exact h1

noncomputable def braidImageOddEquivSp (m : ℕ) : braidImage (2 * m + 1) ≃* Sp m := by
  let ePerm : Equiv.Perm (Fin (2 * m + 1) → ZMod 3) ≃* Equiv.Perm (V m × ZMod 3) :=
    { toEquiv := (fOddEquiv m).permCongr
      map_mul' := fun f g => Equiv.ext fun x => by simp [Equiv.permCongr_apply] }
  have hgen : ∀ i : {i : ℕ // i + 1 < 2 * m + 1},
      ePerm (linSigmaPerm (2 * m + 1) i.1 i.2) =
      embedSpOdd m (transv m (braidOddVec m ⟨i.1, by omega⟩)) := by
    intro i
    refine Equiv.ext fun p => ?_
    change fOddTo m (linSigma (2 * m + 1) i.1 i.2 (fOddInv m p)) =
      ((transv m (braidOddVec m ⟨i.1, by omega⟩)).1 *ᵥ p.1, p.2)
    rw [fOddTo_linSigma, transv_mulVec]
    have hinv : fOddTo m (fOddInv m p) = p := (fOddEquiv m).apply_symm_apply p
    rw [hinv]
  have hmap : Subgroup.map ePerm.toMonoidHom (linBraidSubgroup (2 * m + 1)) =
      Subgroup.map (embedSpOdd m) (braidOddSubgroup m) := by
    unfold linBraidSubgroup braidOddSubgroup
    rw [MonoidHom.map_closure, MonoidHom.map_closure]
    congr 1
    ext g
    simp only [Set.mem_image, Set.mem_range, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨transv m (braidOddVec m ⟨i.1, by omega⟩), ⟨⟨i.1, by omega⟩, rfl⟩, (hgen i).symm⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨linSigmaPerm (2 * m + 1) j.1 (by omega), ⟨⟨j.1, by omega⟩, rfl⟩, hgen ⟨j.1, by omega⟩⟩
  have e1 := braidImageEquivLin (2 * m + 1)
  have e2 := (Subgroup.equivMapOfInjective (linBraidSubgroup (2 * m + 1)) ePerm.toMonoidHom ePerm.injective).trans
    (MulEquiv.subgroupCongr hmap)
  have e3 := (Subgroup.equivMapOfInjective (braidOddSubgroup m) (embedSpOdd m) (embedSpOdd_injective m)).symm
  have e4 := (MulEquiv.subgroupCongr (braidOddSubgroup_eq_top m)).trans Subgroup.topEquiv
  exact ((e1.trans e2).trans e3).trans e4

def embedSpEven (m : ℕ) : Sp (m + 1) →* Equiv.Perm (V (m + 1)) where
  toFun A :=
    { toFun := fun v => A.1 *ᵥ v
      invFun := fun v => A⁻¹.1 *ᵥ v
      left_inv := fun v => sp_inv_mul_mulVec A v
      right_inv := fun v => sp_mul_inv_mulVec A v }
  map_one' := Equiv.ext fun v => sp_one_mulVec v
  map_mul' A B := Equiv.ext fun v => sp_mul_mulVec A B v

lemma embedSpEven_injective (m : ℕ) : Function.Injective (embedSpEven m) := by
  intro A B h
  apply sp_ext_mulVec
  intro x
  exact congrArg (fun σ : Equiv.Perm (V (m + 1)) => σ x) h

noncomputable def braidImageEvenEquivStab (m : ℕ) : braidImage (2 * m + 2) ≃* evenStab m := by
  let ePerm : Equiv.Perm (Fin (2 * m + 2) → ZMod 3) ≃* Equiv.Perm (V (m + 1)) :=
    { toEquiv := (fEvenEquiv m).permCongr
      map_mul' := fun f g => Equiv.ext fun x => by simp [Equiv.permCongr_apply] }
  have hgen : ∀ i : {i : ℕ // i + 1 < 2 * m + 2},
      ePerm (linSigmaPerm (2 * m + 2) i.1 i.2) =
      embedSpEven m (transv (m + 1) (braidOddVec (m + 1) ⟨i.1, by omega⟩)) := by
    intro i
    refine Equiv.ext fun v => ?_
    change fEvenTo m (linSigma (2 * m + 2) i.1 i.2 (fEvenInv m v)) =
      (transv (m + 1) (braidOddVec (m + 1) ⟨i.1, by omega⟩)).1 *ᵥ v
    rw [fEvenTo_linSigma, transv_mulVec]
    have hinv : fEvenTo m (fEvenInv m v) = v := (fEvenEquiv m).apply_symm_apply v
    rw [hinv]
  have hmap : Subgroup.map ePerm.toMonoidHom (linBraidSubgroup (2 * m + 2)) =
      Subgroup.map (embedSpEven m) (braidEvenSubgroup m) := by
    unfold linBraidSubgroup braidEvenSubgroup
    rw [MonoidHom.map_closure, MonoidHom.map_closure]
    congr 1
    ext g
    simp only [Set.mem_image, Set.mem_range, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨transv (m + 1) (braidOddVec (m + 1) ⟨i.1, by omega⟩), ⟨⟨i.1, by omega⟩, rfl⟩, (hgen i).symm⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨linSigmaPerm (2 * m + 2) j.1 (by omega), ⟨⟨j.1, by omega⟩, rfl⟩, hgen ⟨j.1, by omega⟩⟩
  have e1 := braidImageEquivLin (2 * m + 2)
  have e2 := (Subgroup.equivMapOfInjective (linBraidSubgroup (2 * m + 2)) ePerm.toMonoidHom ePerm.injective).trans
    (MulEquiv.subgroupCongr hmap)
  have e3 := (Subgroup.equivMapOfInjective (braidEvenSubgroup m) (embedSpEven m) (embedSpEven_injective m)).symm
  have e4 := MulEquiv.subgroupCongr (braidEvenSubgroup_eq_evenStab m)
  exact ((e1.trans e2).trans e3).trans e4

theorem main_proof : ∀ n : ℕ, HasCompositionFactors (braidImage n) (compositionFactors n) := by
  intro n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · cases m with
    | zero =>
      have : Subsingleton (braidImage 0) := by
        refine ⟨fun a b => Subtype.ext (Equiv.ext fun x => funext fun i => Fin.elim0 i)⟩
      exact hasCompositionFactors_of_subsingleton
    | succ m =>
      have hn : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [hn]
      cases m with
      | zero =>
        have hSp0 : HasCompositionFactors (Sp 0) [] := by
          have : Subsingleton (Sp 0) :=
            ⟨fun a b => Subtype.ext (by ext (i | i) <;> exact Fin.elim0 i)⟩
          exact hasCompositionFactors_of_subsingleton
        have hStab := hasCompositionFactors_evenStab 0 hSp0
        exact hasCompositionFactors_of_mulEquiv (braidImageEvenEquivStab 0) hStab
      | succ k =>
        cases k with
        | zero =>
          have hStab := hasCompositionFactors_evenStab 1 hasCompositionFactors_Sp1
          exact hasCompositionFactors_of_mulEquiv (braidImageEvenEquivStab 1) hStab
        | succ k =>
          have hSp := hasCompositionFactors_Sp_ge2 (k + 2) (by omega)
          have hStab := hasCompositionFactors_evenStab (k + 2) hSp
          have hcf : compositionFactors (2 * (k + 2) + 2) =
              List.replicate (2 * (k + 2) + 1) .C3 ++ [.C2, .psp (k + 2)] := by
            have hmod : (2 * (k + 2) + 2) % 2 = 0 := by omega
            have hdiv : (2 * (k + 2) + 2) / 2 - 1 = k + 2 := by omega
            have hsub : 2 * (k + 2) + 2 - 1 = 2 * (k + 2) + 1 := by omega
            have hge5 : 2 * (k + 2) + 2 = (2 * k + 1) + 5 := by omega
            rw [hge5]
            simp only [compositionFactors]
            have hmod' : ¬ (2 * k + 1 + 5) % 2 = 1 := by omega
            simp only [hmod', ↓reduceIte]
            have h1 : 2 * k + 1 + 5 - 1 = 2 * (k + 2) + 1 := by omega
            have h2 : (2 * k + 1 + 5) / 2 - 1 = k + 2 := by omega
            rw [h1, h2]
          rw [hcf]
          exact hasCompositionFactors_of_mulEquiv (braidImageEvenEquivStab (k + 2)) hStab
  · cases m with
    | zero =>
      have hSp0 : HasCompositionFactors (Sp 0) [] := by
        have : Subsingleton (Sp 0) :=
          ⟨fun a b => Subtype.ext (by ext (i | i) <;> exact Fin.elim0 i)⟩
        exact hasCompositionFactors_of_subsingleton
      exact hasCompositionFactors_of_mulEquiv (braidImageOddEquivSp 0) hSp0
    | succ k =>
      cases k with
      | zero =>
        exact hasCompositionFactors_of_mulEquiv (braidImageOddEquivSp 1) hasCompositionFactors_Sp1
      | succ k =>
        have hSp := hasCompositionFactors_Sp_ge2 (k + 2) (by omega)
        have hcf : compositionFactors (2 * (k + 2) + 1) = [.C2, .psp (k + 2)] := by
          have hge5 : 2 * (k + 2) + 1 = (2 * k) + 5 := by omega
          rw [hge5]
          simp only [compositionFactors]
          have hmod' : (2 * k + 5) % 2 = 1 := by omega
          simp only [hmod', ↓reduceIte]
          have h1 : (2 * k + 5) / 2 = k + 2 := by omega
          rw [h1]
        rw [hcf]
        exact hasCompositionFactors_of_mulEquiv (braidImageOddEquivSp (k + 2)) hSp

end OMA.P_mo_321864_c3

theorem OMA.solution : type_of% @OMA.S_mo_321864_c3.main :=
  OMA.P_mo_321864_c3.main_proof
