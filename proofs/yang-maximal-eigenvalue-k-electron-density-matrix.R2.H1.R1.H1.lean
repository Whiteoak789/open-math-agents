import OMAReductions.R_yang_maximal_eigenvalue_k_electron_density_matrix_R2_H1_R1

-- Step yang-maximal-eigenvalue-k-electron-density-matrix.R2.H1.R1.H1: hypothesis H1 of reduction yang-maximal-eigenvalue-k-electron-density-matrix.R2.H1.R1
-- Credit: @megasnappyjay

namespace YangBoundaryH1

open OMA.S_yang_maximal_eigenvalue_k_electron_density_matrix
open scoped BigOperators

section Helpers

abbrev BIdx (M p : ℕ) := {s : Finset (Fin M) // s.card = p}
abbrev Frm (M p : ℕ) := BIdx M p → ℂ

def inv {M : ℕ} (s t : Finset (Fin M)) : ℕ :=
  ∑ i ∈ s, (t.filter (fun j => j < i)).card

open Classical in
noncomputable def topOverlap {M p q r : ℕ} (x : Frm M p) (y : Frm M q) (z : Frm M r) : ℂ :=
  ∑ s : BIdx M p, ∑ t : BIdx M q, ∑ u : BIdx M r,
    if Disjoint s.val t.val ∧ Disjoint s.val u.val ∧ Disjoint t.val u.val ∧
        s.val ∪ t.val ∪ u.val = Finset.univ then
      (-1 : ℂ) ^ (inv s.val t.val + inv s.val u.val + inv t.val u.val) * x s * y t * z u
    else 0

lemma yangBound_boundary {a b c : ℕ} (h : a = 0 ∨ b = 0 ∨ c = 0) :
    yangBound (a + b + c + 1) (a + b + 1) a false = 1 := by
  unfold yangBound
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases h with rfl | rfl | rfl
  · simp
  · have hpos : (0 : ℝ) < ((a + c).choose a : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_right a c)
    have h1 : a + 0 + c + 1 - (a + 0 + 1) + a = a + c := by omega
    have h2 : a + 0 + c + 1 - 1 = a + c := by omega
    have h3 : a + 0 + 1 - 1 = a := by omega
    rw [h1, h2, h3, Nat.choose_self]
    simp [div_self hpos.ne']
  · have hpos : (0 : ℝ) < ((a + b).choose a : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_right a b)
    have h1 : a + b + 0 + 1 - (a + b + 1) + a = a := by omega
    have h2 : a + b + 0 + 1 - 1 = a + b := by omega
    rw [h1, h2, Nat.choose_self]
    simp [div_self hpos.ne']

lemma inv_empty_right {M : ℕ} (s : Finset (Fin M)) : inv s ∅ = 0 := by
  simp [inv]

lemma inv_singleton_left {M : ℕ} (i : Fin M) (t : Finset (Fin M)) :
    inv {i} t = (t.filter (fun j => j < i)).card := by
  simp [inv]

lemma inv_union_left {M : ℕ} {s₁ s₂ t : Finset (Fin M)} (hd : Disjoint s₁ s₂) :
    inv (s₁ ∪ s₂) t = inv s₁ t + inv s₂ t := by
  unfold inv
  exact Finset.sum_union hd

lemma inv_insert_left {M : ℕ} {i : Fin M} {s t : Finset (Fin M)} (hi : i ∉ s) :
    inv (insert i s) t = inv {i} t + inv s t := by
  unfold inv
  rw [Finset.sum_insert hi, Finset.sum_singleton]

lemma inv_singleton_insert {M : ℕ} {i j : Fin M} {V : Finset (Fin M)} (hj : j ∉ V) :
    inv {i} (insert j V) = inv {i} V + if j < i then 1 else 0 := by
  simp only [inv_singleton_left, Finset.filter_insert]
  split_ifs with hlt
  · rw [Finset.card_insert_of_notMem (by simp [hj])]
  · rfl

lemma inv_add_inv_comm {M : ℕ} {s t : Finset (Fin M)} (hd : Disjoint s t) :
    inv s t + inv t s = s.card * t.card := by
  unfold inv
  have hswap : ∑ j ∈ t, (s.filter (fun i => i < j)).card =
      ∑ i ∈ s, (t.filter (fun j => i < j)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap, ← Finset.sum_add_distrib]
  have hpoint : ∀ i ∈ s,
      (t.filter (fun j => j < i)).card + (t.filter (fun j => i < j)).card = t.card := by
    intro i hi
    have hi_not : i ∉ t := Finset.disjoint_left.mp hd hi
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext j
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
      · intro hj
        have hne : j ≠ i := fun h => hi_not (h ▸ hj)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hj, hlt⟩
        · exact Or.inr ⟨hj, hgt⟩
    · rw [Finset.disjoint_filter]
      intro j _ h1 h2
      exact lt_asymm h1 h2
  rw [Finset.sum_congr rfl hpoint, Finset.sum_const, smul_eq_mul]

lemma neg_one_pow_add_mod {a b : ℕ} :
    (-1 : ℂ) ^ (a + b) = (-1 : ℂ) ^ a * (-1 : ℂ) ^ b := pow_add _ _ _

lemma norm_topOverlap_swap {M p q r : ℕ} (x : Frm M p) (y : Frm M q) (z : Frm M r) :
    ‖topOverlap y x z‖ = ‖topOverlap x y z‖ := by
  classical
  have hEq : topOverlap y x z = (-1 : ℂ) ^ (p * q) * topOverlap x y z := by
    unfold topOverlap
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hcond :
        (Disjoint t.val s.val ∧ Disjoint t.val u.val ∧ Disjoint s.val u.val ∧
          t.val ∪ s.val ∪ u.val = Finset.univ) ↔
        (Disjoint s.val t.val ∧ Disjoint s.val u.val ∧ Disjoint t.val u.val ∧
          s.val ∪ t.val ∪ u.val = Finset.univ) := by
      rw [disjoint_comm, Finset.union_comm t.val s.val]
      tauto
    by_cases hc : Disjoint s.val t.val ∧ Disjoint s.val u.val ∧ Disjoint t.val u.val ∧
        s.val ∪ t.val ∪ u.val = Finset.univ
    · rw [if_pos (hcond.mpr hc), if_pos hc]
      have hcomm : inv s.val t.val + inv t.val s.val = p * q :=
        (inv_add_inv_comm hc.1).trans (by rw [s.2, t.2])
      have hsign : (-1 : ℂ) ^ (inv t.val s.val + inv t.val u.val + inv s.val u.val) =
          (-1 : ℂ) ^ (p * q) * (-1 : ℂ) ^ (inv s.val t.val + inv s.val u.val + inv t.val u.val) := by
        have hsq : (-1 : ℂ) ^ (2 * inv s.val t.val) = 1 := by
          rw [pow_mul]
          norm_num
        calc (-1 : ℂ) ^ (inv t.val s.val + inv t.val u.val + inv s.val u.val)
            = (-1 : ℂ) ^ (2 * inv s.val t.val) *
                (-1 : ℂ) ^ (inv t.val s.val + inv t.val u.val + inv s.val u.val) := by
              rw [hsq, one_mul]
          _ = (-1 : ℂ) ^ (2 * inv s.val t.val + (inv t.val s.val + inv t.val u.val + inv s.val u.val)) :=
              (pow_add _ _ _).symm
          _ = (-1 : ℂ) ^ ((inv s.val t.val + inv t.val s.val) +
                (inv s.val t.val + inv s.val u.val + inv t.val u.val)) := by
              congr 1; omega
          _ = (-1 : ℂ) ^ (p * q + (inv s.val t.val + inv s.val u.val + inv t.val u.val)) := by
              rw [hcomm]
          _ = (-1 : ℂ) ^ (p * q) * (-1 : ℂ) ^ (inv s.val t.val + inv s.val u.val + inv t.val u.val) :=
              pow_add _ _ _
      rw [hsign]
      ring
    · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc, mul_zero]
  rw [hEq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- Complement bijection between `BIdx M p` and `BIdx M q` when `p + q = M`. -/
def compIdx {M p q : ℕ} (h : p + q = M) (s : BIdx M p) : BIdx M q :=
  ⟨s.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, s.2]; omega⟩

def compIdxEquiv {M p q : ℕ} (h : p + q = M) : BIdx M p ≃ BIdx M q where
  toFun := compIdx h
  invFun := compIdx (by omega)
  left_inv s := Subtype.ext (compl_compl s.val)
  right_inv t := Subtype.ext (compl_compl t.val)

lemma compl_eq_of_disjoint_union {α : Type*} [Fintype α] [DecidableEq α]
    {s t : Finset α} (hd : Disjoint s t) (hu : s ∪ t = Finset.univ) : t = sᶜ := by
  ext a
  simp only [Finset.mem_compl]
  constructor
  · intro ht hs; exact Finset.disjoint_left.mp hd hs ht
  · intro hns
    have : a ∈ s ∪ t := by rw [hu]; exact Finset.mem_univ a
    exact (Finset.mem_union.mp this).resolve_left hns

lemma sum_dite_eq_sum_filter {α β : Type*} [AddCommMonoid β] (s : Finset α)
    (p : α → Prop) [DecidablePred p] (f : (a : α) → p a → β) :
    (∑ a ∈ s, if h : p a then f a h else 0) =
    ∑ a ∈ s.filter p, if h : p a then f a h else 0 := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> rfl

lemma mul_star_eq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma mul_star_re (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [mul_star_eq, Complex.ofReal_re]

/-- Case `c = 0`: `z` is a 0-form, so `topOverlap` reduces to a paired inner product and Cauchy-Schwarz. -/
lemma norm_sq_topOverlap_zero_right {M p q : ℕ} (h : p + q = M)
    (x : Frm M p) (y : Frm M q) (z : Frm M 0)
    (hx : ∑ s, ‖x s‖ ^ 2 = 1) (hy : ∑ t, ‖y t‖ ^ 2 = 1) (hz : ∑ u, ‖z u‖ ^ 2 = 1) :
    ‖topOverlap x y z‖ ^ 2 ≤ 1 := by
  classical
  let u₀ : BIdx M 0 := ⟨∅, Finset.card_empty⟩
  have hu_uniq : ∀ u : BIdx M 0, u = u₀ := fun u =>
    Subtype.ext (Finset.card_eq_zero.mp u.2)
  have hzu : ‖z u₀‖ ^ 2 = 1 := by
    rw [← hz]
    symm
    refine Finset.sum_eq_single u₀ (fun u _ hne => (hne (hu_uniq u)).elim) (fun hnot => (hnot (Finset.mem_univ _)).elim)
  have htop : topOverlap x y z =
      z u₀ * ∑ s : BIdx M p, (-1 : ℂ) ^ (inv s.val (compIdx h s).val) * x s * y (compIdx h s) := by
    unfold topOverlap
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single (compIdx h s)]
    · rw [Finset.sum_eq_single u₀]
      · have hcond : Disjoint s.val (compIdx h s).val ∧ Disjoint s.val u₀.val ∧
            Disjoint (compIdx h s).val u₀.val ∧ s.val ∪ (compIdx h s).val ∪ u₀.val = Finset.univ := by
          refine ⟨disjoint_compl_right, Finset.disjoint_empty_right _, Finset.disjoint_empty_right _, ?_⟩
          simp [compIdx, u₀]
        rw [if_pos hcond, inv_empty_right, inv_empty_right, add_zero, add_zero]
        ring
      · intro u _ hne; exact (hne (hu_uniq u)).elim
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · intro t _ hne
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [if_neg]
      rintro ⟨hd, _, _, hunion⟩
      apply hne
      apply Subtype.ext
      have hu0 : u.val = ∅ := Finset.card_eq_zero.mp u.2
      rw [hu0, Finset.union_empty] at hunion
      exact compl_eq_of_disjoint_union hd hunion
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [htop, norm_mul, mul_pow, hzu, one_mul]
  have htri : ‖∑ s : BIdx M p, (-1 : ℂ) ^ (inv s.val (compIdx h s).val) * x s * y (compIdx h s)‖ ≤
      ∑ s : BIdx M p, ‖x s‖ * ‖y (compIdx h s)‖ := by
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    simp
  have hsq : ‖∑ s : BIdx M p, (-1 : ℂ) ^ (inv s.val (compIdx h s).val) * x s * y (compIdx h s)‖ ^ 2 ≤
      (∑ s : BIdx M p, ‖x s‖ * ‖y (compIdx h s)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (BIdx M p))
    (fun s => ‖x s‖) (fun s => ‖y (compIdx h s)‖)
  have hyc : ∑ s : BIdx M p, ‖y (compIdx h s)‖ ^ 2 = 1 := by
    have := Equiv.sum_comp (compIdxEquiv h) (fun t : BIdx M q => ‖y t‖ ^ 2)
    exact this.trans hy
  calc ‖∑ s : BIdx M p, (-1 : ℂ) ^ (inv s.val (compIdx h s).val) * x s * y (compIdx h s)‖ ^ 2
      ≤ (∑ s : BIdx M p, ‖x s‖ * ‖y (compIdx h s)‖) ^ 2 := hsq
    _ ≤ (∑ s : BIdx M p, ‖x s‖ ^ 2) * (∑ s : BIdx M p, ‖y (compIdx h s)‖ ^ 2) := hcs
    _ = 1 := by rw [hx, hyc, mul_one]

open Classical in
/-- Exterior multiplication by a 1-form `v : Fin M → ℂ` on a `q`-form `y`. -/
noncomputable def wedge1 {M q : ℕ} (v : Fin M → ℂ) (y : Frm M q) (W : BIdx M (q + 1)) : ℂ :=
  ∑ i : Fin M, if hi : i ∈ W.val then
    (-1 : ℂ) ^ (inv {i} (W.val.erase i)) * v i *
      y ⟨W.val.erase i, by rw [Finset.card_erase_of_mem hi, W.2]; omega⟩
  else 0

open Classical in
/-- Interior contraction by a 1-form `v : Fin M → ℂ` on a `(q' + 1)`-form `y`. -/
noncomputable def contr1 {M q' : ℕ} (v : Fin M → ℂ) (y : Frm M (q' + 1)) (V : BIdx M q') : ℂ :=
  ∑ i : Fin M, if hi : i ∉ V.val then
    (-1 : ℂ) ^ (inv {i} V.val) * star (v i) *
      y ⟨insert i V.val, by rw [Finset.card_insert_of_notMem hi, V.2]⟩
  else 0

/-- Canonical anticommutation relation (CAR) norm identity:
`‖v ∧ y‖² + ‖ι_v y‖² = ‖v‖² ‖y‖²`. -/
lemma wedge1_add_contr1_norm_sq {M q' : ℕ} (v : Fin M → ℂ) (y : Frm M (q' + 1)) :
    (∑ W : BIdx M (q' + 2), ‖wedge1 v y W‖ ^ 2) +
      (∑ V : BIdx M q', ‖contr1 v y V‖ ^ 2) =
    (∑ i : Fin M, ‖v i‖ ^ 2) * (∑ t : BIdx M (q' + 1), ‖y t‖ ^ 2) := by
  classical
  -- Prove the complex identity first, then take real parts.
  have hC :
      (∑ W : BIdx M (q' + 2), wedge1 v y W * star (wedge1 v y W)) +
        (∑ V : BIdx M q', contr1 v y V * star (contr1 v y V)) =
      (∑ i : Fin M, v i * star (v i)) * (∑ t : BIdx M (q' + 1), y t * star (y t)) := by
    -- Split the wedge sum into diagonal (i = j) and off-diagonal (i ≠ j).
    let diagW : ℂ := ∑ W : BIdx M (q' + 2), ∑ i : Fin M,
      if hi : i ∈ W.val then
        v i * star (v i) *
          (y ⟨W.val.erase i, by rw [Finset.card_erase_of_mem hi, W.2]; omega⟩ *
           star (y ⟨W.val.erase i, by rw [Finset.card_erase_of_mem hi, W.2]; omega⟩))
      else 0
    let offW : ℂ := ∑ W : BIdx M (q' + 2), ∑ i : Fin M, ∑ j : Fin M,
      if h : i ∈ W.val ∧ j ∈ W.val ∧ i ≠ j then
        (-1 : ℂ) ^ (inv {i} (W.val.erase i) + inv {j} (W.val.erase j)) *
          v i * star (v j) *
          y ⟨W.val.erase i, by rw [Finset.card_erase_of_mem h.1, W.2]; omega⟩ *
          star (y ⟨W.val.erase j, by rw [Finset.card_erase_of_mem h.2.1, W.2]; omega⟩)
      else 0
    have hW_split : (∑ W : BIdx M (q' + 2), wedge1 v y W * star (wedge1 v y W)) = diagW + offW := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun W _ => ?_
      unfold wedge1
      rw [star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hterm : (∑ j : Fin M,
          (if hi : i ∈ W.val then
              (-1 : ℂ) ^ inv {i} (W.val.erase i) * v i *
                y ⟨W.val.erase i, by rw [Finset.card_erase_of_mem hi, W.2]; omega⟩
            else 0) *
          star (if hj : j ∈ W.val then
              (-1 : ℂ) ^ inv {j} (W.val.erase j) * v j *
                y ⟨W.val.erase j, by rw [Finset.card_erase_of_mem hj, W.2]; omega⟩
            else 0)) =
          (if hi : i ∈ W.val then
              v i * star (v i) *
                (y ⟨W.val.erase i, by rw [Finset.card_erase_of_mem hi, W.2]; omega⟩ *
                 star (y ⟨W.val.erase i, by rw [Finset.card_erase_of_mem hi, W.2]; omega⟩))
            else 0) +
          ∑ j : Fin M, if h : i ∈ W.val ∧ j ∈ W.val ∧ i ≠ j then
            (-1 : ℂ) ^ (inv {i} (W.val.erase i) + inv {j} (W.val.erase j)) *
              v i * star (v j) *
              y ⟨W.val.erase i, by rw [Finset.card_erase_of_mem h.1, W.2]; omega⟩ *
              star (y ⟨W.val.erase j, by rw [Finset.card_erase_of_mem h.2.1, W.2]; omega⟩)
          else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        · by_cases hi : i ∈ W.val
          · rw [dif_pos hi, dif_pos hi]
            simp only [star_mul', star_pow, star_neg, star_one]
            have hsq : (-1 : ℂ) ^ inv {i} (W.val.erase i) * (-1 : ℂ) ^ inv {i} (W.val.erase i) = 1 := by
              rw [← pow_add, ← two_mul, pow_mul]; norm_num
            linear_combination
              (v i * star (v i) *
                (y ⟨W.val.erase i, by rw [Finset.card_erase_of_mem hi, W.2]; omega⟩ *
                 star (y ⟨W.val.erase i, by rw [Finset.card_erase_of_mem hi, W.2]; omega⟩))) * hsq
          · simp [hi]
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hzero_i : (if h : i ∈ W.val ∧ i ∈ W.val ∧ i ≠ i then
              (-1 : ℂ) ^ (inv {i} (W.val.erase i) + inv {i} (W.val.erase i)) *
                v i * star (v i) *
                y ⟨W.val.erase i, by rw [Finset.card_erase_of_mem h.1, W.2]; omega⟩ *
                star (y ⟨W.val.erase i, by rw [Finset.card_erase_of_mem h.2.1, W.2]; omega⟩)
            else 0) = 0 := dif_neg (fun h => h.2.2 rfl)
          rw [hzero_i, zero_add]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          by_cases hi : i ∈ W.val
          · by_cases hjW : j ∈ W.val
            · rw [dif_pos hi, dif_pos hjW, dif_pos ⟨hi, hjW, hne⟩]
              simp only [star_mul', star_pow, star_neg, star_one, pow_add]
              ring
            · simp [hi, hjW]
          · simp [hi]
      exact hterm
    -- Split the contraction sum into diagonal (i = j) and off-diagonal (i ≠ j).
    let diagC : ℂ := ∑ V : BIdx M q', ∑ i : Fin M,
      if hi : i ∉ V.val then
        v i * star (v i) *
          (y ⟨insert i V.val, by rw [Finset.card_insert_of_notMem hi, V.2]⟩ *
           star (y ⟨insert i V.val, by rw [Finset.card_insert_of_notMem hi, V.2]⟩))
      else 0
    let offC : ℂ := ∑ V : BIdx M q', ∑ i : Fin M, ∑ j : Fin M,
      if h : i ∉ V.val ∧ j ∉ V.val ∧ i ≠ j then
        (-1 : ℂ) ^ (inv {i} V.val + inv {j} V.val) *
          v i * star (v j) *
          y ⟨insert j V.val, by rw [Finset.card_insert_of_notMem h.2.1, V.2]⟩ *
          star (y ⟨insert i V.val, by rw [Finset.card_insert_of_notMem h.1, V.2]⟩)
      else 0
    have hC_split : (∑ V : BIdx M q', contr1 v y V * star (contr1 v y V)) = diagC + offC := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun V _ => ?_
      unfold contr1
      rw [star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · by_cases hi : i ∉ V.val
        · rw [dif_pos hi, dif_pos hi]
          simp only [star_mul', star_pow, star_neg, star_one, star_star]
          have hsq : (-1 : ℂ) ^ inv {i} V.val * (-1 : ℂ) ^ inv {i} V.val = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          linear_combination
            (v i * star (v i) *
              (y ⟨insert i V.val, by rw [Finset.card_insert_of_notMem hi, V.2]⟩ *
               star (y ⟨insert i V.val, by rw [Finset.card_insert_of_notMem hi, V.2]⟩))) * hsq
        · simp [hi]
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hzero_i : (if h : i ∉ V.val ∧ i ∉ V.val ∧ i ≠ i then
            (-1 : ℂ) ^ (inv {i} V.val + inv {i} V.val) *
              v i * star (v i) *
              y ⟨insert i V.val, by rw [Finset.card_insert_of_notMem h.2.1, V.2]⟩ *
              star (y ⟨insert i V.val, by rw [Finset.card_insert_of_notMem h.1, V.2]⟩)
          else 0) = 0 := dif_neg (fun h => h.2.2 rfl)
        rw [hzero_i, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        by_cases hi : i ∉ V.val
        · by_cases hjV : j ∉ V.val
          · rw [dif_pos hjV, dif_pos hi, dif_pos ⟨hi, hjV, hne⟩]
            simp only [star_mul', star_pow, star_neg, star_one, star_star, pow_add]
            ring
          · simp [hi, hjV]
        · simp [hi]
    -- Diagonal sum: diagW + diagC = (∑ i, v i * star (v i)) * (∑ t, y t * star (y t))
    have hdiagW' : diagW = ∑ i : Fin M, ∑ t : BIdx M (q' + 1),
        if i ∉ t.val then v i * star (v i) * (y t * star (y t)) else 0 := by
      unfold diagW
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_dite_eq_sum_filter (p := fun W : BIdx M (q' + 2) => i ∈ W.val)]
      rw [← Finset.sum_filter (p := fun t : BIdx M (q' + 1) => i ∉ t.val)]
      refine Finset.sum_bij
        (fun W hW => ⟨W.val.erase i, by
          have hi : i ∈ W.val := (Finset.mem_filter.mp hW).2
          rw [Finset.card_erase_of_mem hi, W.2]; omega⟩)
        (fun W hW => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i W.val⟩)
        (fun W₁ hW₁ W₂ hW₂ hEq => by
          have hi₁ : i ∈ W₁.val := (Finset.mem_filter.mp hW₁).2
          have hi₂ : i ∈ W₂.val := (Finset.mem_filter.mp hW₂).2
          apply Subtype.ext
          have hv : W₁.val.erase i = W₂.val.erase i := congrArg Subtype.val hEq
          rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, hv])
        (fun t ht => by
          have hi : i ∉ t.val := (Finset.mem_filter.mp ht).2
          refine ⟨⟨insert i t.val, by rw [Finset.card_insert_of_notMem hi, t.2]⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i t.val⟩, ?_⟩
          exact Subtype.ext (Finset.erase_insert hi))
        (fun W hW => by
          have hi : i ∈ W.val := (Finset.mem_filter.mp hW).2
          rw [dif_pos hi])
    have hdiagC : diagC = ∑ i : Fin M, ∑ t : BIdx M (q' + 1),
        if i ∈ t.val then v i * star (v i) * (y t * star (y t)) else 0 := by
      unfold diagC
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_dite_eq_sum_filter (p := fun V : BIdx M q' => i ∉ V.val)]
      rw [← Finset.sum_filter (p := fun t : BIdx M (q' + 1) => i ∈ t.val)]
      refine Finset.sum_bij
        (fun V hV => ⟨insert i V.val, by
          have hi : i ∉ V.val := (Finset.mem_filter.mp hV).2
          rw [Finset.card_insert_of_notMem hi, V.2]⟩)
        (fun V hV => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i V.val⟩)
        (fun V₁ hV₁ V₂ hV₂ hEq => by
          have hi₁ : i ∉ V₁.val := (Finset.mem_filter.mp hV₁).2
          have hi₂ : i ∉ V₂.val := (Finset.mem_filter.mp hV₂).2
          apply Subtype.ext
          have hv : insert i V₁.val = insert i V₂.val := congrArg Subtype.val hEq
          rw [← Finset.erase_insert hi₁, ← Finset.erase_insert hi₂, hv])
        (fun t ht => by
          have hi : i ∈ t.val := (Finset.mem_filter.mp ht).2
          refine ⟨⟨t.val.erase i, by rw [Finset.card_erase_of_mem hi, t.2]; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i t.val⟩, ?_⟩
          exact Subtype.ext (Finset.insert_erase hi))
        (fun V hV => by
          have hi : i ∉ V.val := (Finset.mem_filter.mp hV).2
          rw [dif_pos hi])
    have hdiag_tot : diagW + diagC =
        (∑ i : Fin M, v i * star (v i)) * (∑ t : BIdx M (q' + 1), y t * star (y t)) := by
      rw [hdiagW', hdiagC, ← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hi : i ∈ t.val <;> simp [hi]
    -- Off-diagonal cancellation: offW + offC = 0
    have hoff_cancel : offW + offC = 0 := by
      have hoffW_eq : offW = -offC := by
        unfold offW offC
        conv_lhs =>
          rw [Finset.sum_comm]
          arg 2; ext i
          rw [Finset.sum_comm]
        conv_rhs =>
          arg 1
          rw [Finset.sum_comm]
          arg 2; ext i
          rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_neg_distrib]
        by_cases hne : i ≠ j
        · have hsubW : (∑ W : BIdx M (q' + 2),
              if h : i ∈ W.val ∧ j ∈ W.val ∧ i ≠ j then
                (-1 : ℂ) ^ (inv {i} (W.val.erase i) + inv {j} (W.val.erase j)) *
                  v i * star (v j) *
                  y ⟨W.val.erase i, by rw [Finset.card_erase_of_mem h.1, W.2]; omega⟩ *
                  star (y ⟨W.val.erase j, by rw [Finset.card_erase_of_mem h.2.1, W.2]; omega⟩)
              else 0) =
              ∑ W ∈ Finset.univ.filter (fun W : BIdx M (q' + 2) => i ∈ W.val ∧ j ∈ W.val),
              if h : i ∈ W.val ∧ j ∈ W.val ∧ i ≠ j then
                (-1 : ℂ) ^ (inv {i} (W.val.erase i) + inv {j} (W.val.erase j)) *
                  v i * star (v j) *
                  y ⟨W.val.erase i, by rw [Finset.card_erase_of_mem h.1, W.2]; omega⟩ *
                  star (y ⟨W.val.erase j, by rw [Finset.card_erase_of_mem h.2.1, W.2]; omega⟩)
              else 0 :=
            (Finset.sum_subset (Finset.filter_subset _ _) fun W _ hW => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hW
              exact dif_neg fun h => hW h.1 h.2.1).symm
          have hsubV : (∑ V : BIdx M q',
              -(if h : i ∉ V.val ∧ j ∉ V.val ∧ i ≠ j then
                (-1 : ℂ) ^ (inv {i} V.val + inv {j} V.val) *
                  v i * star (v j) *
                  y ⟨insert j V.val, by rw [Finset.card_insert_of_notMem h.2.1, V.2]⟩ *
                  star (y ⟨insert i V.val, by rw [Finset.card_insert_of_notMem h.1, V.2]⟩)
              else 0)) =
              ∑ V ∈ Finset.univ.filter (fun V : BIdx M q' => i ∉ V.val ∧ j ∉ V.val),
              -(if h : i ∉ V.val ∧ j ∉ V.val ∧ i ≠ j then
                (-1 : ℂ) ^ (inv {i} V.val + inv {j} V.val) *
                  v i * star (v j) *
                  y ⟨insert j V.val, by rw [Finset.card_insert_of_notMem h.2.1, V.2]⟩ *
                  star (y ⟨insert i V.val, by rw [Finset.card_insert_of_notMem h.1, V.2]⟩)
              else 0) :=
            (Finset.sum_subset (Finset.filter_subset _ _) fun V _ hV => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hV
              rw [dif_neg fun h => hV h.1 h.2.1, neg_zero]).symm
          rw [hsubW, hsubV]
          refine Finset.sum_bij
            (fun W hW => ⟨(W.val.erase i).erase j, by
              have hmem := (Finset.mem_filter.mp hW).2
              have hj_er : j ∈ W.val.erase i := Finset.mem_erase.mpr ⟨hne.symm, hmem.2⟩
              rw [Finset.card_erase_of_mem hj_er, Finset.card_erase_of_mem hmem.1, W.2]; omega⟩)
            (fun W hW => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨fun h => (Finset.notMem_erase i W.val) (Finset.mem_of_mem_erase h),
               Finset.notMem_erase j _⟩⟩)
            (fun W₁ hW₁ W₂ hW₂ hEq => by
              have hm₁ := (Finset.mem_filter.mp hW₁).2
              have hm₂ := (Finset.mem_filter.mp hW₂).2
              have hj₁ : j ∈ W₁.val.erase i := Finset.mem_erase.mpr ⟨hne.symm, hm₁.2⟩
              have hj₂ : j ∈ W₂.val.erase i := Finset.mem_erase.mpr ⟨hne.symm, hm₂.2⟩
              have hv : (W₁.val.erase i).erase j = (W₂.val.erase i).erase j := congrArg Subtype.val hEq
              have hv1 : W₁.val.erase i = W₂.val.erase i := by
                rw [← Finset.insert_erase hj₁, ← Finset.insert_erase hj₂, hv]
              apply Subtype.ext
              rw [← Finset.insert_erase hm₁.1, ← Finset.insert_erase hm₂.1, hv1])
            (fun V hV => by
              have hm := (Finset.mem_filter.mp hV).2
              have hi_ins : i ∉ insert j V.val := by simp [hne, hm.1]
              refine ⟨⟨insert i (insert j V.val), by
                rw [Finset.card_insert_of_notMem hi_ins, Finset.card_insert_of_notMem hm.2, V.2]⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩⟩, ?_⟩
              apply Subtype.ext
              simp only [Finset.erase_insert hi_ins, Finset.erase_insert hm.2])
            (fun W hW => by
              have hm := (Finset.mem_filter.mp hW).2
              set V : Finset (Fin M) := (W.val.erase i).erase j
              have hiV : i ∉ V := fun h => (Finset.notMem_erase i W.val) (Finset.mem_of_mem_erase h)
              have hjV : j ∉ V := Finset.notMem_erase j _
              rw [dif_pos ⟨hm.1, hm.2, hne⟩, dif_pos ⟨hiV, hjV, hne⟩]
              have hWi : W.val.erase i = insert j V := by
                have hj_er : j ∈ W.val.erase i := Finset.mem_erase.mpr ⟨hne.symm, hm.2⟩
                exact (Finset.insert_erase hj_er).symm
              have hWj : W.val.erase j = insert i V := by
                have hi_er : i ∈ W.val.erase j := Finset.mem_erase.mpr ⟨hne, hm.1⟩
                have hcomm : (W.val.erase i).erase j = (W.val.erase j).erase i :=
                  Finset.erase_right_comm
                rw [show V = (W.val.erase j).erase i from hcomm]
                exact (Finset.insert_erase hi_er).symm
              have hinv_i : inv {i} (W.val.erase i) = inv {i} V + if j < i then 1 else 0 := by
                rw [hWi]; exact inv_singleton_insert hjV
              have hinv_j : inv {j} (W.val.erase j) = inv {j} V + if i < j then 1 else 0 := by
                rw [hWj]; exact inv_singleton_insert hiV
              have hlt_sum : (if j < i then 1 else 0) + (if i < j then 1 else 0) = 1 := by
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · rw [if_neg (lt_asymm hlt), if_pos hlt]
                · rw [if_pos hgt, if_neg (lt_asymm hgt)]
              have hexp : inv {i} (W.val.erase i) + inv {j} (W.val.erase j) =
                  (inv {i} V + inv {j} V) + 1 := by
                rw [hinv_i, hinv_j]; omega
              have hyi : (⟨W.val.erase i, by rw [Finset.card_erase_of_mem hm.1, W.2]; omega⟩ : BIdx M (q' + 1)) =
                  ⟨insert j V, by rw [Finset.card_insert_of_notMem hjV]; rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hm.2⟩), Finset.card_erase_of_mem hm.1, W.2]; omega⟩ :=
                Subtype.ext hWi
              have hyj : (⟨W.val.erase j, by rw [Finset.card_erase_of_mem hm.2, W.2]; omega⟩ : BIdx M (q' + 1)) =
                  ⟨insert i V, by rw [Finset.card_insert_of_notMem hiV]; rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hm.2⟩), Finset.card_erase_of_mem hm.1, W.2]; omega⟩ :=
                Subtype.ext hWj
              rw [hexp, pow_succ, hyi, hyj]
              ring)
        · have h1 : ∀ W : BIdx M (q' + 2),
              (if h : i ∈ W.val ∧ j ∈ W.val ∧ i ≠ j then
                (-1 : ℂ) ^ (inv {i} (W.val.erase i) + inv {j} (W.val.erase j)) *
                  v i * star (v j) *
                  y ⟨W.val.erase i, by rw [Finset.card_erase_of_mem h.1, W.2]; omega⟩ *
                  star (y ⟨W.val.erase j, by rw [Finset.card_erase_of_mem h.2.1, W.2]; omega⟩)
              else 0) = 0 := fun W => dif_neg (fun h => hne h.2.2)
          have h2 : ∀ V : BIdx M q',
              -(if h : i ∉ V.val ∧ j ∉ V.val ∧ i ≠ j then
                (-1 : ℂ) ^ (inv {i} V.val + inv {j} V.val) *
                  v i * star (v j) *
                  y ⟨insert j V.val, by rw [Finset.card_insert_of_notMem h.2.1, V.2]⟩ *
                  star (y ⟨insert i V.val, by rw [Finset.card_insert_of_notMem h.1, V.2]⟩)
              else 0) = 0 := fun V => by rw [dif_neg (fun h => hne h.2.2), neg_zero]
          rw [Finset.sum_eq_zero fun W _ => h1 W, Finset.sum_eq_zero fun V _ => h2 V]
      rw [hoffW_eq, neg_add_cancel]
    rw [hW_split, hC_split]
    calc (diagW + offW) + (diagC + offC)
        = (diagW + diagC) + (offW + offC) := by ring
      _ = (∑ i : Fin M, v i * star (v i)) * (∑ t : BIdx M (q' + 1), y t * star (y t)) := by
          rw [hdiag_tot, hoff_cancel, add_zero]
  have hre := congrArg Complex.re hC
  have hreal_prod : ((∑ i : Fin M, v i * star (v i)) * (∑ t : BIdx M (q' + 1), y t * star (y t))).re =
      (∑ i : Fin M, ‖v i‖ ^ 2) * (∑ t : BIdx M (q' + 1), ‖y t‖ ^ 2) := by
    have h1 : ∑ i : Fin M, v i * star (v i) = ((∑ i : Fin M, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => by rw [mul_star_eq]; push_cast; rfl
    have h2 : ∑ t : BIdx M (q' + 1), y t * star (y t) =
        ((∑ t : BIdx M (q' + 1), ‖y t‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun t _ => by rw [mul_star_eq]; push_cast; rfl
    rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [Complex.add_re, Complex.re_sum, Complex.re_sum, hreal_prod] at hre
  simpa only [mul_star_re] using hre

/-- Case `a = 0`: `x` is a 1-form, `y` is a `(q' + 1)`-form, `z` is an `r`-form with `1 + (q' + 1) + r = M`. -/
lemma norm_sq_topOverlap_one_left {M q' r : ℕ} (h : (q' + 2) + r = M)
    (x : Frm M 1) (y : Frm M (q' + 1)) (z : Frm M r)
    (hx : ∑ s, ‖x s‖ ^ 2 = 1) (hy : ∑ t, ‖y t‖ ^ 2 = 1) (hz : ∑ u, ‖z u‖ ^ 2 = 1) :
    ‖topOverlap x y z‖ ^ 2 ≤ 1 := by
  classical
  let v : Fin M → ℂ := fun i => x ⟨{i}, Finset.card_singleton i⟩
  have hv : ∑ i : Fin M, ‖v i‖ ^ 2 = 1 := by
    rw [← hx]
    refine Finset.sum_bij
      (fun i _ => ⟨{i}, Finset.card_singleton i⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ _ i₂ _ hEq => Finset.singleton_injective (congrArg Subtype.val hEq))
      (fun s _ => by
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp s.2
        exact ⟨i, Finset.mem_univ _, Subtype.ext hi.symm⟩)
      (fun _ _ => rfl)
  -- Express topOverlap x y z in terms of wedge1 v y and z
  have htop : topOverlap x y z =
      ∑ u : BIdx M r, (-1 : ℂ) ^ (inv (compIdx (by omega : r + (q' + 2) = M) u).val u.val) *
        wedge1 v y (compIdx (by omega : r + (q' + 2) = M) u) * z u := by
    unfold topOverlap
    -- Move u to the outermost sum
    conv_lhs =>
      arg 2; ext s
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    let W : BIdx M (q' + 2) := compIdx (by omega : r + (q' + 2) = M) u
    change (∑ s : BIdx M 1, ∑ t : BIdx M (q' + 1),
      if Disjoint s.val t.val ∧ Disjoint s.val u.val ∧ Disjoint t.val u.val ∧
          s.val ∪ t.val ∪ u.val = Finset.univ then
        (-1 : ℂ) ^ (inv s.val t.val + inv s.val u.val + inv t.val u.val) * x s * y t * z u
      else 0) = (-1 : ℂ) ^ inv W.val u.val * wedge1 v y W * z u
    unfold wedge1
    rw [Finset.mul_sum, Finset.sum_mul]
    -- Reindex s : BIdx M 1 by i : Fin M
    refine Finset.sum_bij
      (fun s _ => (Finset.card_eq_one.mp s.2).choose)
      (fun _ _ => Finset.mem_univ _)
      (fun s₁ _ s₂ _ hEq => by
        apply Subtype.ext
        rw [(Finset.card_eq_one.mp s₁.2).choose_spec, (Finset.card_eq_one.mp s₂.2).choose_spec, hEq])
      (fun i _ => by
        refine ⟨⟨{i}, Finset.card_singleton i⟩, Finset.mem_univ _, ?_⟩
        exact Finset.singleton_injective (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec.symm)
      (fun s _ => ?_)
    let i := (Finset.card_eq_one.mp s.2).choose
    have hs_eq : s.val = {i} := (Finset.card_eq_one.mp s.2).choose_spec
    have hs_sub : s = ⟨{i}, Finset.card_singleton i⟩ := Subtype.ext hs_eq
    by_cases hiW : i ∈ W.val
    · rw [dif_pos hiW]
      let t₀ : BIdx M (q' + 1) := ⟨W.val.erase i, by rw [Finset.card_erase_of_mem hiW, W.2]; omega⟩
      rw [Finset.sum_eq_single t₀]
      · have hW_eq : {i} ∪ t₀.val = W.val := by
          simp [t₀, Finset.insert_erase hiW]
        have hdisj_st : Disjoint s.val t₀.val := by
          rw [hs_eq]; exact Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i W.val)
        have hdisj_su : Disjoint s.val u.val := by
          rw [hs_eq, Finset.disjoint_singleton_left]
          exact Finset.mem_compl.mp hiW
        have hdisj_tu : Disjoint t₀.val u.val :=
          Finset.disjoint_of_subset_left (Finset.erase_subset i W.val) disjoint_compl_left
        have hunion : s.val ∪ t₀.val ∪ u.val = Finset.univ := by
          rw [hs_eq, hW_eq]
          ext a
          simp only [W, compIdx, Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]
          exact (Classical.em (a ∈ u.val)).symm
        rw [if_pos ⟨hdisj_st, hdisj_su, hdisj_tu, hunion⟩]
        have hinv_u : inv s.val u.val + inv t₀.val u.val = inv W.val u.val := by
          rw [← inv_union_left hdisj_st, hs_eq, hW_eq]
        have hexp : inv s.val t₀.val + inv s.val u.val + inv t₀.val u.val =
            inv W.val u.val + inv {i} (W.val.erase i) := by
          rw [add_assoc, hinv_u, hs_eq, add_comm]
        have hxs : x s = v i := by rw [hs_sub]
        rw [hexp, pow_add, hxs]
        change ((-1 : ℂ) ^ inv W.val u.val * (-1 : ℂ) ^ inv {i} (W.val.erase i)) * v i * y t₀ * z u =
          (-1 : ℂ) ^ inv W.val u.val * ((-1 : ℂ) ^ inv {i} (W.val.erase i) * v i * y t₀) * z u
        ring
      · intro t _ hne
        rw [if_neg]
        rintro ⟨hd_st, hd_su, hd_tu, hunion⟩
        apply hne
        apply Subtype.ext
        have hW_eq : s.val ∪ t.val = W.val := by
          have hd : Disjoint (s.val ∪ t.val) u.val := Finset.disjoint_union_left.mpr ⟨hd_su, hd_tu⟩
          exact compl_eq_of_disjoint_union hd.symm (by rw [Finset.union_comm]; exact hunion)
        rw [hs_eq] at hW_eq hd_st
        have hi_not_t : i ∉ t.val := Finset.disjoint_singleton_left.mp hd_st
        change t.val = W.val.erase i
        rw [← hW_eq]
        simp [Finset.erase_insert hi_not_t]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · rw [dif_neg hiW, mul_zero, zero_mul]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [if_neg]
      rintro ⟨_, hd_su, _, _⟩
      apply hiW
      rw [hs_eq, Finset.disjoint_singleton_left] at hd_su
      exact Finset.mem_compl.mpr hd_su
  -- Cauchy-Schwarz on u, followed by the CAR bound on wedge1
  rw [htop]
  have htri : ‖∑ u : BIdx M r,
        (-1 : ℂ) ^ inv (compIdx (by omega : r + (q' + 2) = M) u).val u.val *
          wedge1 v y (compIdx (by omega : r + (q' + 2) = M) u) * z u‖ ≤
      ∑ u : BIdx M r, ‖wedge1 v y (compIdx (by omega : r + (q' + 2) = M) u)‖ * ‖z u‖ := by
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun u _ => ?_
    simp
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (BIdx M r))
    (fun u => ‖wedge1 v y (compIdx (by omega : r + (q' + 2) = M) u)‖) (fun u => ‖z u‖)
  have hW_sum : ∑ u : BIdx M r, ‖wedge1 v y (compIdx (by omega : r + (q' + 2) = M) u)‖ ^ 2 =
      ∑ W : BIdx M (q' + 2), ‖wedge1 v y W‖ ^ 2 :=
    Equiv.sum_comp (compIdxEquiv (by omega : r + (q' + 2) = M)) (fun W => ‖wedge1 v y W‖ ^ 2)
  have hcar := wedge1_add_contr1_norm_sq v y
  have hcontr_nn : 0 ≤ ∑ V : BIdx M q', ‖contr1 v y V‖ ^ 2 :=
    Finset.sum_nonneg fun V _ => sq_nonneg _
  have hW_le : ∑ W : BIdx M (q' + 2), ‖wedge1 v y W‖ ^ 2 ≤ 1 := by
    rw [hv, hy, mul_one] at hcar
    linarith
  calc ‖∑ u : BIdx M r,
          (-1 : ℂ) ^ inv (compIdx (by omega : r + (q' + 2) = M) u).val u.val *
            wedge1 v y (compIdx (by omega : r + (q' + 2) = M) u) * z u‖ ^ 2
      ≤ (∑ u : BIdx M r, ‖wedge1 v y (compIdx (by omega : r + (q' + 2) = M) u)‖ * ‖z u‖) ^ 2 := hsq
    _ ≤ (∑ u : BIdx M r, ‖wedge1 v y (compIdx (by omega : r + (q' + 2) = M) u)‖ ^ 2) *
        (∑ u : BIdx M r, ‖z u‖ ^ 2) := hcs
    _ = (∑ W : BIdx M (q' + 2), ‖wedge1 v y W‖ ^ 2) * 1 := by rw [hW_sum, hz]
    _ ≤ 1 := by linarith

end Helpers

end YangBoundaryH1

theorem OMA.solution : OMA.R_yang_maximal_eigenvalue_k_electron_density_matrix_R2_H1_R1.H1 := by
  classical
  intro a b c h0 x y z hx hy hz
  rw [YangBoundaryH1.yangBound_boundary h0]
  change ‖YangBoundaryH1.topOverlap x y z‖ ^ 2 ≤ 1
  rcases h0 with rfl | rfl | rfl
  · exact YangBoundaryH1.norm_sq_topOverlap_one_left (q' := 2 * b) (r := 2 * c) (by omega)
      x y z hx hy hz
  · rw [← YangBoundaryH1.norm_topOverlap_swap x y z]
    exact YangBoundaryH1.norm_sq_topOverlap_one_left (q' := 2 * a) (r := 2 * c) (by omega)
      y x z hy hx hz
  · exact YangBoundaryH1.norm_sq_topOverlap_zero_right (p := 2 * a + 1) (q := 2 * b + 1) (by omega)
      x y z hx hy hz
