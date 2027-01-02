import OMAStatements.S_arxiv_2309_01785_c3
import Mathlib

/-!
Proof of `OMA.S_arxiv_2309_01785_c3.main`.

Reuses the eigenspace dimension lemmas and three-involution obstruction from `arxiv-2309.01785-c2`
to eliminate trivial factors and commuting pairs, then proves by elementary linear algebra over
any ordered field `K` that neither `J_3` nor `-J_3` is a product of four involutions in `Sp_6(K)`.
-/

open Matrix Module

namespace OMA.P_arxiv_2309_01785_c3

open OMA.S_arxiv_2309_01785_c3

section Eigen

variable {K : Type} [Field K]
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The `ε`-eigenspace of a linear endomorphism `L`. -/
abbrev E (L : V →ₗ[K] V) (ε : K) : Submodule K V := LinearMap.ker (L - ε • LinearMap.id)

omit [FiniteDimensional K V] in
lemma mem_E (L : V →ₗ[K] V) (ε : K) (x : V) : x ∈ E L ε ↔ L x = ε • x := by
  simp [E, LinearMap.mem_ker, sub_eq_zero]

lemma dims_inv (h2 : (2 : K) ≠ 0) (L : V →ₗ[K] V) (hL : ∀ x, L (L x) = x) :
    finrank K (E L 1) + finrank K (E L (-1)) = finrank K V := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (E L 1) (E L (-1))
  have hinf : E L 1 ⊓ E L (-1) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨h1, h3⟩
    have h1 := (mem_E L 1 x).1 h1
    have h3 := (mem_E L (-1) x).1 h3
    rw [h1] at h3
    have : (2 : K) • x = 0 := by
      rw [two_smul]; nth_rw 1 [← one_smul K x]; rw [h3]; simp
    simpa [h2] using this
  have hsup : E L 1 ⊔ E L (-1) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [Submodule.mem_sup]
    refine ⟨(2 : K)⁻¹ • (x + L x), ?_, (2 : K)⁻¹ • (x - L x), ?_, ?_⟩
    · rw [mem_E, map_smul, map_add, hL, one_smul, add_comm]
    · rw [mem_E, map_smul, map_sub, hL]; module
    · rw [← smul_add, add_add_sub_cancel, ← two_smul K x, smul_smul, inv_mul_cancel₀ h2, one_smul]
  rw [hinf, hsup, finrank_bot, finrank_top] at h
  omega

lemma even_neg_inv (h2 : (2 : K) ≠ 0) (L : V →ₗ[K] V) (hL : ∀ x, L (L x) = x)
    (hd : LinearMap.det L = 1) : Even (finrank K (E L (-1))) := by
  have he : E L (-1) ≤ (E L (-1)).comap L := by
    intro x hx
    rw [Submodule.mem_comap, mem_E, hL]
    rw [(mem_E _ _ _).1 hx]; simp
  have h := LinearMap.det_eq_det_mul_det (E L (-1)) L he
  have h1 : L.restrict (p := E L (-1)) (q := E L (-1)) (fun x hx => he hx) = (-1 : K) • LinearMap.id := by
    ext x
    have := (mem_E _ _ _).1 x.2
    simpa using this
  have h3 : (E L (-1)).mapQ (E L (-1)) L he = LinearMap.id := by
    ext x
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.id_apply]
    rw [Submodule.Quotient.eq, mem_E, map_sub, hL]
    simp
  rw [hd, h1, h3, LinearMap.det_id, mul_one, LinearMap.det_smul, LinearMap.det_id, mul_one] at h
  by_contra hc
  rw [Nat.not_even_iff_odd] at hc
  rw [hc.neg_one_pow] at h
  exact h2 (by linear_combination h)

lemma big_eig (h2 : (2 : K) ≠ 0) (L : V →ₗ[K] V) (hL : ∀ x, L (L x) = x)
    (hd : LinearMap.det L = 1) (hV : finrank K V = 6) :
    ∃ ε : K, ε * ε = 1 ∧ 4 ≤ finrank K (E L ε) := by
  have h := dims_inv h2 L hL
  obtain ⟨r, hr⟩ := even_neg_inv h2 L hL hd
  by_cases hc : 4 ≤ finrank K (E L (-1))
  · exact ⟨-1, by simp, hc⟩
  · exact ⟨1, by simp, by omega⟩

end Eigen

section OrderedSp6

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

abbrev V6 (K : Type) := Fin 3 ⊕ Fin 3 → K
abbrev M6 (K : Type) := Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) K

lemma finrank_V6 : finrank K (V6 K) = 6 := by
  simp [V6]

lemma two_ne_zero_K : (2 : K) ≠ 0 := two_ne_zero

lemma dot_nonneg (x : V6 K) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

lemma dot_pos {x : V6 K} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  exact lt_of_le_of_ne (dot_nonneg x) (Ne.symm (fun h => hx (dotProduct_self_eq_zero.1 h)))

lemma finrank_map_eq_of_inj_on {S : Submodule K (V6 K)} {f : V6 K →ₗ[K] V6 K}
    (hf : ∀ x ∈ S, f x = 0 → x = 0) : finrank K (S.map f) = finrank K S := by
  have hinj : Function.Injective (f.comp S.subtype) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext (hf x.1 x.2 hx)
  have hrange : LinearMap.range (f.comp S.subtype) = S.map f := by
    ext y; simp [LinearMap.mem_range, Submodule.mem_map]
  rw [← hrange]
  exact LinearMap.finrank_range_of_inj hinj

/-- Signed symplectic form `symp σ x y = σ * (x ⬝ᵥ (J_3 *ᵥ y))`. -/
def symp (σ : K) (x y : V6 K) : K := σ * (x ⬝ᵥ (J (Fin 3) K *ᵥ y))

lemma symp_inv {σ : K} {c : M6 K} (hc : c ∈ symplecticGroup (Fin 3) K) (x y : V6 K) :
    symp σ (c *ᵥ x) (c *ᵥ y) = symp σ x y := by
  unfold symp
  have h := SymplecticGroup.mem_iff'.1 hc
  congr 1
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h]

lemma symp_alt (σ : K) (x y : V6 K) : symp σ x y = -symp σ y x := by
  unfold symp
  rw [dotProduct_mulVec, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct,
    dotProduct_comm, mul_neg]

lemma symp_self (σ : K) (x : V6 K) : symp σ x x = 0 := by
  have h := symp_alt σ x x
  linarith

lemma symp_add_left (σ : K) (x y z : V6 K) : symp σ (x + y) z = symp σ x z + symp σ y z := by
  simp [symp, add_dotProduct, mul_add]

lemma symp_add_right (σ : K) (x y z : V6 K) : symp σ x (y + z) = symp σ x y + symp σ x z := by
  simp [symp, mulVec_add, dotProduct_add, mul_add]

lemma symp_sub_left (σ : K) (x y z : V6 K) : symp σ (x - y) z = symp σ x z - symp σ y z := by
  simp [symp, sub_dotProduct, mul_sub]

lemma symp_sub_right (σ : K) (x y z : V6 K) : symp σ x (y - z) = symp σ x y - symp σ x z := by
  simp [symp, mulVec_sub, dotProduct_sub, mul_sub]

lemma symp_neg_left (σ : K) (x y : V6 K) : symp σ (-x) y = -symp σ x y := by
  simp [symp, neg_dotProduct]

lemma symp_neg_right (σ : K) (x y : V6 K) : symp σ x (-y) = -symp σ x y := by
  simp [symp, mulVec_neg, dotProduct_neg]

lemma symp_smul_left (σ c : K) (x y : V6 K) : symp σ (c • x) y = c * symp σ x y := by
  simp [symp, smul_dotProduct]; ring

lemma symp_smul_right (σ c : K) (x y : V6 K) : symp σ x (c • y) = c * symp σ x y := by
  simp [symp, mulVec_smul, dotProduct_smul]; ring

lemma symp_zero_left (σ : K) (y : V6 K) : symp σ 0 y = 0 := by simp [symp]
lemma symp_zero_right (σ : K) (x : V6 K) : symp σ x 0 = 0 := by simp [symp]

lemma symp_U_mem {σ : K} (hσ : σ * σ = 1) : (σ • J (Fin 3) K) ∈ symplecticGroup (Fin 3) K := by
  rw [SymplecticGroup.mem_iff']
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hσ, one_smul]
  exact SymplecticGroup.mem_iff'.1 (SymplecticGroup.J_mem (Fin 3) K)

lemma U_sq {σ : K} (hσ : σ * σ = 1) : (σ • J (Fin 3) K) * (σ • J (Fin 3) K) = -1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hσ, one_smul, J_squared]

lemma U_mulVec_U {σ : K} (hσ : σ * σ = 1) (x : V6 K) :
    (σ • J (Fin 3) K) *ᵥ ((σ • J (Fin 3) K) *ᵥ x) = -x := by
  rw [mulVec_mulVec, U_sq hσ, neg_mulVec, one_mulVec]

lemma symp_U_eq_neg_dot {σ : K} (hσ : σ * σ = 1) (x y : V6 K) :
    symp σ x ((σ • J (Fin 3) K) *ᵥ y) = -(x ⬝ᵥ y) := by
  unfold symp
  rw [smul_mulVec, mulVec_smul, mulVec_mulVec, J_squared, neg_mulVec, one_mulVec,
    dotProduct_smul, dotProduct_neg, smul_eq_mul]
  calc σ * (σ * -(x ⬝ᵥ y)) = (σ * σ) * -(x ⬝ᵥ y) := by ring
    _ = -(x ⬝ᵥ y) := by rw [hσ, one_mul]

lemma symp_nondeg {σ : K} (hσ : σ * σ = 1) {x : V6 K} (h : ∀ y, symp σ x y = 0) : x = 0 := by
  have h1 := h ((σ • J (Fin 3) K) *ᵥ x)
  rw [symp_U_eq_neg_dot hσ, neg_eq_zero] at h1
  exact dotProduct_self_eq_zero.1 h1

lemma inv_mulVec_self {a : M6 K} (ha : a * a = 1) (x : V6 K) : a *ᵥ (a *ᵥ x) = x := by
  rw [mulVec_mulVec, ha, one_mulVec]

/-- Three-involution obstruction for `σ • J_3` (reusing the argument from `arxiv-2309.01785-c2`). -/
lemma not_three_inv {σ : K} (hσ : σ * σ = 1)
    {a b c : M6 K} (ha : a ∈ symplecticGroup (Fin 3) K) (hb : b ∈ symplecticGroup (Fin 3) K)
    (hc : c ∈ symplecticGroup (Fin 3) K) (ha2 : a * a = 1) (hb2 : b * b = 1) (hc2 : c * c = 1)
    (heq : σ • J (Fin 3) K = a * b * c) : False := by
  obtain ⟨ε, _, he⟩ := big_eig two_ne_zero_K (toLin' a) (inv_mulVec_self ha2)
    (by rw [LinearMap.det_toLin', SymplecticGroup.det_eq_one ha]) finrank_V6
  obtain ⟨δ, _, hd⟩ := big_eig two_ne_zero_K (toLin' b) (inv_mulVec_self hb2)
    (by rw [LinearMap.det_toLin', SymplecticGroup.det_eq_one hb]) finrank_V6
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (E (toLin' a) ε) (E (toLin' b) δ)
  have hle : finrank K ↥(E (toLin' a) ε ⊔ E (toLin' b) δ) ≤ 6 := by
    simpa [finrank_V6] using Submodule.finrank_le (E (toLin' a) ε ⊔ E (toLin' b) δ)
  have hpos : 0 < finrank K ↥(E (toLin' a) ε ⊓ E (toLin' b) δ) := by omega
  obtain ⟨⟨x, hxa, hxb⟩, hx0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
  have hxa' : a *ᵥ x = ε • x := (mem_E _ _ _).1 hxa
  have hxb' : b *ᵥ x = δ • x := (mem_E _ _ _).1 hxb
  have hx : x ≠ 0 := fun h => hx0 (Subtype.ext h)
  have hcc : c *ᵥ (c *ᵥ x) = x := inv_mulVec_self hc2 x
  have hy : c *ᵥ x ≠ 0 := by intro h; rw [h, mulVec_zero] at hcc; exact hx hcc.symm
  have h1 : symp σ (c *ᵥ x) ((σ • J (Fin 3) K) *ᵥ (c *ᵥ x)) = -((c *ᵥ x) ⬝ᵥ (c *ᵥ x)) :=
    symp_U_eq_neg_dot hσ _ _
  have h2 : (σ • J (Fin 3) K) *ᵥ (c *ᵥ x) = (δ * ε) • x := by
    rw [heq, ← mulVec_mulVec, hcc, ← mulVec_mulVec, hxb', mulVec_smul, hxa', smul_smul]
  have h3 : symp σ (c *ᵥ x) x = 0 := by
    have ha1 := symp_inv (σ := σ) hc x (c *ᵥ x)
    rw [hcc] at ha1
    have ha2 := symp_alt σ (c *ᵥ x) x
    linarith
  rw [h2, symp_smul_right, h3, mul_zero] at h1
  have h4 := dot_pos hy
  linarith

lemma smul_symp_mem {ε : K} (hε : ε * ε = 1) {a : M6 K} (ha : a ∈ symplecticGroup (Fin 3) K) :
    ε • a ∈ symplecticGroup (Fin 3) K := by
  rw [SymplecticGroup.mem_iff']
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hε, one_smul]
  exact SymplecticGroup.mem_iff'.1 ha

lemma smul_inv_sq {ε : K} (hε : ε * ε = 1) {a : M6 K} (ha : a * a = 1) :
    (ε • a) * (ε • a) = 1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hε, one_smul, ha]

lemma E_eq_top_imp_eq_smul {a : M6 K} {ε : K} (h : finrank K (E (toLin' a) ε) = 6) :
    a = ε • (1 : M6 K) := by
  have htop : E (toLin' a) ε = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [h, finrank_V6])
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  have hx : x ∈ E (toLin' a) ε := by rw [htop]; trivial
  have := (mem_E _ _ _).1 hx
  simpa [toLin'_apply, smul_mulVec] using this

lemma normalize_inv {a : M6 K} (ha : a ∈ symplecticGroup (Fin 3) K) (ha2 : a * a = 1)
    (hne1 : a ≠ 1) (hnem1 : a ≠ -1) :
    ∃ ε : K, ε * ε = 1 ∧
      finrank K (E (toLin' (ε • a)) (-1)) = 2 ∧ finrank K (E (toLin' (ε • a)) 1) = 4 := by
  have hdim := dims_inv two_ne_zero_K (toLin' a) (inv_mulVec_self ha2)
  rw [finrank_V6] at hdim
  obtain ⟨r, hr⟩ := even_neg_inv two_ne_zero_K (toLin' a) (inv_mulVec_self ha2)
    (by rw [LinearMap.det_toLin', SymplecticGroup.det_eq_one ha])
  have hne0 : finrank K (E (toLin' a) (-1)) ≠ 0 := by
    intro h0
    have h6 : finrank K (E (toLin' a) 1) = 6 := by omega
    have := E_eq_top_imp_eq_smul h6
    simp at this
    exact hne1 this
  have hne6 : finrank K (E (toLin' a) (-1)) ≠ 6 := by
    intro h6
    have := E_eq_top_imp_eq_smul h6
    simp at this
    exact hnem1 this
  have hcases : finrank K (E (toLin' a) (-1)) = 2 ∨ finrank K (E (toLin' a) (-1)) = 4 := by omega
  rcases hcases with h2 | h4
  · refine ⟨1, by simp, ?_, ?_⟩
    · rw [one_smul]; exact h2
    · rw [one_smul]; omega
  · refine ⟨-1, by simp, ?_, ?_⟩
    · have hswap : E (toLin' ((-1 : K) • a)) (-1) = E (toLin' a) 1 := by
        ext x
        simp only [mem_E, toLin'_apply, neg_one_smul, neg_mulVec, one_smul, neg_inj]
      rw [hswap]; omega
    · have hswap : E (toLin' ((-1 : K) • a)) 1 = E (toLin' a) (-1) := by
        ext x
        simp only [mem_E, toLin'_apply, neg_one_smul, neg_mulVec, one_smul, neg_eq_iff_eq_neg]
      rw [hswap]; exact h4

/-- Symplectic orthogonal complement of a subspace `S`. -/
def sOrth (σ : K) (S : Submodule K (V6 K)) : Submodule K (V6 K) where
  carrier := { x | ∀ y ∈ S, symp σ x y = 0 }
  add_mem' hx hy y hyS := by rw [symp_add_left, hx y hyS, hy y hyS, add_zero]
  zero_mem' y _ := symp_zero_left σ y
  smul_mem' c x hx y hyS := by rw [symp_smul_left, hx y hyS, mul_zero]

lemma mem_sOrth {σ : K} {S : Submodule K (V6 K)} {x : V6 K} :
    x ∈ sOrth σ S ↔ ∀ y ∈ S, symp σ x y = 0 := Iff.rfl

lemma finrank_sOrth_ge (σ : K) (S : Submodule K (V6 K)) :
    6 - finrank K S ≤ finrank K (sOrth σ S) := by
  let φ : V6 K →ₗ[K] (S →ₗ[K] K) :=
    { toFun := fun x =>
        { toFun := fun y => symp σ x y.1
          map_add' := fun y z => symp_add_right σ x y.1 z.1
          map_smul' := fun c y => by simp [symp_smul_right] }
      map_add' := fun x₁ x₂ => by ext y; exact symp_add_left σ x₁ x₂ y.1
      map_smul' := fun c x => by ext y; simp [symp_smul_left] }
  have hker : LinearMap.ker φ = sOrth σ S := by
    ext x
    simp [φ, LinearMap.mem_ker, mem_sOrth, LinearMap.ext_iff]
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hker, finrank_V6] at hrn
  have hle : finrank K (LinearMap.range φ) ≤ finrank K (S →ₗ[K] K) := Submodule.finrank_le _
  have hdual : finrank K (S →ₗ[K] K) = finrank K S := by
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
  omega

lemma symp_orth_eig {σ : K} {a : M6 K} (ha : a ∈ symplecticGroup (Fin 3) K)
    {x y : V6 K} (hx : x ∈ E (toLin' a) 1) (hy : y ∈ E (toLin' a) (-1)) :
    symp σ x y = 0 := by
  have hx' : a *ᵥ x = x := by simpa using (mem_E _ _ _).1 hx
  have hy' : a *ᵥ y = -y := by simpa using (mem_E _ _ _).1 hy
  have h := symp_inv (σ := σ) ha x y
  rw [hx', hy', symp_neg_right] at h
  linarith

lemma eig_neg_nondeg {σ : K} (hσ : σ * σ = 1) {a : M6 K}
    (ha : a ∈ symplecticGroup (Fin 3) K) (ha2 : a * a = 1)
    {x : V6 K} (hx : x ∈ E (toLin' a) (-1)) (h : ∀ y ∈ E (toLin' a) (-1), symp σ x y = 0) :
    x = 0 := by
  apply symp_nondeg hσ
  intro z
  have hz : z = (2 : K)⁻¹ • (z + a *ᵥ z) + (2 : K)⁻¹ • (z - a *ᵥ z) := by
    rw [← smul_add, add_add_sub_cancel, ← two_smul K z, smul_smul,
      inv_mul_cancel₀ two_ne_zero_K, one_smul]
  rw [hz, symp_add_right]
  have hp : (2 : K)⁻¹ • (z + a *ᵥ z) ∈ E (toLin' a) 1 := by
    rw [mem_E, toLin'_apply, mulVec_smul, mulVec_add, inv_mulVec_self ha2, one_smul, add_comm]
  have hm : (2 : K)⁻¹ • (z - a *ᵥ z) ∈ E (toLin' a) (-1) := by
    rw [mem_E, toLin'_apply, mulVec_smul, mulVec_sub, inv_mulVec_self ha2]; module
  have h1 : symp σ x ((2 : K)⁻¹ • (z + a *ᵥ z)) = 0 := by
    rw [symp_alt, symp_orth_eig ha hp hx, neg_zero]
  have h2 : symp σ x ((2 : K)⁻¹ • (z - a *ᵥ z)) = 0 := h _ hm
  rw [h1, h2, add_zero]

lemma mem_E_one_of_orth_E_neg {σ : K} (hσ : σ * σ = 1) {a : M6 K}
    (ha : a ∈ symplecticGroup (Fin 3) K) (ha2 : a * a = 1)
    {x : V6 K} (h : ∀ y ∈ E (toLin' a) (-1), symp σ y x = 0) :
    x ∈ E (toLin' a) 1 := by
  have hx : x = (2 : K)⁻¹ • (x + a *ᵥ x) + (2 : K)⁻¹ • (x - a *ᵥ x) := by
    rw [← smul_add, add_add_sub_cancel, ← two_smul K x, smul_smul,
      inv_mul_cancel₀ two_ne_zero_K, one_smul]
  have hp : (2 : K)⁻¹ • (x + a *ᵥ x) ∈ E (toLin' a) 1 := by
    rw [mem_E, toLin'_apply, mulVec_smul, mulVec_add, inv_mulVec_self ha2, one_smul, add_comm]
  have hm : (2 : K)⁻¹ • (x - a *ᵥ x) ∈ E (toLin' a) (-1) := by
    rw [mem_E, toLin'_apply, mulVec_smul, mulVec_sub, inv_mulVec_self ha2]; module
  have hm0 : (2 : K)⁻¹ • (x - a *ᵥ x) = 0 := by
    apply eig_neg_nondeg hσ ha ha2 hm
    intro y hy
    have h0 := h y hy
    rw [hx, symp_add_right, symp_alt σ y ((2 : K)⁻¹ • (x + a *ᵥ x)), symp_orth_eig ha hp hy,
      neg_zero, zero_add] at h0
    rw [symp_alt, h0, neg_zero]
  rw [hx, hm0, add_zero]
  exact hp

/-- On a 2-dimensional `s`-nondegenerate subspace, an `s`-self-adjoint endomorphism is a scalar. -/
lemma self_adj_on_dim2_scalar {σ : K} {W : Submodule K (V6 K)}
    (hdim : finrank K W = 2)
    (hnd : ∀ x ∈ W, (∀ y ∈ W, symp σ x y = 0) → x = 0)
    (L : V6 K →ₗ[K] V6 K)
    (hstab : ∀ x ∈ W, L x ∈ W)
    (hsa : ∀ x ∈ W, ∀ y ∈ W, symp σ x (L y) = symp σ (L x) y) :
    ∃ c : K, ∀ x ∈ W, L x = c • x := by
  let b := Module.finBasisOfFinrankEq K W hdim
  let u : V6 K := (b 0).1
  let v : V6 K := (b 1).1
  have hu : u ∈ W := (b 0).2
  have hv : v ∈ W := (b 1).2
  have hspan : ∀ x ∈ W, ∃ α β : K, x = α • u + β • v := by
    intro x hx
    let r := b.repr ⟨x, hx⟩
    refine ⟨r 0, r 1, ?_⟩
    have hsum := b.sum_repr ⟨x, hx⟩
    rw [Fin.sum_univ_two] at hsum
    exact (congrArg Subtype.val hsum).symm
  have huv : symp σ u v ≠ 0 := by
    intro h0
    have hu0 : u = 0 := by
      apply hnd u hu
      intro y hy
      obtain ⟨α, β, rfl⟩ := hspan y hy
      rw [symp_add_right, symp_smul_right, symp_smul_right, symp_self, h0]
      ring
    have hb0 : b 0 = 0 := Subtype.ext hu0
    exact b.ne_zero 0 hb0
  obtain ⟨α₁, β₁, hLu⟩ := hspan (L u) (hstab u hu)
  obtain ⟨α₂, β₂, hLv⟩ := hspan (L v) (hstab v hv)
  have hβ1 : β₁ = 0 := by
    have h := hsa u hu u hu
    rw [hLu, symp_add_right, symp_smul_right, symp_smul_right, symp_self,
      symp_add_left, symp_smul_left, symp_smul_left, symp_self, symp_alt σ v u] at h
    have h2 : (2 * β₁) * symp σ u v = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · exact absurd h3 huv
  have hα2 : α₂ = 0 := by
    have h := hsa v hv v hv
    rw [hLv, symp_add_right, symp_smul_right, symp_smul_right, symp_self,
      symp_add_left, symp_smul_left, symp_smul_left, symp_self, symp_alt σ v u] at h
    have h2 : (2 * α₂) * symp σ u v = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · exact absurd h3 huv
  have hαβ : α₁ = β₂ := by
    have h := hsa u hu v hv
    rw [hLu, hLv, hβ1, hα2, zero_smul, zero_smul, add_zero, zero_add,
      symp_smul_right, symp_smul_left] at h
    have h2 : (α₁ - β₂) * symp σ u v = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · exact absurd h3 huv
  refine ⟨α₁, fun x hx => ?_⟩
  obtain ⟨α, β, rfl⟩ := hspan x hx
  rw [map_add, map_smul, map_smul, hLu, hLv, hβ1, hα2, ← hαβ]
  module

/-- Structural scalar lemma for a product of two rank-1 symplectic involutions. -/
lemma prod_two_rank1 {σ : K} (hσ : σ * σ = 1) {i₁ i₂ : M6 K}
    (h1 : i₁ ∈ symplecticGroup (Fin 3) K) (h2 : i₂ ∈ symplecticGroup (Fin 3) K)
    (hi1 : i₁ * i₁ = 1) (hi2 : i₂ * i₂ = 1)
    (hd1 : finrank K (E (toLin' i₁) (-1)) = 2) (hd2 : finrank K (E (toLin' i₂) (-1)) = 2)
    (hnc : (i₁ * i₂) * (i₁ * i₂) ≠ 1) :
    ∃ c : K, ∀ x : V6 K,
      ((i₁ * i₂ + i₂ * i₁ - c • (1 : M6 K)) *ᵥ x) ∈ E (toLin' i₁) 1 ⊓ E (toLin' i₂) 1 := by
  let L : V6 K →ₗ[K] V6 K := toLin' (i₁ * i₂ + i₂ * i₁)
  have hA1 : i₁ * i₂ ∈ symplecticGroup (Fin 3) K := Submonoid.mul_mem _ h1 h2
  have hA2 : i₂ * i₁ ∈ symplecticGroup (Fin 3) K := Submonoid.mul_mem _ h2 h1
  have hAA' : (i₁ * i₂) * (i₂ * i₁) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc i₂ i₂ i₁, hi2, Matrix.one_mul, hi1]
  have hsa : ∀ x y : V6 K, symp σ x (L y) = symp σ (L x) y := by
    intro x y
    change symp σ x ((i₁ * i₂ + i₂ * i₁) *ᵥ y) = symp σ ((i₁ * i₂ + i₂ * i₁) *ᵥ x) y
    rw [add_mulVec, add_mulVec, symp_add_right, symp_add_left]
    have e1 : symp σ x ((i₁ * i₂) *ᵥ y) = symp σ ((i₂ * i₁) *ᵥ x) y := by
      have := symp_inv (σ := σ) hA1 ((i₂ * i₁) *ᵥ x) y
      rw [mulVec_mulVec, hAA', one_mulVec] at this
      exact this
    have e2 : symp σ x ((i₂ * i₁) *ᵥ y) = symp σ ((i₁ * i₂) *ᵥ x) y := by
      have := symp_inv (σ := σ) hA2 ((i₁ * i₂) *ᵥ x) y
      have hA'A : (i₂ * i₁) * (i₁ * i₂) = 1 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc i₁ i₁ i₂, hi1, Matrix.one_mul, hi2]
      rw [mulVec_mulVec, hA'A, one_mulVec] at this
      exact this
    rw [e1, e2, add_comm]
  have hstab1 : ∀ x ∈ E (toLin' i₁) (-1), L x ∈ E (toLin' i₁) (-1) := by
    intro x hx
    have hx' : i₁ *ᵥ x = -x := by simpa using (mem_E _ _ _).1 hx
    rw [mem_E, toLin'_apply]
    change i₁ *ᵥ ((i₁ * i₂ + i₂ * i₁) *ᵥ x) = (-1 : K) • ((i₁ * i₂ + i₂ * i₁) *ᵥ x)
    rw [add_mulVec, mulVec_add, ← mulVec_mulVec, ← mulVec_mulVec, hx', mulVec_neg, mulVec_neg,
      inv_mulVec_self hi1, neg_one_smul, neg_add, neg_neg, add_comm]
  have hstab2 : ∀ x ∈ E (toLin' i₂) (-1), L x ∈ E (toLin' i₂) (-1) := by
    intro x hx
    have hx' : i₂ *ᵥ x = -x := by simpa using (mem_E _ _ _).1 hx
    rw [mem_E, toLin'_apply]
    change i₂ *ᵥ ((i₁ * i₂ + i₂ * i₁) *ᵥ x) = (-1 : K) • ((i₁ * i₂ + i₂ * i₁) *ᵥ x)
    rw [add_mulVec, mulVec_add, ← mulVec_mulVec, ← mulVec_mulVec, hx', mulVec_neg, mulVec_neg,
      inv_mulVec_self hi2, neg_one_smul, neg_add, neg_neg, add_comm]
  obtain ⟨c₁, hc1⟩ := self_adj_on_dim2_scalar hd1 (fun x hx => eig_neg_nondeg hσ h1 hi1 hx) L hstab1
    (fun x _ y _ => hsa x y)
  obtain ⟨c₂, hc2⟩ := self_adj_on_dim2_scalar hd2 (fun x hx => eig_neg_nondeg hσ h2 hi2 hx) L hstab2
    (fun x _ y _ => hsa x y)
  have hex : ∃ x ∈ E (toLin' i₁) (-1), ∃ y ∈ E (toLin' i₂) (-1), symp σ x y ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hcomm : i₁ * i₂ = i₂ * i₁ := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro z
      have h12 : ∀ w ∈ E (toLin' i₂) (-1), i₁ *ᵥ w = w := by
        intro w hw
        have : w ∈ E (toLin' i₁) 1 :=
          mem_E_one_of_orth_E_neg hσ h1 hi1 (fun x hx => hall x hx w hw)
        simpa using (mem_E _ _ _).1 this
      have h21 : ∀ w ∈ E (toLin' i₂) 1, i₁ *ᵥ w ∈ E (toLin' i₂) 1 := by
        intro w hw
        apply mem_E_one_of_orth_E_neg hσ h2 hi2
        intro y hy
        have := symp_inv (σ := σ) h1 y (i₁ *ᵥ w)
        rw [h12 y hy, inv_mulVec_self hi1] at this
        rw [← this, symp_alt, symp_orth_eig h2 hw hy, neg_zero]
      have hz : z = (2 : K)⁻¹ • (z + i₂ *ᵥ z) + (2 : K)⁻¹ • (z - i₂ *ᵥ z) := by
        rw [← smul_add, add_add_sub_cancel, ← two_smul K z, smul_smul,
          inv_mul_cancel₀ two_ne_zero_K, one_smul]
      have hp : (2 : K)⁻¹ • (z + i₂ *ᵥ z) ∈ E (toLin' i₂) 1 := by
        rw [mem_E, toLin'_apply, mulVec_smul, mulVec_add, inv_mulVec_self hi2, one_smul, add_comm]
      have hm : (2 : K)⁻¹ • (z - i₂ *ᵥ z) ∈ E (toLin' i₂) (-1) := by
        rw [mem_E, toLin'_apply, mulVec_smul, mulVec_sub, inv_mulVec_self hi2]; module
      have hp1 : i₂ *ᵥ ((2 : K)⁻¹ • (z + i₂ *ᵥ z)) = (2 : K)⁻¹ • (z + i₂ *ᵥ z) := by
        simpa using (mem_E _ _ _).1 hp
      have hm1 : i₂ *ᵥ ((2 : K)⁻¹ • (z - i₂ *ᵥ z)) = -((2 : K)⁻¹ • (z - i₂ *ᵥ z)) := by
        have h := (mem_E _ _ _).1 hm
        rw [toLin'_apply, neg_one_smul] at h
        exact h
      have hpi1 : i₂ *ᵥ (i₁ *ᵥ ((2 : K)⁻¹ • (z + i₂ *ᵥ z))) =
          i₁ *ᵥ ((2 : K)⁻¹ • (z + i₂ *ᵥ z)) := by
        simpa using (mem_E _ _ _).1 (h21 _ hp)
      change (i₁ * i₂) *ᵥ z = (i₂ * i₁) *ᵥ z
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      conv_lhs => rw [hz]
      conv_rhs => rw [hz]
      rw [mulVec_add, mulVec_add, mulVec_add, mulVec_add, hp1, hm1, mulVec_neg,
        hpi1, h12 _ hm, hm1]
    apply hnc
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc i₂ i₁ i₂, ← hcomm,
      Matrix.mul_assoc i₁ i₂ i₂, hi2, Matrix.mul_one, hi1]
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hex
  have hc12 : c₁ = c₂ := by
    have h := hsa x₀ y₀
    rw [hc1 x₀ hx₀, hc2 y₀ hy₀, symp_smul_right, symp_smul_left] at h
    have h' : (c₁ - c₂) * symp σ x₀ y₀ = 0 := by linarith
    rcases mul_eq_zero.1 h' with h0 | h0
    · linarith
    · exact absurd h0 hxy₀
  refine ⟨c₁, fun x => ⟨?_, ?_⟩⟩
  · apply mem_E_one_of_orth_E_neg hσ h1 hi1
    intro w hw
    have h := hsa w x
    rw [hc1 w hw] at h
    rw [sub_mulVec, smul_mulVec, one_mulVec, symp_sub_right, symp_smul_right]
    change symp σ w (L x) - c₁ * symp σ w x = 0
    rw [h, symp_smul_left, sub_self]
  · apply mem_E_one_of_orth_E_neg hσ h2 hi2
    intro w hw
    have h := hsa w x
    rw [hc2 w hw, ← hc12] at h
    rw [sub_mulVec, smul_mulVec, one_mulVec, symp_sub_right, symp_smul_right]
    change symp σ w (L x) - c₁ * symp σ w x = 0
    rw [h, symp_smul_left, sub_self]

/-- Anti-isometry of `x ↦ symp σ x ((i₁ * i₂) *ᵥ x)` under `i₁`. -/
lemma quad_anti {σ : K} {i₁ i₂ : M6 K}
    (h1 : i₁ ∈ symplecticGroup (Fin 3) K) (h2 : i₂ ∈ symplecticGroup (Fin 3) K)
    (hi1 : i₁ * i₁ = 1) (hi2 : i₂ * i₂ = 1) (x : V6 K) :
    symp σ (i₁ *ᵥ x) ((i₁ * i₂) *ᵥ (i₁ *ᵥ x)) = -symp σ x ((i₁ * i₂) *ᵥ x) := by
  have h := symp_inv (σ := σ) h1 x ((i₂ * i₁) *ᵥ x)
  rw [mulVec_mulVec, Matrix.mul_assoc, ← mulVec_mulVec x i₁ (i₂ * i₁)]
  rw [h]
  have hA : i₁ * i₂ ∈ symplecticGroup (Fin 3) K := Submonoid.mul_mem _ h1 h2
  have hAA' : (i₁ * i₂) * (i₂ * i₁) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc i₂ i₂ i₁, hi2, Matrix.one_mul, hi1]
  have h' := symp_inv (σ := σ) hA x ((i₂ * i₁) *ᵥ x)
  rw [mulVec_mulVec, hAA', one_mulVec] at h'
  rw [← h', symp_alt]

/-- Dimension clash via anti-isometry of `x ↦ symp σ x ((i₁ * i₂) *ᵥ x)`. -/
lemma no_neg_pos_clash {σ : K} {i₁ i₂ : M6 K}
    (h1 : i₁ ∈ symplecticGroup (Fin 3) K) (h2 : i₂ ∈ symplecticGroup (Fin 3) K)
    (hi1 : i₁ * i₁ = 1) (hi2 : i₂ * i₂ = 1)
    {H N : Submodule K (V6 K)}
    (hdim : 6 < finrank K H + finrank K N)
    (hH : ∀ x ∈ H, symp σ x ((i₁ * i₂) *ᵥ x) ≤ 0)
    (hN : ∀ x ∈ N, x ≠ 0 → symp σ x ((i₁ * i₂) *ᵥ x) < 0) : False := by
  let N' : Submodule K (V6 K) := N.map (toLin' i₁)
  have hdimN' : finrank K ↥N' = finrank K ↥N := by
    apply finrank_map_eq_of_inj_on
    intro x _ hx
    have := congrArg (i₁ *ᵥ ·) hx
    simpa [inv_mulVec_self hi1] using this
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq H N'
  rw [hdimN'] at hsum
  have hle : finrank K ↥(H ⊔ N') ≤ 6 := by
    simpa [finrank_V6] using Submodule.finrank_le (H ⊔ N')
  have hpos : 0 < finrank K ↥(H ⊓ N') := by omega
  obtain ⟨⟨z, hzH, hzN'⟩, hz0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
  have hz : z ≠ 0 := fun h => hz0 (Subtype.ext h)
  rcases hzN' with ⟨y, hyN, rfl⟩
  have hy : y ≠ 0 := by intro h; apply hz; simp [h]
  have hle0 := hH (toLin' i₁ y) hzH
  have hlt0 := hN y hyN hy
  have hanti := quad_anti (σ := σ) h1 h2 hi1 hi2 y
  change symp σ (i₁ *ᵥ y) ((i₁ * i₂) *ᵥ (i₁ *ᵥ y)) ≤ 0 at hle0
  linarith

/-- A `U`-invariant subspace of `V6 K` cannot have dimension `3`. -/
lemma no_dim3_U_inv {σ : K} (hσ : σ * σ = 1) {S : Submodule K (V6 K)}
    (hU : ∀ x ∈ S, (σ • J (Fin 3) K) *ᵥ x ∈ S) (h3 : finrank K S = 3) : False := by
  let f : S →ₗ[K] S :=
    (toLin' (σ • J (Fin 3) K)).restrict (p := S) (q := S) (fun x hx => hU x hx)
  have hf2 : f * f = (-1 : K) • LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (σ • J (Fin 3) K) *ᵥ ((σ • J (Fin 3) K) *ᵥ x.1) = (-1 : K) • x.1
    rw [U_mulVec_U hσ, neg_one_smul]
  have hdet : LinearMap.det (f * f) = (-1 : K) ^ 3 := by
    rw [hf2, LinearMap.det_smul, LinearMap.det_id, mul_one, h3]
  rw [map_mul] at hdet
  have hsq : 0 ≤ LinearMap.det f * LinearMap.det f := mul_self_nonneg _
  have hm1 : ((-1 : K) ^ 3) = -1 := by norm_num
  linarith

/-- A `3`-dimensional subspace cannot be `s`-nondegenerate. -/
lemma no_dim3_nondeg {σ : K} {S : Submodule K (V6 K)}
    (hnd : ∀ x ∈ S, (∀ y ∈ S, symp σ x y = 0) → x = 0) (h3 : finrank K S = 3) : False := by
  let b := Module.finBasisOfFinrankEq K S h3
  let M : Matrix (Fin 3) (Fin 3) K := Matrix.of (fun i j => symp σ (b i).1 (b j).1)
  have hMt : Mᵀ = -M := by
    ext i j
    simp only [M, transpose_apply, neg_apply, Matrix.of_apply]
    exact symp_alt σ _ _
  have hdet : M.det = 0 := by
    have h1 : M.det = (-M).det := by rw [← hMt, Matrix.det_transpose]
    rw [Matrix.det_neg, Fintype.card_fin] at h1
    have h2 : ((-1 : K) ^ 3) = -1 := by norm_num
    rw [h2] at h1
    linarith
  obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  let x : S := ∑ j : Fin 3, v j • b j
  have hx0 : x ≠ 0 := by
    intro hx
    have hv : ∀ j, v j = 0 := fun j => by
      have := congrArg (fun z => b.repr z j) hx
      simp only [x, map_sum, map_smul, Basis.repr_self, Finsupp.coe_finset_sum, Finsupp.coe_smul,
        Finset.sum_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_zero, Finsupp.coe_zero,
        Pi.zero_apply] at this
      exact this
    exact hv0 (funext hv)
  have hxorth : ∀ y ∈ S, symp σ x.1 y = 0 := by
    intro y hy
    have hsum : ∑ i : Fin 3, b.repr ⟨y, hy⟩ i • b i = ⟨y, hy⟩ := b.sum_repr ⟨y, hy⟩
    have hyval : y = ∑ i : Fin 3, b.repr ⟨y, hy⟩ i • (b i).1 := by
      have := congrArg Subtype.val hsum
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
      exact this.symm
    rw [hyval]
    have hlin : ∀ i : Fin 3, symp σ x.1 (b i).1 = 0 := by
      intro i
      rw [symp_alt]
      have hbi : symp σ (b i).1 x.1 = (M *ᵥ v) i := by
        have hxval : x.1 = ∑ j : Fin 3, v j • (b j).1 := by simp [x]
        rw [hxval]
        change σ * ((b i).1 ⬝ᵥ (J (Fin 3) K *ᵥ ∑ j : Fin 3, v j • (b j).1)) =
          ∑ j : Fin 3, symp σ (b i).1 (b j).1 * v j
        rw [mulVec_sum, dotProduct_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [mulVec_smul, dotProduct_smul, smul_eq_mul]; unfold symp; ring
      rw [hbi, hMv]
      simp
    simp only [symp]
    rw [mulVec_sum, dotProduct_sum, Finset.mul_sum]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
    have hi := hlin i
    unfold symp at hi
    calc σ * (b.repr ⟨y, hy⟩ i * (x.1 ⬝ᵥ (J (Fin 3) K *ᵥ (b i).1)))
        = b.repr ⟨y, hy⟩ i * (σ * (x.1 ⬝ᵥ (J (Fin 3) K *ᵥ (b i).1))) := by ring
      _ = b.repr ⟨y, hy⟩ i * 0 := by rw [hi]
      _ = 0 := mul_zero _
  exact hx0 (Subtype.ext (hnd x.1 x.2 hxorth))

/-- Packaged hypotheses for a rank-1 four-involution decomposition of `σ • J_3`. -/
structure Setup (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  σ : K
  hσ : σ * σ = 1
  i₁ : M6 K
  i₂ : M6 K
  i₃ : M6 K
  i₄ : M6 K
  h1 : i₁ ∈ symplecticGroup (Fin 3) K
  h2 : i₂ ∈ symplecticGroup (Fin 3) K
  h3 : i₃ ∈ symplecticGroup (Fin 3) K
  h4 : i₄ ∈ symplecticGroup (Fin 3) K
  hi1 : i₁ * i₁ = 1
  hi2 : i₂ * i₂ = 1
  hi3 : i₃ * i₃ = 1
  hi4 : i₄ * i₄ = 1
  hd1m : finrank K (E (toLin' i₁) (-1)) = 2
  hd1p : finrank K (E (toLin' i₁) 1) = 4
  hd2m : finrank K (E (toLin' i₂) (-1)) = 2
  hd2p : finrank K (E (toLin' i₂) 1) = 4
  hd3m : finrank K (E (toLin' i₃) (-1)) = 2
  hd3p : finrank K (E (toLin' i₃) 1) = 4
  hd4m : finrank K (E (toLin' i₄) (-1)) = 2
  hd4p : finrank K (E (toLin' i₄) 1) = 4
  heq : σ • J (Fin 3) K = i₁ * i₂ * i₃ * i₄
  cA : K
  cB : K
  hvA : ∀ x : V6 K, ((i₁ * i₂ + i₂ * i₁ - cA • (1 : M6 K)) *ᵥ x) ∈
    E (toLin' i₁) 1 ⊓ E (toLin' i₂) 1
  hvB : ∀ x : V6 K, ((i₃ * i₄ + i₄ * i₃ - cB • (1 : M6 K)) *ᵥ x) ∈
    E (toLin' i₃) 1 ⊓ E (toLin' i₄) 1

namespace Setup

variable (S : Setup K)

abbrev U : M6 K := S.σ • J (Fin 3) K
abbrev A : M6 K := S.i₁ * S.i₂
abbrev A' : M6 K := S.i₂ * S.i₁
abbrev B : M6 K := S.i₃ * S.i₄
abbrev B' : M6 K := S.i₄ * S.i₃
abbrev VA : Submodule K (V6 K) := E (toLin' S.i₁) 1 ⊓ E (toLin' S.i₂) 1
abbrev VB : Submodule K (V6 K) := E (toLin' S.i₃) 1 ⊓ E (toLin' S.i₄) 1
def vA (x : V6 K) : V6 K := (S.A + S.A' - S.cA • (1 : M6 K)) *ᵥ x
def vB (x : V6 K) : V6 K := (S.B + S.B' - S.cB • (1 : M6 K)) *ᵥ x

/-- Dual setup obtained by reversing the product: `B' * A' = -U`. -/
def dual : Setup K where
  σ := -S.σ
  hσ := by rw [neg_mul_neg, S.hσ]
  i₁ := S.i₄
  i₂ := S.i₃
  i₃ := S.i₂
  i₄ := S.i₁
  h1 := S.h4
  h2 := S.h3
  h3 := S.h2
  h4 := S.h1
  hi1 := S.hi4
  hi2 := S.hi3
  hi3 := S.hi2
  hi4 := S.hi1
  hd1m := S.hd4m
  hd1p := S.hd4p
  hd2m := S.hd3m
  hd2p := S.hd3p
  hd3m := S.hd2m
  hd3p := S.hd2p
  hd4m := S.hd1m
  hd4p := S.hd1p
  heq := by
    have h1 : (S.i₁ * S.i₂ * S.i₃ * S.i₄) * (S.i₄ * S.i₃ * S.i₂ * S.i₁) = 1 := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc S.i₄ S.i₄, S.hi4, Matrix.one_mul,
        ← Matrix.mul_assoc S.i₃ S.i₃, S.hi3, Matrix.one_mul,
        ← Matrix.mul_assoc S.i₂ S.i₂, S.hi2, Matrix.one_mul, S.hi1]
    have h2 : (S.σ • J (Fin 3) K) * (S.i₄ * S.i₃ * S.i₂ * S.i₁) = 1 := by
      rw [S.heq]; exact h1
    have h3 := congrArg ((-(S.σ • J (Fin 3) K)) * ·) h2
    rw [Matrix.mul_one, ← Matrix.mul_assoc, Matrix.neg_mul, U_sq S.hσ, neg_neg,
      Matrix.one_mul, ← neg_smul] at h3
    exact h3.symm
  cA := S.cB
  cB := S.cA
  hvA := fun x => by
    have := S.hvB x
    rw [add_comm S.B S.B'] at this
    exact ⟨this.2, this.1⟩
  hvB := fun x => by
    have := S.hvA x
    rw [add_comm S.A S.A'] at this
    exact ⟨this.2, this.1⟩

lemma hA_mem : S.A ∈ symplecticGroup (Fin 3) K := Submonoid.mul_mem _ S.h1 S.h2
lemma hA'_mem : S.A' ∈ symplecticGroup (Fin 3) K := Submonoid.mul_mem _ S.h2 S.h1
lemma hB_mem : S.B ∈ symplecticGroup (Fin 3) K := Submonoid.mul_mem _ S.h3 S.h4
lemma hB'_mem : S.B' ∈ symplecticGroup (Fin 3) K := Submonoid.mul_mem _ S.h4 S.h3
lemma hU_mem : S.U ∈ symplecticGroup (Fin 3) K := symp_U_mem S.hσ

lemma AA'_eq : S.A * S.A' = 1 := by
  simp only [A, A', Matrix.mul_assoc]
  rw [← Matrix.mul_assoc S.i₂ S.i₂, S.hi2, Matrix.one_mul, S.hi1]

lemma A'A_eq : S.A' * S.A = 1 := by
  simp only [A, A', Matrix.mul_assoc]
  rw [← Matrix.mul_assoc S.i₁ S.i₁, S.hi1, Matrix.one_mul, S.hi2]

lemma BB'_eq : S.B * S.B' = 1 := by
  simp only [B, B', Matrix.mul_assoc]
  rw [← Matrix.mul_assoc S.i₄ S.i₄, S.hi4, Matrix.one_mul, S.hi3]

lemma B'B_eq : S.B' * S.B = 1 := by
  simp only [B, B', Matrix.mul_assoc]
  rw [← Matrix.mul_assoc S.i₃ S.i₃, S.hi3, Matrix.one_mul, S.hi4]

lemma AB_eq : S.A * S.B = S.U := by
  unfold U A B
  rw [S.heq]; simp only [Matrix.mul_assoc]

lemma B_eq_A'U : S.B = S.A' * S.U := by
  rw [← S.AB_eq, ← Matrix.mul_assoc, S.A'A_eq, Matrix.one_mul]

lemma B'_eq_neg_UA : S.B' = -(S.U * S.A) := by
  have h : S.U * S.A * S.B = -1 := by rw [Matrix.mul_assoc, S.AB_eq, U_sq S.hσ]
  have h2 := congrArg (· * S.B') h
  rw [Matrix.mul_assoc, S.BB'_eq, Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul] at h2
  rw [← neg_neg S.B', ← h2]

lemma finrank_VA_ge : 2 ≤ finrank K S.VA := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (E (toLin' S.i₁) 1) (E (toLin' S.i₂) 1)
  have hle : finrank K ↥(E (toLin' S.i₁) 1 ⊔ E (toLin' S.i₂) 1) ≤ 6 := by
    simpa [finrank_V6] using Submodule.finrank_le (E (toLin' S.i₁) 1 ⊔ E (toLin' S.i₂) 1)
  have h1 := S.hd1p; have h2 := S.hd2p
  change 2 ≤ finrank K ↥(E (toLin' S.i₁) 1 ⊓ E (toLin' S.i₂) 1)
  omega

lemma finrank_VB_ge : 2 ≤ finrank K S.VB := by
  have : S.dual.VA = S.VB := by ext z; exact and_comm
  rw [← this]; exact S.dual.finrank_VA_ge

lemma finrank_VA_le3 : finrank K S.VA ≤ 3 := by
  by_contra hge
  push_neg at hge
  have hle1 : finrank K S.VA ≤ finrank K (E (toLin' S.i₁) 1) := Submodule.finrank_mono inf_le_left
  have hle2 : finrank K S.VA ≤ finrank K (E (toLin' S.i₂) 1) := Submodule.finrank_mono inf_le_right
  have hEq1 : S.VA = E (toLin' S.i₁) 1 :=
    Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [S.hd1p] at hle1 ⊢; omega)
  have hEq2 : S.VA = E (toLin' S.i₂) 1 :=
    Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [S.hd2p] at hle2 ⊢; omega)
  have hEeq : E (toLin' S.i₁) 1 = E (toLin' S.i₂) 1 := hEq1.symm.trans hEq2
  have hi12 : S.i₁ = S.i₂ := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro x
    have hx : x = (2 : K)⁻¹ • (x + S.i₁ *ᵥ x) + (2 : K)⁻¹ • (x - S.i₁ *ᵥ x) := by
      rw [← smul_add, add_add_sub_cancel, ← two_smul K x, smul_smul,
        inv_mul_cancel₀ two_ne_zero_K, one_smul]
    have hp : (2 : K)⁻¹ • (x + S.i₁ *ᵥ x) ∈ E (toLin' S.i₁) 1 := by
      rw [mem_E, toLin'_apply, mulVec_smul, mulVec_add, inv_mulVec_self S.hi1, one_smul, add_comm]
    have hm : (2 : K)⁻¹ • (x - S.i₁ *ᵥ x) ∈ E (toLin' S.i₁) (-1) := by
      rw [mem_E, toLin'_apply, mulVec_smul, mulVec_sub, inv_mulVec_self S.hi1]; module
    have hp1 : S.i₁ *ᵥ ((2 : K)⁻¹ • (x + S.i₁ *ᵥ x)) = (2 : K)⁻¹ • (x + S.i₁ *ᵥ x) := by
      simpa using (mem_E _ _ _).1 hp
    have hp2 : S.i₂ *ᵥ ((2 : K)⁻¹ • (x + S.i₁ *ᵥ x)) = (2 : K)⁻¹ • (x + S.i₁ *ᵥ x) := by
      rw [hEeq] at hp; simpa using (mem_E _ _ _).1 hp
    have hm2 : S.i₂ *ᵥ ((2 : K)⁻¹ • (x - S.i₁ *ᵥ x)) = -((2 : K)⁻¹ • (x - S.i₁ *ᵥ x)) := by
      have hm' : (2 : K)⁻¹ • (x - S.i₁ *ᵥ x) ∈ E (toLin' S.i₂) (-1) := by
        let y := (2 : K)⁻¹ • (x - S.i₁ *ᵥ x)
        have hdecomp : y = (2 : K)⁻¹ • (y + S.i₂ *ᵥ y) + (2 : K)⁻¹ • (y - S.i₂ *ᵥ y) := by
          rw [← smul_add, add_add_sub_cancel, ← two_smul K y, smul_smul,
            inv_mul_cancel₀ two_ne_zero_K, one_smul]
        let p2 := (2 : K)⁻¹ • (y + S.i₂ *ᵥ y)
        let m2 := (2 : K)⁻¹ • (y - S.i₂ *ᵥ y)
        have hp2m : p2 ∈ E (toLin' S.i₂) 1 := by
          rw [mem_E, toLin'_apply, mulVec_smul, mulVec_add, inv_mulVec_self S.hi2, one_smul, add_comm]
        have hm2m : m2 ∈ E (toLin' S.i₂) (-1) := by
          rw [mem_E, toLin'_apply, mulVec_smul, mulVec_sub, inv_mulVec_self S.hi2]; module
        have hp2_zero : p2 = 0 := by
          apply symp_nondeg S.hσ
          intro w
          have hw : w = (2 : K)⁻¹ • (w + S.i₁ *ᵥ w) + (2 : K)⁻¹ • (w - S.i₁ *ᵥ w) := by
            rw [← smul_add, add_add_sub_cancel, ← two_smul K w, smul_smul,
              inv_mul_cancel₀ two_ne_zero_K, one_smul]
          have hwp : (2 : K)⁻¹ • (w + S.i₁ *ᵥ w) ∈ E (toLin' S.i₁) 1 := by
            rw [mem_E, toLin'_apply, mulVec_smul, mulVec_add, inv_mulVec_self S.hi1, one_smul, add_comm]
          have hwm : (2 : K)⁻¹ • (w - S.i₁ *ᵥ w) ∈ E (toLin' S.i₁) (-1) := by
            rw [mem_E, toLin'_apply, mulVec_smul, mulVec_sub, inv_mulVec_self S.hi1]; module
          rw [hw, symp_add_right]
          have h1z : symp S.σ p2 ((2 : K)⁻¹ • (w - S.i₁ *ᵥ w)) = 0 :=
            symp_orth_eig S.h1 (by rw [hEeq]; exact hp2m) hwm
          have h2z : symp S.σ p2 ((2 : K)⁻¹ • (w + S.i₁ *ᵥ w)) = 0 := by
            have hsum0 : symp S.σ (p2 + m2) ((2 : K)⁻¹ • (w + S.i₁ *ᵥ w)) = 0 := by
              rw [← hdecomp, symp_alt, symp_orth_eig S.h1 hwp hm, neg_zero]
            have hm0 : symp S.σ m2 ((2 : K)⁻¹ • (w + S.i₁ *ᵥ w)) = 0 := by
              rw [symp_alt, symp_orth_eig S.h2 (by rw [← hEeq]; exact hwp) hm2m, neg_zero]
            rw [symp_add_left, hm0, add_zero] at hsum0
            exact hsum0
          rw [h2z, h1z, add_zero]
        change y ∈ E (toLin' S.i₂) (-1)
        rw [hdecomp]
        change p2 + m2 ∈ E (toLin' S.i₂) (-1)
        rw [hp2_zero, zero_add]
        exact hm2m
      have h := (mem_E _ _ _).1 hm'
      rw [toLin'_apply, neg_one_smul] at h
      exact h
    have hm1 : S.i₁ *ᵥ ((2 : K)⁻¹ • (x - S.i₁ *ᵥ x)) = -((2 : K)⁻¹ • (x - S.i₁ *ᵥ x)) := by
      have h := (mem_E _ _ _).1 hm
      rw [toLin'_apply, neg_one_smul] at h
      exact h
    change S.i₁ *ᵥ x = S.i₂ *ᵥ x
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    rw [mulVec_add, mulVec_add, hp1, hp2, hm1, hm2]
  have hU3 : S.σ • J (Fin 3) K = 1 * S.i₃ * S.i₄ := by
    rw [S.heq, hi12, S.hi2]
  exact not_three_inv S.hσ (Submonoid.one_mem _) S.h3 S.h4 (Matrix.mul_one _) S.hi3 S.hi4 hU3

lemma finrank_VB_le3 : finrank K S.VB ≤ 3 := by
  have : S.dual.VA = S.VB := by ext z; exact and_comm
  rw [← this]; exact S.dual.finrank_VA_le3

lemma A_on_VA {y : V6 K} (hy : y ∈ S.VA) : S.A *ᵥ y = y := by
  have h1 : S.i₁ *ᵥ y = y := by simpa using (mem_E _ _ _).1 hy.1
  have h2 : S.i₂ *ᵥ y = y := by simpa using (mem_E _ _ _).1 hy.2
  rw [A, ← mulVec_mulVec, h2, h1]

lemma A'_on_VA {y : V6 K} (hy : y ∈ S.VA) : S.A' *ᵥ y = y := by
  have h1 : S.i₁ *ᵥ y = y := by simpa using (mem_E _ _ _).1 hy.1
  have h2 : S.i₂ *ᵥ y = y := by simpa using (mem_E _ _ _).1 hy.2
  rw [A', ← mulVec_mulVec, h1, h2]

lemma B_on_VB {x : V6 K} (hx : x ∈ S.VB) : S.B *ᵥ x = x := by
  have h3 : S.i₃ *ᵥ x = x := by simpa using (mem_E _ _ _).1 hx.1
  have h4 : S.i₄ *ᵥ x = x := by simpa using (mem_E _ _ _).1 hx.2
  rw [B, ← mulVec_mulVec, h4, h3]

lemma B'_on_VB {x : V6 K} (hx : x ∈ S.VB) : S.B' *ᵥ x = x := by
  have h3 : S.i₃ *ᵥ x = x := by simpa using (mem_E _ _ _).1 hx.1
  have h4 : S.i₄ *ᵥ x = x := by simpa using (mem_E _ _ _).1 hx.2
  rw [B', ← mulVec_mulVec, h3, h4]

lemma A_on_VB {x : V6 K} (hx : x ∈ S.VB) : S.A *ᵥ x = S.U *ᵥ x := by
  rw [← S.AB_eq, ← mulVec_mulVec x S.A S.B, S.B_on_VB hx]

lemma B'_on_VA {y : V6 K} (hy : y ∈ S.VA) : S.B' *ᵥ y = -(S.U *ᵥ y) := by
  rw [S.B'_eq_neg_UA, neg_mulVec, ← mulVec_mulVec y S.U S.A, S.A_on_VA hy]

lemma vA_mem (x : V6 K) : S.vA x ∈ S.VA := S.hvA x
lemma vB_mem (x : V6 K) : S.vB x ∈ S.VB := S.hvB x

lemma symp_vA_sa (x y : V6 K) : symp S.σ x (S.vA y) = symp S.σ (S.vA x) y := by
  simp only [vA, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec,
    symp_sub_right, symp_add_right, symp_smul_right,
    symp_sub_left, symp_add_left, symp_smul_left]
  have e1 : symp S.σ x (S.A *ᵥ y) = symp S.σ (S.A' *ᵥ x) y := by
    have := symp_inv (σ := S.σ) S.hA_mem (S.A' *ᵥ x) y
    rw [mulVec_mulVec, S.AA'_eq, one_mulVec] at this
    exact this
  have e2 : symp S.σ x (S.A' *ᵥ y) = symp S.σ (S.A *ᵥ x) y := by
    have := symp_inv (σ := S.σ) S.hA'_mem (S.A *ᵥ x) y
    rw [mulVec_mulVec, S.A'A_eq, one_mulVec] at this
    exact this
  rw [e1, e2]; ring

lemma symp_VA_U_VB {y x : V6 K} (hy : y ∈ S.VA) (hx : x ∈ S.VB) :
    symp S.σ y (S.U *ᵥ x) = symp S.σ y x := by
  rw [← S.A_on_VB hx]
  have := symp_inv (σ := S.σ) S.hA_mem y x
  rw [S.A_on_VA hy] at this
  exact this

lemma symp_VB_U_VA {x y : V6 K} (hx : x ∈ S.VB) (hy : y ∈ S.VA) :
    symp S.σ x (S.U *ᵥ y) = -symp S.σ x y := by
  have h := symp_inv (σ := S.σ) S.hU_mem x (S.U *ᵥ y)
  rw [U_mulVec_U S.hσ, symp_neg_right, symp_alt S.σ (S.U *ᵥ x) y,
    S.symp_VA_U_VB hy hx, symp_alt S.σ y x] at h
  linarith

lemma symp_VA_vA {y : V6 K} (hy : y ∈ S.VA) (x : V6 K) :
    symp S.σ y (S.vA x) = (2 - S.cA) * symp S.σ y x := by
  rw [S.symp_vA_sa]
  have h : S.vA y = (2 - S.cA) • y := by
    simp only [vA, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, S.A_on_VA hy, S.A'_on_VA hy]
    module
  rw [h, symp_smul_left]

lemma dual_vA_eq_vB (x : V6 K) : S.dual.vA x = S.vB x := by
  simp only [Setup.vA, Setup.vB, Setup.dual, Setup.A, Setup.A', Setup.B, Setup.B', add_comm]

lemma symp_VB_vB {x : V6 K} (hx : x ∈ S.VB) (y : V6 K) :
    symp S.σ x (S.vB y) = (2 - S.cB) * symp S.σ x y := by
  have h := S.dual.symp_VA_vA (y := x) ⟨hx.2, hx.1⟩ y
  rw [S.dual_vA_eq_vB] at h
  simp only [Setup.dual, symp, neg_mul] at h
  unfold symp
  linarith

lemma A_mul_U_VB {x : V6 K} (hx : x ∈ S.VB) :
    S.A *ᵥ (S.U *ᵥ x) = S.cA • (S.U *ᵥ x) - x + S.vA x := by
  have hv : S.A *ᵥ x + S.A' *ᵥ x - S.cA • x = S.vA x := by
    simp [vA, sub_mulVec, add_mulVec, smul_mulVec]
  have h1 := congrArg (S.A *ᵥ ·) hv
  rw [mulVec_sub, mulVec_add, mulVec_smul, mulVec_mulVec x S.A S.A', S.AA'_eq, one_mulVec,
    S.A_on_VA (S.vA_mem x), S.A_on_VB hx] at h1
  calc S.A *ᵥ (S.U *ᵥ x)
      = (S.A *ᵥ (S.U *ᵥ x) + x - S.cA • (S.U *ᵥ x)) + (S.cA • (S.U *ᵥ x) - x) := by abel
    _ = S.vA x + (S.cA • (S.U *ᵥ x) - x) := by rw [h1]
    _ = S.cA • (S.U *ᵥ x) - x + S.vA x := by abel

lemma A'_on_VB {x : V6 K} (hx : x ∈ S.VB) :
    S.A' *ᵥ x = S.cA • x - S.U *ᵥ x + S.vA x := by
  have hv : S.A *ᵥ x + S.A' *ᵥ x - S.cA • x = S.vA x := by
    simp [vA, sub_mulVec, add_mulVec, smul_mulVec]
  rw [S.A_on_VB hx] at hv
  calc S.A' *ᵥ x = (S.U *ᵥ x + S.A' *ᵥ x - S.cA • x) + (S.cA • x - S.U *ᵥ x) := by abel
    _ = S.vA x + (S.cA • x - S.U *ᵥ x) := by rw [hv]
    _ = S.cA • x - S.U *ᵥ x + S.vA x := by abel

lemma symp_VB_vA {x₁ x₂ : V6 K} (hx1 : x₁ ∈ S.VB) (hx2 : x₂ ∈ S.VB) :
    symp S.σ x₁ (S.vA x₂) = -S.cA * symp S.σ x₁ x₂ := by
  have h1 : symp S.σ (S.U *ᵥ x₁) (S.A *ᵥ (S.U *ᵥ x₂)) = symp S.σ x₁ (S.U *ᵥ x₂) := by
    rw [← S.A_on_VB hx1, ← S.A_on_VB hx2]
    exact symp_inv (σ := S.σ) S.hA_mem x₁ (S.A *ᵥ x₂)
  rw [S.A_mul_U_VB hx2, symp_add_right, symp_sub_right, symp_smul_right,
    symp_inv (σ := S.σ) S.hU_mem x₁ x₂] at h1
  have h2 : symp S.σ (S.U *ᵥ x₁) x₂ = -symp S.σ x₁ (S.U *ᵥ x₂) := by
    have := symp_inv (σ := S.σ) S.hU_mem x₁ (S.U *ᵥ x₂)
    rw [U_mulVec_U S.hσ, symp_neg_right] at this
    linarith
  have h3 : symp S.σ (S.U *ᵥ x₁) (S.vA x₂) = symp S.σ x₁ (S.vA x₂) := by
    rw [symp_alt, S.symp_VA_U_VB (S.vA_mem x₂) hx1, symp_alt, neg_neg]
  rw [h2, h3] at h1
  linarith

lemma symp_VA_vB {y₁ y₂ : V6 K} (hy1 : y₁ ∈ S.VA) (hy2 : y₂ ∈ S.VA) :
    symp S.σ y₁ (S.vB y₂) = -S.cB * symp S.σ y₁ y₂ := by
  have h := S.dual.symp_VB_vA (x₁ := y₁) (x₂ := y₂) ⟨hy1.2, hy1.1⟩ ⟨hy2.2, hy2.1⟩
  rw [S.dual_vA_eq_vB] at h
  simp only [Setup.dual, symp, neg_mul] at h
  unfold symp
  linarith

lemma B_mul_U_VB {x : V6 K} (hx : x ∈ S.VB) :
    S.B *ᵥ (S.U *ᵥ x) = S.U *ᵥ x - S.cA • x - S.vA x := by
  rw [S.B_eq_A'U, ← mulVec_mulVec, U_mulVec_U S.hσ, mulVec_neg, S.A'_on_VB hx]
  abel

lemma B'_mul_U_VB {x : V6 K} (hx : x ∈ S.VB) :
    S.B' *ᵥ (S.U *ᵥ x) = S.U *ᵥ x + S.cA • x - S.U *ᵥ (S.vA x) := by
  have h1 := congrArg (S.B' *ᵥ ·) (S.B_mul_U_VB hx)
  rw [mulVec_mulVec, S.B'B_eq, one_mulVec, mulVec_sub, mulVec_sub, mulVec_smul,
    S.B'_on_VB hx, S.B'_on_VA (S.vA_mem x)] at h1
  calc S.B' *ᵥ (S.U *ᵥ x)
      = (S.B' *ᵥ (S.U *ᵥ x) - S.cA • x - -(S.U *ᵥ S.vA x)) + (S.cA • x - S.U *ᵥ S.vA x) := by abel
    _ = S.U *ᵥ x + (S.cA • x - S.U *ᵥ S.vA x) := by rw [← h1]
    _ = S.U *ᵥ x + S.cA • x - S.U *ᵥ S.vA x := by abel

lemma w_eq {x : V6 K} (hx : x ∈ S.VB) :
    S.vB (S.U *ᵥ x) = (2 - S.cB) • (S.U *ᵥ x) - S.vA x - S.U *ᵥ (S.vA x) := by
  unfold vB
  rw [sub_mulVec, add_mulVec, smul_mulVec S.cB (1 : M6 K), one_mulVec,
    S.B_mul_U_VB hx, S.B'_mul_U_VB hx]
  module

lemma symp_VB_w {x₁ x : V6 K} (hx1 : x₁ ∈ S.VB) (hx : x ∈ S.VB) :
    symp S.σ x₁ (S.vB (S.U *ᵥ x)) = -(2 - S.cB) * (x₁ ⬝ᵥ x) := by
  rw [S.w_eq hx, symp_sub_right, symp_sub_right, symp_smul_right,
    S.symp_VB_U_VA hx1 (S.vA_mem x), symp_U_eq_neg_dot S.hσ]
  ring

lemma norm_vA {x : V6 K} (hx : x ∈ S.VB) :
    S.vA x ⬝ᵥ S.vA x = S.cA * (2 - S.cB) * (x ⬝ᵥ x) := by
  have h1 : symp S.σ (S.vA x) (S.vB (S.U *ᵥ x)) = S.cA * (2 - S.cB) * (x ⬝ᵥ x) := by
    rw [symp_alt, S.symp_VB_vA (S.vB_mem _) hx, symp_alt S.σ (S.vB (S.U *ᵥ x)) x,
      S.symp_VB_w hx hx]
    ring
  have h2 : symp S.σ (S.vA x) (S.vB (S.U *ᵥ x)) = S.vA x ⬝ᵥ S.vA x := by
    rw [S.w_eq hx, symp_sub_right, symp_sub_right, symp_smul_right,
      S.symp_VA_U_VB (S.vA_mem x) hx, symp_self, symp_U_eq_neg_dot S.hσ]
    have h0 : symp S.σ (S.vA x) x = 0 := by
      rw [symp_alt, S.symp_VB_vA hx hx, symp_self]; ring
    rw [h0]; ring
  linarith

lemma norm_vB {y : V6 K} (hy : y ∈ S.VA) :
    S.vB y ⬝ᵥ S.vB y = S.cB * (2 - S.cA) * (y ⬝ᵥ y) := by
  have h := S.dual.norm_vA (x := y) ⟨hy.2, hy.1⟩
  rw [S.dual_vA_eq_vB] at h
  exact h

/-- Ruling out the degenerate case `cB = 2`. -/
lemma absurd_cB_eq_two (hcB : S.cB = 2) : False := by
  have hvA0 : ∀ x ∈ S.VB, S.vA x = 0 := fun x hx => by
    have h := S.norm_vA hx
    rw [hcB, sub_self, mul_zero, zero_mul] at h
    exact dotProduct_self_eq_zero.1 h
  let UB : Submodule K (V6 K) := S.VB ⊔ S.VB.map (toLin' S.U)
  have hUB_U : ∀ u ∈ UB, S.U *ᵥ u ∈ UB := by
    intro u hu
    rcases Submodule.mem_sup.1 hu with ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
    rw [mulVec_add, toLin'_apply, U_mulVec_U S.hσ]
    exact Submodule.add_mem _ (Submodule.mem_sup_right ⟨x, hx, rfl⟩)
      (Submodule.mem_sup_left (S.VB.neg_mem hy))
  have hUB_A : ∀ u ∈ UB, S.A *ᵥ u ∈ UB := by
    intro u hu
    rcases Submodule.mem_sup.1 hu with ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
    rw [mulVec_add, toLin'_apply, S.A_on_VB hx, S.A_mul_U_VB hy, hvA0 y hy, add_zero]
    exact Submodule.add_mem _ (Submodule.mem_sup_right ⟨x, hx, rfl⟩)
      (Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.mem_sup_right ⟨y, hy, rfl⟩))
        (Submodule.mem_sup_left hy))
  have hUB_A' : ∀ u ∈ UB, S.A' *ᵥ u ∈ UB := by
    intro u hu
    rcases Submodule.mem_sup.1 hu with ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
    rw [mulVec_add, toLin'_apply, S.A'_on_VB hx, hvA0 x hx, add_zero]
    have hA'Uy : S.A' *ᵥ (S.U *ᵥ y) = y := by
      rw [← S.A_on_VB hy, mulVec_mulVec, S.A'A_eq, one_mulVec]
    rw [hA'Uy]
    exact Submodule.add_mem _
      (Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.mem_sup_left hx))
        (Submodule.mem_sup_right ⟨x, hx, rfl⟩))
      (Submodule.mem_sup_left hy)
  have hUB_B : ∀ u ∈ UB, S.B *ᵥ u ∈ UB := by
    intro u hu
    rcases Submodule.mem_sup.1 hu with ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
    rw [mulVec_add, toLin'_apply, S.B_on_VB hx, S.B_mul_U_VB hy, hvA0 y hy, sub_zero]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hx)
      (Submodule.sub_mem _ (Submodule.mem_sup_right ⟨y, hy, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.mem_sup_left hy)))
  have hUB_B' : ∀ u ∈ UB, S.B' *ᵥ u ∈ UB := by
    intro u hu
    rcases Submodule.mem_sup.1 hu with ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
    rw [mulVec_add, toLin'_apply, S.B'_on_VB hx, S.B'_mul_U_VB hy, hvA0 y hy, mulVec_zero, sub_zero]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hx)
      (Submodule.add_mem _ (Submodule.mem_sup_right ⟨y, hy, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.mem_sup_left hy)))
  by_cases hcA0 : S.cA = 0
  · have hAeqU : ∀ u ∈ UB, S.A *ᵥ u = S.U *ᵥ u := by
      intro u hu
      rcases Submodule.mem_sup.1 hu with ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
      rw [mulVec_add, mulVec_add, toLin'_apply, S.A_on_VB hx, S.A_mul_U_VB hy,
        hcA0, zero_smul, zero_sub, hvA0 y hy, add_zero, U_mulVec_U S.hσ]
    by_cases h4 : 4 ≤ finrank K UB
    · exact no_neg_pos_clash (σ := S.σ) S.h1 S.h2 S.hi1 S.hi2 (H := UB) (N := UB) (by omega)
        (fun u hu => by rw [hAeqU u hu, symp_U_eq_neg_dot S.hσ]; linarith [dot_nonneg u])
        (fun u hu hu0 => by rw [hAeqU u hu, symp_U_eq_neg_dot S.hσ]; linarith [dot_pos hu0])
    · have hge2 : 2 ≤ finrank K UB := le_trans S.finrank_VB_ge (Submodule.finrank_mono le_sup_left)
      have hne3 : finrank K UB ≠ 3 := fun h3 => no_dim3_U_inv S.hσ hUB_U h3
      have hdim2 : finrank K UB = 2 := by omega
      have hVB_eq : S.VB = UB :=
        Submodule.eq_of_le_of_finrank_eq le_sup_left
          (by have h1 := S.finrank_VB_ge; have h2 : finrank K S.VB ≤ finrank K UB := Submodule.finrank_mono le_sup_left; omega)
      have hVB_U : ∀ x ∈ S.VB, S.U *ᵥ x ∈ S.VB := fun x hx => by
        rw [hVB_eq]; exact hUB_U x (by rw [← hVB_eq]; exact hx)
      obtain ⟨⟨y, hyVA⟩, hy0⟩ := Module.finrank_pos_iff_exists_ne_zero.1
        (lt_of_lt_of_le (by norm_num : 0 < 2) S.finrank_VA_ge)
      have hy : y ≠ 0 := fun h => hy0 (Subtype.ext h)
      have hy_orth : ∀ x ∈ S.VB, symp S.σ y x = 0 := by
        intro x hx
        have h1 := S.symp_VA_U_VB hyVA hx
        have h2 := S.symp_VA_U_VB hyVA (hVB_U x hx)
        rw [U_mulVec_U S.hσ, symp_neg_right] at h2
        linarith
      have hvB0 : S.vB y = 0 := by
        have horth : symp S.σ (S.vB y) (S.U *ᵥ (S.vB y)) = 0 := by
          have hmem : S.U *ᵥ (S.vB y) ∈ S.VB := hVB_U _ (S.vB_mem y)
          have h1 := S.symp_VB_vB hmem y
          have h2 : symp S.σ (S.U *ᵥ S.vB y) y = 0 := by
            rw [symp_alt, hy_orth _ hmem, neg_zero]
          rw [h2, mul_zero] at h1
          rw [symp_alt, h1, neg_zero]
        rw [symp_U_eq_neg_dot S.hσ, neg_eq_zero] at horth
        exact dotProduct_self_eq_zero.1 horth
      have hn := S.norm_vB hyVA
      rw [hvB0, dotProduct_zero, hcB, hcA0, sub_zero] at hn
      linarith [dot_pos hy]
  · -- `cA ≠ 0`
    have hVB_iso : ∀ x₁ ∈ S.VB, ∀ x₂ ∈ S.VB, symp S.σ x₁ x₂ = 0 := by
      intro x₁ hx1 x₂ hx2
      have h := S.symp_VB_vA hx1 hx2
      rw [hvA0 x₂ hx2, symp_zero_right] at h
      have h' : S.cA * symp S.σ x₁ x₂ = 0 := by linarith
      exact (mul_eq_zero.1 h').resolve_left hcA0
    have hinf : S.VB ⊓ S.VB.map (toLin' S.U) = ⊥ := by
      rw [eq_bot_iff]
      rintro z ⟨hz1, ⟨x, hx, rfl⟩⟩
      have h0 := hVB_iso x hx (S.U *ᵥ x) hz1
      rw [symp_U_eq_neg_dot S.hσ, neg_eq_zero] at h0
      have hx0 : x = 0 := dotProduct_self_eq_zero.1 h0
      simp [hx0]
    have hUB_dim : finrank K UB = 2 * finrank K S.VB := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq S.VB (S.VB.map (toLin' S.U))
      have hmap : finrank K (S.VB.map (toLin' S.U)) = finrank K S.VB := by
        apply finrank_map_eq_of_inj_on
        intro x _ hx
        have := congrArg (S.U *ᵥ ·) hx
        rw [toLin'_apply, U_mulVec_U S.hσ, mulVec_zero, neg_eq_zero] at this
        exact this
      change finrank K UB + finrank K ↥(S.VB ⊓ S.VB.map (toLin' S.U)) =
        finrank K S.VB + finrank K ↥(S.VB.map (toLin' S.U)) at hsum
      rw [hinf, finrank_bot, add_zero, hmap] at hsum
      omega
    have hQA_UB : ∀ x ∈ S.VB, ∀ y ∈ S.VB,
        symp S.σ (x + S.U *ᵥ y) (S.A *ᵥ (x + S.U *ᵥ y)) =
          -(x ⬝ᵥ x + S.cA * (x ⬝ᵥ y) + y ⬝ᵥ y) := by
      intro x hx y hy
      rw [mulVec_add, S.A_on_VB hx, S.A_mul_U_VB hy, hvA0 y hy, add_zero]
      rw [symp_add_left, symp_add_right, symp_add_right, symp_sub_right, symp_sub_right,
        symp_smul_right, symp_smul_right]
      have h1 := hVB_iso x hx y hy
      have h2 : symp S.σ (S.U *ᵥ y) (S.U *ᵥ x) = 0 := by
        rw [symp_inv (σ := S.σ) S.hU_mem]; exact hVB_iso y hy x hx
      have h3 : symp S.σ (S.U *ᵥ y) (S.U *ᵥ y) = 0 := symp_self _ _
      have h4 : symp S.σ x (S.U *ᵥ x) = -(x ⬝ᵥ x) := symp_U_eq_neg_dot S.hσ x x
      have h5 : symp S.σ x (S.U *ᵥ y) = -(x ⬝ᵥ y) := symp_U_eq_neg_dot S.hσ x y
      have h6 : symp S.σ (S.U *ᵥ y) y = y ⬝ᵥ y := by
        rw [symp_alt, symp_U_eq_neg_dot S.hσ, neg_neg]
      rw [h1, h2, h3, h4, h5, h6]; ring
    have hcA_le2 : S.cA ≤ 2 := by
      obtain ⟨⟨y, hyVA⟩, hy0⟩ := Module.finrank_pos_iff_exists_ne_zero.1
        (lt_of_lt_of_le (by norm_num : 0 < 2) S.finrank_VA_ge)
      have hy : y ≠ 0 := fun h => hy0 (Subtype.ext h)
      have hn := S.norm_vB hyVA
      rw [hcB] at hn
      have hnn := dot_nonneg (S.vB y)
      have hpos := dot_pos hy
      nlinarith
    have hUB_nd : UB ⊓ sOrth S.σ UB = ⊥ := by
      rw [eq_bot_iff]
      rintro u ⟨hu1, hu2⟩
      have h0 := hu2 (S.U *ᵥ u) (hUB_U u hu1)
      rw [symp_U_eq_neg_dot S.hσ, neg_eq_zero] at h0
      exact dotProduct_self_eq_zero.1 h0
    have hW_dim : finrank K (sOrth S.σ UB) = 6 - finrank K UB := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq UB (sOrth S.σ UB)
      have hle : finrank K ↥(UB ⊔ sOrth S.σ UB) ≤ 6 := by
        simpa [finrank_V6] using Submodule.finrank_le (UB ⊔ sOrth S.σ UB)
      rw [hUB_nd, finrank_bot, add_zero] at hsum
      have hge := finrank_sOrth_ge S.σ UB
      omega
    by_cases hlt2 : S.cA < 2
    · by_cases hgt : -2 < S.cA
      · -- `-2 < cA < 2`: `Q_A` is strictly negative definite on `UB` (dim ≥ 4)
        have h4c : 0 < 4 - S.cA * S.cA := by nlinarith
        have hneg : ∀ u ∈ UB, u ≠ 0 → symp S.σ u (S.A *ᵥ u) < 0 := by
          intro u hu hu0
          rcases Submodule.mem_sup.1 hu with ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
          rw [toLin'_apply, hQA_UB x hx y hy]
          have hid : 4 * (x ⬝ᵥ x + S.cA * (x ⬝ᵥ y) + y ⬝ᵥ y) =
              ((2 : K) • x + S.cA • y) ⬝ᵥ ((2 : K) • x + S.cA • y) +
              (4 - S.cA * S.cA) * (y ⬝ᵥ y) := by
            simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, dotProduct_comm y x]
            ring
          by_cases hy0 : y = 0
          · subst hy0
            rw [toLin'_apply, mulVec_zero, add_zero] at hu0
            simp only [dotProduct_zero, zero_dotProduct, mul_zero, add_zero]
            linarith [dot_pos hu0]
          · have h1 := dot_nonneg ((2 : K) • x + S.cA • y)
            have h2 := dot_pos hy0
            nlinarith
        exact no_neg_pos_clash (σ := S.σ) S.h1 S.h2 S.hi1 S.hi2 (H := UB) (N := UB)
          (by have := S.finrank_VB_ge; omega)
          (fun u hu => if h : u = 0 then by subst h; simp [symp_zero_left] else le_of_lt (hneg u hu h))
          hneg
      · -- `cA ≤ -2`
        push_neg at hgt
        have hVA_orth : ∀ z ∈ S.VA, ∀ u ∈ UB, symp S.σ z u = 0 := by
          intro z hz u hu
          have hzx : ∀ x ∈ S.VB, symp S.σ z x = 0 := by
            intro x hx
            have h1 : symp S.σ z (S.A *ᵥ (S.U *ᵥ x)) = symp S.σ z x := by
              have hinv := symp_inv (σ := S.σ) S.hA_mem z (S.U *ᵥ x)
              rw [S.A_on_VA hz, S.symp_VA_U_VB hz hx] at hinv
              exact hinv
            rw [S.A_mul_U_VB hx, hvA0 x hx, add_zero, symp_sub_right, symp_smul_right,
              S.symp_VA_U_VB hz hx] at h1
            have h2 : (S.cA - 2) * symp S.σ z x = 0 := by linarith
            exact (mul_eq_zero.1 h2).resolve_left (by linarith)
          rcases Submodule.mem_sup.1 hu with ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
          rw [toLin'_apply, symp_add_right, hzx x hx, S.symp_VA_U_VB hz hy, hzx y hy, add_zero]
        have hVA_le : S.VA ≤ sOrth S.σ UB := fun z hz => hVA_orth z hz
        have hUB4 : finrank K UB = 4 := by
          have h1 := Submodule.finrank_mono hVA_le
          have h2 := S.finrank_VA_ge
          have h3 := S.finrank_VB_ge
          omega
        have hVA_eq_W : S.VA = sOrth S.σ UB :=
          Submodule.eq_of_le_of_finrank_eq hVA_le
            (by have := S.finrank_VA_ge; have := Submodule.finrank_mono hVA_le; omega)
        obtain ⟨⟨z, hzVA⟩, hz0⟩ := Module.finrank_pos_iff_exists_ne_zero.1
          (lt_of_lt_of_le (by norm_num : 0 < 2) S.finrank_VA_ge)
        have hz : z ≠ 0 := fun h => hz0 (Subtype.ext h)
        have hUz_VA : S.U *ᵥ z ∈ S.VA := by
          rw [hVA_eq_W] at hzVA ⊢
          intro u hu
          have := symp_inv (σ := S.σ) S.hU_mem z (S.U *ᵥ u)
          rw [U_mulVec_U S.hσ, symp_neg_right, hzVA (S.U *ᵥ u) (hUB_U u hu)] at this
          linarith
        have hBz : S.B *ᵥ z = S.U *ᵥ z := by
          rw [S.B_eq_A'U, ← mulVec_mulVec, S.A'_on_VA hUz_VA]
        have hvBz_inW : S.vB z ∈ sOrth S.σ UB := by
          intro u hu
          simp only [vB, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec,
            symp_sub_left, symp_add_left, symp_smul_left]
          have h1 : symp S.σ (S.B *ᵥ z) u = 0 := by
            have := symp_inv (σ := S.σ) S.hB'_mem (S.B *ᵥ z) u
            rw [mulVec_mulVec, S.B'B_eq, one_mulVec] at this
            rw [← this]; exact hVA_orth z hzVA _ (hUB_B' u hu)
          have h2 : symp S.σ (S.B' *ᵥ z) u = 0 := by
            have := symp_inv (σ := S.σ) S.hB_mem (S.B' *ᵥ z) u
            rw [mulVec_mulVec, S.BB'_eq, one_mulVec] at this
            rw [← this]; exact hVA_orth z hzVA _ (hUB_B u hu)
          have h3 : symp S.σ z u = 0 := hVA_orth z hzVA u hu
          rw [h1, h2, h3]; ring
        have hvBz0 : S.vB z = 0 := by
          have : S.vB z ∈ UB ⊓ sOrth S.σ UB := ⟨Submodule.mem_sup_left (S.vB_mem z), hvBz_inW⟩
          rw [hUB_nd] at this; exact this
        have hcontra : (2 : K) • z = 0 := by
          have h : S.B *ᵥ z + S.B' *ᵥ z - (2 : K) • z = 0 := by
            simpa [vB, hcB, sub_mulVec, add_mulVec, smul_mulVec] using hvBz0
          rw [hBz, S.B'_on_VA hzVA, add_neg_cancel, zero_sub, neg_eq_zero] at h
          exact h
        have : z = 0 := by simpa [two_ne_zero_K] using hcontra
        exact hz this
    · -- `cA = 2`
      have hcA2 : S.cA = 2 := le_antisymm hcA_le2 (not_lt.1 hlt2)
      have hQA_le : ∀ u ∈ UB, symp S.σ u (S.A *ᵥ u) ≤ 0 := by
        intro u hu
        rcases Submodule.mem_sup.1 hu with ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
        rw [toLin'_apply, hQA_UB x hx y hy, hcA2]
        have : x ⬝ᵥ x + 2 * (x ⬝ᵥ y) + y ⬝ᵥ y = (x + y) ⬝ᵥ (x + y) := by
          simp only [add_dotProduct, dotProduct_add, dotProduct_comm y x]; ring
        rw [this]; linarith [dot_nonneg (x + y)]
      let fN : V6 K →ₗ[K] V6 K := LinearMap.id + toLin' S.U
      let N : Submodule K (V6 K) := S.VB.map fN
      have hN_dim : finrank K N = finrank K S.VB := by
        apply finrank_map_eq_of_inj_on
        intro x _ hx
        have hx' : S.U *ᵥ x = -x := by
          have h0 : x + S.U *ᵥ x = 0 := by
            change fN x = 0 at hx
            dsimp only [fN] at hx
            rw [LinearMap.add_apply, LinearMap.id_apply, toLin'_apply] at hx
            exact hx
          calc S.U *ᵥ x = (x + S.U *ᵥ x) - x := by abel
            _ = -x := by rw [h0, zero_sub]
        have h2x : (2 : K) • x = 0 := by
          have h1 := U_mulVec_U S.hσ x
          rw [hx', mulVec_neg, hx', neg_neg] at h1
          rw [two_smul]
          calc x + x = x + (-x) := by nth_rw 2 [h1]
            _ = 0 := add_neg_cancel x
        simpa [two_ne_zero_K] using h2x
      have hN_neg : ∀ z ∈ N, z ≠ 0 → symp S.σ z (S.A *ᵥ z) < 0 := by
        rintro z ⟨x, hx, rfl⟩ hz0
        have hx0 : x ≠ 0 := by intro h; apply hz0; simp [h]
        change symp S.σ (x + S.U *ᵥ x) (S.A *ᵥ (x + S.U *ᵥ x)) < 0
        rw [hQA_UB x hx x hx, hcA2]
        linarith [dot_pos hx0]
      by_cases hVB3 : 3 ≤ finrank K S.VB
      · exact no_neg_pos_clash (σ := S.σ) S.h1 S.h2 S.hi1 S.hi2 (H := UB) (N := N)
          (by omega) hQA_le hN_neg
      · have hVB2 : finrank K S.VB = 2 := by have := S.finrank_VB_ge; omega
        have hUB4 : finrank K UB = 4 := by omega
        let W : Submodule K (V6 K) := sOrth S.σ UB
        have hW2 : finrank K W = 2 := by
          have : finrank K W = 6 - finrank K UB := hW_dim
          omega
        have hW_A : ∀ w ∈ W, S.A *ᵥ w ∈ W := by
          intro w hw u hu
          have := symp_inv (σ := S.σ) S.hA'_mem (S.A *ᵥ w) u
          rw [mulVec_mulVec, S.A'A_eq, one_mulVec] at this
          rw [← this]; exact hw _ (hUB_A' u hu)
        have hW_A' : ∀ w ∈ W, S.A' *ᵥ w ∈ W := by
          intro w hw u hu
          have := symp_inv (σ := S.σ) S.hA_mem (S.A' *ᵥ w) u
          rw [mulVec_mulVec, S.AA'_eq, one_mulVec] at this
          rw [← this]; exact hw _ (hUB_A u hu)
        -- Find a nonzero fixed vector `w0 ∈ W` of `A`
        have hex_fix : ∃ w₀ ∈ W, w₀ ≠ 0 ∧ S.A *ᵥ w₀ = w₀ := by
          by_contra hnofix
          push_neg at hnofix
          have hVA_W : S.VA ⊓ W = ⊥ := by
            rw [eq_bot_iff]
            rintro w ⟨hwVA, hwW⟩
            by_contra hw0
            exact hnofix w hwW hw0 (S.A_on_VA hwVA)
          obtain ⟨⟨w, hwW⟩, hw0⟩ := Module.finrank_pos_iff_exists_ne_zero.1
            (by rw [hW2]; norm_num : 0 < finrank K W)
          have hwne : w ≠ 0 := fun h => hw0 (Subtype.ext h)
          have hvAw_inW : S.vA w ∈ W := by
            simp only [vA, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec]
            exact W.sub_mem (W.add_mem (hW_A w hwW) (hW_A' w hwW)) (W.smul_mem _ hwW)
          have hvAw0 : S.vA w = 0 := by
            have : S.vA w ∈ S.VA ⊓ W := ⟨S.vA_mem w, hvAw_inW⟩
            rw [hVA_W] at this; exact this
          have hsq0 : S.A *ᵥ (S.A *ᵥ w - w) = S.A *ᵥ w - w := by
            have h1 := congrArg (S.A *ᵥ ·) hvAw0
            unfold vA at h1
            rw [hcA2, sub_mulVec, add_mulVec, smul_mulVec (2 : K) (1 : M6 K), one_mulVec,
              mulVec_sub, mulVec_add, mulVec_smul, mulVec_mulVec w S.A S.A', S.AA'_eq, one_mulVec,
              mulVec_zero] at h1
            rw [mulVec_sub]
            calc S.A *ᵥ (S.A *ᵥ w) - S.A *ᵥ w
                = (S.A *ᵥ (S.A *ᵥ w) + w - (2 : K) • (S.A *ᵥ w)) + (S.A *ᵥ w - w) := by module
              _ = S.A *ᵥ w - w := by rw [h1, zero_add]
          have hAw_ne : S.A *ᵥ w - w ≠ 0 := by
            intro h0
            exact hnofix w hwW hwne (sub_eq_zero.1 h0)
          exact hnofix (S.A *ᵥ w - w) (W.sub_mem (hW_A w hwW) hwW) hAw_ne hsq0
        obtain ⟨w₀, hw0W, hw0ne, hw0fix⟩ := hex_fix
        let H : Submodule K (V6 K) := UB ⊔ (K ∙ w₀)
        have hH5 : finrank K H = 5 := by
          have hinfH : UB ⊓ (K ∙ w₀) = ⊥ := by
            rw [eq_bot_iff]
            rintro z ⟨hzUB, hzsp⟩
            rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hzsp
            rcases hzsp with ⟨t, rfl⟩
            have : t • w₀ ∈ UB ⊓ W := ⟨hzUB, W.smul_mem t hw0W⟩
            rw [hUB_nd] at this; exact this
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq UB (K ∙ w₀)
          rw [hinfH, finrank_bot, add_zero, hUB4, finrank_span_singleton hw0ne] at hsum
          omega
        have hH_le : ∀ z ∈ H, symp S.σ z (S.A *ᵥ z) ≤ 0 := by
          intro z hz
          rcases Submodule.mem_sup.1 hz with ⟨u, huUB, _, hsp, rfl⟩
          rw [Submodule.mem_span_singleton] at hsp
          rcases hsp with ⟨t, rfl⟩
          rw [mulVec_add, mulVec_smul, hw0fix, symp_add_left, symp_add_right, symp_add_right,
            symp_smul_left, symp_smul_right, symp_smul_right, symp_smul_left, symp_self]
          have h1 : symp S.σ u w₀ = 0 := by rw [symp_alt, hw0W u huUB, neg_zero]
          have h2 : symp S.σ w₀ (S.A *ᵥ u) = 0 := hw0W (S.A *ᵥ u) (hUB_A u huUB)
          rw [h1, h2]
          linarith [hQA_le u huUB]
        exact no_neg_pos_clash (σ := S.σ) S.h1 S.h2 S.hi1 S.hi2 (H := H) (N := N)
          (by omega) hH_le hN_neg

/-- Ruling out `cA = 0` when `cA ≠ 2` and `cB ≠ 2`. -/
lemma absurd_cA_eq_zero (hcA0 : S.cA = 0) (hcB2 : S.cB ≠ 2)
    (hVA_nd : ∀ y ∈ S.VA, (∀ y' ∈ S.VA, symp S.σ y y' = 0) → y = 0)
    (hVB_nd : ∀ x ∈ S.VB, (∀ x' ∈ S.VB, symp S.σ x x' = 0) → x = 0)
    (hVA2 : finrank K S.VA = 2) (hVB2 : finrank K S.VB = 2) : False := by
  have hvA0 : ∀ x ∈ S.VB, S.vA x = 0 := fun x hx => by
    have h := S.norm_vA hx
    rw [hcA0, zero_mul, zero_mul] at h
    exact dotProduct_self_eq_zero.1 h
  let UB : Submodule K (V6 K) := S.VB ⊔ S.VB.map (toLin' S.U)
  have hUB_U : ∀ u ∈ UB, S.U *ᵥ u ∈ UB := by
    intro u hu
    rcases Submodule.mem_sup.1 hu with ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
    rw [mulVec_add, toLin'_apply, U_mulVec_U S.hσ]
    exact Submodule.add_mem _ (Submodule.mem_sup_right ⟨x, hx, rfl⟩)
      (Submodule.mem_sup_left (S.VB.neg_mem hy))
  have hAeqU : ∀ u ∈ UB, S.A *ᵥ u = S.U *ᵥ u := by
    intro u hu
    rcases Submodule.mem_sup.1 hu with ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
    rw [mulVec_add, mulVec_add, toLin'_apply, S.A_on_VB hx, S.A_mul_U_VB hy,
      hcA0, zero_smul, zero_sub, hvA0 y hy, add_zero, U_mulVec_U S.hσ]
  by_cases h4 : 4 ≤ finrank K UB
  · exact no_neg_pos_clash (σ := S.σ) S.h1 S.h2 S.hi1 S.hi2 (H := UB) (N := UB) (by omega)
      (fun u hu => by rw [hAeqU u hu, symp_U_eq_neg_dot S.hσ]; linarith [dot_nonneg u])
      (fun u hu hu0 => by rw [hAeqU u hu, symp_U_eq_neg_dot S.hσ]; linarith [dot_pos hu0])
  · have hge2 : 2 ≤ finrank K UB := by rw [← hVB2]; exact Submodule.finrank_mono le_sup_left
    have hne3 : finrank K UB ≠ 3 := fun h3 => no_dim3_U_inv S.hσ hUB_U h3
    have hdim2 : finrank K UB = 2 := by omega
    have hVB_eq : S.VB = UB := Submodule.eq_of_le_of_finrank_eq le_sup_left (by omega)
    have hVB_U : ∀ x ∈ S.VB, S.U *ᵥ x ∈ S.VB := fun x hx => by
      rw [hVB_eq]; exact hUB_U x (by rw [← hVB_eq]; exact hx)
    have hVA_orth_VB : ∀ y ∈ S.VA, ∀ x ∈ S.VB, symp S.σ y x = 0 := by
      intro y hy x hx
      have h1 := S.symp_VA_U_VB hy hx
      have h2 := S.symp_VA_U_VB hy (hVB_U x hx)
      rw [U_mulVec_U S.hσ, symp_neg_right] at h2
      linarith
    have hvB_on_VA : ∀ y ∈ S.VA, S.vB y = 0 := by
      intro y hy
      apply hVB_nd (S.vB y) (S.vB_mem y)
      intro x hx
      rw [symp_alt, S.symp_VB_vB hx y, symp_alt S.σ x y, hVA_orth_VB y hy x hx]
      ring
    have hcB0 : S.cB = 0 := by
      obtain ⟨⟨y, hyVA⟩, hy0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (by rw [hVA2]; norm_num)
      have hy : y ≠ 0 := fun h => hy0 (Subtype.ext h)
      have hn := S.norm_vB hyVA
      rw [hvB_on_VA y hyVA, dotProduct_zero, hcA0, sub_zero] at hn
      have hpos := dot_pos hy
      nlinarith
    -- Now `cA = 0` and `cB = 0`; repeat on `UA = VA ⊔ U(VA)`
    let UA : Submodule K (V6 K) := S.VA ⊔ S.VA.map (toLin' S.U)
    have hUA_U : ∀ u ∈ UA, S.U *ᵥ u ∈ UA := by
      intro u hu
      rcases Submodule.mem_sup.1 hu with ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
      rw [mulVec_add, toLin'_apply, U_mulVec_U S.hσ]
      exact Submodule.add_mem _ (Submodule.mem_sup_right ⟨x, hx, rfl⟩)
        (Submodule.mem_sup_left (S.VA.neg_mem hy))
    have hB'eq_negU : ∀ u ∈ UA, S.B' *ᵥ u = -(S.U *ᵥ u) := by
      intro u hu
      rcases Submodule.mem_sup.1 hu with ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
      rw [mulVec_add, mulVec_add, toLin'_apply, S.B'_on_VA hx, U_mulVec_U S.hσ]
      have hB'Uy : S.B' *ᵥ (S.U *ᵥ y) = y := by
        have hv : S.B *ᵥ y + S.B' *ᵥ y = 0 := by
          have h := hvB_on_VA y hy
          simpa [vB, hcB0, sub_mulVec, add_mulVec] using h
        have hBy : S.B *ᵥ y = S.U *ᵥ y := by
          rw [S.B'_on_VA hy] at hv
          calc S.B *ᵥ y = (S.B *ᵥ y + -(S.U *ᵥ y)) + S.U *ᵥ y := by abel
            _ = S.U *ᵥ y := by rw [hv, zero_add]
        rw [← hBy, mulVec_mulVec, S.B'B_eq, one_mulVec]
      rw [hB'Uy]; abel
    have hQB_UA : ∀ u ∈ UA, symp S.σ u (S.B *ᵥ u) = -(u ⬝ᵥ u) := by
      intro u hu
      have h1 := symp_inv (σ := S.σ) S.hB'_mem u (S.B *ᵥ u)
      rw [mulVec_mulVec, S.B'B_eq, one_mulVec] at h1
      rw [← h1, hB'eq_negU u hu, symp_neg_left, symp_alt, symp_U_eq_neg_dot S.hσ, neg_neg]
    by_cases h4A : 4 ≤ finrank K UA
    · exact no_neg_pos_clash (σ := S.σ) S.h3 S.h4 S.hi3 S.hi4 (H := UA) (N := UA) (by omega)
        (fun u hu => by rw [hQB_UA u hu]; linarith [dot_nonneg u])
        (fun u hu hu0 => by rw [hQB_UA u hu]; linarith [dot_pos hu0])
    · have hge2A : 2 ≤ finrank K UA := by rw [← hVA2]; exact Submodule.finrank_mono le_sup_left
      have hne3A : finrank K UA ≠ 3 := fun h3 => no_dim3_U_inv S.hσ hUA_U h3
      have hdim2A : finrank K UA = 2 := by omega
      have hVA_eq : S.VA = UA := Submodule.eq_of_le_of_finrank_eq le_sup_left (by omega)
      have hVA_U : ∀ y ∈ S.VA, S.U *ᵥ y ∈ S.VA := fun y hy => by
        rw [hVA_eq]; exact hUA_U y (by rw [← hVA_eq]; exact hy)
      let W : Submodule K (V6 K) := sOrth S.σ (S.VA ⊔ S.VB)
      have hW_ge : 2 ≤ finrank K W := by
        have h1 : 6 - finrank K ↥(S.VA ⊔ S.VB) ≤ finrank K W := finrank_sOrth_ge S.σ (S.VA ⊔ S.VB)
        have h2 := Submodule.finrank_sup_add_finrank_inf_eq S.VA S.VB
        omega
      obtain ⟨⟨u, huW⟩, hu0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (by omega : 0 < finrank K W)
      have hu : u ≠ 0 := fun h => hu0 (Subtype.ext h)
      have hW_A : ∀ w ∈ W, S.A *ᵥ w ∈ W := by
        intro w hw z hz
        rcases Submodule.mem_sup.1 hz with ⟨y, hy, x, hx, rfl⟩
        rw [symp_add_right]
        have h1 : symp S.σ (S.A *ᵥ w) y = 0 := by
          have := symp_inv (σ := S.σ) S.hA'_mem (S.A *ᵥ w) y
          rw [mulVec_mulVec, S.A'A_eq, one_mulVec, S.A'_on_VA hy] at this
          rw [← this]; exact hw y (Submodule.mem_sup_left hy)
        have h2 : symp S.σ (S.A *ᵥ w) x = 0 := by
          have hA'x : S.A' *ᵥ x = -(S.U *ᵥ x) := by
            rw [S.A'_on_VB hx, hcA0, zero_smul, zero_sub, hvA0 x hx, add_zero]
          have := symp_inv (σ := S.σ) S.hA'_mem (S.A *ᵥ w) x
          rw [mulVec_mulVec, S.A'A_eq, one_mulVec, hA'x, symp_neg_right] at this
          rw [← this, hw (S.U *ᵥ x) (Submodule.mem_sup_right (hVB_U x hx)), neg_zero]
        rw [h1, h2, add_zero]
      have hW_B : ∀ w ∈ W, S.B *ᵥ w ∈ W := by
        intro w hw z hz
        rcases Submodule.mem_sup.1 hz with ⟨y, hy, x, hx, rfl⟩
        rw [symp_add_right]
        have h1 : symp S.σ (S.B *ᵥ w) y = 0 := by
          have := symp_inv (σ := S.σ) S.hB'_mem (S.B *ᵥ w) y
          rw [mulVec_mulVec, S.B'B_eq, one_mulVec, S.B'_on_VA hy, symp_neg_right] at this
          rw [← this, hw (S.U *ᵥ y) (Submodule.mem_sup_left (hVA_U y hy)), neg_zero]
        have h2 : symp S.σ (S.B *ᵥ w) x = 0 := by
          have := symp_inv (σ := S.σ) S.hB'_mem (S.B *ᵥ w) x
          rw [mulVec_mulVec, S.B'B_eq, one_mulVec, S.B'_on_VB hx] at this
          rw [← this]; exact hw x (Submodule.mem_sup_right hx)
        rw [h1, h2, add_zero]
      have hW_A_sq : ∀ w ∈ W, S.A *ᵥ (S.A *ᵥ w) = -w := by
        intro w hw
        have hv0 : S.vA w = 0 := by
          apply hVA_nd (S.vA w) (S.vA_mem w)
          intro y hy
          rw [symp_alt, S.symp_VA_vA hy w, symp_alt S.σ y w, hw y (Submodule.mem_sup_left hy)]
          ring
        have h1 : S.A *ᵥ w + S.A' *ᵥ w = 0 := by simpa [vA, hcA0, sub_mulVec, add_mulVec] using hv0
        have h2 := congrArg (S.A *ᵥ ·) h1
        rw [mulVec_add, mulVec_mulVec w S.A S.A', S.AA'_eq, one_mulVec, mulVec_zero] at h2
        calc S.A *ᵥ (S.A *ᵥ w) = (S.A *ᵥ (S.A *ᵥ w) + w) - w := by abel
          _ = -w := by rw [h2, zero_sub]
      have hW_B_sq : ∀ w ∈ W, S.B *ᵥ (S.B *ᵥ w) = -w := by
        intro w hw
        have hv0 : S.vB w = 0 := by
          apply hVB_nd (S.vB w) (S.vB_mem w)
          intro x hx
          rw [symp_alt, S.symp_VB_vB hx w, symp_alt S.σ x w, hw x (Submodule.mem_sup_right hx)]
          ring
        have h1 : S.B *ᵥ w + S.B' *ᵥ w = 0 := by simpa [vB, hcB0, sub_mulVec, add_mulVec] using hv0
        have h2 := congrArg (S.B *ᵥ ·) h1
        rw [mulVec_add, mulVec_mulVec w S.B S.B', S.BB'_eq, one_mulVec, mulVec_zero] at h2
        calc S.B *ᵥ (S.B *ᵥ w) = (S.B *ᵥ (S.B *ᵥ w) + w) - w := by abel
          _ = -w := by rw [h2, zero_sub]
      -- On `W`, `A U u = -(U A u)` contradicts `dot_pos`!
      have hAU : S.A *ᵥ (S.U *ᵥ u) = -(S.B *ᵥ u) := by
        rw [← S.AB_eq, ← mulVec_mulVec u S.A S.B]
        exact hW_A_sq (S.B *ᵥ u) (hW_B u huW)
      have hUA : S.U *ᵥ (S.A *ᵥ u) = S.B *ᵥ u := by
        have h1 : S.A *ᵥ u = -(S.U *ᵥ (S.B *ᵥ u)) := by
          rw [← S.AB_eq, ← mulVec_mulVec (S.B *ᵥ u) S.A S.B, hW_B_sq u huW, mulVec_neg, neg_neg]
        rw [h1, mulVec_neg, U_mulVec_U S.hσ, neg_neg]
      have hcontra : (S.A *ᵥ u) ⬝ᵥ (S.A *ᵥ u) = -(u ⬝ᵥ u) := by
        have h1 : symp S.σ (S.A *ᵥ u) (S.U *ᵥ (S.A *ᵥ u)) = -((S.A *ᵥ u) ⬝ᵥ (S.A *ᵥ u)) :=
          symp_U_eq_neg_dot S.hσ _ _
        have h2 : symp S.σ (S.A *ᵥ u) (S.U *ᵥ (S.A *ᵥ u)) = u ⬝ᵥ u := by
          rw [hUA, ← neg_neg (S.B *ᵥ u), ← hAU, symp_neg_right,
            symp_inv (σ := S.σ) S.hA_mem u (S.U *ᵥ u), symp_U_eq_neg_dot S.hσ, neg_neg]
        linarith
      have hnn := dot_nonneg (S.A *ᵥ u)
      have hpos := dot_pos hu
      linarith

include S in
/-- Main contradiction: no rank-1 four-involution decomposition of `σ • J_3` exists. -/
lemma absurd : False := by
  by_cases hcB2 : S.cB = 2
  · exact S.absurd_cB_eq_two hcB2
  by_cases hcA2 : S.cA = 2
  · exact S.dual.absurd_cB_eq_two hcA2
  -- Both `VB` and `VA` are `s`-nondegenerate
  have hVB_nd : ∀ x ∈ S.VB, (∀ x' ∈ S.VB, symp S.σ x x' = 0) → x = 0 := by
    intro x hx horth
    have h0 := horth (S.vB (S.U *ᵥ x)) (S.vB_mem _)
    rw [S.symp_VB_w hx hx] at h0
    have hdot : x ⬝ᵥ x = 0 := (mul_eq_zero.1 h0).resolve_left (by intro h; apply hcB2; linarith)
    exact dotProduct_self_eq_zero.1 hdot
  have hVA_nd : ∀ y ∈ S.VA, (∀ y' ∈ S.VA, symp S.σ y y' = 0) → y = 0 := by
    intro y hy horth
    have := S.dual.symp_VB_w (x₁ := y) (x := y) ⟨hy.2, hy.1⟩ ⟨hy.2, hy.1⟩
    have hv : S.dual.vB (S.dual.U *ᵥ y) ∈ S.VA := by
      have hmem := S.dual.vB_mem (S.dual.U *ᵥ y)
      exact ⟨hmem.2, hmem.1⟩
    have h0 : symp S.dual.σ y (S.dual.vB (S.dual.U *ᵥ y)) = 0 := by
      have := horth _ hv
      simp only [Setup.dual, symp, neg_mul, neg_eq_zero]
      unfold symp at this
      exact this
    rw [h0] at this
    have hdot : y ⬝ᵥ y = 0 :=
      (mul_eq_zero.1 this.symm).resolve_left (by intro h; apply hcA2; simp [Setup.dual] at h; linarith)
    exact dotProduct_self_eq_zero.1 hdot
  -- Hence `finrank VA = 2` and `finrank VB = 2`
  have hVB2 : finrank K S.VB = 2 := by
    have hge := S.finrank_VB_ge
    have hle := S.finrank_VB_le3
    have hne3 : finrank K S.VB ≠ 3 := fun h3 => no_dim3_nondeg hVB_nd h3
    omega
  have hVA2 : finrank K S.VA = 2 := by
    have hge := S.finrank_VA_ge
    have hle := S.finrank_VA_le3
    have hne3 : finrank K S.VA ≠ 3 := fun h3 => no_dim3_nondeg hVA_nd h3
    omega
  -- Rule out `cA = 0` and `cB = 0`
  by_cases hcA0 : S.cA = 0
  · exact S.absurd_cA_eq_zero hcA0 hcB2 hVA_nd hVB_nd hVA2 hVB2
  by_cases hcB0 : S.cB = 0
  · have hVA_nd' : ∀ x ∈ S.dual.VB, (∀ x' ∈ S.dual.VB, symp (-S.σ) x x' = 0) → x = 0 := by
      intro x hx horth
      apply hVA_nd x ⟨hx.2, hx.1⟩
      intro y hy
      have := horth y ⟨hy.2, hy.1⟩
      simp only [symp, neg_mul, neg_eq_zero] at this
      exact this
    have hVB_nd' : ∀ y ∈ S.dual.VA, (∀ y' ∈ S.dual.VA, symp (-S.σ) y y' = 0) → y = 0 := by
      intro y hy horth
      apply hVB_nd y ⟨hy.2, hy.1⟩
      intro x hx
      have := horth x ⟨hx.2, hx.1⟩
      simp only [symp, neg_mul, neg_eq_zero] at this
      exact this
    have hVA2' : finrank K S.dual.VA = 2 := by
      have : S.dual.VA = S.VB := by ext z; exact and_comm
      rw [this]; exact hVB2
    have hVB2' : finrank K S.dual.VB = 2 := by
      have : S.dual.VB = S.VA := by ext z; exact and_comm
      rw [this]; exact hVA2
    exact S.dual.absurd_cA_eq_zero hcB0 hcA2 hVB_nd' hVA_nd' hVA2' hVB2'
  -- Now `cA ≠ 0, cB ≠ 0, cA ≠ 2, cB ≠ 2`: prove `cA = cB`!
  obtain ⟨⟨x₁, hx1⟩, hx1_0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (by rw [hVB2]; norm_num)
  have hx1_ne : x₁ ≠ 0 := fun h => hx1_0 (Subtype.ext h)
  have hex2 : ∃ x₂ ∈ S.VB, symp S.σ x₁ x₂ ≠ 0 := by
    by_contra hall; push_neg at hall; exact hx1_ne (hVB_nd x₁ hx1 hall)
  obtain ⟨x₂, hx2, hs12⟩ := hex2
  have hcEq : S.cA = S.cB := by
    have h1 : symp S.σ (S.vA x₁) (S.vA x₂) = -S.cA * (2 - S.cA) * symp S.σ x₁ x₂ := by
      rw [S.symp_VA_vA (S.vA_mem x₁) x₂, symp_alt, S.symp_VB_vA hx2 hx1, symp_alt S.σ x₂ x₁]
      ring
    have h2 : symp S.σ (S.vA x₁) (S.vB (S.vA x₂)) =
        S.cA * S.cB * (2 - S.cA) * symp S.σ x₁ x₂ := by
      rw [S.symp_VA_vB (S.vA_mem x₁) (S.vA_mem x₂), h1]; ring
    have h3 : symp S.σ (S.vA x₁) (S.vB (S.vA x₂)) =
        S.cA * S.cA * (2 - S.cB) * symp S.σ x₁ x₂ := by
      rw [symp_alt, S.symp_VB_vA (S.vB_mem _) hx1, symp_alt S.σ (S.vB (S.vA x₂)) x₁,
        S.symp_VB_vB hx1 (S.vA x₂), S.symp_VB_vA hx1 hx2]
      ring
    have h4 : (2 * S.cA * (S.cB - S.cA)) * symp S.σ x₁ x₂ = 0 := by linarith
    have h5 : 2 * S.cA * (S.cB - S.cA) = 0 := (mul_eq_zero.1 h4).resolve_right hs12
    have h6 : S.cB - S.cA = 0 :=
      (mul_eq_zero.1 h5).resolve_left (mul_ne_zero two_ne_zero_K hcA0)
    linarith
  -- Show `0 < cA` and `cA < 2`
  have hc_pos_prod : 0 < S.cA * (2 - S.cA) := by
    have hn := S.norm_vA hx1
    rw [← hcEq] at hn
    have hnn := dot_nonneg (S.vA x₁)
    have hpos := dot_pos hx1_ne
    have hne : S.cA * (2 - S.cA) ≠ 0 := mul_ne_zero hcA0 (by intro h; apply hcA2; linarith)
    have hge : 0 ≤ S.cA * (2 - S.cA) := by nlinarith
    exact lt_of_le_of_ne hge (Ne.symm hne)
  have hcA_pos : 0 < S.cA := by nlinarith
  have hcA_lt2 : S.cA < 2 := by nlinarith
  -- Prove `VA ≤ UB := VB ⊔ U(VB)`
  let UB : Submodule K (V6 K) := S.VB ⊔ S.VB.map (toLin' S.U)
  have hvA_in_UB : ∀ x ∈ S.VB, S.vA x ∈ UB := by
    intro x hx
    have hw := S.w_eq hx
    rw [← hcEq] at hw
    have hUw := congrArg (S.U *ᵥ ·) hw
    rw [mulVec_sub, mulVec_sub, mulVec_smul, U_mulVec_U S.hσ, U_mulVec_U S.hσ] at hUw
    have h2v : (2 : K) • S.vA x =
        ((2 - S.cA) • x - S.vB (S.U *ᵥ x)) +
        S.U *ᵥ ((2 - S.cA) • x + S.vB (S.U *ᵥ x)) := by
      rw [mulVec_add, mulVec_smul]
      calc (2 : K) • S.vA x
          = (S.U *ᵥ S.vB (S.U *ᵥ x) - S.vB (S.U *ᵥ x)) +
            ((2 - S.cA) • x + (2 - S.cA) • (S.U *ᵥ x)) +
            (S.vB (S.U *ᵥ x) - ((2 - S.cA) • (S.U *ᵥ x) - S.vA x - S.U *ᵥ S.vA x)) -
            (S.U *ᵥ S.vB (S.U *ᵥ x) - ((2 - S.cA) • (-x) - S.U *ᵥ S.vA x - -S.vA x)) := by module
        _ = (S.U *ᵥ S.vB (S.U *ᵥ x) - S.vB (S.U *ᵥ x)) +
            ((2 - S.cA) • x + (2 - S.cA) • (S.U *ᵥ x)) + 0 - 0 := by rw [← hw, ← hUw, sub_self, sub_self]
        _ = ((2 - S.cA) • x - S.vB (S.U *ᵥ x)) +
            ((2 - S.cA) • (S.U *ᵥ x) + S.U *ᵥ S.vB (S.U *ᵥ x)) := by module
    have h2mem : (2 : K) • S.vA x ∈ UB := by
      rw [h2v]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.mem_sup_left (S.VB.sub_mem (S.VB.smul_mem _ hx) (S.vB_mem _))
      · exact Submodule.mem_sup_right ⟨(2 - S.cA) • x + S.vB (S.U *ᵥ x),
          S.VB.add_mem (S.VB.smul_mem _ hx) (S.vB_mem _), rfl⟩
    have hinv : (2 : K)⁻¹ • ((2 : K) • S.vA x) = S.vA x := by
      rw [smul_smul, inv_mul_cancel₀ two_ne_zero_K, one_smul]
    rw [← hinv]
    exact UB.smul_mem _ h2mem
  let L_vA : V6 K →ₗ[K] V6 K := toLin' (S.A + S.A' - S.cA • (1 : M6 K))
  have him_le_VA : S.VB.map L_vA ≤ S.VA := by
    rintro _ ⟨x, _, rfl⟩; exact S.vA_mem x
  have him_dim : finrank K (S.VB.map L_vA) = 2 := by
    rw [← hVB2]
    apply finrank_map_eq_of_inj_on
    intro x hx hx0
    have hn := S.norm_vA hx
    change S.vA x = 0 at hx0
    rw [hx0, dotProduct_zero, ← hcEq] at hn
    have hdot0 : x ⬝ᵥ x = 0 := (mul_eq_zero.1 hn.symm).resolve_left (ne_of_gt hc_pos_prod)
    exact dotProduct_self_eq_zero.1 hdot0
  have hVA_eq_im : S.VB.map L_vA = S.VA :=
    Submodule.eq_of_le_of_finrank_eq him_le_VA (by rw [him_dim, hVA2])
  have hVA_le_UB : S.VA ≤ UB := by
    rw [← hVA_eq_im]
    rintro _ ⟨x, hx, rfl⟩
    exact hvA_in_UB x hx
  -- `VA ⊓ VB = ⊥`, so `VA ⊔ VB = UB` and `finrank UB = 4`
  have hVAVB_inf : S.VA ⊓ S.VB = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxA, hxB⟩
    have hUx : S.U *ᵥ x = x := by rw [← S.A_on_VB hxB, S.A_on_VA hxA]
    have hneg : -x = x := by rw [← U_mulVec_U S.hσ x, hUx, hUx]
    have h2x : (2 : K) • x = 0 := by
      rw [two_smul]; calc x + x = x + (-x) := by nth_rw 2 [← hneg]
        _ = 0 := add_neg_cancel x
    simpa [two_ne_zero_K] using h2x
  have hUB_le4 : finrank K UB ≤ 4 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq S.VB (S.VB.map (toLin' S.U))
    have hmap : finrank K (S.VB.map (toLin' S.U)) = finrank K S.VB := by
      apply finrank_map_eq_of_inj_on
      intro x _ hx
      have := congrArg (S.U *ᵥ ·) hx
      rw [toLin'_apply, U_mulVec_U S.hσ, mulVec_zero, neg_eq_zero] at this
      exact this
    rw [hmap, hVB2] at hsum
    change finrank K UB + _ = _ at hsum
    omega
  have hVAVB_dim : finrank K ↥(S.VA ⊔ S.VB) = 4 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq S.VA S.VB
    rw [hVAVB_inf, finrank_bot, add_zero, hVA2, hVB2] at hsum
    exact hsum
  have hVAVB_eq_UB : S.VA ⊔ S.VB = UB := by
    have hle : S.VA ⊔ S.VB ≤ UB := sup_le hVA_le_UB le_sup_left
    have hUB4 : finrank K UB = 4 := by
      have := Submodule.finrank_mono hle
      omega
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hUB4 : finrank K UB = 4 := by rw [← hVAVB_eq_UB]; exact hVAVB_dim
  -- `UB` is `U, A, A', B, B'`-invariant
  have hUB_U : ∀ u ∈ UB, S.U *ᵥ u ∈ UB := by
    intro u hu
    rcases Submodule.mem_sup.1 hu with ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
    rw [mulVec_add, toLin'_apply, U_mulVec_U S.hσ]
    exact Submodule.add_mem _ (Submodule.mem_sup_right ⟨x, hx, rfl⟩)
      (Submodule.mem_sup_left (S.VB.neg_mem hy))
  have hUB_A : ∀ u ∈ UB, S.A *ᵥ u ∈ UB := by
    intro u hu
    rcases Submodule.mem_sup.1 hu with ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
    rw [mulVec_add, toLin'_apply, S.A_on_VB hx, S.A_mul_U_VB hy]
    exact UB.add_mem (Submodule.mem_sup_right ⟨x, hx, rfl⟩)
      (UB.add_mem (UB.sub_mem (UB.smul_mem _ (Submodule.mem_sup_right ⟨y, hy, rfl⟩))
        (Submodule.mem_sup_left hy)) (hVA_le_UB (S.vA_mem y)))
  have hUB_A' : ∀ u ∈ UB, S.A' *ᵥ u ∈ UB := by
    intro u hu
    rcases Submodule.mem_sup.1 hu with ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
    rw [mulVec_add, toLin'_apply, S.A'_on_VB hx]
    have hA'Uy : S.A' *ᵥ (S.U *ᵥ y) = y := by
      rw [← S.A_on_VB hy, mulVec_mulVec, S.A'A_eq, one_mulVec]
    rw [hA'Uy]
    exact UB.add_mem
      (UB.add_mem (UB.sub_mem (UB.smul_mem _ (Submodule.mem_sup_left hx))
        (Submodule.mem_sup_right ⟨x, hx, rfl⟩)) (hVA_le_UB (S.vA_mem x)))
      (Submodule.mem_sup_left hy)
  have hUB_B : ∀ u ∈ UB, S.B *ᵥ u ∈ UB := by
    intro u hu; rw [S.B_eq_A'U, ← mulVec_mulVec]; exact hUB_A' _ (hUB_U u hu)
  have hUB_B' : ∀ u ∈ UB, S.B' *ᵥ u ∈ UB := by
    intro u hu; rw [S.B'_eq_neg_UA, neg_mulVec, ← mulVec_mulVec]; exact UB.neg_mem (hUB_U _ (hUB_A u hu))
  -- Split `UB = VA ⊔ U₂` where `U₂ = sOrth VA ⊓ UB`, and `Q_A < 0` on `U₂ \ {0}`
  let U₂ : Submodule K (V6 K) := sOrth S.σ S.VA ⊓ UB
  have hVA_U2_inf : S.VA ⊓ U₂ = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨hyA, hyO, _⟩
    exact hVA_nd y hyA hyO
  have hU2_dim : finrank K U₂ = 2 := by
    have hge1 : 4 ≤ finrank K (sOrth S.σ S.VA) := by have := finrank_sOrth_ge S.σ S.VA; omega
    have hsum1 := Submodule.finrank_sup_add_finrank_inf_eq (sOrth S.σ S.VA) UB
    have hle1 : finrank K ↥(sOrth S.σ S.VA ⊔ UB) ≤ 6 := by
      simpa [finrank_V6] using Submodule.finrank_le (sOrth S.σ S.VA ⊔ UB)
    have hge2 : 2 ≤ finrank K U₂ := by
      change 2 ≤ finrank K ↥(sOrth S.σ S.VA ⊓ UB)
      omega
    have hsum2 := Submodule.finrank_sup_add_finrank_inf_eq S.VA U₂
    have hle2 : finrank K ↥(S.VA ⊔ U₂) ≤ 4 := by
      rw [← hUB4]; exact Submodule.finrank_mono (sup_le hVA_le_UB inf_le_right)
    rw [hVA_U2_inf, finrank_bot, add_zero, hVA2] at hsum2
    omega
  have hVA_U2_sup : S.VA ⊔ U₂ = UB :=
    Submodule.eq_of_le_of_finrank_eq (sup_le hVA_le_UB inf_le_right) (by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq S.VA U₂
      rw [hVA_U2_inf, finrank_bot, add_zero, hVA2, hU2_dim] at hsum
      omega)
  have hU2_A : ∀ t ∈ U₂, S.A *ᵥ t ∈ U₂ := by
    rintro t ⟨htO, htUB⟩
    refine ⟨fun y hy => ?_, hUB_A t htUB⟩
    have := symp_inv (σ := S.σ) S.hA'_mem (S.A *ᵥ t) y
    rw [mulVec_mulVec, S.A'A_eq, one_mulVec, S.A'_on_VA hy] at this
    rw [← this]; exact htO y hy
  have hQA_U2_neg : ∀ t ∈ U₂, t ≠ 0 → symp S.σ t (S.A *ᵥ t) < 0 := by
    intro t ht ht0
    have ht_in : t ∈ S.VA ⊔ S.VB := by rw [hVAVB_eq_UB]; exact ht.2
    rcases Submodule.mem_sup.1 ht_in with ⟨y, hyVA, x, hxVB, htx⟩
    have hx0 : x ≠ 0 := by
      intro h; subst h; rw [add_zero] at htx; subst htx
      have : y ∈ S.VA ⊓ U₂ := ⟨hyVA, ht⟩
      rw [hVA_U2_inf] at this; exact ht0 this
    have hx_eq : x = t - y := by rw [← htx]; abel
    have hQA_eq : symp S.σ x (S.A *ᵥ x) = symp S.σ t (S.A *ᵥ t) := by
      rw [hx_eq, mulVec_sub, S.A_on_VA hyVA, symp_sub_left, symp_sub_right, symp_sub_right,
        symp_self, ht.1 y hyVA, symp_alt S.σ y (S.A *ᵥ t), (hU2_A t ht).1 y hyVA]
      ring
    rw [← hQA_eq, S.A_on_VB hxVB, symp_U_eq_neg_dot S.hσ]
    linarith [dot_pos hx0]
  have hQA_UB_le : ∀ v ∈ UB, symp S.σ v (S.A *ᵥ v) ≤ 0 := by
    intro v hv
    rw [← hVA_U2_sup] at hv
    rcases Submodule.mem_sup.1 hv with ⟨y, hyVA, t, htU2, rfl⟩
    rw [mulVec_add, S.A_on_VA hyVA, symp_add_left, symp_add_right, symp_add_right,
      symp_self, htU2.1 y hyVA, symp_alt S.σ y (S.A *ᵥ t), (hU2_A t htU2).1 y hyVA]
    by_cases ht0 : t = 0
    · subst ht0; simp [symp_zero_left]
    · linarith [hQA_U2_neg t htU2 ht0]
  -- On `W := sOrth UB`, `finrank W = 2`, `UB ⊓ W = ⊥`, and `Q_A > 0` on `W \ {0}`!
  let W : Submodule K (V6 K) := sOrth S.σ UB
  have hUB_W_inf : UB ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    rintro u ⟨hu1, hu2⟩
    have h0 := hu2 (S.U *ᵥ u) (hUB_U u hu1)
    rw [symp_U_eq_neg_dot S.hσ, neg_eq_zero] at h0
    exact dotProduct_self_eq_zero.1 h0
  have hW2 : finrank K W = 2 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq UB W
    have hle : finrank K ↥(UB ⊔ W) ≤ 6 := by simpa [finrank_V6] using Submodule.finrank_le (UB ⊔ W)
    rw [hUB_W_inf, finrank_bot, add_zero, hUB4] at hsum
    have hge : 6 - finrank K UB ≤ finrank K W := finrank_sOrth_ge S.σ UB
    omega
  have hW_U : ∀ u ∈ W, S.U *ᵥ u ∈ W := by
    intro u hu v hv
    have := symp_inv (σ := S.σ) S.hU_mem u (S.U *ᵥ v)
    rw [U_mulVec_U S.hσ, symp_neg_right, hu (S.U *ᵥ v) (hUB_U v hv)] at this
    linarith
  have hW_A : ∀ u ∈ W, S.A *ᵥ u ∈ W := by
    intro u hu v hv
    have := symp_inv (σ := S.σ) S.hA'_mem (S.A *ᵥ u) v
    rw [mulVec_mulVec, S.A'A_eq, one_mulVec] at this
    rw [← this]; exact hu _ (hUB_A' v hv)
  have hW_A' : ∀ u ∈ W, S.A' *ᵥ u ∈ W := by
    intro u hu v hv
    have := symp_inv (σ := S.σ) S.hA_mem (S.A' *ᵥ u) v
    rw [mulVec_mulVec, S.AA'_eq, one_mulVec] at this
    rw [← this]; exact hu _ (hUB_A v hv)
  have hW_B : ∀ u ∈ W, S.B *ᵥ u ∈ W := by
    intro u hu v hv
    have := symp_inv (σ := S.σ) S.hB'_mem (S.B *ᵥ u) v
    rw [mulVec_mulVec, S.B'B_eq, one_mulVec] at this
    rw [← this]; exact hu _ (hUB_B' v hv)
  have hW_B' : ∀ u ∈ W, S.B' *ᵥ u ∈ W := by
    intro u hu v hv
    have := symp_inv (σ := S.σ) S.hB_mem (S.B' *ᵥ u) v
    rw [mulVec_mulVec, S.BB'_eq, one_mulVec] at this
    rw [← this]; exact hu _ (hUB_B v hv)
  have hQA_W_pos : ∀ u ∈ W, u ≠ 0 → 0 < symp S.σ u (S.A *ᵥ u) := by
    intro u₀ hu₀W hu₀ne
    by_contra hle0
    push_neg at hle0
    let H : Submodule K (V6 K) := UB ⊔ (K ∙ u₀)
    have hH5 : finrank K H = 5 := by
      have hinfH : UB ⊓ (K ∙ u₀) = ⊥ := by
        rw [eq_bot_iff]
        rintro z ⟨hzUB, hzsp⟩
        rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hzsp
        rcases hzsp with ⟨t, rfl⟩
        have : t • u₀ ∈ UB ⊓ W := ⟨hzUB, W.smul_mem t hu₀W⟩
        rw [hUB_W_inf] at this; exact this
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq UB (K ∙ u₀)
      rw [hinfH, finrank_bot, add_zero, hUB4, finrank_span_singleton hu₀ne] at hsum
      omega
    have hH_le : ∀ z ∈ H, symp S.σ z (S.A *ᵥ z) ≤ 0 := by
      intro z hz
      rcases Submodule.mem_sup.1 hz with ⟨v, hvUB, _, hsp, rfl⟩
      rw [Submodule.mem_span_singleton] at hsp
      rcases hsp with ⟨t, rfl⟩
      rw [mulVec_add, mulVec_smul, symp_add_left, symp_add_right, symp_add_right,
        symp_smul_left, symp_smul_right, symp_smul_right, symp_smul_left]
      have h1 : symp S.σ v (S.A *ᵥ u₀) = 0 := by
        rw [symp_alt, hW_A u₀ hu₀W v hvUB, neg_zero]
      have h2 : symp S.σ u₀ (S.A *ᵥ v) = 0 := hu₀W (S.A *ᵥ v) (hUB_A v hvUB)
      rw [h1, h2]
      have h3 : t * (t * symp S.σ u₀ (S.A *ᵥ u₀)) = (t * t) * symp S.σ u₀ (S.A *ᵥ u₀) := by ring
      have h4 := mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg t) hle0
      linarith [hQA_UB_le v hvUB]
    exact no_neg_pos_clash (σ := S.σ) S.h1 S.h2 S.hi1 S.hi2 (H := H) (N := U₂)
      (by omega) hH_le hQA_U2_neg
  -- Final contradiction on `u ∈ W \ {0}`
  obtain ⟨⟨u, huW⟩, hu0⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (by rw [hW2]; norm_num)
  have hu : u ≠ 0 := fun h => hu0 (Subtype.ext h)
  have hUu : S.U *ᵥ u ≠ 0 := by
    intro h; have := congrArg (S.U *ᵥ ·) h; rw [U_mulVec_U S.hσ, mulVec_zero, neg_eq_zero] at this
    exact hu this
  have hvA_W0 : ∀ w ∈ W, S.vA w = 0 := fun w hw => by
    have hm1 : S.vA w ∈ UB := hVA_le_UB (S.vA_mem w)
    have hm2 : S.vA w ∈ W := by
      simp only [vA, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec]
      exact W.sub_mem (W.add_mem (hW_A w hw) (hW_A' w hw)) (W.smul_mem _ hw)
    have : S.vA w ∈ UB ⊓ W := ⟨hm1, hm2⟩
    rw [hUB_W_inf] at this; exact this
  have hvB_W0 : ∀ w ∈ W, S.vB w = 0 := fun w hw => by
    have hm1 : S.vB w ∈ UB := Submodule.mem_sup_left (S.vB_mem w)
    have hm2 : S.vB w ∈ W := by
      simp only [vB, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec]
      exact W.sub_mem (W.add_mem (hW_B w hw) (hW_B' w hw)) (W.smul_mem _ hw)
    have : S.vB w ∈ UB ⊓ W := ⟨hm1, hm2⟩
    rw [hUB_W_inf] at this; exact this
  have hA'Uu : S.A' *ᵥ (S.U *ᵥ u) = S.cA • (S.U *ᵥ u) - S.A *ᵥ (S.U *ᵥ u) := by
    have h := hvA_W0 (S.U *ᵥ u) (hW_U u huW)
    unfold vA at h
    rw [sub_mulVec, add_mulVec, smul_mulVec S.cA (1 : M6 K), one_mulVec] at h
    calc S.A' *ᵥ (S.U *ᵥ u)
        = (S.A *ᵥ (S.U *ᵥ u) + S.A' *ᵥ (S.U *ᵥ u) - S.cA • (S.U *ᵥ u)) +
          (S.cA • (S.U *ᵥ u) - S.A *ᵥ (S.U *ᵥ u)) := by abel
      _ = S.cA • (S.U *ᵥ u) - S.A *ᵥ (S.U *ᵥ u) := by rw [h, zero_add]
  have hBB'u : S.B *ᵥ u + S.B' *ᵥ u = S.cA • u := by
    have h := hvB_W0 u huW
    unfold vB at h
    rw [← hcEq, sub_mulVec, add_mulVec, smul_mulVec S.cA (1 : M6 K), one_mulVec] at h
    exact sub_eq_zero.1 h
  have hanticomm : S.A *ᵥ (S.U *ᵥ u) + S.U *ᵥ (S.A *ᵥ u) = S.cA • (S.U *ᵥ u - u) := by
    rw [S.B_eq_A'U, S.B'_eq_neg_UA, neg_mulVec, ← mulVec_mulVec u S.A' S.U,
      ← mulVec_mulVec u S.U S.A, hA'Uu] at hBB'u
    calc S.A *ᵥ (S.U *ᵥ u) + S.U *ᵥ (S.A *ᵥ u)
        = S.cA • (S.U *ᵥ u - u) -
          (S.cA • (S.U *ᵥ u) - S.A *ᵥ (S.U *ᵥ u) + -(S.U *ᵥ (S.A *ᵥ u)) - S.cA • u) := by module
      _ = S.cA • (S.U *ᵥ u - u) := by rw [hBB'u, sub_self, sub_zero]
  have hUanti := congrArg (S.U *ᵥ ·) hanticomm
  rw [mulVec_add, U_mulVec_U S.hσ, mulVec_smul, mulVec_sub, U_mulVec_U S.hσ] at hUanti
  have hs_eq := congrArg (symp S.σ u) hUanti
  rw [symp_add_right, symp_neg_right, symp_smul_right, symp_sub_right, symp_neg_right,
    symp_self, neg_zero, zero_sub] at hs_eq
  have h1 : symp S.σ u (S.U *ᵥ (S.A *ᵥ (S.U *ᵥ u))) = -symp S.σ (S.U *ᵥ u) (S.A *ᵥ (S.U *ᵥ u)) := by
    have := symp_inv (σ := S.σ) S.hU_mem u (S.U *ᵥ (S.A *ᵥ (S.U *ᵥ u)))
    rw [U_mulVec_U S.hσ, symp_neg_right] at this
    linarith
  have h2 : symp S.σ u (S.U *ᵥ u) = -(u ⬝ᵥ u) := symp_U_eq_neg_dot S.hσ u u
  rw [h1, h2] at hs_eq
  have hp1 := hQA_W_pos u huW hu
  have hp2 := hQA_W_pos (S.U *ᵥ u) (hW_U u huW) hUu
  have hp3 : 0 < S.cA * (u ⬝ᵥ u) := mul_pos hcA_pos (dot_pos hu)
  linarith

end Setup

/-- Neither `J_3` nor `-J_3` is a product of four involutions in `Sp_6(K)`. -/
lemma not_four_inv_signed {σ : K} (hσ : σ * σ = 1) :
    ¬ IsProdFourInvolutions (σ • J (Fin 3) K) := by
  rintro ⟨a, ha, b, hb, c, hc, d, hd, ha2, hb2, hc2, hd2, heq⟩
  have hne : ∀ (x : M6 K), (x = 1 ∨ x = -1) →
      ∀ (y z w : M6 K), y ∈ symplecticGroup (Fin 3) K → z ∈ symplecticGroup (Fin 3) K →
      w ∈ symplecticGroup (Fin 3) K → y * y = 1 → z * z = 1 → w * w = 1 →
      (σ • J (Fin 3) K = x * y * z * w ∨ σ • J (Fin 3) K = y * x * z * w ∨
       σ • J (Fin 3) K = y * z * x * w ∨ σ • J (Fin 3) K = y * z * w * x) → False := by
    intro x hx y z w hy hz hw hy2 hz2 hw2 hcases
    rcases hx with rfl | rfl
    · have h3 : σ • J (Fin 3) K = y * z * w := by
        rcases hcases with h | h | h | h <;> simpa [Matrix.mul_assoc] using h
      exact not_three_inv hσ hy hz hw hy2 hz2 hw2 h3
    · have h3 : (-σ) • J (Fin 3) K = y * z * w := by
        rw [neg_smul]
        rcases hcases with h | h | h | h
        · rw [h]; simp [Matrix.mul_assoc]
        · rw [h]; simp [Matrix.mul_assoc]
        · rw [h]; simp [Matrix.mul_assoc]
        · rw [h]; simp [Matrix.mul_assoc]
      exact not_three_inv (by rw [neg_mul_neg, hσ]) hy hz hw hy2 hz2 hw2 h3
  have ha_ne1 : a ≠ 1 := fun h => hne a (Or.inl h) b c d hb hc hd hb2 hc2 hd2 (Or.inl heq)
  have ha_nem1 : a ≠ -1 := fun h => hne a (Or.inr h) b c d hb hc hd hb2 hc2 hd2 (Or.inl heq)
  have hb_ne1 : b ≠ 1 := fun h => hne b (Or.inl h) a c d ha hc hd ha2 hc2 hd2 (Or.inr (Or.inl heq))
  have hb_nem1 : b ≠ -1 := fun h => hne b (Or.inr h) a c d ha hc hd ha2 hc2 hd2 (Or.inr (Or.inl heq))
  have hc_ne1 : c ≠ 1 := fun h => hne c (Or.inl h) a b d ha hb hd ha2 hb2 hd2 (Or.inr (Or.inr (Or.inl heq)))
  have hc_nem1 : c ≠ -1 := fun h => hne c (Or.inr h) a b d ha hb hd ha2 hb2 hd2 (Or.inr (Or.inr (Or.inl heq)))
  have hd_ne1 : d ≠ 1 := fun h => hne d (Or.inl h) a b c ha hb hc ha2 hb2 hc2 (Or.inr (Or.inr (Or.inr heq)))
  have hd_nem1 : d ≠ -1 := fun h => hne d (Or.inr h) a b c ha hb hc ha2 hb2 hc2 (Or.inr (Or.inr (Or.inr heq)))
  obtain ⟨ε₁, hε1, hd1m, hd1p⟩ := normalize_inv ha ha2 ha_ne1 ha_nem1
  obtain ⟨ε₂, hε2, hd2m, hd2p⟩ := normalize_inv hb hb2 hb_ne1 hb_nem1
  obtain ⟨ε₃, hε3, hd3m, hd3p⟩ := normalize_inv hc hc2 hc_ne1 hc_nem1
  obtain ⟨ε₄, hε4, hd4m, hd4p⟩ := normalize_inv hd hd2 hd_ne1 hd_nem1
  let i₁ := ε₁ • a
  let i₂ := ε₂ • b
  let i₃ := ε₃ • c
  let i₄ := ε₄ • d
  let σ' := (ε₁ * ε₂ * ε₃ * ε₄) * σ
  have hσ' : σ' * σ' = 1 := by
    dsimp [σ']
    calc ((ε₁ * ε₂ * ε₃ * ε₄) * σ) * ((ε₁ * ε₂ * ε₃ * ε₄) * σ)
        = (ε₁ * ε₁) * (ε₂ * ε₂) * (ε₃ * ε₃) * (ε₄ * ε₄) * (σ * σ) := by ring
      _ = 1 := by rw [hε1, hε2, hε3, hε4, hσ]; ring
  have h1 : i₁ ∈ symplecticGroup (Fin 3) K := smul_symp_mem hε1 ha
  have h2 : i₂ ∈ symplecticGroup (Fin 3) K := smul_symp_mem hε2 hb
  have h3 : i₃ ∈ symplecticGroup (Fin 3) K := smul_symp_mem hε3 hc
  have h4 : i₄ ∈ symplecticGroup (Fin 3) K := smul_symp_mem hε4 hd
  have hi1 : i₁ * i₁ = 1 := smul_inv_sq hε1 ha2
  have hi2 : i₂ * i₂ = 1 := smul_inv_sq hε2 hb2
  have hi3 : i₃ * i₃ = 1 := smul_inv_sq hε3 hc2
  have hi4 : i₄ * i₄ = 1 := smul_inv_sq hε4 hd2
  have heq' : σ' • J (Fin 3) K = i₁ * i₂ * i₃ * i₄ := by
    dsimp [σ', i₁, i₂, i₃, i₄]
    rw [mul_smul, heq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; ring
  have hncA : (i₁ * i₂) * (i₁ * i₂) ≠ 1 := fun h =>
    not_three_inv hσ' (Submonoid.mul_mem _ h1 h2) h3 h4 h hi3 hi4 heq'
  have hncB : (i₃ * i₄) * (i₃ * i₄) ≠ 1 := fun h =>
    not_three_inv hσ' h1 h2 (Submonoid.mul_mem _ h3 h4) hi1 hi2 h (by rw [heq', Matrix.mul_assoc])
  obtain ⟨cA, hvA⟩ := prod_two_rank1 hσ' h1 h2 hi1 hi2 hd1m hd2m hncA
  obtain ⟨cB, hvB⟩ := prod_two_rank1 hσ' h3 h4 hi3 hi4 hd3m hd4m hncB
  exact (Setup.mk σ' hσ' i₁ i₂ i₃ i₄ h1 h2 h3 h4 hi1 hi2 hi3 hi4
    hd1m hd1p hd2m hd2p hd3m hd3p hd4m hd4p heq' cA cB hvA hvB).absurd

end OrderedSp6

end OMA.P_arxiv_2309_01785_c3

open OMA.S_arxiv_2309_01785_c3 OMA.P_arxiv_2309_01785_c3 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01785_c3.main := by
  have hpart1 : ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      -J (Fin 3) K ∈ symplecticGroup (Fin 3) K ∧
      ¬ IsProdFourInvolutions (-J (Fin 3) K) ∧
      J (Fin 3) K ∈ symplecticGroup (Fin 3) K ∧
      ¬ IsProdFourInvolutions (J (Fin 3) K) := by
    intro K _ _ _
    refine ⟨?_, ?_, SymplecticGroup.J_mem (Fin 3) K, ?_⟩
    · have := symp_U_mem (K := K) (σ := -1) (by simp)
      simpa using this
    · have := not_four_inv_signed (K := K) (σ := -1) (by simp)
      simpa using this
    · have := not_four_inv_signed (K := K) (σ := 1) (by simp)
      simpa using this
  refine ⟨hpart1, fun hall => ?_⟩
  have h3 := hall ℚ two_ne_zero 1 (le_refl 1) (J (Fin 3) ℚ) (SymplecticGroup.J_mem (Fin 3) ℚ)
  exact (hpart1 ℚ).2.2.2 h3
