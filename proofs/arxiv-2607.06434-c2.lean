import OMAStatements.S_arxiv_2607_06434_c2
import Mathlib

open OMA.S_arxiv_2607_06434_c2

namespace L3KE.L32

abbrev G := GL (Fin 3) (ZMod 2)
abbrev Mat := Matrix (Fin 3) (Fin 3) (ZMod 2)

instance act : MulAction G (Fin 3 → ZMod 2) where
  smul g v := (g : Mat).mulVec v
  one_smul v := by
    show ((1 : G) : Mat).mulVec v = v
    simp
  mul_smul g h v := by
    show ((g * h : G) : Mat).mulVec v = (g : Mat).mulVec ((h : Mat).mulVec v)
    simp [Matrix.mulVec_mulVec]

theorem smul_def (g : G) (v : Fin 3 → ZMod 2) : g • v = (g : Mat).mulVec v := rfl

def e1 : Fin 3 → ZMod 2 := ![1, 0, 0]

/-- An invertible completion of each nonzero vector as a first column, with its inverse. -/
def compl (v : Fin 3 → ZMod 2) : Mat × Mat :=
  if v = ![0, 0, 1] then (!![0, 0, 1; 0, 1, 0; 1, 0, 0], !![0, 0, 1; 0, 1, 0; 1, 0, 0])
  else if v = ![0, 1, 0] then (!![0, 0, 1; 1, 0, 0; 0, 1, 0], !![0, 1, 0; 0, 0, 1; 1, 0, 0])
  else if v = ![0, 1, 1] then (!![0, 0, 1; 1, 0, 0; 1, 1, 0], !![0, 1, 0; 0, 1, 1; 1, 0, 0])
  else if v = ![1, 0, 1] then (!![1, 0, 0; 0, 0, 1; 1, 1, 0], !![1, 0, 0; 1, 0, 1; 0, 1, 0])
  else if v = ![1, 1, 0] then (!![1, 0, 0; 1, 0, 1; 0, 1, 0], !![1, 0, 0; 0, 0, 1; 1, 1, 0])
  else if v = ![1, 1, 1] then (!![1, 0, 0; 1, 0, 1; 1, 1, 0], !![1, 0, 0; 1, 0, 1; 1, 1, 0])
  else (1, 1)

theorem compl_spec : ∀ v : Fin 3 → ZMod 2, v ≠ 0 →
    (compl v).1 * (compl v).2 = 1 ∧ (compl v).2 * (compl v).1 = 1 ∧ (compl v).1.mulVec e1 = v := by
  decide

theorem nonzero_card : (Finset.univ.filter (fun v : Fin 3 → ZMod 2 => v ≠ 0)).card = 7 := by
  decide


/-- The stabilizer of `e₁`. -/
abbrev M : Subgroup G := MulAction.stabilizer G e1

theorem e1_ne : e1 ≠ 0 := by decide

theorem orbit_eq : MulAction.orbit G e1 = {v | v ≠ 0} := by
  ext v
  simp only [MulAction.mem_orbit_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, rfl⟩ h
    apply e1_ne
    have : g⁻¹ • (g • e1) = g⁻¹ • (0 : Fin 3 → ZMod 2) := by rw [h]
    rw [inv_smul_smul, smul_def, Matrix.mulVec_zero] at this
    exact this
  · intro hv
    obtain ⟨h1, h2, h3⟩ := compl_spec v hv
    exact ⟨⟨(compl v).1, (compl v).2, h1, h2⟩, h3⟩

theorem index_M : M.index = 7 := by
  rw [MulAction.index_stabilizer, orbit_eq, Set.ncard_eq_toFinset_card']
  simpa using nonzero_card

theorem coatom_of_prime_index {H : Type} [Group H] (K : Subgroup H) (hp : K.index.Prime) :
    IsCoatom K := by
  refine ⟨fun h => ?_, fun L hL => ?_⟩
  · rw [← Subgroup.index_eq_one] at h
    rw [h] at hp
    exact Nat.not_prime_one hp
  · have hd := Subgroup.index_dvd_of_le hL.le
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · exact Subgroup.index_eq_one.mp h
    · exfalso
      have hm := Subgroup.relIndex_mul_index hL.le
      rw [h] at hm
      have h1 : K.relIndex L = 1 := by
        have hpos : 0 < K.index := hp.pos
        have : K.relIndex L * K.index = 1 * K.index := by rw [hm, one_mul]
        exact Nat.eq_of_mul_eq_mul_right hpos this
      exact hL.2 (Subgroup.relIndex_eq_one.mp h1)

theorem M_coatom : IsCoatom M := by
  apply coatom_of_prime_index
  rw [index_M]
  norm_num


theorem col0 (m : M) (i : Fin 2) : ((m : G) : Mat) i.succ 0 = 0 := by
  have h : (m : G) • e1 = e1 := m.2
  rw [smul_def] at h
  have h2 := congrFun h i.succ
  simp only [Matrix.mulVec, dotProduct, e1, Fin.sum_univ_three] at h2
  fin_cases i <;> simpa using h2

/-- The lower right `2 × 2` block, a monoid homomorphism on `M`. -/
def block : M →* Matrix (Fin 2) (Fin 2) (ZMod 2) where
  toFun m := Matrix.of fun i j => ((m : G) : Mat) i.succ j.succ
  map_one' := by
    ext i j
    simp [Matrix.one_apply]
  map_mul' m n := by
    ext i j
    simp only [Matrix.of_apply, Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_succ,
      col0 m i, zero_mul, zero_add]

def mkM (A B : Mat) (h1 : A * B = 1) (h2 : B * A = 1) (h3 : A.mulVec e1 = e1) : M :=
  ⟨⟨A, B, h1, h2⟩, h3⟩

/-- A transvection in the kernel of `block`. -/
def tM : M := mkM !![1, 1, 0; 0, 1, 0; 0, 0, 1] !![1, 1, 0; 0, 1, 0; 0, 0, 1] (by decide) (by decide)
  (by decide)
/-- Two involutions whose product has order `3`. -/
def gM : M := mkM !![1, 0, 0; 0, 0, 1; 0, 1, 0] !![1, 0, 0; 0, 0, 1; 0, 1, 0] (by decide) (by decide)
  (by decide)
def hM : M := mkM !![1, 0, 0; 0, 1, 1; 0, 0, 1] !![1, 0, 0; 0, 1, 1; 0, 0, 1] (by decide) (by decide)
  (by decide)

theorem M_ext {x y : M} (h : ((x : G) : Mat) = ((y : G) : Mat)) : x = y :=
  Subtype.ext (Units.ext h)

theorem not_simple : ¬ IsSimpleGroup M := by
  intro hs
  have hn : (block.ker).Normal := inferInstance
  rcases hs.eq_bot_or_eq_top_of_normal _ hn with h | h
  · have ht : tM ∈ block.ker := by
      rw [MonoidHom.mem_ker]
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [h, Subgroup.mem_bot] at ht
    have : ((tM : G) : Mat) = ((1 : M) : G) := by rw [ht]
    have h01 := congrFun (congrFun this 0) 1
    exact absurd h01 (by decide)
  · have hg : gM ∈ block.ker := by rw [h]; exact Subgroup.mem_top _
    rw [MonoidHom.mem_ker] at hg
    have h00 := congrFun (congrFun hg 0) 0
    exact absurd h00 (by decide)

theorem gM_sq : gM ^ 2 = 1 := M_ext (by decide)
theorem hM_sq : hM ^ 2 = 1 := M_ext (by decide)
theorem gh_cube : (gM * hM) ^ 3 = 1 := M_ext (by decide)
theorem gh_ne : gM * hM ≠ 1 := by
  intro h
  have := congrArg (fun x : M => ((x : G) : Mat) 1 1) h
  exact absurd this (by decide)

theorem mem_of_sq {H : Type} [Group H] (N : Subgroup H) [N.Normal] (k : ℕ) (hk : N.index = 3 ^ k)
    (x : H) (hx : x ^ 2 = 1) : x ∈ N := by
  rw [← QuotientGroup.eq_one_iff]
  set q : H ⧸ N := (x : H ⧸ N)
  have h1 : q ^ 2 = 1 := by
    show ((x ^ 2 : H) : H ⧸ N) = 1
    rw [hx]; rfl
  have h2 : q ^ (3 ^ k) = 1 := by
    rw [← hk, Subgroup.index]
    exact pow_card_eq_one'
  have hg : Nat.gcd 2 (3 ^ k) = 1 := Nat.Coprime.pow_right k (by norm_num)
  have := (pow_gcd_eq_one (a := q) (m := 2) (n := 3 ^ k)).mpr ⟨h1, h2⟩
  rwa [hg, pow_one] at this

theorem not_pnil : ¬ PNilpotent 3 M := by
  rintro ⟨N, hN, hc, k, hk⟩
  have hg := mem_of_sq N k hk gM gM_sq
  have hh := mem_of_sq N k hk hM hM_sq
  have hgh : gM * hM ∈ N := N.mul_mem hg hh
  have hord : orderOf (gM * hM) = 3 := by
    apply orderOf_eq_prime gh_cube gh_ne
  have hord' : orderOf (⟨gM * hM, hgh⟩ : N) = 3 := by
    rw [Subgroup.orderOf_mk]; exact hord
  have hdvd : 3 ∣ Nat.card N := by
    have := orderOf_dvd_natCard (⟨gM * hM, hgh⟩ : N)
    rwa [hord'] at this
  have := Nat.Coprime.eq_one_of_dvd hc.symm hdvd
  omega

end L3KE.L32

open L3KE.L32 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06434_c2.main := by
  intro h
  rcases h M M_coatom with ⟨hs, _⟩ | hn
  · exact not_simple hs
  · exact not_pnil hn
