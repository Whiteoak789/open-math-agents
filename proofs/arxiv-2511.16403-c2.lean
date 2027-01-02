import OMAStatements.S_arxiv_2511_16403_c2
import Mathlib

/-! The conjecture is false for T = SL₂(16).

**The group G.** T acts on the Hermitian 2 x 2 matrices over the field with 16 elements by
X ↦ g X gᴴ. This is a space of dimension 8 over the field with 2 elements with an invariant
symplectic form, so each g in T is implemented, up to scalars, by a 16 x 16 matrix U over the field
with 13 elements which permutes the 256 Pauli matrices P a b up to scalars. Let M be the group of
the pairs (g, U) and G = V ⋊ M, where V is the space of dimension 16. The kernel of M → T is a
solvable {2, 3}-group. The elements of order 5 and 17 of M have no fixed vector in V (`exists_M`).
So G has no element of order 65, 85 or 221, and 5, 13, 17 is a triangle in the prime graph
complement (`exists_G`).

**No model A ⋊ (H × K).** 5 and 13 have to be adjacent, so 13 does not divide |K|. Let E be the
quasi-simple subgroup of H. Then E / Z(E) ≃ T (`section_iso`), and 5 and 13 do not divide |Z(E)|
(transfer, `E_card`). If 13 divides |H|, an element of order 13 centralizes a Sylow 5-subgroup of E
(Frattini, `frattini65`). If 13 divides |A|, E acts on the 13-torsion of A. The preimage in E of the
group of the upper unitriangular matrices is abelian (`N_comm`). With a Frobenius partition argument
it follows that an element of order 5 has a nontrivial fixed point (`exists_fixed`). In both cases
there is an element of order 65 (`no_model`). -/

namespace OMA.TSolvCE
open OMA.S_arxiv_2511_16403_c2

/-- The field with 16 elements: bit vectors of length 4, product modulo X^4 + X + 1. -/
structure F16 where
  v : Fin 16
deriving DecidableEq

namespace F16

def equiv : F16 ≃ Fin 16 := ⟨F16.v, F16.mk, fun _ => rfl, fun _ => rfl⟩

instance : Fintype F16 := Fintype.ofEquiv (Fin 16) equiv.symm

def red (r : ℕ) : ℕ := Nat.xor (Nat.xor (r % 16) (r / 16)) (2 * (r / 16))

def mulN (a b : ℕ) : ℕ :=
  red (Nat.xor (Nat.xor (a * (b % 2)) (2 * a * (b / 2 % 2)))
    (Nat.xor (4 * a * (b / 4 % 2)) (8 * a * (b / 8 % 2))))

def add (a b : F16) : F16 := ⟨Fin.ofNat 16 (Nat.xor a.v.val b.v.val)⟩
def mul (a b : F16) : F16 := ⟨Fin.ofNat 16 (mulN a.v.val b.v.val)⟩
def inv (a : F16) : F16 :=
  let b := mul a a
  let c := mul b b
  mul b (mul c (mul c c))

instance : Add F16 := ⟨add⟩
instance : Mul F16 := ⟨mul⟩
instance : Zero F16 := ⟨⟨0⟩⟩
instance : One F16 := ⟨⟨1⟩⟩
instance : Neg F16 := ⟨fun a => a⟩
instance : Inv F16 := ⟨inv⟩

theorem all_iff (p : F16 → Prop) : (∀ a, p a) ↔ ∀ i : Fin 16, p ⟨i⟩ :=
  ⟨fun h i => h ⟨i⟩, fun h a => h a.v⟩

theorem t_add_assoc : ∀ i j k : Fin 16, (⟨i⟩ + ⟨j⟩ + ⟨k⟩ : F16) = ⟨i⟩ + (⟨j⟩ + ⟨k⟩) := by
  decide +kernel
theorem t_mul_assoc : ∀ i j k : Fin 16, (⟨i⟩ * ⟨j⟩ * ⟨k⟩ : F16) = ⟨i⟩ * (⟨j⟩ * ⟨k⟩) := by
  decide +kernel
theorem t_distrib : ∀ i j k : Fin 16, (⟨i⟩ * (⟨j⟩ + ⟨k⟩) : F16) = ⟨i⟩ * ⟨j⟩ + ⟨i⟩ * ⟨k⟩ := by
  decide +kernel
theorem t_add_comm : ∀ i j : Fin 16, (⟨i⟩ + ⟨j⟩ : F16) = ⟨j⟩ + ⟨i⟩ := by decide +kernel
theorem t_mul_comm : ∀ i j : Fin 16, (⟨i⟩ * ⟨j⟩ : F16) = ⟨j⟩ * ⟨i⟩ := by decide +kernel
theorem t_zero_add : ∀ i : Fin 16, (0 + ⟨i⟩ : F16) = ⟨i⟩ := by decide +kernel
theorem t_one_mul : ∀ i : Fin 16, (1 * ⟨i⟩ : F16) = ⟨i⟩ := by decide +kernel
theorem t_zero_mul : ∀ i : Fin 16, (0 * ⟨i⟩ : F16) = 0 := by decide +kernel
theorem t_add_self : ∀ i : Fin 16, (⟨i⟩ + ⟨i⟩ : F16) = 0 := by decide +kernel
theorem t_mul_inv : ∀ i : Fin 16, (⟨i⟩ : F16) ≠ 0 → (⟨i⟩ * ⟨i⟩⁻¹ : F16) = 1 := by decide +kernel

instance : CommRing F16 where
  add_assoc a b c := t_add_assoc a.v b.v c.v
  add_comm a b := t_add_comm a.v b.v
  zero_add a := t_zero_add a.v
  add_zero a := (t_add_comm a.v 0).trans (t_zero_add a.v)
  mul_assoc a b c := t_mul_assoc a.v b.v c.v
  mul_comm a b := t_mul_comm a.v b.v
  one_mul a := t_one_mul a.v
  mul_one a := (t_mul_comm a.v 1).trans (t_one_mul a.v)
  zero_mul a := t_zero_mul a.v
  mul_zero a := (t_mul_comm a.v 0).trans (t_zero_mul a.v)
  left_distrib a b c := t_distrib a.v b.v c.v
  right_distrib a b c := by
    have h1 := t_mul_comm (a + b).v c.v
    have h2 := t_distrib c.v a.v b.v
    have h3 := t_mul_comm c.v a.v
    have h4 := t_mul_comm c.v b.v
    exact h1.trans (h2.trans (congrArg₂ (· + ·) h3 h4))
  neg_add_cancel a := t_add_self a.v
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Field F16 where
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel a h := t_mul_inv a.v h
  inv_zero := by decide +kernel
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

theorem add_self (a : F16) : a + a = 0 := t_add_self a.v

theorem card_eq : Nat.card F16 = 16 := by
  rw [Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_fin]

end F16

abbrev T := Matrix.SpecialLinearGroup (Fin 2) F16

/-- A root of X^4 + X + 1. -/
def th : F16 := ⟨2⟩

theorem th_pow : th ^ 4 = th + 1 := by decide +kernel
theorem th_ne : th ≠ 0 := by decide +kernel

def uu (a : F16) : T := ⟨!![1, a; 0, 1], by simp [Matrix.det_fin_two]⟩

def dd (k : F16) (hk : k ≠ 0) : T := ⟨!![k, 0; 0, k⁻¹], by
  simp [Matrix.det_fin_two, mul_inv_cancel₀ hk]⟩

theorem one_add_one : (1 : F16) + 1 = 0 := F16.add_self 1

def tw : T := ⟨!![0, 1; 1, 0], by
  rw [Matrix.det_fin_two_of]
  decide +kernel⟩

def sgn (x : F16) : ZMod 13 := if x + x ^ 2 + x ^ 4 + x ^ 8 = 0 then 1 else -1

def P (a b : F16) : Matrix F16 F16 (ZMod 13) :=
  fun i j => if i = j + a then sgn (b * j) else 0

end OMA.TSolvCE

namespace OMA.TSolvCE
open OMA.S_arxiv_2511_16403_c2

-- Lemmas on T-solvable groups

theorem tsolvable_of_solvable (T : Type) [Group T] : ∀ (n : ℕ) (X : Type) [Group X] [Finite X],
    Nat.card X ≤ n → IsSolvable X → TSolvable T X := by
  intro n
  induction n with
  | zero =>
    intro X _ _ h _
    have := Nat.card_pos (α := X)
    omega
  | succ n ih =>
    intro X _ _ hc hs
    haveI : Group.IsSolvable X := hs
    by_cases htop : commutator X = ⊤
    · apply TSolvable.one
      obtain ⟨k, hk⟩ := hs.solvable
      have hall : ∀ m, derivedSeries X m = ⊤ := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [derivedSeries_succ, ihm]
          exact htop
      rw [hall k] at hk
      constructor
      intro a b
      have ha : a ∈ (⊥ : Subgroup X) := by rw [← hk]; exact Subgroup.mem_top a
      have hb : b ∈ (⊥ : Subgroup X) := by rw [← hk]; exact Subgroup.mem_top b
      rw [Subgroup.mem_bot] at ha hb
      rw [ha, hb]
    · have hle := Subgroup.card_le_card_group (commutator X)
      have hne : Nat.card (commutator X) ≠ Nat.card X := fun h =>
        htop ((Subgroup.card_eq_iff_eq_top _).mp h)
      refine TSolvable.ext X (commutator X) (ih (↥(commutator X)) (by omega)
        (Group.isSolvable_of_isSolvable_injective (commutator X).subtype_injective)) (Or.inl ?_)
      intro x y
      exact @mul_comm (Abelianization X) _ x y

theorem tsolvable_of_hom {T X : Type} [Group T] [Group X] [Finite X] (p : X →* T)
    (hp : Function.Surjective p) (hs : IsSolvable p.ker) : TSolvable T X :=
  TSolvable.ext X p.ker (tsolvable_of_solvable T _ p.ker le_rfl hs)
    (Or.inr ⟨QuotientGroup.quotientKerEquivOfSurjective p hp⟩)

private theorem comm_of_comm_one {S : Type} [Group S] (a b : S) (h : a * b * a⁻¹ * b⁻¹ = 1) :
    a * b = b * a := by
  calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
    _ = b * a := by rw [h, one_mul]

theorem section_iso {T S X : Type} [Group T] [Group S] [Group X] (hT : IsSimpleGroup T)
    (hS : IsSimpleGroup S) (hnc : ∃ x y : S, x * y ≠ y * x) (hX : TSolvable T X)
    (E : Subgroup X) (hE : E.Normal) (f : E →* S) (hf : Function.Surjective f) :
    Nonempty (S ≃* T) := by
  haveI := hT
  haveI := hS
  obtain ⟨s1, s2, hs⟩ := hnc
  revert E
  induction hX with
  | @one G _ hsub =>
    intro E hE f hf
    haveI := hsub
    exfalso
    apply hs
    obtain ⟨e1, rfl⟩ := hf s1
    obtain ⟨e2, rfl⟩ := hf s2
    have : e1 = e2 := Subtype.ext (Subsingleton.elim _ _)
    rw [this]
  | @ext G _ N hNn hN hq ih =>
    intro E hE f hf
    -- the restriction of f to E ∩ N, as a map on a subgroup of N
    let g : (E.subgroupOf N) →* S :=
      MonoidHom.mk' (fun x => f ⟨x.1.1, Subgroup.mem_subgroupOf.mp x.2⟩)
        (fun x y => map_mul f ⟨x.1.1, Subgroup.mem_subgroupOf.mp x.2⟩
          ⟨y.1.1, Subgroup.mem_subgroupOf.mp y.2⟩)
    have hEN : (E.subgroupOf N).Normal := by
      constructor
      intro n hn m
      rw [Subgroup.mem_subgroupOf] at hn ⊢
      exact hE.conj_mem _ hn _
    have hgn : g.range.Normal := by
      constructor
      intro n hn s
      obtain ⟨x, rfl⟩ := MonoidHom.mem_range.mp hn
      obtain ⟨e, rfl⟩ := hf s
      have hx : (x.1.1 : G) ∈ E := Subgroup.mem_subgroupOf.mp x.2
      have hN1 : (e : G) * x.1.1 * (e : G)⁻¹ ∈ N := hNn.conj_mem _ x.1.2 _
      have hE1 : (e : G) * x.1.1 * (e : G)⁻¹ ∈ E := E.mul_mem (E.mul_mem e.2 hx) (E.inv_mem e.2)
      refine MonoidHom.mem_range.mpr ⟨⟨⟨_, hN1⟩, Subgroup.mem_subgroupOf.mpr hE1⟩, ?_⟩
      change f (e * ⟨x.1.1, hx⟩ * e⁻¹) = f e * f ⟨x.1.1, hx⟩ * (f e)⁻¹
      rw [map_mul, map_mul, map_inv]
    rcases hgn.eq_bot_or_eq_top with hbot | htop
    · -- f kills E ∩ N
      have K : ∀ a : E, (a : G) ∈ N → f a = 1 := by
        intro a ha
        have hmem : g ⟨⟨a, ha⟩, Subgroup.mem_subgroupOf.mpr a.2⟩ ∈ g.range := ⟨_, rfl⟩
        rw [hbot, Subgroup.mem_bot] at hmem
        exact hmem
      rcases hq with hab | hq2
      · exfalso
        apply hs
        obtain ⟨e1, rfl⟩ := hf s1
        obtain ⟨e2, rfl⟩ := hf s2
        apply comm_of_comm_one
        rw [← map_inv f e1, ← map_inv f e2, ← map_mul f, ← map_mul f, ← map_mul f]
        apply K
        rw [← QuotientGroup.eq_one_iff]
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        rw [hab ((e1 : G) : G ⧸ N) ((e2 : G) : G ⧸ N)]
        group
      · obtain ⟨φ⟩ := hq2
        let h : E →* T := φ.toMonoidHom.comp ((QuotientGroup.mk' N).comp E.subtype)
        have hkerN : ∀ e : E, h e = 1 → (e : G) ∈ N := by
          intro e he
          have h1 : φ ((e : G) : G ⧸ N) = 1 := he
          rw [← QuotientGroup.eq_one_iff]
          rw [← map_one φ] at h1
          exact φ.injective h1
        have hhn : h.range.Normal := by
          constructor
          intro n hn t
          obtain ⟨e, rfl⟩ := MonoidHom.mem_range.mp hn
          obtain ⟨q, rfl⟩ := φ.surjective t
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
          have hE1 : x * (e : G) * x⁻¹ ∈ E := hE.conj_mem _ e.2 _
          refine MonoidHom.mem_range.mpr ⟨⟨_, hE1⟩, ?_⟩
          change φ ((x * (e : G) * x⁻¹ : G) : G ⧸ N) = φ (x : G ⧸ N) * φ ((e : G) : G ⧸ N) * (φ (x : G ⧸ N))⁻¹
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_mul, map_inv]
        rcases hhn.eq_bot_or_eq_top with hb | ht
        · exfalso
          apply hs
          have hall : ∀ e : E, f e = 1 := by
            intro e
            apply K
            apply hkerN
            have hmem : h e ∈ h.range := ⟨e, rfl⟩
            rw [hb, Subgroup.mem_bot] at hmem
            exact hmem
          obtain ⟨e1, rfl⟩ := hf s1
          obtain ⟨e2, rfl⟩ := hf s2
          rw [hall e1, hall e2]
        · have hsurj : Function.Surjective h := MonoidHom.range_eq_top.mp ht
          have hle : h.ker ≤ f.ker := by
            intro e he
            rw [MonoidHom.mem_ker] at he ⊢
            exact K e (hkerN e he)
          let ψ' : E ⧸ h.ker →* S := QuotientGroup.lift h.ker f hle
          have hψ' : Function.Surjective ψ' := by
            intro s
            obtain ⟨e, rfl⟩ := hf s
            exact ⟨(e : E ⧸ h.ker), rfl⟩
          let eqv := QuotientGroup.quotientKerEquivOfSurjective h hsurj
          let ψ : T →* S := ψ'.comp eqv.symm.toMonoidHom
          have hψ : Function.Surjective ψ := hψ'.comp eqv.symm.surjective
          rcases (MonoidHom.normal_ker ψ).eq_bot_or_eq_top with hk | hk
          · have hinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hk
            exact ⟨(MulEquiv.ofBijective ψ ⟨hinj, hψ⟩).symm⟩
          · exfalso
            apply hs
            obtain ⟨t1, rfl⟩ := hψ s1
            obtain ⟨t2, rfl⟩ := hψ s2
            have h1 : t1 ∈ ψ.ker := by rw [hk]; exact Subgroup.mem_top _
            have h2 : t2 ∈ ψ.ker := by rw [hk]; exact Subgroup.mem_top _
            rw [MonoidHom.mem_ker] at h1 h2
            rw [h1, h2]
    · exact ih (E.subgroupOf N) hEN g (MonoidHom.range_eq_top.mp htop)

end OMA.TSolvCE

namespace OMA.TSolvCE
open Matrix Matrix.SpecialLinearGroup

theorem uu_add (a b : F16) : uu (a + b) = uu a * uu b := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  show !![1, a + b; 0, 1] = !![1, a; 0, 1] * !![1, b; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem dd_uu (k a : F16) (hk : k ≠ 0) : dd k hk * uu a * (dd k hk)⁻¹ = uu (k ^ 2 * a) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  show !![k, 0; 0, k⁻¹] * !![1, a; 0, 1] = !![1, k ^ 2 * a; 0, 1] * !![k, 0; 0, k⁻¹]
  have h1 : k * a = k ^ 2 * a * k⁻¹ := by field_simp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  exact h1

theorem T_nc : ∃ x y : T, x * y ≠ y * x := by
  refine ⟨uu 1, tw, ?_⟩
  intro h
  have h1 : (uu 1 * tw : T).1 = (tw * uu 1 : T).1 := congrArg Subtype.val h
  revert h1
  decide +kernel

theorem T_center : Subgroup.center T = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  obtain ⟨r, hr, hA'⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hA
  have hr1 : r = 1 := by
    have h1 : r ^ 2 = 1 := by simpa using hr
    have h2 : (r + 1) ^ 2 = 0 := by
      have h3 : (r + 1) ^ 2 = r ^ 2 + 1 + (r + r) := by ring
      rw [h3, F16.add_self, add_zero, h1]
      exact F16.add_self 1
    have h4 : r + 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h2
    have h5 : r = r + (1 + 1) := by rw [F16.add_self 1, add_zero]
    rw [h5, ← add_assoc, h4, zero_add]
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  rw [← hA', hr1, map_one]
  rfl

theorem T_simple : IsSimpleGroup T := by
  haveI hP : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F16) := by
    apply Matrix.ProjectiveSpecialLinearGroup.rank_two_simple
    rw [F16.card_eq]; norm_num
  have hinj : Function.Injective (QuotientGroup.mk' (Subgroup.center T)) := by
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', T_center]
  have e : T ≃* (T ⧸ Subgroup.center T) :=
    MulEquiv.ofBijective (QuotientGroup.mk' (Subgroup.center T))
      ⟨hinj, QuotientGroup.mk'_surjective _⟩
  haveI hP' : IsSimpleGroup (T ⧸ Subgroup.center T) := hP
  exact e.isSimpleGroup

theorem T_card : Nat.card T = 4080 := by
  have hq : Fintype.card F16 = 16 := by rw [← Nat.card_eq_fintype_card, F16.card_eq]
  have hGL : Nat.card (GL (Fin 2) F16) = 61200 := by
    rw [Matrix.card_GL_field, hq, Fin.prod_univ_two]
    norm_num
  have hsurj : Function.Surjective
      (Matrix.GeneralLinearGroup.det : GL (Fin 2) F16 →* F16ˣ) := by
    intro u
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![(u : F16), 0; 0, 1] (by
      rw [Matrix.det_fin_two_of]; simp), ?_⟩
    apply Units.ext
    show Matrix.det !![(u : F16), 0; 0, 1] = (u : F16)
    rw [Matrix.det_fin_two_of]; simp
  have hU : Nat.card F16ˣ = 15 := by rw [Nat.card_units, F16.card_eq]
  have hker : Nat.card (Matrix.GeneralLinearGroup.det : GL (Fin 2) F16 →* F16ˣ).ker =
      Nat.card T := by
    have h1 : (Matrix.GeneralLinearGroup.det : GL (Fin 2) F16 →* F16ˣ).ker =
        (Matrix.SpecialLinearGroup.toGL : T →* GL (Fin 2) F16).range := by
      ext x
      constructor
      · intro hx
        have h2 : Matrix.GeneralLinearGroup.det x = 1 := hx
        have h3 : Matrix.det (x : Matrix (Fin 2) (Fin 2) F16) = 1 := congrArg Units.val h2
        exact ⟨⟨(x : Matrix (Fin 2) (Fin 2) F16), h3⟩, Units.ext rfl⟩
      · rintro ⟨y, rfl⟩
        exact Matrix.SpecialLinearGroup.coeToGL_det y
    rw [h1]
    exact (Nat.card_congr (MonoidHom.ofInjective
      (Matrix.SpecialLinearGroup.toGL_injective (n := Fin 2) (R := F16))).toEquiv).symm
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Matrix.GeneralLinearGroup.det : GL (Fin 2) F16 →* F16ˣ).ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv, hU, hker,
    hGL] at h1
  omega

theorem sq_eq (M : Matrix (Fin 2) (Fin 2) F16) (h : M.det = 1) :
    M * M = (M 0 0 + M 1 1) • M + 1 := by
  rw [Matrix.det_fin_two] at h
  have h1 : M 0 1 * M 1 0 = M 0 0 * M 1 1 + 1 := by
    have h2 : M 0 0 * M 1 1 = 1 + M 0 1 * M 1 0 := by rw [← h]; ring
    rw [h2, add_right_comm, F16.add_self, zero_add]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [h1]; ring
  · ring
  · ring
  · rw [mul_comm (M 1 0), h1]; ring

theorem sq_lin (M : Matrix (Fin 2) (Fin 2) F16) (h : M.det = 1) (a b : F16) :
    (a • M + b • (1 : Matrix (Fin 2) (Fin 2) F16)) * (a • M + b • (1 : Matrix (Fin 2) (Fin 2) F16))
      = (a * a * (M 0 0 + M 1 1)) • M + (a * a + b * b) • (1 : Matrix (Fin 2) (Fin 2) F16) := by
  have h1 : (a • M + b • (1 : Matrix (Fin 2) (Fin 2) F16)) *
      (a • M + b • (1 : Matrix (Fin 2) (Fin 2) F16)) =
      (a * a) • (M * M) + ((a * b) • M + (a * b) • M) +
        (b * b) • (1 : Matrix (Fin 2) (Fin 2) F16) := by
    rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, one_mul, mul_one, one_mul, mul_comm b a]
    abel
  rw [h1, ← add_smul, F16.add_self, zero_smul, add_zero, sq_eq M h, smul_add, smul_smul, add_smul]
  abel

theorem tr_end : ∀ i : Fin 16, (⟨i⟩ : F16) = 0 ∨ ((⟨i⟩ : F16) ^ 15 = 1 ∧
    ((⟨i⟩ : F16) ^ 14 + ⟨i⟩ ^ 12 + ⟨i⟩ ^ 8 + 1 = 0 ∨
      (⟨i⟩ : F16) ^ 14 + ⟨i⟩ ^ 12 + ⟨i⟩ ^ 8 + 1 = ⟨i⟩)) := by decide +kernel

theorem pow16 (M : Matrix (Fin 2) (Fin 2) F16) (h : M.det = 1) (t : F16)
    (ht : t = M 0 0 + M 1 1) :
    M ^ 16 = (t ^ 15) • M + (t ^ 14 + t ^ 12 + t ^ 8 + 1) • (1 : Matrix (Fin 2) (Fin 2) F16) := by
  have h2 : M ^ 2 = t • M + (1 : F16) • (1 : Matrix (Fin 2) (Fin 2) F16) := by
    rw [pow_two, sq_eq M h, ← ht, one_smul]
  have e4 : t * t * t = t ^ 3 := by ring
  have f4 : t * t + 1 * 1 = t ^ 2 + 1 := by ring
  have h4 : M ^ 4 = (t ^ 3) • M + (t ^ 2 + 1) • (1 : Matrix (Fin 2) (Fin 2) F16) := by
    have h' : M ^ 4 = M ^ 2 * M ^ 2 := by rw [← pow_add]
    rw [h', h2, sq_lin M h, ← ht, e4, f4]
  have e8 : t ^ 3 * t ^ 3 * t = t ^ 7 := by ring
  have f8 : t ^ 3 * t ^ 3 + (t ^ 2 + 1) * (t ^ 2 + 1) = t ^ 6 + t ^ 4 + 1 := by
    have h3 : t ^ 3 * t ^ 3 + (t ^ 2 + 1) * (t ^ 2 + 1) =
      t ^ 6 + t ^ 4 + 1 + (t ^ 2 + t ^ 2) := by ring
    rw [h3, F16.add_self, add_zero]
  have h8 : M ^ 8 = (t ^ 7) • M + (t ^ 6 + t ^ 4 + 1) • (1 : Matrix (Fin 2) (Fin 2) F16) := by
    have h' : M ^ 8 = M ^ 4 * M ^ 4 := by rw [← pow_add]
    rw [h', h4, sq_lin M h, ← ht, e8, f8]
  have e16 : t ^ 7 * t ^ 7 * t = t ^ 15 := by ring
  have f16 : t ^ 7 * t ^ 7 + (t ^ 6 + t ^ 4 + 1) * (t ^ 6 + t ^ 4 + 1) =
      t ^ 14 + t ^ 12 + t ^ 8 + 1 := by
    have h3 : t ^ 7 * t ^ 7 + (t ^ 6 + t ^ 4 + 1) * (t ^ 6 + t ^ 4 + 1) =
      t ^ 14 + t ^ 12 + t ^ 8 + 1 +
        ((t ^ 10 + t ^ 6 + t ^ 4) + (t ^ 10 + t ^ 6 + t ^ 4)) := by ring
    rw [h3, F16.add_self, add_zero]
  have h' : M ^ 16 = M ^ 8 * M ^ 8 := by rw [← pow_add]
  rw [h', h8, sq_lin M h, ← ht, e16, f16]

theorem T_pow (g : T) : g ^ 30 = 1 ∨ g ^ 17 = 1 := by
  obtain ⟨t, ht⟩ : ∃ t : F16, t = g.1 0 0 + g.1 1 1 := ⟨_, rfl⟩
  have h16 := pow16 g.1 g.2 t ht
  have hsq : g.1 * g.1 = t • g.1 + 1 := by rw [sq_eq g.1 g.2, ← ht]
  have hc : ∀ n : ℕ, (g ^ n).1 = g.1 ^ n := fun n => Matrix.SpecialLinearGroup.coe_pow g n
  have hend : t = 0 ∨ (t ^ 15 = 1 ∧ (t ^ 14 + t ^ 12 + t ^ 8 + 1 = 0 ∨
      t ^ 14 + t ^ 12 + t ^ 8 + 1 = t)) := tr_end t.v
  rcases hend with h0 | ⟨h15, hb | hb⟩
  · left
    have h2 : g ^ 2 = 1 := by
      apply Subtype.ext
      rw [hc 2, pow_two, hsq, h0, zero_smul, zero_add]
      rfl
    have h3 : g ^ 30 = (g ^ 2) ^ 15 := by rw [← pow_mul]
    rw [h3, h2, one_pow]
  · left
    have h2 : g ^ 16 = g := by
      apply Subtype.ext
      rw [hc 16, h16, h15, hb, one_smul, zero_smul, add_zero]
    have h3 : g ^ 15 = 1 := by
      have h4 : g ^ 15 * g = 1 * g := by rw [← pow_succ, h2, one_mul]
      exact mul_right_cancel h4
    have h5 : g ^ 30 = (g ^ 15) ^ 2 := by rw [← pow_mul]
    rw [h5, h3, one_pow]
  · right
    apply Subtype.ext
    rw [hc 17, pow_succ, h16, h15, hb, one_smul, add_mul, hsq, smul_mul_assoc, one_mul]
    have h6 : t • g.1 + 1 + t • g.1 = 1 + (t • g.1 + t • g.1) := by abel
    rw [h6, ← add_smul, F16.add_self, zero_smul, add_zero]
    rfl

theorem span16 : ∀ i : Fin 16, ∃ a b c d : Bool, (⟨i⟩ : F16) =
    (if a then 1 else 0) + (if b then (th ^ 2) else 0) + (if c then (th ^ 2) ^ 2 else 0) +
      (if d then (th ^ 3) ^ 2 else 0) := by
  decide +kernel

theorem T_gen (K : Subgroup T) (h1 : tw ∈ K) (h2 : uu 1 ∈ K) (h3 : ∀ h, dd th h ∈ K) :
    K = ⊤ := by
  have hz : uu 0 ∈ K := by
    have h := uu_add 0 0
    rw [add_zero] at h
    rw [left_eq_mul.1 h]
    exact K.one_mem
  have hstep : ∀ a : F16, uu a ∈ K → uu (th ^ 2 * a) ∈ K := by
    intro a ha
    rw [← dd_uu th a th_ne]
    exact K.mul_mem (K.mul_mem (h3 th_ne) ha) (K.inv_mem (h3 th_ne))
  have hadd : ∀ a b : F16, uu a ∈ K → uu b ∈ K → uu (a + b) ∈ K := by
    intro a b ha hb
    rw [uu_add]
    exact K.mul_mem ha hb
  have e1 : uu (th ^ 2) ∈ K := by
    have h := hstep 1 h2
    rwa [mul_one] at h
  have e2 : uu ((th ^ 2) ^ 2) ∈ K := by
    have h := hstep _ e1
    rwa [← pow_two] at h
  have e3 : uu ((th ^ 3) ^ 2) ∈ K := by
    have h := hstep _ e2
    have h4 : th ^ 2 * (th ^ 2) ^ 2 = (th ^ 3) ^ 2 := by ring
    rwa [h4] at h
  have hif : ∀ (b : Bool) (x : F16), uu x ∈ K → uu (if b then x else 0) ∈ K := by
    intro b x hx
    cases b
    · exact hz
    · exact hx
  have hall : ∀ a : F16, uu a ∈ K := by
    intro a
    obtain ⟨p, q, r, s, h⟩ := span16 a.v
    have h' : a = (if p then 1 else 0) + (if q then (th ^ 2) else 0) +
      (if r then (th ^ 2) ^ 2 else 0) + (if s then (th ^ 3) ^ 2 else 0) := h
    rw [h']
    exact hadd _ _ (hadd _ _ (hadd _ _ (hif p _ h2) (hif q _ e1)) (hif r _ e2)) (hif s _ e3)
  rw [eq_top_iff]
  intro A _
  refine SL2.transvection_induction (fun X => X ∈ K) ?_ (fun _ _ => K.mul_mem) A
  intro i j hij c
  have hc : ∀ X : T, X.1 = (1 : Matrix (Fin 2) (Fin 2) F16) + Matrix.single i j c → X ∈ K := by
    intro X hX
    have h01 : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
      have h6 : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
      exact h6 i j hij
    rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h5 : X = uu c := by
        apply Subtype.ext
        rw [hX]
        show _ = !![1, c; 0, 1]
        ext a b
        fin_cases a <;> fin_cases b <;> simp [Matrix.single_apply]
      rw [h5]; exact hall c
    · have h5 : X = tw * uu c * tw := by
        apply Subtype.ext
        rw [hX, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
        show _ = !![0, 1; 1, 0] * !![1, c; 0, 1] * !![0, 1; 1, 0]
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [Matrix.single_apply, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h5]; exact K.mul_mem (K.mul_mem h1 (hall c)) h1
  exact hc _ rfl

end OMA.TSolvCE

namespace OMA.TSolvCE
open OMA.S_arxiv_2511_16403_c2
open scoped commutatorElement

theorem a3_ar (k c : ℕ) (h : k * 4080 = 25 * c) : k * 816 = 5 * c := by
  have h2 : 5 * (k * 816) = 5 * (5 * c) := by
    calc 5 * (k * 816) = k * 4080 := by ring
      _ = 25 * c := h
      _ = 5 * (5 * c) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) h2

open scoped IsMulCommutative in
/-- Transfer into the preimage of a cyclic subgroup: a central kernel of a perfect group is killed
by the index of any cyclic subgroup of the quotient. -/
theorem a3_pow {E Q : Type} [Group E] [Finite E] [Group Q] (hperf : commutator E = ⊤)
    (π : E →* Q) (hπ : Function.Surjective π) (hk : π.ker ≤ Subgroup.center E) (t : Q) (z : E)
    (hz : z ∈ π.ker) : z ^ (Subgroup.zpowers t).index = 1 := by
  have h5 : ((Subgroup.zpowers t).comap π).index = (Subgroup.zpowers t).index :=
    Subgroup.index_comap_of_surjective _ hπ
  rw [← h5]
  generalize hH : (Subgroup.zpowers t).comap π = H
  have hmem : ∀ h : H, π (h : E) ∈ Subgroup.zpowers t := by
    intro h
    exact (SetLike.ext_iff.1 hH (h : E)).2 h.2
  have hcomm : ∀ x y : H, x * y = y * x := by
    intro x y
    let f : H →* Subgroup.zpowers t := (π.comp H.subtype).codRestrict (Subgroup.zpowers t) hmem
    refine commutative_of_cyclic_center_quotient f ?_ x y
    intro w hw
    rw [Subgroup.mem_center_iff]
    intro g
    have h1 : π (w : E) = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hw)
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp (hk (MonoidHom.mem_ker.mpr h1)) (g : E)
  haveI : IsMulCommutative H := ⟨⟨hcomm⟩⟩
  have hcen := Subgroup.mem_center_iff.mp (hk hz)
  have key : ∀ (k : ℕ) (g₀ : E), g₀⁻¹ * z ^ k * g₀ ∈ H → g₀⁻¹ * z ^ k * g₀ = z ^ k := by
    intro k g₀ _
    have h1 : Commute g₀ (z ^ k) := (show Commute g₀ z from hcen g₀).pow_right k
    rw [mul_assoc, ← h1.eq, inv_mul_cancel_left]
  have h2 := MonoidHom.transfer_eq_pow (MonoidHom.id H) z key
  have h3 : MonoidHom.transfer (MonoidHom.id H) z = 1 := by
    have h4 : commutator E ≤ (MonoidHom.transfer (MonoidHom.id H)).ker :=
      Abelianization.commutator_subset_ker _
    have h6 : z ∈ commutator E := by rw [hperf]; exact Subgroup.mem_top z
    exact MonoidHom.mem_ker.mp (h4 h6)
  rw [h3] at h2
  exact (congrArg Subtype.val h2).symm

theorem E_card {E : Type} [Group E] [Finite E] (hperf : commutator E = ⊤) (π : E →* T)
    (hπ : Function.Surjective π) (hk : π.ker ≤ Subgroup.center E) :
    ¬ 13 ∣ Nat.card E ∧ 5 ∣ Nat.card E ∧ ¬ 25 ∣ Nat.card E := by
  haveI : Finite T := Nat.finite_of_card_ne_zero (by rw [T_card]; norm_num)
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨t, ht⟩ : ∃ t : T, orderOf t = 5 :=
    exists_prime_orderOf_dvd_card' 5 (by rw [T_card]; norm_num)
  have hidx : (Subgroup.zpowers t).index = 816 := by
    have h := Subgroup.card_mul_index (Subgroup.zpowers t)
    rw [Nat.card_zpowers, ht, T_card] at h
    omega
  have hno : ∀ p : ℕ, p.Prime → ¬ p ∣ 816 → ¬ p ∣ Nat.card π.ker := by
    intro p hp h8 hd
    haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hd
    apply h8
    rw [← hz]
    apply orderOf_dvd_of_pow_eq_one
    apply Subtype.ext
    have h := a3_pow hperf π hπ hk t (z : E) z.2
    rw [hidx] at h
    exact h
  have hi : π.ker.index = 4080 := by
    rw [Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ).toEquiv, T_card]
  have hE : Nat.card π.ker * 4080 = Nat.card E := by
    rw [← hi]
    exact Subgroup.card_mul_index π.ker
  have h13 := hno 13 (by norm_num) (by norm_num)
  have h5 := hno 5 (by norm_num) (by norm_num)
  rw [← hE]
  generalize Nat.card π.ker = k at h13 h5 ⊢
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h with h | h
    · exact h13 h
    · norm_num at h
  · exact Dvd.dvd.mul_left (by norm_num) k
  · intro h
    obtain ⟨c, hc⟩ := h
    have h1 : 5 ∣ k * 816 := ⟨c, a3_ar k c hc⟩
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h1 with h | h
    · exact h5 h
    · norm_num at h

theorem a3_sqrt : ∀ k : F16, ∃ m : F16, m * m = k := by decide +kernel
theorem a3_inv : ∀ r : F16, r ≠ 0 → r + 1 ≠ 0 → (r * r + r)⁻¹ = r⁻¹ + (r + 1)⁻¹ := by
  decide +kernel
theorem a3_ne : ∀ r : F16, r ≠ 0 → r + 1 ≠ 0 → r * r + r ≠ 0 := by decide +kernel
theorem a3_th : ∃ r : F16, r * r + r = th := by decide +kernel
theorem a3_split : ∀ x : F16, ∃ r : F16, x = r * r + r ∨ x = (r * r + r) + th⁻¹ := by
  decide +kernel

/-- Modulo the centre a commutator depends only on the images. -/
theorem a3_left {E Q : Type} [Group E] [Group Q] (π : E →* Q)
    (hk : π.ker ≤ Subgroup.center E) (x x' y : E) (h : π x = π x') : ⁅x, y⁆ = ⁅x', y⁆ := by
  obtain ⟨z, rfl⟩ : ∃ z, x = x' * z := ⟨x'⁻¹ * x, by group⟩
  have hz : π z = 1 := by
    rw [map_mul] at h
    exact mul_eq_left.mp h
  have hzy : y * z = z * y := Subgroup.mem_center_iff.mp (hk (MonoidHom.mem_ker.mpr hz)) y
  have h1 : z * y * z⁻¹ = y := by rw [← hzy, mul_inv_cancel_right]
  rw [commutatorElement_def, commutatorElement_def]
  calc x' * z * y * (x' * z)⁻¹ * y⁻¹ = x' * (z * y * z⁻¹) * x'⁻¹ * y⁻¹ := by group
    _ = x' * y * x'⁻¹ * y⁻¹ := by rw [h1]

theorem a3_both {E Q : Type} [Group E] [Group Q] (π : E →* Q)
    (hk : π.ker ≤ Subgroup.center E) (x x' y y' : E) (h : π x = π x') (h' : π y = π y') :
    ⁅x, y⁆ = ⁅x', y'⁆ := by
  rw [a3_left π hk x x' y h, ← commutatorElement_inv y x', ← commutatorElement_inv y' x',
    a3_left π hk y y' x' h']

theorem N_comm {E : Type} [Group E] [Finite E] (π : E →* T) (hπ : Function.Surjective π)
    (hk : π.ker ≤ Subgroup.center E) (x y : E) (a b : F16) (hx : π x = uu a) (hy : π y = uu b) :
    x * y = y * x := by
  choose s hs using hπ
  obtain ⟨c, hcdef⟩ : ∃ c : F16 → F16 → E, ∀ a b, c a b = ⁅s (uu a), s (uu b)⁆ :=
    ⟨_, fun _ _ => rfl⟩
  have hc : ∀ (x y : E) (a b : F16), π x = uu a → π y = uu b → ⁅x, y⁆ = c a b := by
    intro x y a b hx hy
    rw [hcdef]
    exact a3_both π hk _ _ _ _ (hx.trans (hs _).symm) (hy.trans (hs _).symm)
  have hcen : ∀ (a b : F16) (g : E), g * c a b = c a b * g := by
    intro a b
    have h1 : π (c a b) = 1 := by
      rw [hcdef, map_commutatorElement, hs, hs, commutatorElement_eq_one_iff_mul_comm,
        ← uu_add, ← uu_add, add_comm]
    exact Subgroup.mem_center_iff.mp (hk (MonoidHom.mem_ker.mpr h1))
  have hself : ∀ a, c a a = 1 := fun a => by rw [hcdef, commutatorElement_self]
  have hsymm : ∀ a b, (c a b)⁻¹ = c b a := fun a b => by
    rw [hcdef, hcdef, commutatorElement_inv]
  have hadd : ∀ a a' b, c (a + a') b = c a b * c a' b := by
    intro a a' b
    rw [← hc (s (uu a) * s (uu a')) (s (uu b)) (a + a') b (by rw [map_mul, hs, hs, uu_add])
      (hs _)]
    have h1 : ⁅s (uu a) * s (uu a'), s (uu b)⁆ =
        s (uu a) * ⁅s (uu a'), s (uu b)⁆ * (s (uu a))⁻¹ * ⁅s (uu a), s (uu b)⁆ := by
      simp only [commutatorElement_def]
      group
    rw [h1, ← hcdef, ← hcdef, hcen a' b (s (uu a)), mul_inv_cancel_right, hcen a' b (c a b)]
  have haddr : ∀ a b b', c a (b + b') = c a b' * c a b := by
    intro a b b'
    rw [← hsymm (b + b') a, hadd, mul_inv_rev, hsymm, hsymm]
  have hzero : ∀ a, c a 0 = 1 := by
    intro a
    have h := haddr a 0 0
    rw [add_zero] at h
    exact mul_left_cancel (a := c a 0) (by rw [mul_one]; exact h.symm)
  have hscale : ∀ k a b : F16, k ≠ 0 → c (k * a) (k * b) = c a b := by
    intro k a b hk0
    obtain ⟨m, rfl⟩ := a3_sqrt k
    have hm : m ≠ 0 := fun h => hk0 (by rw [h, mul_zero])
    have e : ∀ u : F16, π (s (dd m hm) * s (uu u) * (s (dd m hm))⁻¹) = uu (m * m * u) := by
      intro u
      rw [map_mul, map_mul, map_inv, hs, hs, dd_uu, pow_two]
    rw [← hc _ _ _ _ (e a) (e b)]
    have h1 : ⁅s (dd m hm) * s (uu a) * (s (dd m hm))⁻¹, s (dd m hm) * s (uu b) * (s (dd m hm))⁻¹⁆ =
        s (dd m hm) * ⁅s (uu a), s (uu b)⁆ * (s (dd m hm))⁻¹ := by
      simp only [commutatorElement_def]
      group
    rw [h1, ← hcdef, hcen a b, mul_inv_cancel_right]
  have hsq : ∀ r, (c 1 r)⁻¹ = c 1 r := by
    intro r
    have h := haddr 1 r r
    rw [F16.add_self, hzero] at h
    exact inv_eq_of_mul_eq_one_left h.symm
  have hinv : ∀ r : F16, r ≠ 0 → c 1 r⁻¹ = c 1 r := by
    intro r hr
    have h := hscale r 1 r⁻¹ hr
    rw [mul_one, mul_inv_cancel₀ hr, ← hsymm 1 r, hsq] at h
    exact h.symm
  have hq : ∀ r : F16, c 1 (r * r + r) = 1 := by
    intro r
    by_cases h0 : r = 0
    · rw [h0, mul_zero, add_zero, hzero]
    by_cases h1 : r + 1 = 0
    · have h2 : r * r + r = 0 := by
        have h3 : r * r + r = r * (r + 1) := by ring
        rw [h3, h1, mul_zero]
      rw [h2, hzero]
    · rw [← hinv _ (a3_ne r h0 h1), a3_inv r h0 h1, haddr, hinv _ h1, hinv _ h0, haddr, hself,
        one_mul]
      have h := haddr 1 r r
      rw [F16.add_self, hzero] at h
      exact h.symm
  have hth : c 1 th⁻¹ = 1 := by
    obtain ⟨r, hr⟩ := a3_th
    rw [hinv _ th_ne, ← hr, hq]
  have hone : ∀ u, c 1 u = 1 := by
    intro u
    obtain ⟨r, h | h⟩ := a3_split u
    · rw [h, hq]
    · rw [h, haddr, hq, hth, one_mul]
  have hall : c a b = 1 := by
    by_cases ha : a = 0
    · rw [ha, ← hsymm b 0, hzero, inv_one]
    · have h := hscale a 1 (a⁻¹ * b) ha
      rw [mul_one, mul_inv_cancel_left₀ ha, hone] at h
      exact h
  exact commutatorElement_eq_one_iff_mul_comm.mp ((hc x y a b hx hy).trans hall)

end OMA.TSolvCE

namespace OMA.TSolvCE

/-- Frattini argument: an element of order 13 that normalises a Sylow 5-subgroup of order 5
centralises it. -/
theorem frattini65 {X : Type} [Group X] [Finite X] (E : Subgroup X) (hE : E.Normal)
    (h13 : 13 ∣ Nat.card X) (hE13 : ¬ 13 ∣ Nat.card E) (h5 : 5 ∣ Nat.card E)
    (h25 : ¬ 25 ∣ Nat.card E) : ∃ x : X, orderOf x = 65 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  haveI := hE
  have hP0 : Nonempty (Sylow 5 E) := inferInstance
  obtain ⟨P⟩ := hP0
  set Q : Subgroup X := (P : Subgroup E).map E.subtype with hQ
  have hcP : Nat.card (P : Subgroup E) = 5 := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp P.isPGroup'
    have h1 : 5 ^ 1 ∣ Nat.card (P : Subgroup E) :=
      P.pow_dvd_card_of_pow_dvd_card (by rw [pow_one]; exact h5)
    have h2 : Nat.card (P : Subgroup E) ∣ Nat.card E := Subgroup.card_subgroup_dvd_card _
    have h3 : n < 2 := by
      by_contra h
      apply h25
      have h4 : 5 ^ 2 ∣ 5 ^ n := pow_dvd_pow 5 (by omega)
      have h6 : 5 ^ 2 ∣ Nat.card E := h4.trans (by rw [← hn]; exact h2)
      norm_num at h6
      exact h6
    have h4 : n ≠ 0 := by
      intro h
      have h7 : Nat.card (P : Subgroup E) = 5 ^ n := hn
      rw [h7, h] at h1
      norm_num at h1
    have h5' : n = 1 := by omega
    have h7 : Nat.card (P : Subgroup E) = 5 ^ n := hn
    rw [h7, h5', pow_one]
  have hcQ : Nat.card Q = 5 := by
    rw [hQ, Subgroup.card_map_of_injective E.subtype_injective, hcP]
  have hsup : Subgroup.normalizer (Q : Set X) ⊔ E = ⊤ := P.normalizer_sup_eq_top
  set L : Subgroup X := Subgroup.normalizer (Q : Set X) with hL
  have hsurj : Function.Surjective ((QuotientGroup.mk' E).comp L.subtype) := by
    intro z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective E z
    have hx : x ∈ L ⊔ E := by rw [hsup]; trivial
    obtain ⟨y, hy, t, ht, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hx
    refine ⟨⟨y, hy⟩, ?_⟩
    show QuotientGroup.mk' E y = QuotientGroup.mk' E (y * t)
    have h1 : QuotientGroup.mk' E t = 1 := (QuotientGroup.eq_one_iff t).2 ht
    rw [map_mul, h1, mul_one]
  have hL13 : 13 ∣ Nat.card L := by
    have h1 : Nat.card (X ⧸ E) ∣ Nat.card L := Subgroup.card_dvd_of_surjective _ hsurj
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup E
    rw [h2] at h13
    exact (((by norm_num : Nat.Prime 13).dvd_mul.1 h13).resolve_right hE13).trans h1
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := L) 13 hL13
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := Q) 5 (by rw [hcQ])
  have hgX : orderOf (g : X) = 5 := by rw [Subgroup.orderOf_coe, hg]
  have hyX : orderOf (y : X) = 13 := by rw [Subgroup.orderOf_coe, hy]
  have hgen : ∀ q ∈ Q, ∃ k : ℕ, (g : X) ^ k = q := by
    intro q hq
    have h1 : Subgroup.zpowers g = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, hg, hcQ]
    have h2 : (⟨q, hq⟩ : Q) ∈ Subgroup.zpowers g := by rw [h1]; trivial
    have h3 : (⟨q, hq⟩ : Q) ∈ Submonoid.powers g := mem_powers_iff_mem_zpowers.2 h2
    obtain ⟨k, hk⟩ := h3
    refine ⟨k, ?_⟩
    have h4 := congrArg (Subtype.val) hk
    simpa using h4
  have hconj : (y : X) * (g : X) * (y : X)⁻¹ ∈ Q :=
    (Subgroup.mem_normalizer_iff.1 y.2 (g : X)).1 g.2
  obtain ⟨k, hk⟩ := hgen _ hconj
  have hiter : ∀ m : ℕ, (y : X) ^ m * (g : X) * ((y : X) ^ m)⁻¹ = (g : X) ^ (k ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : (y : X) ^ (m + 1) * (g : X) * ((y : X) ^ (m + 1))⁻¹ =
          (y : X) * ((y : X) ^ m * (g : X) * ((y : X) ^ m)⁻¹) * (y : X)⁻¹ := by
        rw [pow_succ']; group
      rw [h1, ih, ← conj_pow, ← hk, ← pow_mul, pow_succ']
  have h13' := hiter 13
  have hy1 : (y : X) ^ 13 = 1 := by rw [← hyX]; exact pow_orderOf_eq_one _
  rw [hy1, one_mul, inv_one, mul_one] at h13'
  have hmod : k ^ 13 % 5 = 1 := by
    have h1 : (g : X) ^ 1 = (g : X) ^ (k ^ 13) := by rw [pow_one]; exact h13'
    have h2 := pow_inj_mod.1 h1
    rw [hgX] at h2
    omega
  have hk1 : k % 5 = 1 := by
    have h1 : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
    rw [Nat.pow_mod] at hmod
    rcases h1 with h | h | h | h | h <;> rw [h] at hmod <;> first | exact h | (norm_num at hmod)
  have hcomm : Commute (y : X) (g : X) := by
    have h1 : (g : X) ^ k = (g : X) := by
      have h2 := pow_mod_orderOf (g : X) k
      rw [hgX, hk1, pow_one] at h2
      exact h2.symm
    rw [h1] at hk
    have h3 : (y : X) * (g : X) = (g : X) * (y : X) := mul_inv_eq_iff_eq_mul.1 hk.symm
    exact h3
  refine ⟨(y : X) * (g : X), ?_⟩
  rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hyX, hgX]; norm_num), hyX, hgX]

end OMA.TSolvCE

namespace OMA.TSolvAnn
open scoped commutatorElement

open Finset

/-- n f n⁻¹ f⁻¹ -/
def cm {E : Type*} [Group E] (f n : E) : E := n * f * n⁻¹ * f⁻¹

section ann
variable {E : Type*} [Group E]

theorem cm_mem (N : Subgroup E) (f : E) (hn : ∀ x ∈ N, f * x * f⁻¹ ∈ N) {n : E} (h : n ∈ N) :
    cm f n ∈ N := by
  have h1 : cm f n = n * (f * n⁻¹ * f⁻¹) := by unfold cm; group
  rw [h1]
  exact N.mul_mem h (hn _ (N.inv_mem h))

theorem cm_mul (N : Subgroup E) (hab : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x) (f : E)
    (hn : ∀ x ∈ N, f * x * f⁻¹ ∈ N) {v w : E} (hv : v ∈ N) (hw : w ∈ N) :
    cm f (v * w) = cm f v * cm f w := by
  have h1 : cm f (v * w) = v * (cm f w * (f * v⁻¹ * f⁻¹)) := by unfold cm; group
  have h2 : cm f v * cm f w = v * ((f * v⁻¹ * f⁻¹) * cm f w) := by unfold cm; group
  rw [h1, h2, hab _ (cm_mem N f hn hw) _ (hn _ (N.inv_mem hv))]

theorem pow_norm (N : Subgroup E) (f : E) (hn : ∀ x ∈ N, f * x * f⁻¹ ∈ N) (k : ℕ) :
    ∀ x ∈ N, f ^ k * x * (f ^ k)⁻¹ ∈ N := by
  induction k with
  | zero => intro x hx; simpa using hx
  | succ k ih =>
    intro x hx
    have h1 : f ^ (k + 1) * x * (f ^ (k + 1))⁻¹ = f * (f ^ k * x * (f ^ k)⁻¹) * f⁻¹ := by
      rw [pow_succ' f k]; group
    rw [h1]
    exact hn _ (ih x hx)

theorem cm_pow (N : Subgroup E) (hab : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x) (f : E)
    (hn : ∀ x ∈ N, f * x * f⁻¹ ∈ N) (k : ℕ) :
    ∀ n ∈ N, ∃ w ∈ N, cm (f ^ k) n = cm f w := by
  induction k with
  | zero => intro n _; exact ⟨1, N.one_mem, by simp [cm]⟩
  | succ k ih =>
    intro n h
    obtain ⟨w, hw, hwe⟩ := ih n h
    have hm := pow_norm N f hn k n h
    refine ⟨w * (f ^ k * n * (f ^ k)⁻¹), N.mul_mem hw hm, ?_⟩
    rw [cm_mul N hab f hn hw hm, ← hwe]
    unfold cm
    rw [pow_succ f k]
    group

theorem absorb {R : Type*} [Ring R] (ρ : E →* R) (N : Subgroup E) [Fintype N]
    (hab : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x) (f : E) (hn : ∀ x ∈ N, f * x * f⁻¹ ∈ N)
    {w : E} (hw : w ∈ N) :
    ρ (cm f w) * ∑ m : N, ρ (cm f (m : E)) = ∑ m : N, ρ (cm f (m : E)) := by
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (⟨w, hw⟩ : N)) _ _ ?_
  intro m
  have h1 : (((Equiv.mulLeft (⟨w, hw⟩ : N)) m : N) : E) = w * (m : E) := rfl
  rw [h1, cm_mul N hab f hn hw m.2, map_mul]

theorem ann {R : Type*} [Ring R] (h13 : (13 : R) = 0) (ρ : E →* R) (e : E) (he : e ^ 5 = 1)
    (h0 : ∑ j ∈ Finset.range 5, ρ (e ^ j) = 0) (N : Subgroup E) [Finite N]
    (hcard : ¬ 13 ∣ Nat.card N) (hab : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x)
    (hn : ∀ x ∈ N, e * x * e⁻¹ ∈ N) {n : E} (hnN : n ∈ N) : ρ (cm e n) = 1 := by
  classical
  haveI : Fintype N := Fintype.ofFinite N
  have hT : ∀ j ∈ Finset.range 5, j ≠ 0 →
      ρ (cm e n) * ∑ m : N, ρ (cm (e ^ j) (m : E)) = ∑ m : N, ρ (cm (e ^ j) (m : E)) := by
    intro j hj hj0
    have hk : ∃ k : ℕ, (e ^ j) ^ k = e := by
      have h6 : ∀ a b : ℕ, a = 5 * b + 1 → e ^ a = e := by
        intro a b hab'
        rw [hab', pow_succ, pow_mul, he, one_pow, one_mul]
      have hj5 : j < 5 := Finset.mem_range.1 hj
      interval_cases j
      · exact absurd rfl hj0
      · exact ⟨1, by simp⟩
      · exact ⟨3, by rw [← pow_mul]; exact h6 _ 1 (by norm_num)⟩
      · exact ⟨2, by rw [← pow_mul]; exact h6 _ 1 (by norm_num)⟩
      · exact ⟨4, by rw [← pow_mul]; exact h6 _ 3 (by norm_num)⟩
    obtain ⟨k, hk⟩ := hk
    have hnj := pow_norm N e hn j
    obtain ⟨w, hw, hwe⟩ := cm_pow N hab (e ^ j) hnj k n hnN
    rw [hk] at hwe
    rw [hwe]
    exact absorb ρ N hab (e ^ j) hnj hw
  -- the averaged relation
  have hS : (Fintype.card N : R) +
      ∑ j ∈ (Finset.range 5).erase 0, (∑ m : N, ρ (cm (e ^ j) (m : E))) * ρ (e ^ j) = 0 := by
    have h1 : ∑ j ∈ Finset.range 5, (∑ m : N, ρ (cm (e ^ j) (m : E))) * ρ (e ^ j) = 0 := by
      have h2 : ∀ j ∈ Finset.range 5, (∑ m : N, ρ (cm (e ^ j) (m : E))) * ρ (e ^ j) =
          ∑ m : N, ρ (m : E) * ρ (e ^ j) * ρ ((m : E)⁻¹) := by
        intro j _
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro m _
        rw [← map_mul, ← map_mul, ← map_mul]
        congr 1
        unfold cm
        rw [inv_mul_cancel_right]
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
      refine Finset.sum_eq_zero ?_
      intro m _
      rw [← Finset.sum_mul, ← Finset.mul_sum, h0, mul_zero, zero_mul]
    rw [← Finset.add_sum_erase (Finset.range 5) _ (Finset.mem_range.2 (by norm_num : 0 < 5))] at h1
    have h3 : (∑ m : N, ρ (cm (e ^ 0) (m : E))) * ρ (e ^ 0) = (Fintype.card N : R) := by
      have h4 : ∀ m : N, ρ (cm (e ^ 0) (m : E)) = 1 := by
        intro m
        have h5 : cm (e ^ 0) (m : E) = 1 := by simp [cm]
        rw [h5, map_one]
      rw [Finset.sum_congr rfl (fun m _ => h4 m), pow_zero, map_one, mul_one]
      simp
    rw [h3] at h1
    exact h1
  have hS2 : ρ (cm e n) * (Fintype.card N : R) +
      ∑ j ∈ (Finset.range 5).erase 0, (∑ m : N, ρ (cm (e ^ j) (m : E))) * ρ (e ^ j) = 0 := by
    have h1 := congrArg (fun z => ρ (cm e n) * z) hS
    simp only [mul_add, mul_zero, Finset.mul_sum (s := (Finset.range 5).erase 0)] at h1
    rw [← h1]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [← mul_assoc, hT j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)]
  have hd : (ρ (cm e n) - 1) * (Fintype.card N : R) = 0 := by
    rw [sub_mul, one_mul]
    rw [sub_eq_zero]
    exact add_right_cancel (hS2.trans hS.symm)
  have hco : IsCoprime ((Nat.card N : ℕ) : ℤ) ((13 : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.2
      (((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 13)).2 hcard).symm)
  obtain ⟨a, b, hb⟩ := hco
  have hb' : (Fintype.card N : R) * (a : R) = 1 := by
    have h1 := congrArg (fun z : ℤ => (z : R)) hb
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] at h1
    have h2 : ((13 : ℕ) : R) = 0 := by exact_mod_cast h13
    rw [h2, mul_zero, add_zero, Nat.card_eq_fintype_card] at h1
    rw [← h1]
    exact Nat.cast_comm _ _
  have hz : ρ (cm e n) - 1 = 0 := by
    calc ρ (cm e n) - 1 = (ρ (cm e n) - 1) * ((Fintype.card N : R) * (a : R)) := by
          rw [hb', mul_one]
      _ = 0 := by rw [← mul_assoc, hd, zero_mul]
  exact sub_eq_zero.1 hz

/-- A normal subgroup of a perfect central extension of a simple group, not inside the kernel, is
everything. -/
theorem normal_eq_top {S : Type*} [Group S] (hperf : commutator E = ⊤) (hs : IsSimpleGroup S)
    (π : E →* S) (hπ : Function.Surjective π) (hk : π.ker ≤ Subgroup.center E)
    (C : Subgroup E) [hC : C.Normal] {g : E} (hg : g ∈ C) (hgz : π g ≠ 1) : C = ⊤ := by
  have hM : (C.map π).Normal := hC.map π hπ
  have htop : C.map π = ⊤ := by
    rcases hs.eq_bot_or_eq_top_of_normal _ hM with h | h
    · exfalso
      have h1 : π g ∈ C.map π := Subgroup.mem_map_of_mem _ hg
      rw [h, Subgroup.mem_bot] at h1
      exact hgz h1
    · exact h
  have hdec : ∀ x : E, ∃ c ∈ C, ∃ z ∈ Subgroup.center E, x = c * z := by
    intro x
    have h1 : π x ∈ C.map π := by rw [htop]; trivial
    obtain ⟨c, hc, hcx⟩ := Subgroup.mem_map.1 h1
    refine ⟨c, hc, c⁻¹ * x, hk ?_, by group⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, hcx, inv_mul_cancel]
  rw [eq_top_iff, ← hperf, commutator, Subgroup.commutator_le]
  intro x _ y _
  obtain ⟨c, hc, z, hz, rfl⟩ := hdec x
  obtain ⟨d, hd, t, ht, rfl⟩ := hdec y
  have hz' := Subgroup.mem_center_iff.1 hz
  have ht' := Subgroup.mem_center_iff.1 ht
  have h1 : ⁅c * z, d * t⁆ = c * (d * c⁻¹ * d⁻¹) := by
    rw [commutatorElement_def]
    have e1 : c * z * (d * t) * (c * z)⁻¹ = c * (d * t) * c⁻¹ := by
      have : z * (d * t) = (d * t) * z := (hz' (d * t)).symm
      calc c * z * (d * t) * (c * z)⁻¹ = c * (z * (d * t)) * z⁻¹ * c⁻¹ := by group
        _ = c * ((d * t) * z) * z⁻¹ * c⁻¹ := by rw [this]
        _ = c * (d * t) * c⁻¹ := by group
    have e2 : c * (d * t) * c⁻¹ * (d * t)⁻¹ = c * (d * c⁻¹ * d⁻¹) := by
      have : t * c⁻¹ = c⁻¹ * t := (ht' c⁻¹).symm
      calc c * (d * t) * c⁻¹ * (d * t)⁻¹ = c * d * (t * c⁻¹) * t⁻¹ * d⁻¹ := by group
        _ = c * d * (c⁻¹ * t) * t⁻¹ * d⁻¹ := by rw [this]
        _ = c * (d * c⁻¹ * d⁻¹) := by group
    rw [e1, e2]
  rw [h1]
  exact C.mul_mem hc (hC.conj_mem _ (C.inv_mem hc) d)

end ann

section act
variable {E A : Type*} [Group E] [CommGroup A]

/-- The elements with a ^ 13 = 1. -/
def B13 (A : Type*) [CommGroup A] : Subgroup A := (powMonoidHom 13 : A →* A).ker

theorem mem_B13 {a : A} : a ∈ B13 A ↔ a ^ 13 = 1 := Iff.rfl

/-- The action on B13, as a multiplicative map to the endomorphism ring. -/
def rep (ψ : E →* MulAut A) : E →* AddMonoid.End (Additive (B13 A)) where
  toFun x :=
    { toFun := fun b => Additive.ofMul
        ⟨ψ x ((Additive.toMul b : B13 A) : A), mem_B13.2 (by
          rw [← map_pow, mem_B13.1 (Additive.toMul b).2, map_one])⟩
      map_zero' := by
        apply Additive.toMul.injective
        apply Subtype.ext
        exact map_one (ψ x)
      map_add' := by
        intro b c
        apply Additive.toMul.injective
        apply Subtype.ext
        exact map_mul (ψ x) _ _ }
  map_one' := by
    ext b
    show (ψ 1) ((Additive.toMul b : B13 A) : A) = _
    rw [map_one]
    rfl
  map_mul' := by
    intro x y
    ext b
    show (ψ (x * y)) ((Additive.toMul b : B13 A) : A) = _
    rw [map_mul]
    rfl

theorem rep_val (ψ : E →* MulAut A) (x : E) (b : Additive (B13 A)) :
    ((Additive.toMul (rep ψ x b) : B13 A) : A) = ψ x ((Additive.toMul b : B13 A) : A) := rfl

/-- If A has an element of order 13, then an element e of order 5 of the central extension E fixes
an element of order 13. -/
theorem fixed13 {S : Type*} [Group S] (hperf : commutator E = ⊤) (hs : IsSimpleGroup S)
    (π : E →* S) (hπ : Function.Surjective π) (hk : π.ker ≤ Subgroup.center E)
    (ψ : E →* MulAut A) (e : E) (he : e ^ 5 = 1)
    (N : Subgroup E) [Finite N] (hcard : ¬ 13 ∣ Nat.card N)
    (hab : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x) (hn : ∀ x ∈ N, e * x * e⁻¹ ∈ N)
    (hnc : ∃ n ∈ N, π (cm e n) ≠ 1) (hA : ∃ a : A, orderOf a = 13) :
    ∃ b : A, orderOf b = 13 ∧ ψ e b = b := by
  by_contra hno
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hfree : ∀ b : Additive (B13 A), rep ψ e b = b → b = 0 := by
    intro b hb
    by_contra hb0
    refine hno ⟨((Additive.toMul b : B13 A) : A), ?_, ?_⟩
    · refine orderOf_eq_prime (mem_B13.1 (Additive.toMul b).2) ?_
      intro h1
      apply hb0
      apply Additive.toMul.injective
      apply Subtype.ext
      exact h1
    · rw [← rep_val, hb]
  have h13 : (13 : AddMonoid.End (Additive (B13 A))) = 0 := by
    ext b
    have h2 : (13 : AddMonoid.End (Additive (B13 A))) b = (13 : ℕ) • b := by
      have h3 : (13 : AddMonoid.End (Additive (B13 A))) =
          ((13 : ℕ) : AddMonoid.End (Additive (B13 A))) := by norm_num
      rw [h3]
      exact AddMonoid.End.natCast_apply 13 b
    have h4 : (13 : ℕ) • b = 0 := by
      apply Additive.toMul.injective
      apply Subtype.ext
      exact mem_B13.1 (Additive.toMul b).2
    rw [h2, h4]
    rfl
  have h0 : ∑ j ∈ Finset.range 5, rep ψ (e ^ j) = 0 := by
    have hfix : rep ψ e * ∑ j ∈ Finset.range 5, rep ψ (e ^ j) =
        ∑ j ∈ Finset.range 5, rep ψ (e ^ j) := by
      rw [Finset.mul_sum]
      have h1 : ∀ j ∈ Finset.range 5, rep ψ e * rep ψ (e ^ j) = rep ψ (e ^ (j + 1)) := by
        intro j _
        rw [← map_mul, ← pow_succ']
      rw [Finset.sum_congr rfl h1]
      have h2 := Finset.sum_range_succ (fun j => rep ψ (e ^ j)) 5
      have h3 := Finset.sum_range_succ' (fun j => rep ψ (e ^ j)) 5
      rw [h2] at h3
      simp only [he, pow_zero] at h3
      exact (add_right_cancel h3).symm
    refine AddMonoidHom.ext ?_
    intro b
    exact hfree _ (DFunLike.congr_fun hfix b)
  obtain ⟨n, hnN, hnz⟩ := hnc
  have h1 : rep ψ (cm e n) = 1 := ann h13 (rep ψ) e he h0 N hcard hab hn hnN
  have hker : (rep ψ).ker = ⊤ :=
    normal_eq_top hperf hs π hπ hk (rep ψ).ker (g := cm e n) (MonoidHom.mem_ker.2 h1) hnz
  have he1 : rep ψ e = 1 := by
    have h2 : e ∈ (rep ψ).ker := by rw [hker]; trivial
    exact MonoidHom.mem_ker.1 h2
  obtain ⟨b, hb⟩ := hA
  apply hno
  refine ⟨b, hb, ?_⟩
  have hbm : b ∈ B13 A := mem_B13.2 (by rw [← hb]; exact pow_orderOf_eq_one b)
  have h3 := rep_val ψ e (Additive.ofMul ⟨b, hbm⟩)
  rw [he1] at h3
  exact h3.symm

/-- The general form of `exists_fixed`. -/
theorem fixed_gen {S : Type*} [Group S] [Finite E] (hperf : commutator E = ⊤)
    (hs : IsSimpleGroup S) (π : E →* S) (hπ : Function.Surjective π)
    (hk : π.ker ≤ Subgroup.center E) (h13 : ¬ 13 ∣ Nat.card E) (h25 : ¬ 25 ∣ Nat.card E)
    (h5 : 5 ∣ Nat.card S) (U : Subgroup S)
    (hab : ∀ x y : E, π x ∈ U → π y ∈ U → x * y = y * x) (D u : S) (hD : D ^ 5 = 1)
    (hDU : ∀ x ∈ U, D * x * D⁻¹ ∈ U) (hu : u ∈ U) (hDu : D * u ≠ u * D)
    (ψ : E →* MulAut A) (hA : ∃ a : A, orderOf a = 13) :
    ∃ e : E, orderOf e = 5 ∧ ∃ b : A, orderOf b = 13 ∧ ψ e b = b := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨d, hd⟩ := hπ D
  obtain ⟨n, hn⟩ := hπ u
  have hcardE : Nat.card E = Nat.card S * Nat.card π.ker := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ).toEquiv] at h1
    exact h1
  have hk5 : ¬ 5 ∣ Nat.card π.ker := by
    intro h
    apply h25
    rw [hcardE]
    exact mul_dvd_mul h5 h
  set k := Nat.card π.ker with hkdef
  have hDk : D ^ k = D ^ (k % 5) := pow_eq_pow_mod k hD
  have hkl : ∃ l : ℕ, (D ^ k) ^ l = D := by
    have h6 : ∀ a b : ℕ, a = 5 * b + 1 → D ^ a = D := by
      intro a b hab'
      rw [hab', pow_succ, pow_mul, hD, one_pow, one_mul]
    have h7 : k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
    rw [hDk]
    rcases h7 with h | h | h | h <;> rw [h]
    · exact ⟨1, by simp⟩
    · exact ⟨3, by rw [← pow_mul]; exact h6 _ 1 (by norm_num)⟩
    · exact ⟨2, by rw [← pow_mul]; exact h6 _ 1 (by norm_num)⟩
    · exact ⟨4, by rw [← pow_mul]; exact h6 _ 3 (by norm_num)⟩
  have hncom : ¬ Commute (D ^ k) u := by
    intro h
    obtain ⟨l, hl⟩ := hkl
    have h1 := h.pow_left l
    rw [hl] at h1
    exact hDu h1
  have hd5 : d ^ 5 ∈ π.ker := by rw [MonoidHom.mem_ker, map_pow, hd, hD]
  have he5 : (d ^ k) ^ 5 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    have h1 : ((⟨d ^ 5, hd5⟩ : π.ker)) ^ Nat.card π.ker = 1 := pow_card_eq_one'
    exact congrArg Subtype.val h1
  have hpe : π (d ^ k) = D ^ k := by rw [map_pow, hd]
  have hne : d ^ k ≠ 1 := by
    intro h
    apply hncom
    rw [← hpe, h, map_one]
    exact Commute.one_left u
  have hcmk : π (cm (d ^ k) n) ≠ 1 := by
    intro h
    apply hncom
    unfold cm at h
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hpe, hn] at h
    have h1 : u * D ^ k = D ^ k * u := by
      have h2 := mul_inv_eq_one.1 h
      exact mul_inv_eq_iff_eq_mul.1 h2
    exact h1.symm
  refine ⟨d ^ k, orderOf_eq_prime he5 hne, ?_⟩
  refine fixed13 hperf hs π hπ hk ψ (d ^ k) he5 (U.comap π) ?_ ?_ ?_ ⟨n, ?_, hcmk⟩ hA
  · intro h
    exact h13 (h.trans (Subgroup.card_subgroup_dvd_card _))
  · intro x hx y hy
    exact hab x y hx hy
  · intro x hx
    show π (d ^ k * x * (d ^ k)⁻¹) ∈ U
    rw [map_mul, map_mul, map_inv, hpe]
    exact pow_norm U D hDU k _ hx
  · show π n ∈ U
    rw [hn]; exact hu

end act

/-- A fixed element of order 13 gives an element of order 65 in the semidirect product. -/
theorem order65 {A K H : Type*} [CommGroup A] [Group K] [Group H] (φ : H × K →* MulAut A)
    (h : H) (hh : orderOf h = 5) (b : A) (hb : orderOf b = 13) (hfix : φ (h, 1) b = b) :
    ∃ g : A ⋊[φ] (H × K), orderOf g = 5 * 13 := by
  have hc : Commute (SemidirectProduct.inr (h, 1) : A ⋊[φ] (H × K)) (SemidirectProduct.inl b) := by
    show _ * _ = _ * _
    ext <;> simp [hfix]
  have h5 : orderOf (SemidirectProduct.inr (h, 1) : A ⋊[φ] (H × K)) = 5 := by
    rw [orderOf_injective _ SemidirectProduct.inr_injective, Prod.orderOf_mk, hh, orderOf_one, Nat.lcm_one_right]
  have h13 : orderOf (SemidirectProduct.inl b : A ⋊[φ] (H × K)) = 13 := by
    rw [orderOf_injective _ SemidirectProduct.inl_injective, hb]
  refine ⟨SemidirectProduct.inr (h, 1) * SemidirectProduct.inl b, ?_⟩
  rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [h5, h13]; norm_num), h5, h13]

end OMA.TSolvAnn


namespace OMA.TSolvCE

/-- The unipotent subgroup. -/
def UT : Subgroup T where
  carrier := {x | ∃ a : F16, x = uu a}
  one_mem' := ⟨0, by
    have h := uu_add 0 0
    rw [add_zero] at h
    exact (left_eq_mul.1 h).symm⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (uu_add a b).symm⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    refine ⟨a, ?_⟩
    have h0 := uu_add 0 0
    rw [add_zero] at h0
    have h1 : uu (0 : F16) = 1 := (left_eq_mul.1 h0)
    have h := uu_add a a
    rw [F16.add_self, h1] at h
    exact inv_eq_of_mul_eq_one_right h.symm

theorem mem_UT {x : T} : x ∈ UT ↔ ∃ a : F16, x = uu a := Iff.rfl

/-- The diagonal element of order 5. -/
def D5 : T := dd (th ^ 3) (pow_ne_zero 3 th_ne)

theorem D5_pow : D5 ^ 5 = 1 := by
  apply Subtype.ext
  decide +kernel

theorem D5_uu : D5 * uu 1 ≠ uu 1 * D5 := by
  intro h
  have h1 : (D5 * uu 1 : T).1 = (uu 1 * D5 : T).1 := congrArg Subtype.val h
  revert h1
  decide +kernel

theorem exists_fixed {E : Type} [Group E] [Finite E] (hperf : commutator E = ⊤) (π : E →* T)
    (hπ : Function.Surjective π) (hk : π.ker ≤ Subgroup.center E) {B : Type} [CommGroup B]
    (hB : ∀ b : B, b ^ 13 = 1) [Nontrivial B] (ψ : E →* MulAut B) :
    ∃ e : E, orderOf e = 5 ∧ ∃ b : B, b ≠ 1 ∧ ψ e b = b := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  obtain ⟨h13, _, h25⟩ := E_card hperf π hπ hk
  have hA : ∃ a : B, orderOf a = 13 := by
    obtain ⟨a, ha⟩ := exists_ne (1 : B)
    exact ⟨a, orderOf_eq_prime (hB a) ha⟩
  obtain ⟨e, he, b, hb, hbe⟩ := OMA.TSolvAnn.fixed_gen hperf T_simple π hπ hk h13 h25
    (by rw [T_card]; norm_num) UT
    (by
      rintro x y ⟨a, hx⟩ ⟨b, hy⟩
      exact N_comm π hπ hk x y a b hx hy)
    D5 (uu 1) D5_pow
    (by
      rintro _ ⟨a, rfl⟩
      exact ⟨_, dd_uu (th ^ 3) a (pow_ne_zero 3 th_ne)⟩)
    ⟨1, rfl⟩ D5_uu ψ hA
  refine ⟨e, he, b, ?_, hbe⟩
  intro h
  rw [h, orderOf_one] at hb
  norm_num at hb

end OMA.TSolvCE

namespace OMA.TSolvCE
open OMA.S_arxiv_2511_16403_c2

/-- The second alternative is impossible: a group of the small structure whose order is divisible
by 13 has an element of order 65. -/
theorem no_model {A K H : Type} [CommGroup A] [Group K] [Group H] [Finite A] [Finite K] [Finite H]
    (φ : H × K →* MulAut A) (hH : TSolvable T H) (hq : IsAlmostQuasiSimple H)
    (hK : ¬ 13 ∣ Nat.card K) (h : 13 ∣ Nat.card (A ⋊[φ] (H × K))) :
    ∃ g : A ⋊[φ] (H × K), orderOf g = 65 := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  obtain ⟨E, Z, _, hE, ⟨hperf, hsimp⟩, _, _⟩ := hq
  have hnc : ∃ x y : E ⧸ Subgroup.center E, x * y ≠ y * x := by
    by_contra hcon
    push_neg at hcon
    haveI := hsimp
    have h1 : commutator E ≤ Subgroup.center E := by
      rw [commutator, Subgroup.commutator_le]
      intro x _ y _
      rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_commutatorElement,
        commutatorElement_eq_one_iff_mul_comm]
      exact hcon _ _
    rw [hperf] at h1
    obtain ⟨z, hz⟩ := exists_ne (1 : E ⧸ Subgroup.center E)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ z
    exact hz ((QuotientGroup.eq_one_iff x).2 (h1 trivial))
  obtain ⟨ι⟩ := section_iso T_simple hsimp hnc hH E hE (QuotientGroup.mk' (Subgroup.center E))
    (QuotientGroup.mk'_surjective _)
  let π : E →* T := ι.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center E))
  have hπ : Function.Surjective π := ι.surjective.comp (QuotientGroup.mk'_surjective _)
  have hk : π.ker ≤ Subgroup.center E := by
    intro x hx
    have h1 : ι (QuotientGroup.mk' (Subgroup.center E) x) = 1 := hx
    have h2 : QuotientGroup.mk' (Subgroup.center E) x = 1 := (map_eq_one_iff ι ι.injective).1 h1
    exact (QuotientGroup.eq_one_iff x).1 h2
  obtain ⟨h13E, h5E, h25E⟩ := E_card hperf π hπ hk
  rw [SemidirectProduct.card, Nat.card_prod] at h
  have hp13 : Nat.Prime 13 := by norm_num
  rcases hp13.dvd_mul.1 h with hA | hHK
  · -- 13 divides the order of A
    let θ : E →* MulAut A := φ.comp ((MonoidHom.inl H K).comp E.subtype)
    obtain ⟨e, he, b, hb, hfix⟩ := OMA.TSolvAnn.fixed_gen hperf T_simple π hπ hk h13E h25E
      (by rw [T_card]; norm_num) UT
      (by
        rintro x y ⟨a, hx⟩ ⟨b, hy⟩
        exact N_comm π hπ hk x y a b hx hy)
      D5 (uu 1) D5_pow
      (by
        rintro _ ⟨a, rfl⟩
        exact ⟨_, dd_uu (th ^ 3) a (pow_ne_zero 3 th_ne)⟩)
      ⟨1, rfl⟩ D5_uu θ (exists_prime_orderOf_dvd_card' (G := A) 13 hA)
    obtain ⟨g, hg⟩ := OMA.TSolvAnn.order65 φ (e : H) (by rw [Subgroup.orderOf_coe, he]) b hb hfix
    exact ⟨g, by rw [hg]⟩
  · have hH13 : 13 ∣ Nat.card H := (hp13.dvd_mul.1 hHK).resolve_right hK
    obtain ⟨x, hx⟩ := frattini65 E hE hH13 h13E h5E h25E
    refine ⟨SemidirectProduct.inr (x, 1), ?_⟩
    rw [orderOf_injective _ SemidirectProduct.inr_injective, Prod.orderOf_mk, hx, orderOf_one]
    norm_num

end OMA.TSolvCE

namespace OMA.TSolvCE
open OMA.S_arxiv_2511_16403_c2

-- Paulis up to scalars

instance B1_fact13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩

theorem B1_sgn0 : sgn (0 : F16) = 1 := by decide +kernel

theorem B1_sep_t : ∀ i j : Fin 16, (⟨i⟩ : F16) ≠ ⟨j⟩ →
    ∃ b : Fin 16, sgn ((⟨b⟩ : F16) * ⟨i⟩) ≠ sgn ((⟨b⟩ : F16) * ⟨j⟩) := by
  decide +kernel

theorem B1_sep (i j : F16) (h : i ≠ j) : ∃ b : F16, sgn (b * i) ≠ sgn (b * j) := by
  obtain ⟨b, hb⟩ := B1_sep_t i.v j.v h
  exact ⟨⟨b⟩, hb⟩

theorem B1_eq_add (i k a : F16) : i = k + a ↔ k = i + a := by
  constructor
  · rintro rfl
    rw [add_assoc, F16.add_self, add_zero]
  · rintro rfl
    rw [add_assoc, F16.add_self, add_zero]

theorem B1_mulP (M : Matrix F16 F16 (ZMod 13)) (a b i j : F16) :
    (M * P a b) i j = M i (j + a) * sgn (b * j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (j + a)]
  · show M i (j + a) * (if j + a = j + a then sgn (b * j) else 0) = _
    rw [if_pos rfl]
  · intro k _ hk
    show M i k * (if k = j + a then sgn (b * j) else 0) = 0
    rw [if_neg hk, mul_zero]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

theorem B1_Pmul (M : Matrix F16 F16 (ZMod 13)) (a b i j : F16) :
    (P a b * M) i j = sgn (b * (i + a)) * M (i + a) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (i + a)]
  · show (if i = i + a + a then sgn (b * (i + a)) else 0) * M (i + a) j = _
    rw [if_pos ((B1_eq_add i (i + a) a).mpr rfl)]
  · intro k _ hk
    show (if i = k + a then sgn (b * k) else 0) * M k j = 0
    rw [if_neg (fun h' => hk ((B1_eq_add i k a).mp h')), zero_mul]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

theorem B1_P_ne (a b : F16) : P a b ≠ 0 := by
  intro h
  have h1 : P a b a 0 = 0 := by rw [h]; rfl
  have h2 : P a b a 0 = 1 := by
    show (if a = 0 + a then sgn (b * 0) else 0) = 1
    rw [if_pos (zero_add a).symm, mul_zero]
    exact B1_sgn0
  rw [h1] at h2
  exact zero_ne_one h2

theorem B1_scalar (M : Matrix F16 F16 (ZMod 13)) (h : ∀ a b, M * P a b = P a b * M) :
    M = M 0 0 • (1 : Matrix F16 F16 (ZMod 13)) := by
  have hoff : ∀ i j, i ≠ j → M i j = 0 := by
    intro i j hij
    obtain ⟨b, hb⟩ := B1_sep i j hij
    have e := congrFun (congrFun (h 0 b) i) j
    rw [B1_mulP, B1_Pmul, add_zero, add_zero] at e
    have e2 : M i j * (sgn (b * j) - sgn (b * i)) = 0 := by
      rw [mul_sub, e, mul_comm, sub_self]
    rcases mul_eq_zero.mp e2 with h0 | h0
    · exact h0
    · exact absurd (sub_eq_zero.mp h0).symm hb
  have hdiag : ∀ a, M a a = M 0 0 := by
    intro a
    have e := congrFun (congrFun (h a 0) 0) a
    rw [B1_mulP, B1_Pmul, zero_mul, zero_mul, B1_sgn0, F16.add_self, zero_add, mul_one,
      one_mul] at e
    exact e.symm
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact hdiag i
  · rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, hoff i j hij]

theorem B1_cuniq (U : (Matrix F16 F16 (ZMod 13))ˣ) (a b : F16) (c c' : ZMod 13)
    (h1 : U.1 * P a b = c • (P a b * U.1)) (h2 : U.1 * P a b = c' • (P a b * U.1)) : c = c' := by
  have hX : P a b * U.1 ≠ 0 := by
    intro h0
    apply B1_P_ne a b
    have : P a b * U.1 * (U⁻¹).1 = P a b := by
      rw [mul_assoc, Units.mul_inv, mul_one]
    rw [← this, h0, zero_mul]
  obtain ⟨k, l, hkl⟩ : ∃ k l, (P a b * U.1) k l ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hX (Matrix.ext hc)
  have e := congrFun (congrFun (h1.symm.trans h2) k) l
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at e
  exact mul_right_cancel₀ hkl e

theorem B1_cne (U : (Matrix F16 F16 (ZMod 13))ˣ) (a b : F16) (c : ZMod 13)
    (h1 : U.1 * P a b = c • (P a b * U.1)) : c ≠ 0 := by
  intro hc
  rw [hc, zero_smul] at h1
  apply B1_P_ne a b
  have : (U⁻¹).1 * (U.1 * P a b) = P a b := by
    rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [← this, h1, mul_zero]

theorem R_good {Γ : Type} [Group Γ] [Finite Γ] (σ : Γ →* (Matrix F16 F16 (ZMod 13))ˣ)
    (hσ : Function.Injective σ)
    (h : ∀ γ a b, ∃ c : ZMod 13, (σ γ).1 * P a b = c • (P a b * (σ γ).1)) :
    IsSolvable Γ ∧ ∀ p : ℕ, p.Prime → p ∣ Nat.card Γ → p = 2 ∨ p = 3 := by
  classical
  let cc : Γ → F16 × F16 → ZMod 13 := fun γ x => Classical.choose (h γ x.1 x.2)
  have hcc : ∀ γ x, (σ γ).1 * P x.1 x.2 = cc γ x • (P x.1 x.2 * (σ γ).1) :=
    fun γ x => Classical.choose_spec (h γ x.1 x.2)
  have hmul : ∀ γ δ x, cc (γ * δ) x = cc γ x * cc δ x := by
    intro γ δ x
    apply B1_cuniq (σ (γ * δ)) x.1 x.2 _ _ (hcc (γ * δ) x)
    rw [map_mul, Units.val_mul, mul_assoc, hcc δ x, Matrix.mul_smul,
      ← mul_assoc (σ γ).1 (P x.1 x.2), hcc γ x,
      Matrix.smul_mul, smul_smul, mul_assoc, mul_comm (cc δ x) (cc γ x)]
  have hone : ∀ x, cc 1 x = 1 := by
    intro x
    apply B1_cuniq (σ 1) x.1 x.2 _ _ (hcc 1 x)
    rw [map_one, Units.val_one, one_mul, mul_one, one_smul]
  let χ : Γ →* (F16 × F16 → (ZMod 13)ˣ) :=
    { toFun := fun γ x => Units.mk0 (cc γ x) (B1_cne (σ γ) x.1 x.2 _ (hcc γ x))
      map_one' := by
        funext x
        exact Units.ext (hone x)
      map_mul' := by
        intro γ δ
        funext x
        exact Units.ext (hmul γ δ x) }
  have hker : ∀ γ, χ γ = 1 → (σ γ).1 = (σ γ).1 0 0 • (1 : Matrix F16 F16 (ZMod 13)) := by
    intro γ hγ
    apply B1_scalar
    intro a b
    have e1 : cc γ (a, b) = 1 := congrArg Units.val (congrFun hγ (a, b))
    have e := hcc γ (a, b)
    rw [e1, one_smul] at e
    exact e
  have hcomm : ∀ γ δ, χ γ = 1 → γ * δ = δ * γ := by
    intro γ δ hγ
    apply hσ
    apply Units.ext
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hker γ hγ, Matrix.smul_mul,
      Matrix.mul_smul, one_mul, mul_one]
  refine ⟨?_, ?_⟩
  · have hK : Group.IsSolvable χ.ker := Group.isSolvable_of_comm (fun x y => by
      apply Subtype.ext
      exact hcomm x.1 y.1 (MonoidHom.mem_ker.mp x.2))
    exact Group.isSolvable_of_ker_le_range χ.ker.subtype χ (by simp)
  · intro p hp hdvd
    haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
    have h12 : χ (g ^ 12) = 1 := by
      rw [map_pow]
      funext x
      rw [Pi.pow_apply, Pi.one_apply]
      exact ZMod.units_pow_card_sub_one_eq_one 13 (χ g x)
    have hs := hker (g ^ 12) h12
    have hs0 : (σ (g ^ 12)).1 0 0 ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hs
      have : (σ (g ^ 12)).1 * ((σ (g ^ 12))⁻¹).1 = 1 := Units.mul_inv _
      rw [hs, zero_mul] at this
      have h00 := congrFun (congrFun this 0) 0
      rw [Matrix.zero_apply, Matrix.one_apply_eq] at h00
      exact zero_ne_one h00
    have h144 : g ^ 144 = 1 := by
      apply hσ
      apply Units.ext
      have e : g ^ 144 = (g ^ 12) ^ 12 := pow_mul g 12 12
      have hs12 : (σ (g ^ 12)).1 0 0 ^ 12 = 1 := ZMod.pow_card_sub_one_eq_one hs0
      rw [e, map_pow, Units.val_pow_eq_pow_val, hs, smul_pow, one_pow, hs12, one_smul, map_one,
        Units.val_one]
    have hp144 : p ∣ 144 := by
      rw [← hg]
      exact orderOf_dvd_of_pow_eq_one h144
    have h144' : (144 : ℕ) = 2 ^ 4 * 3 ^ 2 := by norm_num
    rw [h144'] at hp144
    rcases (Nat.Prime.dvd_mul hp).mp hp144 with h2 | h3
    · left
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
    · right
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)

end OMA.TSolvCE

namespace OMA.TSolvCE
open OMA.S_arxiv_2511_16403_c2

/-! Explicit 16 x 16 matrices over the field with 13 elements, packed in numbers base 16. -/

def ent (N i j : ℕ) : ℕ := N / 2 ^ (4 * (16 * i + j)) % 16
def dgt (N i : ℕ) : ℕ := N / 2 ^ (4 * i) % 16
def tab (N : ℕ) (x : F16) : F16 := ⟨Fin.ofNat 16 (dgt N x.v.val)⟩
def mat (N : ℕ) : Matrix F16 F16 (ZMod 13) := fun i j => ((ent N i.v.val j.v.val : ℕ) : ZMod 13)

def dotN (A B i j : ℕ) : ℕ :=
  ent A i 0 * ent B 0 j + ent A i 1 * ent B 1 j + ent A i 2 * ent B 2 j + ent A i 3 * ent B 3 j +
  ent A i 4 * ent B 4 j + ent A i 5 * ent B 5 j + ent A i 6 * ent B 6 j + ent A i 7 * ent B 7 j +
  ent A i 8 * ent B 8 j + ent A i 9 * ent B 9 j + ent A i 10 * ent B 10 j +
  ent A i 11 * ent B 11 j + ent A i 12 * ent B 12 j + ent A i 13 * ent B 13 j +
  ent A i 14 * ent B 14 j + ent A i 15 * ent B 15 j

theorem sum_F16 {R : Type} [AddCommMonoid R] (f : ℕ → R) :
    ∑ k : F16, f k.v.val = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 +
      f 11 + f 12 + f 13 + f 14 + f 15 := by
  have h1 : ∑ k : F16, f k.v.val = ∑ k : Fin 16, f k.val :=
    Fintype.sum_equiv F16.equiv _ _ (fun _ => rfl)
  rw [h1, Fin.sum_univ_eq_sum_range f 16]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

theorem mat_mul (A B C : ℕ) (h : ∀ i j : Fin 16, dotN A B i.val j.val % 13 = ent C i.val j.val % 13) :
    mat A * mat B = mat C := by
  ext i j
  have h2 := (ZMod.natCast_eq_natCast_iff' _ _ 13).2 (h i.v j.v)
  rw [Matrix.mul_apply]
  change ∑ k : F16, ((ent A i.v.val k.v.val : ℕ) : ZMod 13) * ((ent B k.v.val j.v.val : ℕ) : ZMod 13)
    = ((ent C i.v.val j.v.val : ℕ) : ZMod 13)
  rw [← h2, sum_F16 (fun k => ((ent A i.v.val k : ℕ) : ZMod 13) * ((ent B k j.v.val : ℕ) : ZMod 13))]
  unfold dotN
  push_cast
  rfl

def tA0 (x : F16) : F16 := tab 0 x
def tA1 (x : F16) : F16 := tab 14412798917353966656 x
def tA2 (x : F16) : F16 := tab 2531885077007372304 x
def tB0 (x : F16) : F16 := tab 15697648623453552704 x
def tB1 (x : F16) : F16 := tab 3689330049457127424 x
def tB2 (x : F16) : F16 := tab 0 x
def sT : ℕ := 68112683085349189607634916667876383113467293239074573797481439560616286093312
def Uw : ℕ := 136060696062496449326223431101908555570301159538899564343197033597934904040884703639237590298943087795556703696436864497412317616289890751582658504646584963206488538645291789425499942267976906131310514137559711930507163279752011472138650410691637158470177476344478982802482605317571064326031070035872740086033
def Vw : ℕ := 51463372096058643241523579461970427056751267040697100502096744627002895573343400498247450183391485553630669632196572100654167244948992497173189728250132961717331365500203480229266774341266835321775010509640056983730301406279370328031971054944322318933463905117185562321385884845204182024003682983458215926169
def aw : ℕ := 10852262714050759181721403392
def bw : ℕ := 241783934121222302914880
def aw' : ℕ := 21472337958851372393232
def bw' : ℕ := 67235779575026243538979389440
def cw : ℕ := 5282764033024394246910710033
def Uu : ℕ := 31391853726160175418410890244423140516489510150704719618287428964258252252921849496162394011318871867882473582370703212178421173056910389466460478391810504489152711859217598085755937662451201559994263633434168567830817890942518094260453318145685389045552843597016871949420466806775394965211372847105
def Vu : ℕ := 2615987810513347951534242465352444696047617002035961946417786983651996290624681421345478549714383914289193987747854046724297169749179213207205255723017699141739860363331363274838645240013530028450943718276294407361635002396549425190896353930670921358638086619970085720007605751938460330053917999105
def au : ℕ := 10852262714050759181721403392
def bu : ℕ := 241783934121222302914880
def au' : ℕ := 72826635930775109193858809856
def bu' : ℕ := 61975500289440330780386580800
def cu : ℕ := 8686212608985751595542188305
def Ud : ℕ := 3511130119277544332127923695552517443877846400179703396689821178680659204221792377204225656440031941026277439058875624848575436885808549326910170693731494076929491573553280894880732829875514158483321740785760456833570834868478417919328037956262364116673280401129711426941466330226284072632238871629380517889
def Vd : ℕ := 87785351753031092142888105011020698928054416574213934710994173535188046650019679153146014996855134169775245064539744756731988840703701763447409506502363920344951663032863655904272832722899519181490577785888939395686406347264117240680706268577630793188832294816923011700583816620198786442872167047585464330
def ad : ℕ := 10852262714050759181721403392
def bd : ℕ := 241783934121222302914880
def ad' : ℕ := 15204361353162052440856461312
def bd' : ℕ := 156170365047967306501520
def cd : ℕ := 5282199877092688966303420689
def ia1 (x : F16) : F16 := tab 0 x
def ia2 (x : F16) : F16 := tab 8608461801301016576 x
def ib1 (x : F16) : F16 := tab 2459584640920387584 x
def ib2 (x : F16) : F16 := tab 10161683190474922064 x
def id1 (x : F16) : F16 := tab 7426549105680213776 x
def id2 (x : F16) : F16 := tab 0 x
def D2 : ℕ := 482785615095046810480511884507614493713143907707452868875980241561139632080122206917459738611537914848321980440372584150711505956649044735897043071636519864495132096829960684934806262248193658445425779803845906990542182184451405248768990241959634475211180442887616491175209485854464701164116302874615611402
def D3 : ℕ := 44943871367496495464202919074472245345201838381710031966119283397075976383363415124117196180649749430009580769941688014096488198662943344926654592728131826689129713117065807512472946778782379649656955681597785087200609313457769959933825547347045523783967338642992864061136661551719843029796000980136400125959
def D6 : ℕ := 101121438943957592354364643890080557246170764746827791592979178031476968600342775122402517588131992417800319127809237193481661142455242511794706391931675278729222582063800600249577945699486118537281186463065891192409428867539102843061749247728799357143307933356017037099060999431234786800381579418872545083399
def D12 : ℕ := 67415035545427480879355325370419804546565688895335051632056187210495236116725705606448213610620118515560719659624944254981858486002730487638253110366673478541774773546498656479300133426774034398580943655065971401612373400615907825805438829859706650736993006009202887727386011772096265879743007813048499372041
def D24 : ℕ := 101120924619826023195632014820270369034806686427629658195675099784769278383016120244036577169086543628625870716134785511950531051019118596000474479676418214698220632353502679935814804543315760084498999401599534440535694052778949725546311811487528701380251555166383987991891341018400273079142492368749059244038
def D48 : ℕ := 67414692665289089250713587275422783226215096842327335530009017781364401722818022428480396602310181735872528565099078464036684797854939368783722368887193074162728594953938545801598717885344315284756118792504236669708540719589563918508714006318326798349690165967010224241926567772438046532345202039513214943236
def ID : ℕ := 11235582092889474423346225075288435831520115496499069077201776009721068493146906053430989538046330553664592886118555326939276516011882886951268710549050012169796608283470965136481003757673297671109313062730537642795510006989901769807884357217599258395756323710538468781861139232360269221473623685730653962241
def Y0 : ℕ := 131411134972455196026356611691879668906690683921452925958342183408823011425931994074240425939921477669591960005837081653332010811577175454100298007271654131976665626230489358060622364529945070466680278483035289992910861402121924877635994457059847339667097744058621803699383440914978416197127116257385680413218
def Y1 : ℕ := 40822872101122524335096136377962810022524469391287359223636536046780879282621253567614284397708942960044761504829055285532779104662625976110667099601893909938203618815596466331574371951459286719638624431793554696095908748101571895546268360454027600353071610797771273316517921315389455759240199075076745409458
def Y2 : ℕ := 4214029050403464373458802423862498163465048600169240550650340117195070601395546480784503127957387225420662761597472831729349770105342269273139792474313799722819940612124924297402118988405248493805192600069103900880215061199511496648357346704536685829613301486559710591145857342276515975484477697792778701056
def Y4 : ℕ := 125484669417539126924257156623606708800651862334866670923139286302268396904121910424994913627988243382234153059732914062128179708734882087200631785368975716326607401127474057608868863827111768581976191433578281930032053196089428741015744526303655003039095668453630306984731132962430109310227038871729878580002
def Y8 : ℕ := 41527593665537558903218246525726982131866288921597862220928735591787984050019355602564611410816276517228394328455020658482129746746750493972256921205028519401441457476751861978904515050132998439677157459164332250729763831300704941785675406515899492738383255808278898770346958945115707139939112183560940466994
def Y16 : ℕ := 24390569719842721779447378530953225663418221099100114947184017621504798291516528972142141876757386757283312120681983768121995942359285408685506100016856386548317106960978064462360494750638476650112375956722726730114086236677315433253133147321839733403221244532687275048298446416438197564869749765979877094195
def Y32 : ℕ := 1302803785440620121920105815331999404137389843044132368609922280788621179006786014365720023248637024937712740976595188816373226620164041256745368066382619984599095446301630371669975415080081970618751556283532805097697314670368154708327610487075328737017265641309554949957952055440181589693628486229426176
def Y64 : ℕ := 25023955537340067228505910587924896485424969735152969259727539505099845519170804729516110509196989379098781186577214868685860846282580442700916656126802854067246875698185176473361042366018017202724627541888146963996428980267797598819273951168969392210235535217825175107657348791175385872461557786867783641771
def BD : ℕ := 134828699549373373009618342665317990792499012844472716306298719823648753219543902333211509020213066348454358469082119273989788283639271474028769921056472013474476750501770024045772407692830176459483443544803154946318021795473674524530087516609320498143293464970050158518078431965753774809720177513005186220043
def CD : ℕ := 1714434699679929463641761856760814257626886483887379877407706995931301781029711287390758638880860070364666894065025109151146024065636537749571137135684171060400399386462263295132630018285908822404446557990393101353344768370564554175037144256944920921037056288528670635108915993691848389568363708025077772
def BY : ℕ := 84279147872446482376082563760054704275764217895974398835974666675046265821984015371070554950681450487010722066389227853154457131572918308666938186349637068587648036300496353634272799260692550376744793599127107491766446033813052351367984580281475095837993295723632641059557529605127101622311150410145214374010
def CY : ℕ := 95514729965335956799428788835343140107284333392473467913176442684767334315130921424501544488727781040675314952507783180093733647584801195618206896898687080757444644583967318770753803009772120453580874875482746130135932523033693242640213086798640015666474333362123614113958933121188667825099017770572210380923

theorem m_Ud_Ud : mat Ud * mat Ud = mat D2 := mat_mul _ _ _ (by decide +kernel)
theorem m_D2_Ud : mat D2 * mat Ud = mat D3 := mat_mul _ _ _ (by decide +kernel)
theorem m_D3_D3 : mat D3 * mat D3 = mat D6 := mat_mul _ _ _ (by decide +kernel)
theorem m_D6_D6 : mat D6 * mat D6 = mat D12 := mat_mul _ _ _ (by decide +kernel)
theorem m_D12_D12 : mat D12 * mat D12 = mat D24 := mat_mul _ _ _ (by decide +kernel)
theorem m_D24_D24 : mat D24 * mat D24 = mat D48 := mat_mul _ _ _ (by decide +kernel)
theorem m_D48_D12 : mat D48 * mat D12 = mat ID := mat_mul _ _ _ (by decide +kernel)
theorem m_Uw_Ud : mat Uw * mat Ud = mat Y0 := mat_mul _ _ _ (by decide +kernel)
theorem m_Y0_Uu : mat Y0 * mat Uu = mat Y1 := mat_mul _ _ _ (by decide +kernel)
theorem m_Y1_Y1 : mat Y1 * mat Y1 = mat Y2 := mat_mul _ _ _ (by decide +kernel)
theorem m_Y2_Y2 : mat Y2 * mat Y2 = mat Y4 := mat_mul _ _ _ (by decide +kernel)
theorem m_Y4_Y4 : mat Y4 * mat Y4 = mat Y8 := mat_mul _ _ _ (by decide +kernel)
theorem m_Y8_Y8 : mat Y8 * mat Y8 = mat Y16 := mat_mul _ _ _ (by decide +kernel)
theorem m_Y16_Y16 : mat Y16 * mat Y16 = mat Y32 := mat_mul _ _ _ (by decide +kernel)
theorem m_Y32_Y32 : mat Y32 * mat Y32 = mat Y64 := mat_mul _ _ _ (by decide +kernel)
theorem m_Y64_Y4 : mat Y64 * mat Y4 = mat ID := mat_mul _ _ _ (by decide +kernel)
theorem m_BD_D12 : mat BD * mat D12 = mat CD := mat_mul _ _ _ (by decide +kernel)
theorem m_BY_Y4 : mat BY * mat Y4 = mat CY := mat_mul _ _ _ (by decide +kernel)
theorem m_Uw_Vw : mat Uw * mat Vw = mat ID := mat_mul _ _ _ (by decide +kernel)
theorem m_Uu_Vu : mat Uu * mat Vu = mat ID := mat_mul _ _ _ (by decide +kernel)
theorem m_Ud_Vd : mat Ud * mat Vd = mat ID := mat_mul _ _ _ (by decide +kernel)

theorem mat_ID : mat ID = 1 := by
  ext i j
  have h : ∀ i j : Fin 16, ent ID i.val j.val = if i = j then 1 else 0 := by decide +kernel
  change ((ent ID i.v.val j.v.val : ℕ) : ZMod 13) = _
  rw [h i.v j.v, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have h3 : i.v ≠ j.v := fun h4 => hij (congrArg F16.mk h4)
    simp [hij, h3]

theorem mat_succ (B C : ℕ) (h : ∀ i j : Fin 16,
    (ent B i.val j.val + ent ID i.val j.val) % 13 = ent C i.val j.val % 13) :
    mat C = mat B + 1 := by
  rw [← mat_ID]
  ext i j
  have h2 := (ZMod.natCast_eq_natCast_iff' _ _ 13).2 (h i.v j.v)
  push_cast at h2
  exact h2.symm

theorem CD_eq : mat CD = mat BD + 1 := mat_succ _ _ (by decide +kernel)
theorem CY_eq : mat CY = mat BY + 1 := mat_succ _ _ (by decide +kernel)

end OMA.TSolvCE

namespace OMA.TSolvCE
open OMA.S_arxiv_2511_16403_c2
open Matrix

/-! The conjugation a -> a^4 and the action of T on Hermitian matrices. -/

instance : StarRing F16 where
  star a := (a * a) * (a * a)
  star_involutive a := by
    have h : ∀ i : Fin 16, (((⟨i⟩ * ⟨i⟩) * (⟨i⟩ * ⟨i⟩)) * ((⟨i⟩ * ⟨i⟩) * (⟨i⟩ * ⟨i⟩))) *
        (((⟨i⟩ * ⟨i⟩) * (⟨i⟩ * ⟨i⟩)) * ((⟨i⟩ * ⟨i⟩) * (⟨i⟩ * ⟨i⟩))) = (⟨i⟩ : F16) := by
      decide +kernel
    exact h a.v
  star_mul a b := by
    change (a * b * (a * b)) * (a * b * (a * b)) = ((b * b) * (b * b)) * ((a * a) * (a * a))
    ring
  star_add a b := by
    have h : ∀ i j : Fin 16, (((⟨i⟩ + ⟨j⟩) * (⟨i⟩ + ⟨j⟩)) * ((⟨i⟩ + ⟨j⟩) * (⟨i⟩ + ⟨j⟩)) : F16) =
        (⟨i⟩ * ⟨i⟩) * (⟨i⟩ * ⟨i⟩) + (⟨j⟩ * ⟨j⟩) * (⟨j⟩ * ⟨j⟩) := by decide +kernel
    exact h a.v b.v

abbrev X2 := Matrix (Fin 2) (Fin 2) F16

def act (g : T) (X : X2) : X2 := g.1 * X * (g.1)ᴴ

theorem act_mul (g h : T) (X : X2) : act (g * h) X = act g (act h X) := by
  unfold act
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem act_add (g : T) (X Y : X2) : act g (X + Y) = act g X + act g Y := by
  unfold act
  rw [Matrix.mul_add, Matrix.add_mul]

theorem act_one (X : X2) : act 1 X = X := by
  unfold act
  simp

theorem act_herm (g : T) (X : X2) (h : Xᴴ = X) : (act g X)ᴴ = act g X := by
  unfold act
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, h,
    Matrix.mul_assoc]

/-! The coordinates of a Hermitian matrix in a symplectic basis. -/

theorem tA0_add : ∀ i j : Fin 16, tA0 (⟨i⟩ + ⟨j⟩) = tA0 ⟨i⟩ + tA0 ⟨j⟩ := by decide +kernel
theorem tA1_add : ∀ i j : Fin 16, tA1 (⟨i⟩ + ⟨j⟩) = tA1 ⟨i⟩ + tA1 ⟨j⟩ := by decide +kernel
theorem tA2_add : ∀ i j : Fin 16, tA2 (⟨i⟩ + ⟨j⟩) = tA2 ⟨i⟩ + tA2 ⟨j⟩ := by decide +kernel
theorem tB0_add : ∀ i j : Fin 16, tB0 (⟨i⟩ + ⟨j⟩) = tB0 ⟨i⟩ + tB0 ⟨j⟩ := by decide +kernel
theorem tB1_add : ∀ i j : Fin 16, tB1 (⟨i⟩ + ⟨j⟩) = tB1 ⟨i⟩ + tB1 ⟨j⟩ := by decide +kernel
theorem tB2_add : ∀ i j : Fin 16, tB2 (⟨i⟩ + ⟨j⟩) = tB2 ⟨i⟩ + tB2 ⟨j⟩ := by decide +kernel

def al (X : X2) : F16 := tA0 (X 0 0) + tA1 (X 0 1) + tA2 (X 1 1)
def be (X : X2) : F16 := tB0 (X 0 0) + tB1 (X 0 1) + tB2 (X 1 1)

theorem al_add (X Y : X2) : al (X + Y) = al X + al Y := by
  have h0 : tA0 (X 0 0 + Y 0 0) = tA0 (X 0 0) + tA0 (Y 0 0) := tA0_add _ _
  have h1 : tA1 (X 0 1 + Y 0 1) = tA1 (X 0 1) + tA1 (Y 0 1) := tA1_add _ _
  have h2 : tA2 (X 1 1 + Y 1 1) = tA2 (X 1 1) + tA2 (Y 1 1) := tA2_add _ _
  unfold al
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, h0, h1, h2]
  ring

theorem be_add (X Y : X2) : be (X + Y) = be X + be Y := by
  have h0 : tB0 (X 0 0 + Y 0 0) = tB0 (X 0 0) + tB0 (Y 0 0) := tB0_add _ _
  have h1 : tB1 (X 0 1 + Y 0 1) = tB1 (X 0 1) + tB1 (Y 0 1) := tB1_add _ _
  have h2 : tB2 (X 1 1 + Y 1 1) = tB2 (X 1 1) + tB2 (Y 1 1) := tB2_add _ _
  unfold be
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, h0, h1, h2]
  ring

/-- Each pair (a, b) belongs to a Hermitian matrix. -/
def iX (a b : F16) : X2 := !![ia1 a + ia2 b, ib1 a + ib2 b; star (ib1 a + ib2 b), id1 a + id2 b]

theorem iX_ok : ∀ i j : Fin 16, (iX ⟨i⟩ ⟨j⟩)ᴴ = iX ⟨i⟩ ⟨j⟩ ∧ al (iX ⟨i⟩ ⟨j⟩) = ⟨i⟩ ∧
    be (iX ⟨i⟩ ⟨j⟩) = ⟨j⟩ := by decide +kernel

/-! Products with the monomial matrices P a b. -/

theorem sgn_add' : ∀ i j : Fin 16, sgn (⟨i⟩ + ⟨j⟩) = sgn ⟨i⟩ * sgn ⟨j⟩ := by decide +kernel
theorem sgn_sq' : ∀ i : Fin 16, sgn ⟨i⟩ * sgn ⟨i⟩ = 1 := by decide +kernel

theorem swap_add (i k a : F16) : i = k + a ↔ k = i + a := by
  have h := F16.add_self a
  constructor
  · intro e; rw [e, add_assoc, h, add_zero]
  · intro e; rw [e, add_assoc, h, add_zero]

theorem mul_P (M : Matrix F16 F16 (ZMod 13)) (a b i j : F16) :
    (M * P a b) i j = M i (j + a) * sgn (b * j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (j + a)]
  · simp [P]
  · intro k _ hk; simp [P, hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem P_mul (M : Matrix F16 F16 (ZMod 13)) (a b i j : F16) :
    (P a b * M) i j = sgn (b * (i + a)) * M (i + a) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (i + a)]
  · have h : i = i + a + a := (swap_add i (i + a) a).2 rfl
    simp only [P]
    rw [if_pos h]
  · intro k _ hk
    have h : ¬ i = k + a := fun e => hk ((swap_add i k a).1 e)
    simp only [P]
    rw [if_neg h, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem P_P (a b a' b' : F16) : P a b * P a' b' = sgn (b * a') • P (a + a') (b + b') := by
  ext i j
  rw [mul_P, Matrix.smul_apply]
  have e : (i = j + a' + a) ↔ (i = j + (a + a')) := by rw [add_assoc, add_comm a' a]
  have h1 : sgn (b * (j + a')) = sgn (b * j) * sgn (b * a') := by
    rw [mul_add]; exact sgn_add' _ _
  have h2 : sgn ((b + b') * j) = sgn (b * j) * sgn (b' * j) := by
    rw [add_mul]; exact sgn_add' _ _
  simp only [P, smul_eq_mul]
  by_cases h : i = j + (a + a')
  · rw [if_pos (e.2 h), if_pos h, h1, h2]; ring
  · rw [if_neg (fun q => h (e.1 q)), if_neg h]; ring

/-! U implements g on the Hermitian matrix X. -/

def good (U : Matrix F16 F16 (ZMod 13)) (g : T) (X : X2) : Prop :=
  ∃ c : ZMod 13, U * P (al X) (be X) = c • (P (al (act g X)) (be (act g X)) * U)

theorem good_add (U : Matrix F16 F16 (ZMod 13)) (g : T) (X Y : X2) (hX : good U g X)
    (hY : good U g Y) : good U g (X + Y) := by
  obtain ⟨c, hc⟩ := hX
  obtain ⟨d, hd⟩ := hY
  have e1 := P_P (al X) (be X) (al Y) (be Y)
  have e2 := P_P (al (act g X)) (be (act g X)) (al (act g Y)) (be (act g Y))
  have s1 : sgn (be X * al Y) * sgn (be X * al Y) = 1 := sgn_sq' _
  refine ⟨sgn (be X * al Y) * c * d * sgn (be (act g X) * al (act g Y)), ?_⟩
  rw [act_add, al_add, be_add, al_add, be_add]
  have e3 : P (al X + al Y) (be X + be Y) =
      sgn (be X * al Y) • (P (al X) (be X) * P (al Y) (be Y)) := by
    rw [e1, smul_smul, s1, one_smul]
  rw [e3, Matrix.mul_smul, ← Matrix.mul_assoc, hc, Matrix.smul_mul, Matrix.mul_assoc, hd,
    Matrix.mul_smul, ← Matrix.mul_assoc, e2, Matrix.smul_mul]
  simp only [smul_smul, mul_assoc]

theorem good_mul (U V : Matrix F16 F16 (ZMod 13)) (g h : T) (X : X2) (hV : good V h X)
    (hU : good U g (act h X)) : good (U * V) (g * h) X := by
  obtain ⟨c, hc⟩ := hV
  obtain ⟨d, hd⟩ := hU
  refine ⟨c * d, ?_⟩
  rw [Matrix.mul_assoc, hc, Matrix.mul_smul, ← Matrix.mul_assoc, hd, Matrix.smul_mul, act_mul,
    smul_smul, Matrix.mul_assoc]

/-! The three generators: check on 24 Hermitian matrices that span all of them. -/

def f4 (t : ℕ) : F16 := tab 30224 ⟨Fin.ofNat 16 t⟩

def cX (t : Fin 24) : X2 :=
  if t.val < 4 then !![f4 t.val, 0; 0, 0]
  else if t.val < 20 then !![0, ⟨Fin.ofNat 16 (t.val - 4)⟩; star (⟨Fin.ofNat 16 (t.val - 4)⟩ : F16), 0]
  else !![0, 0; 0, f4 (t.val - 20)]

def sN (b j : ℕ) : ℕ := if sT / 2 ^ (16 * b + j) % 2 = 0 then 1 else 12

theorem sN_ok : ∀ i j : Fin 16, ((sN i.val j.val : ℕ) : ZMod 13) = sgn (⟨i⟩ * ⟨j⟩) := by
  decide +kernel

def rel (N a b a' b' c : ℕ) : Prop := ∀ i j : Fin 16,
  (ent N i.val (Nat.xor j.val a) * sN b j.val) % 13 =
    (c * (sN b' (Nat.xor i.val a') * ent N (Nat.xor i.val a') j.val)) % 13

instance (N a b a' b' c : ℕ) : Decidable (rel N a b a' b' c) := by unfold rel; infer_instance

theorem add_v : ∀ i j : Fin 16, ((⟨i⟩ + ⟨j⟩ : F16)).v.val = Nat.xor i.val j.val := by decide +kernel

theorem good_of_rel (N : ℕ) (g : T) (X : X2) (c : ℕ)
    (h : rel N (al X).v.val (be X).v.val (al (act g X)).v.val (be (act g X)).v.val c) :
    good (mat N) g X := by
  refine ⟨(c : ZMod 13), ?_⟩
  ext i j
  rw [Matrix.smul_apply, mul_P, P_mul, smul_eq_mul]
  have h2 := (ZMod.natCast_eq_natCast_iff' _ _ 13).2 (h i.v j.v)
  have e1 := add_v j.v (al X).v
  have e2 := add_v i.v (al (act g X)).v
  rw [← e1, ← e2] at h2
  push_cast at h2
  rw [sN_ok, sN_ok] at h2
  exact h2

theorem gens_ok (N : ℕ) (g : T) (A B A' B' C : ℕ)
    (h1 : ∀ t : Fin 24, (al (cX t)).v.val = dgt A t.val ∧ (be (cX t)).v.val = dgt B t.val ∧
      (al (act g (cX t))).v.val = dgt A' t.val ∧ (be (act g (cX t))).v.val = dgt B' t.val)
    (h2 : ∀ t : Fin 24, rel N (dgt A t.val) (dgt B t.val) (dgt A' t.val) (dgt B' t.val) (dgt C t.val))
    (t : Fin 24) : good (mat N) g (cX t) := by
  apply good_of_rel N g (cX t) (dgt C t.val)
  obtain ⟨a, b, c, d⟩ := h1 t
  rw [a, b, c, d]
  exact h2 t

theorem diag_ok : ∀ i : Fin 16, star (⟨i⟩ : F16) = ⟨i⟩ → ∃ t : Fin 4, f4 t.val = ⟨i⟩ := by
  decide +kernel

theorem good_all (U : Matrix F16 F16 (ZMod 13)) (g : T) (h : ∀ t : Fin 24, good U g (cX t))
    (X : X2) (hX : Xᴴ = X) : good U g X := by
  have e00 : star (X 0 0) = X 0 0 := congrFun (congrFun hX 0) 0
  have e11 : star (X 1 1) = X 1 1 := congrFun (congrFun hX 1) 1
  have e10 : star (X 0 1) = X 1 0 := congrFun (congrFun hX 1) 0
  obtain ⟨t, ht⟩ := diag_ok (X 0 0).v e00
  obtain ⟨s, hs⟩ := diag_ok (X 1 1).v e11
  have h1 : good U g !![X 0 0, 0; 0, 0] := by
    have q := h ⟨t.val, by omega⟩
    have r : cX ⟨t.val, by omega⟩ = !![X 0 0, 0; 0, 0] := by
      unfold cX
      rw [if_pos t.isLt, ht]
    rw [r] at q; exact q
  have h2 : good U g !![0, X 0 1; X 1 0, 0] := by
    have q := h ⟨(X 0 1).v.val + 4, by omega⟩
    have r : cX ⟨(X 0 1).v.val + 4, by omega⟩ = !![0, X 0 1; X 1 0, 0] := by
      unfold cX
      have z : (⟨Fin.ofNat 16 ((X 0 1).v.val + 4 - 4)⟩ : F16) = X 0 1 := by
        have : Fin.ofNat 16 ((X 0 1).v.val + 4 - 4) = (X 0 1).v := by
          apply Fin.ext
          simp [Nat.mod_eq_of_lt (X 0 1).v.isLt]
        rw [this]
      simp only
      rw [if_neg (by omega), if_pos (by omega), z, e10]
    rw [r] at q; exact q
  have h3 : good U g !![0, 0; 0, X 1 1] := by
    have q := h ⟨s.val + 20, by omega⟩
    have r : cX ⟨s.val + 20, by omega⟩ = !![0, 0; 0, X 1 1] := by
      unfold cX
      simp only
      rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel, hs]
    rw [r] at q; exact q
  have h4 := good_add U g _ _ (good_add U g _ _ h1 h2) h3
  have h5 : !![X 0 0, 0; 0, 0] + !![0, X 0 1; X 1 0, 0] + !![0, 0; 0, X 1 1] = X := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h5] at h4
  exact h4

theorem good_w (X : X2) (hX : Xᴴ = X) : good (mat Uw) tw X :=
  good_all _ _ (gens_ok Uw tw aw bw aw' bw' cw (by decide +kernel) (by decide +kernel)) X hX
theorem good_u (X : X2) (hX : Xᴴ = X) : good (mat Uu) (uu 1) X :=
  good_all _ _ (gens_ok Uu (uu 1) au bu au' bu' cu (by decide +kernel) (by decide +kernel)) X hX
theorem good_d (X : X2) (hX : Xᴴ = X) : good (mat Ud) (dd th th_ne) X :=
  good_all _ _ (gens_ok Ud (dd th th_ne) ad bd ad' bd' cd (by decide +kernel) (by decide +kernel)) X hX

end OMA.TSolvCE

namespace OMA.TSolvCE
open OMA.S_arxiv_2511_16403_c2
open Matrix

abbrev Mat := Matrix F16 F16 (ZMod 13)

theorem finT : Finite T := by
  have h : Finite {A : Matrix (Fin 2) (Fin 2) F16 // A.det = 1} := inferInstance
  exact h

/-- The group of pairs (g, U) for which U implements g up to scalars. -/
def Mgp : Subgroup (T × Matˣ) where
  carrier := {x | ∀ X : X2, Xᴴ = X → good x.2.1 x.1 X}
  mul_mem' := by
    intro x y hx hy X hX
    exact good_mul x.2.1 y.2.1 x.1 y.1 X (hy X hX) (hx _ (act_herm _ _ hX))
  one_mem' := by
    intro X _
    refine ⟨1, ?_⟩
    change (1 : Mat) * P (al X) (be X) = (1 : ZMod 13) • (P (al (act 1 X)) (be (act 1 X)) * (1 : Mat))
    rw [act_one, one_smul, Matrix.one_mul, Matrix.mul_one]
  inv_mem' := by
    intro x hx
    haveI := finT
    have hpow : ∀ n : ℕ, ∀ X : X2, Xᴴ = X → good (x ^ (n + 1)).2.1 (x ^ (n + 1)).1 X := by
      intro n
      induction n with
      | zero => intro X hX; rw [zero_add, pow_one]; exact hx X hX
      | succ n ih =>
        intro X hX
        rw [pow_succ]
        exact good_mul _ _ _ _ X (hx X hX) (ih _ (act_herm _ _ hX))
    have hone : x ^ (Nat.card (T × Matˣ)) = 1 := pow_card_eq_one'
    have hinv : x⁻¹ = x ^ (Nat.card (T × Matˣ) - 1) := by
      apply inv_eq_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel Nat.card_pos, hone]
    have hinv2 : x⁻¹ = x ^ (Nat.card (T × Matˣ) - 1 + Nat.card (T × Matˣ) - 1 + 1) := by
      have h0 : 0 < Nat.card (T × Matˣ) := Nat.card_pos
      have e : Nat.card (T × Matˣ) - 1 + Nat.card (T × Matˣ) - 1 + 1 =
          (Nat.card (T × Matˣ) - 1) + Nat.card (T × Matˣ) := by omega
      rw [e, pow_add, hone, mul_one, hinv]
    intro X hX
    rw [hinv2]
    exact hpow _ X hX

def mkU (N V : ℕ) (h : mat N * mat V = mat ID) : Matˣ :=
  ⟨mat N, mat V, h.trans mat_ID, mul_eq_one_comm.1 (h.trans mat_ID)⟩

def gw : Mgp := ⟨(tw, mkU Uw Vw m_Uw_Vw), fun X hX => good_w X hX⟩
def gu : Mgp := ⟨(uu 1, mkU Uu Vu m_Uu_Vu), fun X hX => good_u X hX⟩
def gd : Mgp := ⟨(dd th th_ne, mkU Ud Vd m_Ud_Vd), fun X hX => good_d X hX⟩

def pM : Mgp →* T := (MonoidHom.fst T Matˣ).comp Mgp.subtype
def sM : Mgp →* Matˣ := (MonoidHom.snd T Matˣ).comp Mgp.subtype

theorem pM_surj : Function.Surjective pM := by
  rw [← MonoidHom.range_eq_top]
  exact T_gen _ ⟨gw, rfl⟩ ⟨gu, rfl⟩ (fun _ => ⟨gd, rfl⟩)

theorem ker_good : IsSolvable pM.ker ∧ ∀ p : ℕ, p.Prime → p ∣ Nat.card pM.ker → p = 2 ∨ p = 3 := by
  haveI := finT
  apply R_good (sM.comp pM.ker.subtype)
  · intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · have h1 : pM x.1 = 1 := x.2
      have h2 : pM y.1 = 1 := y.2
      exact h1.trans h2.symm
    · exact hxy
  · intro γ a b
    obtain ⟨h1, h2, h3⟩ := iX_ok a.v b.v
    obtain ⟨c, hc⟩ := γ.1.2 (iX a b) h1
    have h4 : γ.1.1.1 = 1 := γ.2
    rw [h4, act_one] at hc
    have h2' : al (iX a b) = a := h2
    have h3' : be (iX a b) = b := h3
    rw [h2', h3'] at hc
    exact ⟨c, hc⟩

theorem card_M : Nat.card Mgp = Nat.card pM.ker * 4080 := by
  rw [← pM.ker.card_mul_index, Subgroup.index_ker, MonoidHom.range_eq_top.2 pM_surj,
    Subgroup.card_top, T_card]

abbrev Vv := Multiplicative (F16 → ZMod 13)

def phi0 : Matˣ →* MulAut Vv where
  toFun U :=
    { toFun := fun v => Multiplicative.ofAdd (U.1.mulVec v.toAdd)
      invFun := fun v => Multiplicative.ofAdd ((U⁻¹).1.mulVec v.toAdd)
      left_inv := fun v => by
        have h : (U⁻¹).1 * U.1 = 1 := U.inv_mul
        change Multiplicative.ofAdd ((U⁻¹).1.mulVec (U.1.mulVec v.toAdd)) = v
        rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
        rfl
      right_inv := fun v => by
        have h : U.1 * (U⁻¹).1 = 1 := U.mul_inv
        change Multiplicative.ofAdd (U.1.mulVec ((U⁻¹).1.mulVec v.toAdd)) = v
        rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
        rfl
      map_mul' := fun v w => by
        change Multiplicative.ofAdd (U.1.mulVec (v.toAdd + w.toAdd)) = _
        rw [Matrix.mulVec_add]
        rfl }
  map_one' := by
    refine MulEquiv.ext fun v => ?_
    change Multiplicative.ofAdd ((1 : Mat).mulVec v.toAdd) = v
    rw [Matrix.one_mulVec]
    rfl
  map_mul' U W := by
    refine MulEquiv.ext fun v => ?_
    change Multiplicative.ofAdd ((U.1 * W.1).mulVec v.toAdd) =
      Multiplicative.ofAdd (U.1.mulVec (W.1.mulVec v.toAdd))
    rw [Matrix.mulVec_mulVec]

theorem fpf (B N C : ℕ) (h : mat B * mat N = mat C) (hC : mat C = mat B + 1) (U : Matˣ)
    (hU : U.1 = mat N) (v : Vv) (hv : phi0 U v = v) : v = 1 := by
  have h1 : (mat N).mulVec v.toAdd = v.toAdd := by rw [← hU]; exact hv
  have h2 : (mat B).mulVec ((mat N).mulVec v.toAdd) = (mat B).mulVec v.toAdd := by rw [h1]
  rw [Matrix.mulVec_mulVec, h, hC, Matrix.add_mulVec, Matrix.one_mulVec] at h2
  have h3 : v.toAdd = 0 := add_eq_left.1 h2
  exact h3

/-! Orders, computed in the monoid of pairs of matrices. -/

def lit (a b c d : ℕ) : X2 := !![⟨Fin.ofNat 16 a⟩, ⟨Fin.ofNat 16 b⟩; ⟨Fin.ofNat 16 c⟩, ⟨Fin.ofNat 16 d⟩]

def vM : Mgp →* X2 × Mat where
  toFun x := (x.1.1.1, x.1.2.1)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem vM_inj : Function.Injective vM := by
  intro x y h
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext (congrArg Prod.fst h)
  · exact Units.ext (congrArg Prod.snd h)

theorem lit_one : lit 1 0 0 1 = 1 := by decide +kernel

theorem gd_pow : vM gd ^ 12 = (lit 15 0 0 8, mat D12) ∧ vM gd ^ 60 = 1 := by
  have h1 : vM gd = (lit 2 0 0 9, mat Ud) := Prod.ext (by decide +kernel) rfl
  have h2 : vM gd ^ 2 = (lit 4 0 0 13, mat D2) := by
    rw [pow_two, h1]
    exact Prod.ext (by decide +kernel : lit 2 0 0 9 * lit 2 0 0 9 = lit 4 0 0 13) m_Ud_Ud
  have h3 : vM gd ^ 3 = (lit 8 0 0 15, mat D3) := by
    rw [pow_succ (vM gd) 2, h2, h1]
    exact Prod.ext (by decide +kernel : lit 4 0 0 13 * lit 2 0 0 9 = lit 8 0 0 15) m_D2_Ud
  have h6 : vM gd ^ 6 = (lit 12 0 0 10, mat D6) := by
    rw [show 6 = 3 + 3 from rfl, pow_add, h3]
    exact Prod.ext (by decide +kernel : lit 8 0 0 15 * lit 8 0 0 15 = lit 12 0 0 10) m_D3_D3
  have h12 : vM gd ^ 12 = (lit 15 0 0 8, mat D12) := by
    rw [show 12 = 6 + 6 from rfl, pow_add, h6]
    exact Prod.ext (by decide +kernel : lit 12 0 0 10 * lit 12 0 0 10 = lit 15 0 0 8) m_D6_D6
  have h24 : vM gd ^ 24 = (lit 10 0 0 12, mat D24) := by
    rw [show 24 = 12 + 12 from rfl, pow_add, h12]
    exact Prod.ext (by decide +kernel : lit 15 0 0 8 * lit 15 0 0 8 = lit 10 0 0 12) m_D12_D12
  have h48 : vM gd ^ 48 = (lit 8 0 0 15, mat D48) := by
    rw [show 48 = 24 + 24 from rfl, pow_add, h24]
    exact Prod.ext (by decide +kernel : lit 10 0 0 12 * lit 10 0 0 12 = lit 8 0 0 15) m_D24_D24
  refine ⟨h12, ?_⟩
  rw [show 60 = 48 + 12 from rfl, pow_add, h48, h12]
  exact Prod.ext ((by decide +kernel : lit 8 0 0 15 * lit 15 0 0 8 = lit 1 0 0 1).trans lit_one)
    (m_D48_D12.trans mat_ID)

theorem gy_pow : vM (gw * gd * gu) ^ 4 = (lit 5 4 3 6, mat Y4) ∧ vM (gw * gd * gu) ^ 68 = 1 := by
  have h1 : vM (gw * gd * gu) = (lit 0 9 2 2, mat Y1) := by
    have e1 : vM gw = (lit 0 1 1 0, mat Uw) := Prod.ext (by decide +kernel) rfl
    have e2 : vM gd = (lit 2 0 0 9, mat Ud) := Prod.ext (by decide +kernel) rfl
    have e3 : vM gu = (lit 1 1 0 1, mat Uu) := Prod.ext (by decide +kernel) rfl
    rw [map_mul, map_mul, e1, e2, e3]
    have e4 : ((lit 0 1 1 0, mat Uw) * (lit 2 0 0 9, mat Ud) : X2 × Mat) = (lit 0 9 2 0, mat Y0) :=
      Prod.ext (by decide +kernel : lit 0 1 1 0 * lit 2 0 0 9 = lit 0 9 2 0) m_Uw_Ud
    rw [e4]
    exact Prod.ext (by decide +kernel : lit 0 9 2 0 * lit 1 1 0 1 = lit 0 9 2 2) m_Y0_Uu
  have h2 : vM (gw * gd * gu) ^ 2 = (lit 1 1 4 5, mat Y2) := by
    rw [pow_two, h1]
    exact Prod.ext (by decide +kernel : lit 0 9 2 2 * lit 0 9 2 2 = lit 1 1 4 5) m_Y1_Y1
  have h4 : vM (gw * gd * gu) ^ 4 = (lit 5 4 3 6, mat Y4) := by
    rw [show 4 = 2 + 2 from rfl, pow_add, h2]
    exact Prod.ext (by decide +kernel : lit 1 1 4 5 * lit 1 1 4 5 = lit 5 4 3 6) m_Y2_Y2
  have h8 : vM (gw * gd * gu) ^ 8 = (lit 14 12 5 11, mat Y8) := by
    rw [show 8 = 4 + 4 from rfl, pow_add, h4]
    exact Prod.ext (by decide +kernel : lit 5 4 3 6 * lit 5 4 3 6 = lit 14 12 5 11) m_Y4_Y4
  have h16 : vM (gw * gd * gu) ^ 16 = (lit 2 9 2 0, mat Y16) := by
    rw [show 16 = 8 + 8 from rfl, pow_add, h8]
    exact Prod.ext (by decide +kernel : lit 14 12 5 11 * lit 14 12 5 11 = lit 2 9 2 0) m_Y8_Y8
  have h32 : vM (gw * gd * gu) ^ 32 = (lit 5 1 4 1, mat Y32) := by
    rw [show 32 = 16 + 16 from rfl, pow_add, h16]
    exact Prod.ext (by decide +kernel : lit 2 9 2 0 * lit 2 9 2 0 = lit 5 1 4 1) m_Y16_Y16
  have h64 : vM (gw * gd * gu) ^ 64 = (lit 6 4 3 5, mat Y64) := by
    rw [show 64 = 32 + 32 from rfl, pow_add, h32]
    exact Prod.ext (by decide +kernel : lit 5 1 4 1 * lit 5 1 4 1 = lit 6 4 3 5) m_Y32_Y32
  refine ⟨h4, ?_⟩
  rw [show 68 = 64 + 4 from rfl, pow_add, h64, h4]
  exact Prod.ext ((by decide +kernel : lit 6 4 3 5 * lit 5 4 3 6 = lit 1 0 0 1).trans lit_one)
    (m_Y64_Y4.trans mat_ID)

theorem exists_v : ∃ v : Vv, v ≠ 1 := by
  refine ⟨Multiplicative.ofAdd (fun _ => 1), fun h => ?_⟩
  have h1 : (1 : ZMod 13) = 0 := congrFun (congrArg Multiplicative.toAdd h) 0
  exact absurd h1 (by decide)

theorem order_of_fpf (q : ℕ) (hq : q.Prime) (m : Mgp) (h1 : vM m ^ q = 1)
    (h2 : ∀ v : Vv, phi0 (sM m) v = v → v = 1) : orderOf m = q := by
  haveI : Fact q.Prime := ⟨hq⟩
  apply orderOf_eq_prime
  · apply vM_inj
    rw [map_pow, h1, map_one]
  · intro h
    obtain ⟨v, hv⟩ := exists_v
    apply hv
    apply h2
    rw [h, map_one, map_one]
    rfl

theorem exists_M : ∃ (M : Type) (_ : Group M) (_ : Finite M) (V : Type) (_ : CommGroup V)
    (_ : Finite V) (φ : M →* MulAut V) (p : M →* T), Function.Surjective p ∧ IsSolvable p.ker ∧
    (∀ v : V, v ^ 13 = 1) ∧ Nontrivial V ∧
    ¬ 13 ∣ Nat.card M ∧ ¬ 25 ∣ Nat.card M ∧ ¬ 289 ∣ Nat.card M ∧
    (∃ m : M, orderOf m = 5 ∧ ∀ v, φ m v = v → v = 1) ∧
    (∃ m : M, orderOf m = 17 ∧ ∀ v, φ m v = v → v = 1) := by
  haveI := finT
  obtain ⟨hs, hp⟩ := ker_good
  have key : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → Nat.Coprime q (Nat.card pM.ker) := by
    intro q hq h2 h3
    rw [Nat.Prime.coprime_iff_not_dvd hq]
    intro h
    rcases hp q hq h with h | h
    · exact h2 h
    · exact h3 h
  refine ⟨Mgp, inferInstance, inferInstance, Vv, inferInstance, inferInstance, phi0.comp sM, pM,
    pM_surj, hs, ?_, ?_, ?_, ?_, ?_, ⟨gd ^ 12, ?_⟩, ⟨(gw * gd * gu) ^ 4, ?_⟩⟩
  · intro v
    have h : (13 : ℕ) • v.toAdd = 0 := by
      funext i
      have h13 : ((13 : ℕ) : ZMod 13) = 0 := ZMod.natCast_self 13
      change (13 : ℕ) • (v.toAdd i) = 0
      rw [nsmul_eq_mul, h13, zero_mul]
    exact h
  · obtain ⟨v, hv⟩ := exists_v
    exact ⟨v, 1, hv⟩
  · rw [card_M]
    intro h
    have h1 := (key 13 (by norm_num) (by norm_num) (by norm_num)).dvd_of_dvd_mul_left h
    revert h1; norm_num
  · rw [card_M]
    intro h
    have h1 := (Nat.Coprime.pow_left 2 (key 5 (by norm_num) (by norm_num)
      (by norm_num))).dvd_of_dvd_mul_left h
    revert h1; norm_num
  · rw [card_M]
    intro h
    have h1 := (Nat.Coprime.pow_left 2 (key 17 (by norm_num) (by norm_num)
      (by norm_num))).dvd_of_dvd_mul_left h
    revert h1; norm_num
  · have h2 : ∀ v : Vv, phi0 (sM (gd ^ 12)) v = v → v = 1 := by
      apply fpf BD D12 CD m_BD_D12 CD_eq
      have h3 := congrArg Prod.snd gd_pow.1
      rw [← map_pow] at h3
      exact h3
    refine ⟨order_of_fpf 5 (by norm_num) _ ?_ h2, h2⟩
    rw [map_pow, ← pow_mul]
    exact gd_pow.2
  · have h2 : ∀ v : Vv, phi0 (sM ((gw * gd * gu) ^ 4)) v = v → v = 1 := by
      apply fpf BY Y4 CY m_BY_Y4 CY_eq
      have h3 := congrArg Prod.snd gy_pow.1
      rw [← map_pow] at h3
      exact h3
    refine ⟨order_of_fpf 17 (by norm_num) _ ?_ h2, h2⟩
    rw [map_pow, ← pow_mul]
    exact gy_pow.2

end OMA.TSolvCE

namespace OMA.TSolvCE
open OMA.S_arxiv_2511_16403_c2

-- The group G, a semidirect product of V and M.

/-- In a finite group with p ∤ p^2-divisible order, every element of order p acts fixed point
freely once one does. (Sylow conjugacy.) -/
theorem fpf_all {M V : Type} [Group M] [Finite M] [CommGroup V] (φ : M →* MulAut V) (p : ℕ)
    (hp : p.Prime) (hp2 : ¬ p * p ∣ Nat.card M) (m0 : M) (h0 : orderOf m0 = p)
    (hf0 : ∀ v, φ m0 v = v → v = 1) (m : M) (hm : orderOf m = p) (v : V) (hv : φ m v = v) :
    v = 1 := by
  haveI := Fact.mk hp
  have hne : Nat.card M ≠ 0 := Nat.card_pos.ne'
  have hf1 : (Nat.card M).factorization p = 1 := by
    have h1 : p ^ 1 ∣ Nat.card M := by rw [pow_one, ← h0]; exact orderOf_dvd_natCard m0
    have h2 : ¬ p ^ 2 ∣ Nat.card M := by rw [sq]; exact hp2
    rw [hp.pow_dvd_iff_le_factorization hne] at h1 h2
    omega
  have hc0 : Nat.card (Subgroup.zpowers m0) = p ^ (Nat.card M).factorization p := by
    rw [Nat.card_zpowers, h0, hf1, pow_one]
  have hc : Nat.card (Subgroup.zpowers m) = p ^ (Nat.card M).factorization p := by
    rw [Nat.card_zpowers, hm, hf1, pow_one]
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq M (Sylow.ofCard (Subgroup.zpowers m0) hc0)
    (Sylow.ofCard (Subgroup.zpowers m) hc)
  have hmQ : m ∈ ((g • Sylow.ofCard (Subgroup.zpowers m0) hc0 : Sylow p M) : Subgroup M) := by
    rw [hg, Sylow.coe_ofCard]
    exact Subgroup.mem_zpowers m
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Sylow.coe_ofCard,
    MulAut.smul_def, MulAut.conj_inv_apply] at hmQ
  -- hmQ : g⁻¹ * m * g ∈ zpowers m0
  have hoy : orderOf (g⁻¹ * m * g) = p := by
    rw [← hm]
    refine (SemiconjBy.orderOf_eq g⁻¹ ?_).symm
    show g⁻¹ * m = g⁻¹ * m * g * g⁻¹
    group
  have heq : Subgroup.zpowers (g⁻¹ * m * g) = Subgroup.zpowers m0 := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hmQ)
    rw [Nat.card_zpowers, Nat.card_zpowers, hoy, h0]
  let w : V := φ g⁻¹ v
  let Fix : Subgroup M :=
    { carrier := {x | φ x w = w}
      mul_mem' := by
        intro a b ha hb
        change φ a w = w at ha
        change φ b w = w at hb
        change φ (a * b) w = w
        rw [map_mul, MulAut.mul_apply, hb, ha]
      one_mem' := by
        change φ 1 w = w
        rw [map_one, MulAut.one_apply]
      inv_mem' := by
        intro a ha
        change φ a w = w at ha
        change φ a⁻¹ w = w
        calc φ a⁻¹ w = φ a⁻¹ (φ a w) := by rw [ha]
          _ = w := by rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply] }
  have hyF : g⁻¹ * m * g ∈ Fix := by
    change φ (g⁻¹ * m * g) (φ g⁻¹ v) = φ g⁻¹ v
    simp only [map_mul, MulAut.mul_apply]
    rw [← MulAut.mul_apply _ (φ g), ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply, hv]
  have hm0F : m0 ∈ Fix := by
    have h1 : m0 ∈ Subgroup.zpowers (g⁻¹ * m * g) := by rw [heq]; exact Subgroup.mem_zpowers m0
    exact Subgroup.zpowers_le.mpr hyF h1
  have hw : φ g⁻¹ v = 1 := hf0 w hm0F
  apply (φ g⁻¹).injective
  rw [hw, map_one]

theorem no_order_13p {M V : Type} [Group M] [Finite M] [CommGroup V] (φ : M →* MulAut V)
    (hV : ∀ v : V, v ^ 13 = 1) (h13 : ¬ 13 ∣ Nat.card M) (p : ℕ) (hp : p.Prime) (hp13 : p ≠ 13)
    (hfpf : ∀ m : M, orderOf m = p → ∀ v, φ m v = v → v = 1) (g : V ⋊[φ] M) :
    orderOf g ≠ 13 * p := by
  intro hg
  have pp13 : Nat.Prime 13 := by norm_num
  have hp2 := hp.two_le
  have hk13 : (g ^ p) ^ 13 = 1 := by
    rw [← pow_mul, mul_comm, ← hg, pow_orderOf_eq_one]
  have hh : (g ^ 13) ^ p = 1 := by
    rw [← pow_mul, ← hg, pow_orderOf_eq_one]
  have hk1 : g ^ p ≠ 1 := by
    intro h1
    have h2 := orderOf_dvd_of_pow_eq_one h1
    rw [hg] at h2
    have := Nat.le_of_dvd hp.pos h2
    omega
  have hh1 : g ^ 13 ≠ 1 := by
    intro h1
    have h2 := orderOf_dvd_of_pow_eq_one h1
    rw [hg] at h2
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  have hkr : (g ^ p).right = 1 := by
    have d1 : orderOf (SemidirectProduct.rightHom (g ^ p)) ∣ 13 :=
      orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hk13, map_one])
    rcases (Nat.dvd_prime pp13).mp d1 with h1 | h1
    · exact orderOf_eq_one_iff.mp h1
    · exfalso
      apply h13
      rw [← h1]
      exact orderOf_dvd_natCard _
  have hkl : g ^ p = SemidirectProduct.inl (g ^ p).left := by
    have := SemidirectProduct.inl_left_mul_inr_right (g ^ p)
    rw [hkr, map_one, mul_one] at this
    exact this.symm
  have hkl1 : (g ^ p).left ≠ 1 := fun h1 => hk1 (by rw [hkl, h1, map_one])
  have hhr : orderOf (g ^ 13).right = p := by
    have d1 : orderOf (SemidirectProduct.rightHom (g ^ 13)) ∣ p :=
      orderOf_dvd_of_pow_eq_one (by rw [← map_pow, hh, map_one])
    rcases (Nat.dvd_prime hp).mp d1 with h1 | h1
    · exfalso
      have hr : (g ^ 13).right = 1 := orderOf_eq_one_iff.mp h1
      have hl : g ^ 13 = SemidirectProduct.inl (g ^ 13).left := by
        have := SemidirectProduct.inl_left_mul_inr_right (g ^ 13)
        rw [hr, map_one, mul_one] at this
        exact this.symm
      have h3 : (g ^ 13) ^ 13 = 1 := by rw [hl, ← map_pow, hV, map_one]
      have d13 := orderOf_dvd_of_pow_eq_one h3
      have dp := orderOf_dvd_of_pow_eq_one hh
      rcases (Nat.dvd_prime pp13).mp d13 with h4 | h4
      · exact hh1 (orderOf_eq_one_iff.mp h4)
      · rw [h4] at dp
        rcases (Nat.dvd_prime hp).mp dp with h5 | h5
        · omega
        · exact hp13 h5.symm
    · exact h1
  have hc : g ^ 13 * g ^ p = g ^ p * g ^ 13 := (Commute.pow_pow_self g 13 p).eq
  have hconj : g ^ 13 * g ^ p * (g ^ 13)⁻¹ = g ^ p := by
    rw [hc, mul_inv_cancel_right]
  have key : (g ^ 13 * g ^ p * (g ^ 13)⁻¹).left = φ (g ^ 13).right (g ^ p).left := by
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.inv_left, hkr, mul_one, map_inv φ (g ^ 13).right,
      MulAut.apply_inv_self _ (φ (g ^ 13).right), mul_comm _ ((g ^ 13).left⁻¹), inv_mul_cancel_left]
  rw [hconj] at key
  exact hkl1 (hfpf _ hhr _ key.symm)

theorem two_in_ker {M : Type} [Group M] [Finite M] (p : M →* T) (hp : Function.Surjective p)
    (q : ℕ) (hq : q.Prime) (hqT : q ∣ Nat.card T) (z : M) (hz : p z = 1) (hzq : z ^ q = 1)
    (hz1 : z ≠ 1) : q * q ∣ Nat.card M := by
  have hcard : Nat.card M = Nat.card T * Nat.card p.ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup p.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective p hp).toEquiv]
  have hord : orderOf z = q := by
    rcases (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hzq) with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hz1
    · exact h
  have hzk : z ∈ p.ker := MonoidHom.mem_ker.mpr hz
  have hk : q ∣ Nat.card p.ker := by
    have := orderOf_dvd_natCard (⟨z, hzk⟩ : p.ker)
    rwa [Subgroup.orderOf_mk, hord] at this
  rw [hcard]
  exact Nat.mul_dvd_mul hqT hk

theorem exists_G : ∃ (G : Type) (_ : Group G) (_ : Finite G), TSolvable T G ∧ 5 ∣ Nat.card G ∧
    13 ∣ Nat.card G ∧ 17 ∣ Nat.card G ∧
    (∀ g : G, orderOf g ≠ 65) ∧ (∀ g : G, orderOf g ≠ 85) ∧ (∀ g : G, orderOf g ≠ 221) := by
  obtain ⟨M, _, _, V, _, _, φ, p, hp, hker, hV, hVn, h13, h25, h289, ⟨m5, hm5, hf5⟩,
    ⟨m17, hm17, hf17⟩⟩ := exists_M
  have pp5 : Nat.Prime 5 := by norm_num
  have pp13 : Nat.Prime 13 := by norm_num
  have pp17 : Nat.Prime 17 := by norm_num
  have hTc := T_card
  let q : V ⋊[φ] M →* T := p.comp SemidirectProduct.rightHom
  have hq : Function.Surjective q := hp.comp SemidirectProduct.rightHom_surjective
  have hcard : Nat.card (V ⋊[φ] M) = Nat.card V * Nat.card M := SemidirectProduct.card
  -- kernel of q is solvable: V by ker p
  have hqs : IsSolvable q.ker := by
    haveI : Group.IsSolvable p.ker := hker
    let g2 : q.ker →* p.ker :=
      MonoidHom.mk' (fun x => ⟨SemidirectProduct.rightHom x.1, x.2⟩)
        (fun x y => Subtype.ext (map_mul SemidirectProduct.rightHom x.1 y.1))
    let f1 : V →* q.ker :=
      MonoidHom.mk' (fun v => ⟨SemidirectProduct.inl v, by
          rw [MonoidHom.mem_ker]
          change p (SemidirectProduct.rightHom (SemidirectProduct.inl v)) = 1
          rw [SemidirectProduct.rightHom_inl, map_one]⟩)
        (fun v w => Subtype.ext (map_mul SemidirectProduct.inl v w))
    refine Group.isSolvable_of_ker_le_range f1 g2 ?_
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    have hx2 : SemidirectProduct.rightHom x.1 = 1 := congrArg Subtype.val hx
    have hx3 : x.1 ∈ (SemidirectProduct.inl : V →* V ⋊[φ] M).range := by
      rw [SemidirectProduct.range_inl_eq_ker_rightHom]
      exact MonoidHom.mem_ker.mpr hx2
    obtain ⟨v, hv⟩ := MonoidHom.mem_range.mp hx3
    exact MonoidHom.mem_range.mpr ⟨v, Subtype.ext hv⟩
  haveI := hVn
  haveI hfin : Finite (V ⋊[φ] M) := Finite.of_equiv (V × M) SemidirectProduct.equivProd.symm
  refine ⟨V ⋊[φ] M, inferInstance, hfin, tsolvable_of_hom q hq hqs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard]
    have h5M : 5 ∣ Nat.card M := by rw [← hm5]; exact orderOf_dvd_natCard m5
    exact Dvd.dvd.mul_left h5M _
  · rw [hcard]
    obtain ⟨v, hv⟩ := exists_ne (1 : V)
    have hov : orderOf v = 13 := by
      rcases (Nat.dvd_prime pp13).mp (orderOf_dvd_of_pow_eq_one (hV v)) with h | h
      · exact absurd (orderOf_eq_one_iff.mp h) hv
      · exact h
    have h13V : 13 ∣ Nat.card V := by rw [← hov]; exact orderOf_dvd_natCard v
    exact Dvd.dvd.mul_right h13V _
  · rw [hcard]
    have h17M : 17 ∣ Nat.card M := by rw [← hm17]; exact orderOf_dvd_natCard m17
    exact Dvd.dvd.mul_left h17M _
  · intro g
    have h25' : ¬ 5 * 5 ∣ Nat.card M := h25
    exact no_order_13p φ hV h13 5 pp5 (by norm_num)
      (fun m hm v hv => fpf_all φ 5 pp5 h25' m5 hm5 hf5 m hm v hv) g
  · intro g hg
    have hg85 : g ^ 85 = 1 := by rw [← hg, pow_orderOf_eq_one]
    let y := SemidirectProduct.rightHom g
    have hy85 : y ^ 85 = 1 := by
      change (SemidirectProduct.rightHom g) ^ 85 = 1
      rw [← map_pow, hg85, map_one]
    -- y ^ n = 1 forces g ^ (13 n) = 1
    have lift1 : ∀ n : ℕ, y ^ n = 1 → g ^ (n * 13) = 1 := by
      intro n hn
      have hr : (g ^ n).right = 1 := by
        change SemidirectProduct.rightHom (g ^ n) = 1
        rw [map_pow]
        exact hn
      have hl : g ^ n = SemidirectProduct.inl (g ^ n).left := by
        have := SemidirectProduct.inl_left_mul_inr_right (g ^ n)
        rw [hr, map_one, mul_one] at this
        exact this.symm
      rw [pow_mul, hl, ← map_pow, hV, map_one]
    rcases T_pow (p y) with h30 | h17
    · have hz : p (y ^ 30) = 1 := by rw [map_pow]; exact h30
      have hzq : (y ^ 30) ^ 17 = 1 := by
        rw [← pow_mul, show 30 * 17 = 85 * 6 by norm_num, pow_mul, hy85, one_pow]
      have hz1 : y ^ 30 ≠ 1 := by
        intro h1
        have := orderOf_dvd_of_pow_eq_one (lift1 30 h1)
        rw [hg] at this
        norm_num at this
      have := two_in_ker p hp 17 pp17 (by rw [hTc]; norm_num) _ hz hzq hz1
      exact h289 this
    · have hz : p (y ^ 17) = 1 := by rw [map_pow]; exact h17
      have hzq : (y ^ 17) ^ 5 = 1 := by
        rw [← pow_mul, show 17 * 5 = 85 by norm_num, hy85]
      have hz1 : y ^ 17 ≠ 1 := by
        intro h1
        have := orderOf_dvd_of_pow_eq_one (lift1 17 h1)
        rw [hg] at this
        norm_num at this
      have := two_in_ker p hp 5 pp5 (by rw [hTc]; norm_num) _ hz hzq hz1
      exact h25 this
  · intro g
    have h289' : ¬ 17 * 17 ∣ Nat.card M := h289
    exact no_order_13p φ hV h13 17 pp17 (by norm_num)
      (fun m hm v hv => fpf_all φ 17 pp17 h289' m17 hm17 hf17 m hm v hv) g

end OMA.TSolvCE

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2511_16403_c2.main) := by
  intro hmain
  haveI hT : Finite OMA.TSolvCE.T := Nat.finite_of_card_ne_zero (by rw [OMA.TSolvCE.T_card]; norm_num)
  obtain ⟨G, iG, iF, hTS, h5, h13, h17, h65, h85, h221⟩ := OMA.TSolvCE.exists_G
  have p5 : 5 ∈ OMA.S_arxiv_2511_16403_c2.primesOf G := ⟨by norm_num, h5⟩
  have p13 : 13 ∈ OMA.S_arxiv_2511_16403_c2.primesOf G := ⟨by norm_num, h13⟩
  have p17 : 17 ∈ OMA.S_arxiv_2511_16403_c2.primesOf G := ⟨by norm_num, h17⟩
  have a1 : (OMA.S_arxiv_2511_16403_c2.pgc G).Adj 5 13 :=
    (SimpleGraph.fromRel_adj _ _ _).2 ⟨by norm_num, Or.inl ⟨p5, p13, fun g hg => h65 g hg⟩⟩
  have a2 : (OMA.S_arxiv_2511_16403_c2.pgc G).Adj 5 17 :=
    (SimpleGraph.fromRel_adj _ _ _).2 ⟨by norm_num, Or.inl ⟨p5, p17, fun g hg => h85 g hg⟩⟩
  have a3 : (OMA.S_arxiv_2511_16403_c2.pgc G).Adj 13 17 :=
    (SimpleGraph.fromRel_adj _ _ _).2 ⟨by norm_num, Or.inl ⟨p13, p17, fun g hg => h221 g hg⟩⟩
  rcases hmain OMA.TSolvCE.T OMA.TSolvCE.T_simple OMA.TSolvCE.T_nc G hTS with ⟨hfree, _⟩ | hmodel
  · exact hfree {5, 13, 17} (SimpleGraph.is3Clique_triple_iff.2 ⟨a1, a2, a3⟩)
  · obtain ⟨A, K, H, iA, iK, iH, φ, fA, fK, fH, _, _, hH, hq, hKT, hpr, hgr⟩ := hmodel
    have hK : ¬ 13 ∣ Nat.card K := by
      intro h
      have h1 := (hKT 13 ⟨by norm_num, h⟩).2 5
        ⟨by norm_num, by rw [OMA.TSolvCE.T_card]; norm_num⟩
      exact h1 a1
    have hd : 13 ∈ OMA.S_arxiv_2511_16403_c2.primesOf (A ⋊[φ] (H × K)) := by
      rw [hpr]; exact p13
    obtain ⟨g, hg⟩ := OMA.TSolvCE.no_model φ hH hq hK hd.2
    rw [← hgr] at a1
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 a1).2 with h | h
    · exact h.2.2 g hg
    · exact h.2.2 g hg
