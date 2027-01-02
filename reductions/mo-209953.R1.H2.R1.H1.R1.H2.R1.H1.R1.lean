import OMAReductions.R_mo_209953_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# A commuting pair of Sylow generators, and primes close to the degree

Suppose an element of order `p` has a class of size prime to `q`. Then `G` has commuting
generators `z`, `w` of a Sylow `p`- and a Sylow `q`-subgroup. Take `p < q`.

* Every element commuting with both has class size prime to all primes `t` with `n / 2 < t ≤ q`,
  because its class size is that of a permutation fixing at least `q` points.
* If the centralizer of `w` has more than one Sylow `p`-subgroup, their number is one modulo
  every such prime `t < q`. If it has exactly one, the class of `z * w` is larger than that of
  `w` by a factor dividing every `t - 1`.
* These facts and Sylow counting leave no possible class sizes when `n ≤ q + 14`. This is a
  finite computation with the class sizes of the alternating groups of degree `151` to `300`.

What remains is the same question with `q + 14 < n`, in two cases, each with the facts above as
extra hypotheses. Nothing here uses the classification of finite simple groups, and the
remaining cases are not claimed.

The opening argument is not new. It was given on paper, for `n ≤ max p q + 4`, in the note of
24 December 2026, 16:45 UTC, on https://lefttosolve.com/p/mo-209953. Here `commuting` formalizes its
step (1), `fixing_model` its step (2) and `class_strict` its step (3), and the size test in `no_close`
extends its step (4) from `4` to `14`. The lemmas on a third prime (`omega_count`,
`index_dvd_third`) and the finite tables are added here.

The lemmas `class_mul_centralizer`, `class_eq_index`, `mem_sylow_of_order`, `inherited_cyclic` and
`central_derived_forces_nonabelian_sylow` are copied from
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-209953.R1.lean.

Source: https://lefttosolve.com/p/mo-209953 (note of 24 December 2026)

Credit: @MonMothma1ABY
-/

open OMA.S_mo_209953
open Subgroup
open scoped commutatorElement

namespace OMA.R_mo_209953_R1_H2_R1_H1_R1_H2_R1_H1_R1

private theorem class_mul_centralizer {G : Type*} [Group G] [Finite G] (x : G) :
    (conjugatesOf x).ncard * Nat.card (Subgroup.centralizer {x}) = Nat.card G := by
  classical
  let _ := Fintype.ofFinite G
  have he : MulAction.orbit (ConjAct G) x = conjugatesOf x :=
    ConjAct.orbit_eq_carrier_conjClasses x
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) x
  simp only [← Nat.card_eq_fintype_card] at h
  rw [he] at h
  rw [Subgroup.nat_card_centralizer_nat_card_stabilizer]
  exact h

private theorem class_eq_index {G : Type*} [Group G] [Finite G] (x : G) :
    (conjugatesOf x).ncard = (Subgroup.centralizer {x}).index :=
  Nat.eq_of_mul_eq_mul_right Nat.card_pos
    ((class_mul_centralizer x).trans (Subgroup.centralizer {x}).index_mul_card.symm)

private theorem mem_sylow_of_order {G : Type*} [Group G] {r : ℕ} {x : G}
    (hx : orderOf x = r) : ∃ P : Sylow r G, x ∈ P := by
  have hP : IsPGroup r (zpowers x) :=
    IsPGroup.of_card (n := 1) (by simp [hx])
  obtain ⟨P, h⟩ := hP.exists_le_sylow
  exact ⟨P, h (mem_zpowers x)⟩

private theorem inherited_cyclic {G : Type*} [Group G] {r : ℕ}
    (hcyc : ∀ P : Sylow r G, IsCyclic P) (H : Subgroup G) (P : Sylow r H) : IsCyclic P := by
  obtain ⟨Q, hQ⟩ := P.exists_comap_subtype_eq
  have _ := hcyc Q
  have h : Subgroup.map H.subtype P ≤ Q := hQ ▸ Subgroup.map_comap_le H.subtype Q
  let _ := Subgroup.isCyclic_of_le h
  exact isCyclic_of_surjective _ (Subgroup.equivMapOfInjective P H.subtype H.subtype_injective).symm.surjective

open scoped IsMulCommutative in
private theorem central_derived_forces_nonabelian_sylow {G : Type*} [Group G] [Finite G] {r : ℕ}
    (hr : r.Prime) (x : G) (hx : orderOf x = r) (hcent : x ∈ center G)
    (hcomm : x ∈ commutator G) (P : Sylow r G) : ¬ IsMulCommutative P := by
  intro habel
  let _ : Fact r.Prime := ⟨hr⟩
  let φ := MonoidHom.id P
  have ht : MonoidHom.transfer φ x = 1 :=
    Abelianization.commutator_subset_ker _ hcomm
  have hfix (k : ℕ) (g : G) (_ : g⁻¹ * x ^ k * g ∈ (P : Subgroup G)) :
      g⁻¹ * x ^ k * g = x ^ k := by
    rw [mul_assoc, ← Subgroup.mem_center_iff.mp ((center G).pow_mem hcent k) g, inv_mul_cancel_left]
  rw [MonoidHom.transfer_eq_pow φ x hfix] at ht
  have hpow : x ^ P.index = 1 := congrArg Subtype.val ht
  exact P.not_dvd_index (hx.symm.dvd.trans (orderOf_dvd_of_pow_eq_one hpow))

private theorem centralizer_gen {G : Type*} [Group G] (y : G) (R : Subgroup G)
    (h : zpowers y = R) : centralizer {y} = centralizer (R : Set G) := by
  subst h
  ext g
  rw [mem_centralizer_singleton_iff, mem_centralizer_iff]
  constructor
  · rintro hg _ ⟨k, rfl⟩
    exact ((show Commute g y from hg).zpow_right k).symm
  · intro hg
    exact (hg y (mem_zpowers y)).symm

/-- The class of a generator of a cyclic Sylow `r`-subgroup has size the number of Sylow
subgroups times a divisor of `r - 1`. -/
private theorem cyc_class {X : Type*} [Group X] [Finite X] {r : ℕ} (hr : r.Prime) (R : Sylow r X)
    (y : X) (hy : zpowers y = (R : Subgroup X)) :
    ∃ e, e ∣ r - 1 ∧ (conjugatesOf y).ncard = Nat.card (Sylow r X) * e := by
  have : Fact r.Prime := ⟨hr⟩
  have : IsCyclic R := by
    have : IsCyclic (zpowers y) := inferInstance
    exact isCyclic_of_surjective (MulEquiv.subgroupCongr hy) (MulEquiv.surjective _)
  let C := centralizer ((R : Subgroup X) : Set X)
  let N := normalizer ((R : Subgroup X) : Set X)
  have hCN : C ≤ N := centralizer_le_normalizer _
  have h1 : C.relIndex N * N.index = C.index := relIndex_mul_index hCN
  have hRC : (R : Subgroup X) ≤ C := le_centralizer_iff_isMulCommutative.mpr inferInstance
  have h2 : ¬ r ∣ C.index := fun h => R.not_dvd_index (h.trans (index_dvd_of_le hRC))
  have h3 : ¬ r ∣ C.relIndex N := fun h => h2 (h1 ▸ h.mul_right _)
  have h4 : C.relIndex N ∣ Nat.totient (Nat.card R) := by
    have h5 := Subgroup.index_ker (normalizerMonoidHom (R : Subgroup X))
    rw [normalizerMonoidHom_ker] at h5
    rw [← IsCyclic.card_mulAut]
    change (C.subgroupOf N).index ∣ _
    rw [h5]
    exact card_subgroup_dvd_card _
  refine ⟨C.relIndex N, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := R.isPGroup'.exists_card_eq
    have hk' : Nat.card R = r ^ k := hk
    rw [hk'] at h4
    rcases k with _ | k
    · have h6 : C.relIndex N = 1 := by simpa using h4
      rw [h6]; exact one_dvd _
    · rw [Nat.totient_prime_pow_succ hr] at h4
      exact ((hr.coprime_iff_not_dvd.mpr h3).symm.pow_right k).dvd_of_dvd_mul_left h4
  · rw [class_eq_index, centralizer_gen y _ hy, R.card_eq_index_normalizer, mul_comm]
    exact h1.symm

private theorem gen_in {G : Type*} [Group G] [Finite G] {r : ℕ} (hr : r.Prime)
    (hcyc : ∀ P : Sylow r G, IsCyclic P) (H : Subgroup G) (hH : ¬ r ∣ H.index) :
    ∃ y ∈ H, ∃ R : Sylow r G, zpowers y = (R : Subgroup G) := by
  have : Fact r.Prime := ⟨hr⟩
  let T : Sylow r H := default
  have hTp : IsPGroup r ((T : Subgroup H).map H.subtype) := T.isPGroup'.map _
  obtain ⟨S, hS⟩ := hTp.exists_le_sylow
  have hi : ¬ r ∣ ((T : Subgroup H).map H.subtype).index := by
    rw [index_map_subtype, hr.dvd_mul]
    exact fun h => h.elim T.not_dvd_index hH
  have hST : (S : Subgroup G) ≤ (T : Subgroup H).map H.subtype := by
    have h1 : ((T : Subgroup H).map H.subtype).relIndex S ∣ Nat.card S := relIndex_dvd_card _ _
    obtain ⟨k, hk⟩ := S.isPGroup'.exists_card_eq
    have hk' : Nat.card S = r ^ k := hk
    rw [hk'] at h1
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hr).mp h1
    have h2 := relIndex_dvd_index_of_le hS
    rcases j with _ | j
    · exact relIndex_eq_one.mp (by simpa using hj)
    · exact absurd ((dvd_pow_self r (Nat.succ_ne_zero j)).trans (hj ▸ h2)) hi
  have _ := hcyc S
  obtain ⟨⟨y, hyS⟩, hy⟩ := IsCyclic.exists_generator (α := S)
  refine ⟨y, ?_, S, ?_⟩
  · obtain ⟨t, -, ht⟩ := hST hyS
    exact ht ▸ t.2
  · apply le_antisymm (zpowers_le_of_mem hyS)
    intro u hu
    obtain ⟨k, hk⟩ := hy ⟨u, hu⟩
    exact ⟨k, congrArg Subtype.val hk⟩

private theorem gen_subtype {G : Type*} [Group G] {r : ℕ} (H : Subgroup G) (R : Sylow r G)
    (hR : (R : Subgroup G) ≤ H) (y : G) (hy : zpowers y = (R : Subgroup G)) (hyH : y ∈ H) :
    zpowers (⟨y, hyH⟩ : H) = (R.subtype hR : Subgroup H) := by
  rw [Sylow.coe_subtype]
  ext u
  rw [mem_subgroupOf, ← hy, mem_zpowers_iff, mem_zpowers_iff]
  exact exists_congr fun k => by rw [Subtype.ext_iff]; rfl

/-- If an element of order `p` is centralized by a Sylow `q`-subgroup, then some Sylow
`p`-subgroup centralizes some Sylow `q`-subgroup. -/
private theorem commuting {G : Type*} [Group G] [Finite G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hpq : ¬ p ∣ q - 1) (hcp : ∀ P : Sylow p G, IsCyclic P)
    (hcq : ∀ P : Sylow q G, IsCyclic P)
    (x : G) (hx : orderOf x = p) (hqx : ¬ q ∣ (conjugatesOf x).ncard) :
    ∃ z w : G, Commute z w ∧ (∃ P : Sylow p G, zpowers z = (P : Subgroup G)) ∧
      ∃ Q : Sylow q G, zpowers w = (Q : Subgroup G) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  rw [class_eq_index] at hqx
  obtain ⟨w, hwX, Q, hwQ⟩ := gen_in hq hcq (centralizer {x}) hqx
  obtain ⟨P, hxP⟩ := mem_sylow_of_order hx
  have _ := hcp P
  let X := centralizer {x}
  have hPX : (P : Subgroup G) ≤ X := by
    intro g hg
    have h1 : (P : Subgroup G) ≤ centralizer ((P : Subgroup G) : Set G) :=
      le_centralizer_iff_isMulCommutative.mpr inferInstance
    exact mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp (h1 hg) x hxP).symm
  have hQX : (Q : Subgroup G) ≤ X := hwQ ▸ zpowers_le_of_mem hwX
  have hpX : ¬ p ∣ X.index := fun h => P.not_dvd_index (h.trans (index_dvd_of_le hPX))
  let P' : Sylow p X := P.subtype hPX
  let Q' : Sylow q X := Q.subtype hQX
  have : IsCyclic P' := inherited_cyclic hcp X P'
  have hxX : x ∈ X := hPX hxP
  have hN : normalizer ((P' : Subgroup X) : Set X) ≤ centralizer ((P' : Subgroup X) : Set X) := by
    rcases Sylow.normalizer_le_centralizer_or_le_commutator P' with h | h
    · exact h
    · exfalso
      have hxP' : (⟨x, hxX⟩ : X) ∈ (P' : Subgroup X) := by
        change _ ∈ ((P.subtype hPX : Sylow p X) : Subgroup X)
        rw [Sylow.coe_subtype]
        exact hxP
      have hc : (⟨x, hxX⟩ : X) ∈ center X := Subgroup.mem_center_iff.mpr
        (fun g => Subtype.ext (mem_centralizer_singleton_iff.mp g.2))
      exact central_derived_forces_nonabelian_sylow hp _
        ((Subgroup.orderOf_mk x hxX).trans hx) hc (h hxP') P' inferInstance
  let f := MonoidHom.transferSylow P' hN
  let V := f.ker
  have hV : ¬ p ∣ Nat.card V := MonoidHom.not_dvd_card_ker_transferSylow P' hN
  have hQV : (Q' : Subgroup X) ≤ V := by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    obtain ⟨a, ha⟩ := Q'.isPGroup' ⟨g, hg⟩
    obtain ⟨b, hb⟩ := P'.isPGroup' (f g)
    have ha' : (f g) ^ q ^ a = 1 := by
      rw [← map_pow, show g ^ q ^ a = 1 from congrArg Subtype.val ha, map_one]
    have h1 : orderOf (f g) ∣ Nat.gcd (q ^ a) (p ^ b) :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ha') (orderOf_dvd_of_pow_eq_one hb)
    rw [Nat.Coprime.gcd_eq_one (((Nat.coprime_primes hq hp).mpr hne.symm).pow a b)] at h1
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h1)
  let N := normalizer ((Q' : Subgroup X) : Set X)
  have hsup : N ⊔ V = ⊤ := Sylow.normalizer_sup_eq_top' Q' hQV
  have hrel : V.relIndex N = V.index := by
    rw [← relIndex_sup_right N V, hsup, relIndex_top_right]
  have hidx : N.index ∣ Nat.card V := by
    obtain ⟨j, hj⟩ : V.index ∣ Nat.card N := hrel ▸ relIndex_dvd_card V N
    have h1 := N.index_mul_card.trans V.index_mul_card.symm
    rw [hj] at h1
    refine ⟨j, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero V.index_ne_zero_of_finite) ?_⟩
    rw [← h1]; ring
  have hw' := gen_subtype X Q hQX w hwQ hwX
  obtain ⟨e, he, hcl⟩ := cyc_class hq Q' ⟨w, hwX⟩ hw'
  rw [class_eq_index, Q'.card_eq_index_normalizer] at hcl
  have hpw : ¬ p ∣ (centralizer {(⟨w, hwX⟩ : X)}).index := by
    rw [hcl, hp.dvd_mul]
    exact fun h => h.elim (fun h => hV (h.trans hidx)) (fun h => hpq (h.trans he))
  obtain ⟨z, ⟨v, hv, rfl⟩, hz⟩ := gen_in hp hcp ((centralizer {(⟨w, hwX⟩ : X)}).map X.subtype) (by
    rw [index_map_subtype, hp.dvd_mul]
    exact fun h => h.elim hpw hpX)
  exact ⟨_, w, congrArg Subtype.val (mem_centralizer_singleton_iff.mp hv), hz, Q, hwQ⟩

private theorem map_sylow {G : Type*} [Group G] [Finite G] {r : ℕ} (hr : r.Prime)
    (H : Subgroup G) (hH : ¬ r ∣ H.index) (T : Sylow r H) :
    ∃ S : Sylow r G, (S : Subgroup G) = (T : Subgroup H).map H.subtype := by
  have : Fact r.Prime := ⟨hr⟩
  have hTp : IsPGroup r ((T : Subgroup H).map H.subtype) := T.isPGroup'.map _
  obtain ⟨S, hS⟩ := hTp.exists_le_sylow
  have hi : ¬ r ∣ ((T : Subgroup H).map H.subtype).index := by
    rw [index_map_subtype, hr.dvd_mul]
    exact fun h => h.elim T.not_dvd_index hH
  refine ⟨S, le_antisymm ?_ hS⟩
  have h1 : ((T : Subgroup H).map H.subtype).relIndex S ∣ Nat.card S := relIndex_dvd_card _ _
  obtain ⟨k, hk⟩ := S.isPGroup'.exists_card_eq
  have hk' : Nat.card S = r ^ k := hk
  rw [hk'] at h1
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hr).mp h1
  have h2 := relIndex_dvd_index_of_le hS
  rcases j with _ | j
  · exact relIndex_eq_one.mp (by simpa using hj)
  · exact absurd ((dvd_pow_self r (Nat.succ_ne_zero j)).trans (hj ▸ h2)) hi

private theorem coprime_orders {G : Type*} [Group G] [Finite G] {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hne : p ≠ q) (P : Sylow p G) (Q : Sylow q G) (z w : G)
    (hz : zpowers z = (P : Subgroup G)) (hw : zpowers w = (Q : Subgroup G)) :
    (orderOf z).Coprime (orderOf w) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨a, ha⟩ := P.isPGroup'.exists_card_eq
  obtain ⟨b, hb⟩ := Q.isPGroup'.exists_card_eq
  have ha' : orderOf z = p ^ a := by rw [← Nat.card_zpowers, hz]; exact ha
  have hb' : orderOf w = q ^ b := by rw [← Nat.card_zpowers, hw]; exact hb
  rw [ha', hb']
  exact ((Nat.coprime_primes hp hq).mpr hne).pow a b

private theorem centralizer_mul {G : Type*} [Group G] (z w : G) (hc : Commute z w)
    (ho : (orderOf z).Coprime (orderOf w)) :
    centralizer {z * w} = centralizer {z} ⊓ centralizer {w} := by
  have key : ∀ (a b : G), Commute a b → (orderOf a).Coprime (orderOf b) →
      ∀ g : G, Commute g (a * b) → Commute g a := by
    intro a b hab hco g hg
    obtain ⟨k, h1, h2⟩ := Nat.chineseRemainder hco 1 0
    have h3 : (a * b) ^ k = a := by
      rw [hab.mul_pow, (pow_eq_pow_iff_modEq).mpr h1, (pow_eq_pow_iff_modEq).mpr h2,
        pow_one, pow_zero, mul_one]
    have h4 := hg.pow_right k
    rwa [h3] at h4
  ext g
  rw [mem_inf, mem_centralizer_singleton_iff, mem_centralizer_singleton_iff,
    mem_centralizer_singleton_iff]
  constructor
  · intro hg
    exact ⟨key z w hc ho g hg, key w z hc.symm ho.symm g (hc.eq ▸ hg)⟩
  · rintro ⟨h1, h2⟩
    exact (show Commute g z from h1).mul_right (show Commute g w from h2)

/-- The class size of `z * w` is that of `w` times the class size of `z` inside the
centralizer of `w`. -/
private theorem quot_class {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (P : Sylow p G)
    (z w : G) (hz : zpowers z = (P : Subgroup G)) (hc : Commute z w)
    (ho : (orderOf z).Coprime (orderOf w)) :
    ∃ e, e ∣ p - 1 ∧ (conjugatesOf (z * w)).ncard =
      (conjugatesOf w).ncard * (Nat.card (Sylow p (centralizer {w})) * e) := by
  have hzw : z ∈ centralizer {w} := mem_centralizer_singleton_iff.mpr hc
  have hP : (P : Subgroup G) ≤ centralizer {w} := hz ▸ zpowers_le_of_mem hzw
  obtain ⟨e, he, h⟩ := cyc_class hp (P.subtype hP) ⟨z, hzw⟩ (gen_subtype _ P hP z hz hzw)
  refine ⟨e, he, ?_⟩
  rw [← h, class_eq_index, class_eq_index, class_eq_index, centralizer_mul z w hc ho,
    ← relIndex_mul_index (inf_le_right : centralizer {z} ⊓ centralizer {w} ≤ centralizer {w}),
    inf_relIndex_right, mul_comm]
  congr 1
  change ((centralizer {z}).subgroupOf (centralizer {w})).index = _
  congr 1
  ext g
  rw [mem_subgroupOf, mem_centralizer_singleton_iff, mem_centralizer_singleton_iff, Subtype.ext_iff]
  rfl

/-- A `q`-group normalizing a cyclic `p`-group centralizes it when `q` does not divide
`p * (p - 1)`. -/
private theorem normalizes_centralizes {G : Type*} [Group G] [Finite G] {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hne : p ≠ q) (hqp : ¬ q ∣ p - 1) (Q S : Subgroup G) (hQ : IsPGroup q Q)
    (hS : IsPGroup p S) [IsCyclic S] (h : Q ≤ normalizer (S : Set G)) :
    Q ≤ centralizer (S : Set G) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  intro u hu
  let f := normalizerMonoidHom S
  let u' : normalizer (S : Set G) := ⟨u, h hu⟩
  obtain ⟨a, ha⟩ := hQ ⟨u, hu⟩
  have h0 : u ^ q ^ a = 1 := congrArg Subtype.val ha
  have ha' : u' ^ q ^ a = 1 := Subtype.ext h0
  have h1 : orderOf (f u') ∣ q ^ a := orderOf_dvd_of_pow_eq_one (by rw [← map_pow, ha', map_one])
  have h2 : orderOf (f u') ∣ Nat.card (MulAut S) := orderOf_dvd_natCard _
  obtain ⟨k, hk⟩ := hS.exists_card_eq
  rw [IsCyclic.card_mulAut, hk] at h2
  have h3 : (q ^ a).Coprime (Nat.totient (p ^ k)) := by
    apply Nat.Coprime.pow_left
    rw [hq.coprime_iff_not_dvd]
    rcases k with _ | k
    · simpa using hq.one_lt.ne'
    · rw [Nat.totient_prime_pow_succ hp, hq.dvd_mul]
      exact fun h => h.elim (fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp
        (hq.dvd_of_dvd_pow h)).symm) hqp
  have h4 : f u' = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes h3 h1 h2)
  have h5 : u' ∈ f.ker := h4
  rw [normalizerMonoidHom_ker] at h5
  exact h5

/-- Counting fixed points of a Sylow `q`-subgroup on the Sylow `p`-subgroups. -/
private theorem sylow_count_mod {G : Type*} [Group G] [Finite G] {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hne : p ≠ q) (hqp : ¬ q ∣ p - 1) (hcp : ∀ P : Sylow p G, IsCyclic P)
    (w : G) (Q : Sylow q G) (hw : zpowers w = (Q : Subgroup G))
    (hi : ¬ p ∣ (centralizer {w}).index) :
    Nat.card (Sylow p G) ≡ Nat.card (Sylow p (centralizer {w})) [MOD q] := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have h1 := Q.isPGroup'.card_modEq_card_fixedPoints (Sylow p G)
  refine h1.trans ?_
  have hle : ∀ S : MulAction.fixedPoints Q (Sylow p G),
      ((S : Sylow p G) : Subgroup G) ≤ centralizer {w} := by
    intro S g hg
    have h2 := (Subgroup.sylow_mem_fixedPoints_iff (Q : Subgroup G)).mp S.2
    have _ := hcp (S : Sylow p G)
    have h3 := normalizes_centralizes hp hq hne hqp (Q : Subgroup G) ((S : Sylow p G) : Subgroup G)
      Q.isPGroup' (S : Sylow p G).isPGroup' h2
    have h4 := h3 (hw ▸ mem_zpowers w)
    exact mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp h4 g hg)
  have hb : Function.Bijective (fun S : MulAction.fixedPoints Q (Sylow p G) =>
      (S : Sylow p G).subtype (hle S)) := by
    constructor
    · intro S T h
      exact Subtype.ext (Sylow.subtype_injective h)
    · intro T
      obtain ⟨S, hS⟩ := map_sylow hp (centralizer {w}) hi T
      have hSle : (S : Subgroup G) ≤ centralizer {w} := by
        rw [hS]; exact map_subtype_le _
      have hfix : S ∈ MulAction.fixedPoints Q (Sylow p G) := by
        apply (Subgroup.sylow_mem_fixedPoints_iff (Q : Subgroup G)).mpr
        rw [← hw]
        refine le_trans (zpowers_le_of_mem ?_) (centralizer_le_normalizer _)
        exact mem_centralizer_iff.mpr fun g hg => mem_centralizer_singleton_iff.mp (hSle hg)
      refine ⟨⟨S, hfix⟩, Sylow.ext ?_⟩
      change ((S.subtype hSle : Sylow p (centralizer {w})) : Subgroup (centralizer {w})) = T
      rw [Sylow.coe_subtype, hS]
      exact comap_map_eq_self_of_injective (centralizer {w}).subtype_injective _
  rw [Nat.card_eq_of_bijective _ hb]

private theorem prime_sq_not_dvd_factorial {n r : ℕ} (hr : r.Prime)
    (hlo : r ≤ n) (hhi : n < 2 * r) : ¬ r ^ 2 ∣ n.factorial := by
  let _ : Fact r.Prime := ⟨hr⟩
  have he : r * 1 + (n - r) = n := by omega
  have hv := padicValNat_factorial_mul_add (p := r) (n := n - r) 1 (by omega)
  rw [he, padicValNat_factorial_mul] at hv
  simp only [Nat.factorial_one, padicValNat_one_right, zero_add] at hv
  rw [padicValNat_dvd_iff_le (Nat.factorial_ne_zero _), hv]
  decide

private theorem card_cent {n : ℕ} (u : Equiv.Perm (Fin n)) :
    Nat.card (centralizer {u}) = (n - u.cycleType.sum).factorial * ((u.cycleType).prod * ∏ k ∈ (u.cycleType).toFinset, ((u.cycleType).count k).factorial) := by
  rw [Equiv.Perm.nat_card_centralizer, Fintype.card_fin, mul_assoc]

private theorem moved_le {n : ℕ} (u : Equiv.Perm (Fin n)) : u.cycleType.sum ≤ n := by
  simpa using u.sum_cycleType_le

private theorem split_count (v : Multiset ℕ) (a : ℕ) :
    v = Multiset.replicate (v.count a) a + v.filter (fun x => ¬ x = a) := by
  rw [← Multiset.filter_eq' v a]
  exact (Multiset.filter_add_not _ v).symm

private theorem count_mul_le (v : Multiset ℕ) (a : ℕ) : v.count a * a ≤ v.sum := by
  have h := congrArg Multiset.sum (split_count v a)
  rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at h
  omega

private theorem prime_dvd_cent {n t : ℕ} (ht : t.Prime) (h2 : n < 2 * t)
    (u : Equiv.Perm (Fin n)) (h : t ∣ Nat.card (centralizer {u})) :
    t ≤ n - u.cycleType.sum ∨ t ∈ u.cycleType := by
  have hs := moved_le u
  rw [card_cent, ht.dvd_mul, ht.dvd_mul] at h
  rcases h with h | h | h
  · exact Or.inl (ht.dvd_factorial.mp h)
  · right
    obtain ⟨a, ha, k, hk⟩ := ht.prime.exists_mem_multiset_dvd h
    have h3 := Multiset.le_sum_of_mem ha
    have h4 := Equiv.Perm.two_le_of_mem_cycleType ha
    have hk1 : k = 1 := by
      by_contra hk1
      have hk2 : 2 ≤ k := by
        rcases k with _ | k
        · simp_all
        · omega
      have := Nat.mul_le_mul_left t hk2
      omega
    simpa [hk, hk1] using ha
  · exfalso
    obtain ⟨a, ha, hd⟩ := (ht.prime.dvd_finset_prod_iff _).mp h
    have h3 := ht.dvd_factorial.mp hd
    have h4 := Equiv.Perm.two_le_of_mem_cycleType (Multiset.mem_toFinset.mp ha)
    have h5 := count_mul_le u.cycleType a
    have h6 := Nat.mul_le_mul h3 h4
    omega

private theorem two_primes_cycle {n p q : ℕ} (hpq : p ≠ q) (hn : n < p + q)
    (u : Equiv.Perm (Fin n)) (h1 : p ∈ u.cycleType) (h2 : q ∈ u.cycleType) : False := by
  have h2' : q ∈ u.cycleType.erase p := (Multiset.mem_erase_of_ne hpq.symm).mpr h2
  have hsum := Multiset.le_sum_of_mem h2'
  have htot := moved_le u
  rw [← Multiset.cons_erase h1, Multiset.sum_cons] at htot
  omega

private theorem fixes_many {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hnp : n < 2 * p) (u : Equiv.Perm (Fin n))
    (h1 : p ∣ Nat.card (centralizer {u})) (h2 : q ∣ Nat.card (centralizer {u})) :
    q ≤ n - u.cycleType.sum := by
  have hs := moved_le u
  rcases prime_dvd_cent hq (by omega) u h2 with h | h
  · exact h
  · exfalso
    have h3 := Multiset.le_sum_of_mem h
    rcases prime_dvd_cent hp hnp u h1 with h' | h'
    · omega
    · exact two_primes_cycle hpq.ne (by omega) u h' h

private theorem alt_cent {n : ℕ} (hn : 2 ≤ n) (u : alternatingGroup (Fin n)) :
    ∃ i, (i = 1 ∨ i = 2) ∧
      Nat.card (centralizer {(u : Equiv.Perm (Fin n))}) = i * Nat.card (centralizer {u}) ∧
      (i = 1 → centralizer {(u : Equiv.Perm (Fin n))} ≤ alternatingGroup (Fin n)) := by
  have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let A := alternatingGroup (Fin n)
  let C := centralizer {(u : Equiv.Perm (Fin n))}
  have hC : centralizer {u} = C.subgroupOf A := by
    ext g
    rw [mem_subgroupOf, mem_centralizer_singleton_iff, mem_centralizer_singleton_iff, Subtype.ext_iff]
    rfl
  let e : C.subgroupOf A ≃ A.subgroupOf C :=
    { toFun := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩
      invFun := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : A.relIndex C ∣ 2 := by
    have h := relIndex_dvd_index_of_normal A C
    rwa [alternatingGroup.index_eq_two] at h
  refine ⟨A.relIndex C, (Nat.dvd_prime Nat.prime_two).mp h1, ?_, fun h => relIndex_eq_one.mp h⟩
  rw [hC, Nat.card_congr e]
  exact (A.subgroupOf C).index_mul_card.symm

private theorem two_mul_card_alt {n : ℕ} (hn : 2 ≤ n) :
    2 * Nat.card (alternatingGroup (Fin n)) = n.factorial := by
  have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have he := two_mul_nat_card_alternatingGroup (α := Fin n)
  rwa [Nat.card_perm, Nat.card_fin] at he

private theorem dvd_class_iff {n t : ℕ} (ht : t.Prime) (h2 : 2 < t) (htn : t ≤ n) (hnt : n < 2 * t)
    (u : alternatingGroup (Fin n)) :
    t ∣ (conjugatesOf u).ncard ↔ ¬ t ∣ Nat.card (centralizer {(u : Equiv.Perm (Fin n))}) := by
  have hA := two_mul_card_alt (n := n) (by omega)
  have hm := class_mul_centralizer u
  obtain ⟨i, hi, hc, -⟩ := alt_cent (by omega) u
  have hiff : t ∣ Nat.card (centralizer {(u : Equiv.Perm (Fin n))}) ↔ t ∣ Nat.card (centralizer {u}) := by
    rw [hc, ht.dvd_mul]
    refine or_iff_right fun h => ?_
    have := Nat.le_of_dvd (by omega) h
    omega
  rw [hiff]
  constructor
  · intro h3 h4
    apply prime_sq_not_dvd_factorial ht htn hnt
    rw [← hA, ← hm, pow_two]
    exact (Nat.mul_dvd_mul h3 h4).mul_left 2
  · intro h3
    have h5 : t ∣ 2 * Nat.card (alternatingGroup (Fin n)) := hA ▸ ht.dvd_factorial.mpr htn
    have h6 := (ht.dvd_mul.mp h5).resolve_left (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
    rw [← hm] at h6
    exact (ht.dvd_mul.mp h6).resolve_right h3

private theorem alt_fixes {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (h2 : 2 < p)
    (hnp : n < 2 * p) (hqn : q ≤ n) (u : alternatingGroup (Fin n))
    (h1 : ¬ p ∣ (conjugatesOf u).ncard) (h3 : ¬ q ∣ (conjugatesOf u).ncard) :
    q ≤ n - (u : Equiv.Perm (Fin n)).cycleType.sum := by
  rw [dvd_class_iff hp h2 (by omega) hnp, not_not] at h1
  rw [dvd_class_iff hq (by omega) hqn (by omega), not_not] at h3
  exact fixes_many hp hq hpq hnp _ h1 h3

private theorem alt_small_primes {n q t : ℕ} (ht : t.Prime) (htq : t ≤ q) (h2 : 2 < t) (hnt : n < 2 * t)
    (hqn : q ≤ n) (u : alternatingGroup (Fin n))
    (h : q ≤ n - (u : Equiv.Perm (Fin n)).cycleType.sum) : ¬ t ∣ (conjugatesOf u).ncard := by
  rw [dvd_class_iff ht h2 (by omega) hnt, not_not, card_cent]
  exact (ht.dvd_factorial.mpr (by omega)).mul_right _

private theorem exists_separating {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (h2 : 2 < p) (h2q : 2 < q) (hnp : n < 2 * p) (hpn : p ≤ n) (hnq : n < 2 * q) (hqn : q ≤ n) :
    ∃ u : alternatingGroup (Fin n), ¬ p ∣ (conjugatesOf u).ncard ∧ q ∣ (conjugatesOf u).ncard := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hA := two_mul_card_alt (n := n) (by omega)
  have h5 : p ∣ 2 * Nat.card (alternatingGroup (Fin n)) := hA ▸ hp.dvd_factorial.mpr hpn
  have h6 := (hp.dvd_mul.mp h5).resolve_left (fun h => by have := Nat.le_of_dvd (by omega) h; omega)
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' p h6
  have hu' : orderOf (u : Equiv.Perm (Fin n)) = p := (Subgroup.orderOf_coe u).trans hu
  have hpc : p ∣ Nat.card (centralizer {(u : Equiv.Perm (Fin n))}) := by
    have h7 := orderOf_dvd_natCard (⟨(u : Equiv.Perm (Fin n)), mem_centralizer_singleton_iff.mpr rfl⟩ :
      centralizer {(u : Equiv.Perm (Fin n))})
    rwa [Subgroup.orderOf_mk, hu'] at h7
  have hmem : p ∈ (u : Equiv.Perm (Fin n)).cycleType := by
    obtain ⟨k, hk⟩ := Equiv.Perm.cycleType_prime_order (σ := (u : Equiv.Perm (Fin n))) (hu'.symm ▸ hp)
    rw [hk, hu']
    exact Multiset.mem_replicate.mpr ⟨Nat.succ_ne_zero _, rfl⟩
  refine ⟨u, ?_, ?_⟩
  · rw [dvd_class_iff hp h2 hpn hnp, not_not]
    exact hpc
  · rw [dvd_class_iff hq h2q hqn hnq]
    intro h
    have h8 := Multiset.le_sum_of_mem hmem
    rcases prime_dvd_cent hq hnq _ h with h | h
    · omega
    · exact two_primes_cycle hpq (by omega) _ hmem h

/-- A class of the alternating group whose elements fix at least two points has the size of
the class in the symmetric group. -/
private theorem alt_size {n : ℕ} (hn : 2 ≤ n) (u : alternatingGroup (Fin n))
    (h : 2 ≤ n - (u : Equiv.Perm (Fin n)).cycleType.sum) :
    (conjugatesOf u).ncard * (((u : Equiv.Perm (Fin n)).cycleType).prod * ∏ k ∈ ((u : Equiv.Perm (Fin n)).cycleType).toFinset, (((u : Equiv.Perm (Fin n)).cycleType).count k).factorial) =
      n.descFactorial (u : Equiv.Perm (Fin n)).cycleType.sum := by
  have hA := two_mul_card_alt hn
  have hm := class_mul_centralizer u
  obtain ⟨i, hi, hc, hle⟩ := alt_cent hn u
  have hs := moved_le (u : Equiv.Perm (Fin n))
  have hi2 : i = 2 := by
    refine hi.resolve_left fun h1 => ?_
    have hsup : 1 < ((u : Equiv.Perm (Fin n)).supportᶜ).card := by
      rw [Finset.card_compl, Fintype.card_fin, ← Equiv.Perm.sum_cycleType]
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hsup
    have ha' : (u : Equiv.Perm (Fin n)) a = a := by simpa using ha
    have hb' : (u : Equiv.Perm (Fin n)) b = b := by simpa using hb
    have hcomm : Equiv.swap a b ∈ centralizer {(u : Equiv.Perm (Fin n))} := by
      apply mem_centralizer_singleton_iff.mpr
      have h9 := Equiv.mul_swap_eq_swap_mul (u : Equiv.Perm (Fin n)) a b
      rw [ha', hb'] at h9
      exact h9.symm
    have h10 := Equiv.Perm.mem_alternatingGroup.mp (hle h1 hcomm)
    rw [Equiv.Perm.sign_swap hab] at h10
    exact absurd h10 (by decide)
  rw [hi2, card_cent] at hc
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (n - (u : Equiv.Perm (Fin n)).cycleType.sum))
  rw [Nat.factorial_mul_descFactorial hs, ← hA, ← hm]
  calc _ = (conjugatesOf u).ncard * ((n - (u : Equiv.Perm (Fin n)).cycleType.sum).factorial *
        (((u : Equiv.Perm (Fin n)).cycleType).prod * ∏ k ∈ ((u : Equiv.Perm (Fin n)).cycleType).toFinset, (((u : Equiv.Perm (Fin n)).cycleType).count k).factorial)) := by ring
    _ = _ := by rw [hc]; ring

private theorem not_dvd_class {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (P : Sylow p G) (z g : G) (hz : zpowers z = (P : Subgroup G)) (hg : Commute g z) :
    ¬ p ∣ (conjugatesOf g).ncard := by
  have : Fact p.Prime := ⟨hp⟩
  have hle : (P : Subgroup G) ≤ centralizer {g} :=
    hz ▸ zpowers_le_of_mem (mem_centralizer_singleton_iff.mpr hg.symm)
  rw [class_eq_index]
  exact fun h => P.not_dvd_index (h.trans (index_dvd_of_le hle))

private theorem parity {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hn : 8 ≤ n)
    (hnp : n < 2 * p) (hqn : q < n) (hnq : n < 2 * q) : ¬ p ∣ q - 1 := by
  rintro ⟨k, hk⟩
  have hp2 := hp.eq_two_or_odd
  have hq2 := hq.eq_two_or_odd
  have hk2 : k < 2 := by
    by_contra h
    have := Nat.mul_le_mul_left p (not_lt.mp h)
    omega
  interval_cases k <;> omega

/-- An element commuting with both generators has the class size of a permutation fixing at
least `q` points. -/
private theorem fixing_model {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (h2 : 2 < p)
    (hnp : n < 2 * p) (hqn : q ≤ n) {G : Type} [Group G] [Finite G]
    (hN : classSizes G = classSizes (alternatingGroup (Fin n)))
    (P : Sylow p G) (Q : Sylow q G) (z w g : G) (hz : zpowers z = (P : Subgroup G))
    (hw : zpowers w = (Q : Subgroup G)) (hgz : Commute g z) (hgw : Commute g w) :
    ∃ u : alternatingGroup (Fin n), (conjugatesOf u).ncard = (conjugatesOf g).ncard ∧
      q ≤ n - (u : Equiv.Perm (Fin n)).cycleType.sum := by
  have hmem : (conjugatesOf g).ncard ∈ classSizes G := ⟨g, rfl⟩
  rw [hN] at hmem
  obtain ⟨u, hu⟩ := hmem
  refine ⟨u, hu, alt_fixes hp hq hpq h2 hnp hqn u ?_ ?_⟩
  · rw [hu]; exact not_dvd_class hp P z g hz hgz
  · rw [hu]; exact not_dvd_class hq Q w g hw hgw

/-- The two Sylow generators have different centralizers, in both directions. -/
private theorem class_strict {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (h2 : 2 < p) (h2q : 2 < q) (hnp : n < 2 * p) (hpn : p ≤ n) (hnq : n < 2 * q) (hqn : q ≤ n)
    {G : Type} [Group G] [Finite G]
    (hN : classSizes G = classSizes (alternatingGroup (Fin n)))
    (hcp : ∀ P : Sylow p G, IsCyclic P)
    (P : Sylow p G) (Q : Sylow q G) (z w : G) (hz : zpowers z = (P : Subgroup G))
    (hw : zpowers w = (Q : Subgroup G)) (hc : Commute z w) :
    (conjugatesOf z).ncard ≠ (conjugatesOf (z * w)).ncard := by
  intro heq
  have : Fact p.Prime := ⟨hp⟩
  rw [class_eq_index, class_eq_index,
    centralizer_mul z w hc (coprime_orders hp hq hpq P Q z w hz hw),
    ← relIndex_mul_index (inf_le_left : centralizer {z} ⊓ centralizer {w} ≤ centralizer {z})] at heq
  have h1 : (centralizer {z} ⊓ centralizer {w}).relIndex (centralizer {z}) = 1 := by
    have hpos : 0 < (centralizer {z}).index := Nat.pos_of_ne_zero index_ne_zero_of_finite
    exact (Nat.eq_of_mul_eq_mul_right hpos ((one_mul _).trans heq)).symm
  have hle := relIndex_eq_one.mp h1
  obtain ⟨u, hu1, hu2⟩ := exists_separating hp hq hpq h2 h2q hnp hpn hnq hqn
  have hmem : (conjugatesOf u).ncard ∈ classSizes (alternatingGroup (Fin n)) := ⟨u, rfl⟩
  rw [← hN] at hmem
  obtain ⟨y, hy⟩ := hmem
  rw [← hy, class_eq_index] at hu1
  obtain ⟨z0, hz0, P0, hP0⟩ := gen_in hp hcp (centralizer {y}) hu1
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P0 P
  have hzP : z ∈ ((g • P0 : Sylow p G) : Subgroup G) := by
    rw [hg, ← hz]; exact mem_zpowers z
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← hP0] at hzP
  have h3 : Commute y ((MulAut.conj g)⁻¹ • z) :=
    (mem_centralizer_singleton_iff.mp (zpowers_le_of_mem hz0 hzP) : _ * y = y * _).symm
  have h4 : Commute (g * y * g⁻¹) z := by
    have h5 := h3.map (MulAut.conj g).toMonoidHom
    have h6 : (MulAut.conj g).toMonoidHom ((MulAut.conj g)⁻¹ • z) = z :=
      smul_inv_smul (MulAut.conj g) z
    rw [h6] at h5
    exact h5
  have h7 : g * y * g⁻¹ ∈ centralizer {w} := (hle (mem_centralizer_singleton_iff.mpr h4)).2
  have h8 := not_dvd_class hq Q w _ hw (mem_centralizer_singleton_iff.mp h7)
  have h9 : IsConj y (g * y * g⁻¹) := isConj_iff.mpr ⟨g, rfl⟩
  rw [← h9.conjugatesOf_eq, hy] at h8
  exact h8 hu2

private theorem commute_of_coprime_pows {G : Type*} [Group G] {g h : G} {a b : ℕ}
    (hab : a.Coprime b) (h1 : Commute h (g ^ a)) (h2 : Commute h (g ^ b)) : Commute h g := by
  have h3 : ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hab.gcd_eq_one, Nat.cast_one]
  have h4 : (g ^ a) ^ (Nat.gcdA a b) * (g ^ b) ^ (Nat.gcdB a b) = g := by
    rw [← zpow_natCast g a, ← zpow_natCast g b, ← zpow_mul, ← zpow_mul, ← zpow_add, h3, zpow_one]
  have h5 := (h1.zpow_right (Nat.gcdA a b)).mul_right (h2.zpow_right (Nat.gcdB a b))
  rwa [h4] at h5

/-- Joining a Sylow generator to a commuting element: the common centralizer is the
centralizer of one element. -/
private theorem adjoin {G : Type*} [Group G] [Finite G] {q : ℕ} (hq : q.Prime) (Q : Sylow q G)
    (w g : G) (hw : zpowers w = (Q : Subgroup G)) (hg : Commute g w) :
    ∃ u, centralizer {u} = centralizer {g} ⊓ centralizer {w} := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨a, b, hb, hab⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos g).ne' q hq.ne_one
  have hcop : (q ^ a).Coprime b := (hq.coprime_iff_not_dvd.mpr hb).pow_left a
  have ho : (orderOf (g ^ q ^ a)).Coprime (orderOf w) := by
    obtain ⟨k, hk⟩ := Q.isPGroup'.exists_card_eq
    have hk' : orderOf w = q ^ k := by rw [← Nat.card_zpowers, hw]; exact hk
    rw [hk']
    have h1 : orderOf (g ^ q ^ a) ∣ b := by
      apply orderOf_dvd_of_pow_eq_one
      rw [← pow_mul, ← hab, pow_orderOf_eq_one]
    exact Nat.Coprime.coprime_dvd_left h1 ((hq.coprime_iff_not_dvd.mpr hb).symm.pow_right k)
  refine ⟨g ^ q ^ a * w, ?_⟩
  rw [centralizer_mul _ w (hg.pow_left _) ho]
  apply le_antisymm
  · rintro h ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have h1' : Commute h (g ^ q ^ a) := mem_centralizer_singleton_iff.mp h1
    have h2' : Commute h w := mem_centralizer_singleton_iff.mp h2
    have h3 : g ^ b ∈ (Q : Subgroup G) := by
      have h4 : IsPGroup q (zpowers (g ^ b)) := by
        obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hq).mp (show orderOf (g ^ b) ∣ q ^ a by
          apply orderOf_dvd_of_pow_eq_one
          rw [← pow_mul, mul_comm b, ← hab, pow_orderOf_eq_one])
        exact IsPGroup.of_card (n := j) (by rw [Nat.card_zpowers, hj])
      have h5 : zpowers (g ^ b) ⊓ normalizer ((Q : Subgroup G) : Set G) =
          zpowers (g ^ b) ⊓ (Q : Subgroup G) := h4.inf_normalizer_sylow Q
      have h6 : g ^ b ∈ normalizer ((Q : Subgroup G) : Set G) := by
        apply centralizer_le_normalizer
        rw [← centralizer_gen w _ hw]
        exact mem_centralizer_singleton_iff.mpr (hg.pow_left b)
      have h7 : g ^ b ∈ zpowers (g ^ b) ⊓ normalizer ((Q : Subgroup G) : Set G) := ⟨mem_zpowers _, h6⟩
      rw [h5] at h7
      exact h7.2
    rw [← hw] at h3
    obtain ⟨j, hj⟩ := h3
    have h8 : Commute h (g ^ b) := by
      have h9 := h2'.zpow_right j
      rwa [show w ^ j = g ^ b from hj] at h9
    exact mem_centralizer_singleton_iff.mpr (commute_of_coprime_pows hcop h1' h8)
  · rintro h ⟨h1, h2⟩
    exact ⟨mem_centralizer_singleton_iff.mpr
      ((show Commute h g from mem_centralizer_singleton_iff.mp h1).pow_right _), h2⟩

private theorem subsingleton_of_fixed {A X : Type*} [Group A] [Finite A]
    [MulAction A X] [Finite X] [Nonempty X] [MulAction.IsPretransitive A X]
    (hfixed : ∀ a : A, ∃ x : X, a • x = x) : Subsingleton X := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient A X)
  have hcard := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group A X
  let _ : Unique (MulAction.orbitRel.Quotient A X) :=
    ((MulAction.pretransitive_iff_unique_quotient_of_nonempty A X).mp inferInstance).some
  have hquot : Fintype.card (MulAction.orbitRel.Quotient A X) = 1 :=
    Fintype.card_unique
  rw [hquot, one_mul] at hcard
  by_contra hnon
  have _ := not_subsingleton_iff_nontrivial.mp hnon
  have pos (a : A) : 1 ≤ Fintype.card (MulAction.fixedBy X a) := by
    obtain ⟨x, hx⟩ := hfixed a
    exact Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
  have h1 : 1 < Fintype.card (MulAction.fixedBy X (1 : A)) := by
    simpa [MulAction.fixedBy_one_eq_univ] using Fintype.one_lt_card (α := X)
  have hlt := Finset.sum_lt_sum (s := (Finset.univ : Finset A))
    (fun a _ => pos a) ⟨1, Finset.mem_univ _, h1⟩
  have hleft : (∑ _a : A, (1 : ℕ)) = Fintype.card A := by simp
  rw [hleft, hcard] at hlt
  exact hlt.false

/-- A subgroup of a finite group that meets every conjugacy class is the whole group. -/
private theorem eq_top_of_conj {Y : Type*} [Group Y] [Finite Y] (H : Subgroup Y)
    (h : ∀ g : Y, ∃ y : Y, y * g * y⁻¹ ∈ H) : H = ⊤ := by
  apply QuotientGroup.subgroup_eq_top_of_subsingleton
  apply subsingleton_of_fixed (A := Y)
  intro g
  obtain ⟨y, hy⟩ := h g
  refine ⟨((y⁻¹ : Y) : Y ⧸ H), ?_⟩
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, eq_comm, QuotientGroup.eq]
  simpa [mul_assoc] using hy

private theorem model_third {n q t r : ℕ} (hq : q.Prime) (ht : t.Prime) (hr : r.Prime) (h2 : 2 < t)
    (h2r : 2 < r) (htq : t < q) (hrq : r ≤ q) (hnt : n < 2 * t) (hnr : n < 2 * r) (hqn : q ≤ n)
    {G : Type} [Group G] [Finite G]
    (hN : classSizes G = classSizes (alternatingGroup (Fin n))) (g : G)
    (h3 : ¬ t ∣ (conjugatesOf g).ncard) (h4 : ¬ q ∣ (conjugatesOf g).ncard) :
    ¬ r ∣ (conjugatesOf g).ncard := by
  have hmem : (conjugatesOf g).ncard ∈ classSizes G := ⟨g, rfl⟩
  rw [hN] at hmem
  obtain ⟨u, hu⟩ := hmem
  rw [← hu] at h3 h4 ⊢
  exact alt_small_primes hr hrq h2r hnr hqn u (alt_fixes ht hq htq h2 hnt hqn u h3 h4)

/-- The elements that centralize `w` and a Sylow `t`-subgroup commuting with `z` and `w`
also centralize `z`. -/
private theorem third_sylow {n p q t : ℕ} (hp : p.Prime) (hq : q.Prime) (ht : t.Prime)
    (h2 : 2 < p) (h2t : 2 < t) (hpq : p < q) (htq : t < q) (hnp : n < 2 * p) (hnt : n < 2 * t)
    (hqn : q ≤ n) {G : Type} [Group G] [Finite G]
    (hN : classSizes G = classSizes (alternatingGroup (Fin n)))
    (hcp : ∀ P : Sylow p G, IsCyclic P)
    (P : Sylow p G) (Q : Sylow q G) (R : Sylow t G) (z w : G) (hz : zpowers z = (P : Subgroup G))
    (hw : zpowers w = (Q : Subgroup G)) (hc : Commute z w)
    (hRz : (R : Subgroup G) ≤ centralizer {z}) (hRw : (R : Subgroup G) ≤ centralizer {w}) :
    centralizer {w} ⊓ centralizer ((R : Subgroup G) : Set G) ≤ centralizer {z} := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact t.Prime := ⟨ht⟩
  let Y := centralizer {w} ⊓ centralizer ((R : Subgroup G) : Set G)
  have hzY : z ∈ Y := ⟨mem_centralizer_singleton_iff.mpr hc,
    mem_centralizer_iff.mpr fun r hr => mem_centralizer_singleton_iff.mp (hRz hr)⟩
  have hPY : (P : Subgroup G) ≤ Y := hz ▸ zpowers_le_of_mem hzY
  suffices hH : (centralizer {z}).subgroupOf Y = ⊤ from subgroupOf_eq_top.mp hH
  apply eq_top_of_conj
  rintro ⟨g, hgw, hgR⟩
  have hgw' : Commute g w := mem_centralizer_singleton_iff.mp hgw
  obtain ⟨u, hu⟩ := adjoin hq Q w g hw hgw'
  have hwu : Commute u w := by
    have h1 : w ∈ centralizer {u} := by
      rw [hu]; exact ⟨mem_centralizer_singleton_iff.mpr hgw'.symm, mem_centralizer_singleton_iff.mpr rfl⟩
    exact (show Commute w u from mem_centralizer_singleton_iff.mp h1).symm
  have hRu : (R : Subgroup G) ≤ centralizer {u} := by
    rw [hu]
    intro r hr
    exact ⟨mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp hgR r hr), hRw hr⟩
  have hup : ¬ p ∣ (conjugatesOf u).ncard := by
    apply model_third hq ht hp h2t h2 htq hpq.le hnt hnp hqn hN
    · rw [class_eq_index]
      exact fun h => R.not_dvd_index (h.trans (index_dvd_of_le hRu))
    · exact not_dvd_class hq Q w u hw hwu
  rw [class_eq_index] at hup
  obtain ⟨z1, hz1, P1, hP1⟩ := gen_in hp hcp (centralizer {u}) hup
  have hz1u : Commute z1 u := mem_centralizer_singleton_iff.mp hz1
  have hz1' := hz1
  rw [hu] at hz1'
  have hz1w : Commute z1 w := mem_centralizer_singleton_iff.mp hz1'.2
  obtain ⟨v, hv⟩ := adjoin hp P1 z1 u hP1 hz1u.symm
  have hvz : Commute v z1 := by
    have h1 : z1 ∈ centralizer {v} := by
      rw [hv]; exact ⟨hz1, mem_centralizer_singleton_iff.mpr rfl⟩
    exact (show Commute z1 v from mem_centralizer_singleton_iff.mp h1).symm
  have hvw : Commute v w := by
    have h1 : w ∈ centralizer {v} := by
      rw [hv]
      exact ⟨mem_centralizer_singleton_iff.mpr hwu.symm, mem_centralizer_singleton_iff.mpr hz1w.symm⟩
    exact (show Commute w v from mem_centralizer_singleton_iff.mp h1).symm
  have hvt : ¬ t ∣ (conjugatesOf v).ncard :=
    model_third hq hp ht h2 h2t hpq htq.le hnp hnt hqn hN v (not_dvd_class hp P1 z1 v hP1 hvz)
      (not_dvd_class hq Q w v hw hvw)
  rw [class_eq_index] at hvt
  obtain ⟨S, hS⟩ := map_sylow ht (centralizer {v}) hvt default
  have hSv : (S : Subgroup G) ≤ centralizer {u} ⊓ centralizer {z1} := by
    rw [← hv, hS]; exact map_subtype_le _
  obtain ⟨c, hc'⟩ := MulAction.exists_smul_eq (centralizer {u}) (S.subtype (hSv.trans inf_le_left))
    (R.subtype hRu)
  let z2 : G := (c : G) * z1 * (c : G)⁻¹
  have hz2u : z2 ∈ centralizer {u} :=
    mul_mem (mul_mem c.2 hz1) (inv_mem c.2)
  have hz2R : z2 ∈ centralizer ((R : Subgroup G) : Set G) := by
    rw [mem_centralizer_iff]
    intro r hr
    have h1 : (⟨r, hRu hr⟩ : centralizer {u}) ∈
        ((c • (S.subtype (hSv.trans inf_le_left)) : Sylow t (centralizer {u})) :
          Subgroup (centralizer {u})) := by
      rw [hc', Sylow.coe_subtype]; exact hr
    rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Sylow.coe_subtype,
      mem_subgroupOf] at h1
    have h2 : (c : G)⁻¹ * r * (c : G) ∈ (S : Subgroup G) := by
      have h3 : ((((MulAut.conj c)⁻¹ • (⟨r, hRu hr⟩ : centralizer {u})) : centralizer {u}) : G) =
          (c : G)⁻¹ * r * (c : G) := by
        rw [← map_inv]
        change (((c⁻¹ * ⟨r, hRu hr⟩ * (c⁻¹)⁻¹ : centralizer {u})) : G) = _
        simp
      rwa [h3] at h1
    have h4 : (c : G)⁻¹ * r * (c : G) * z1 = z1 * ((c : G)⁻¹ * r * (c : G)) :=
      mem_centralizer_singleton_iff.mp (hSv h2).2
    change r * ((c : G) * z1 * (c : G)⁻¹) = (c : G) * z1 * (c : G)⁻¹ * r
    calc r * ((c : G) * z1 * (c : G)⁻¹) = (c : G) * ((c : G)⁻¹ * r * (c : G) * z1) * (c : G)⁻¹ := by group
      _ = (c : G) * (z1 * ((c : G)⁻¹ * r * (c : G))) * (c : G)⁻¹ := by rw [h4]
      _ = _ := by group
  rw [hu] at hz2u
  have hz2Y : z2 ∈ Y := ⟨hz2u.2, hz2R⟩
  have hP2 : zpowers z2 = (((c : G) • P1 : Sylow p G) : Subgroup G) := by
    rw [Sylow.coe_subgroup_smul, ← hP1]
    change _ = Subgroup.map (MulAut.conj (c : G)).toMonoidHom (zpowers z1)
    rw [MonoidHom.map_zpowers]
    rfl
  have hP2Y : (((c : G) • P1 : Sylow p G) : Subgroup G) ≤ Y := hP2 ▸ zpowers_le_of_mem hz2Y
  obtain ⟨y, hy⟩ := MulAction.exists_smul_eq Y (((c : G) • P1 : Sylow p G).subtype hP2Y) (P.subtype hPY)
  refine ⟨y, ?_⟩
  have h1 : (⟨z, hzY⟩ : Y) ∈ ((y • (((c : G) • P1 : Sylow p G).subtype hP2Y) : Sylow p Y) : Subgroup Y) := by
    rw [hy, Sylow.coe_subtype, mem_subgroupOf, ← hz]; exact mem_zpowers z
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Sylow.coe_subtype,
    mem_subgroupOf, ← hP2] at h1
  have h2 : (y : G)⁻¹ * z * (y : G) ∈ zpowers z2 := by
    have h3 : ((((MulAut.conj y)⁻¹ • (⟨z, hzY⟩ : Y)) : Y) : G) = (y : G)⁻¹ * z * (y : G) := by
      rw [← map_inv]
      change (((y⁻¹ * ⟨z, hzY⟩ * (y⁻¹)⁻¹ : Y)) : G) = _
      simp
    rwa [h3] at h1
  have h4 : (y : G)⁻¹ * z * (y : G) * g = g * ((y : G)⁻¹ * z * (y : G)) :=
    mem_centralizer_singleton_iff.mp (zpowers_le_of_mem hz2u.1 h2)
  rw [mem_subgroupOf, mem_centralizer_singleton_iff]
  change (y : G) * g * (y : G)⁻¹ * z = z * ((y : G) * g * (y : G)⁻¹)
  calc (y : G) * g * (y : G)⁻¹ * z = (y : G) * (g * ((y : G)⁻¹ * z * (y : G))) * (y : G)⁻¹ := by group
    _ = (y : G) * ((y : G)⁻¹ * z * (y : G) * g) * (y : G)⁻¹ := by rw [h4]
    _ = _ := by group

/-- The number of Sylow `p`-subgroups of the centralizer of `w` is one modulo every other prime
of the range below `q`. -/
private theorem omega_count {n p q t : ℕ} (hp : p.Prime) (hq : q.Prime) (ht : t.Prime) (hn : 8 ≤ n)
    (hpq : p < q) (htq : t < q) (htp : t ≠ p) (hnp : n < 2 * p) (hnt : n < 2 * t)
    (hqn : q < n) {G : Type} [Group G] [Finite G]
    (hN : classSizes G = classSizes (alternatingGroup (Fin n)))
    (hcp : ∀ P : Sylow p G, IsCyclic P)
    (P : Sylow p G) (Q : Sylow q G) (z w : G) (hz : zpowers z = (P : Subgroup G))
    (hw : zpowers w = (Q : Subgroup G)) (hc : Commute z w) :
    Nat.card (Sylow p (centralizer {w})) ≡ 1 [MOD t] := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact t.Prime := ⟨ht⟩
  have hco := coprime_orders hp hq hpq.ne P Q z w hz hw
  have h1 : ¬ t ∣ (conjugatesOf (z * w)).ncard :=
    model_third hq hp ht (by omega) (by omega) hpq htq.le hnp hnt hqn.le hN (z * w)
      (not_dvd_class hp P z _ hz ((Commute.refl z).mul_left hc.symm))
      (not_dvd_class hq Q w _ hw (hc.mul_left (Commute.refl w)))
  rw [class_eq_index] at h1
  obtain ⟨R, hR⟩ := map_sylow ht _ h1 default
  have hRle : (R : Subgroup G) ≤ centralizer {z} ⊓ centralizer {w} := by
    rw [← centralizer_mul z w hc hco, hR]; exact map_subtype_le _
  have hY := third_sylow hp hq ht (by omega) (by omega) hpq htq hnp hnt hqn.le hN hcp P Q R z w hz hw hc
    (hRle.trans inf_le_left) (hRle.trans inf_le_right)
  let C := centralizer {w}
  let R' : Sylow t C := R.subtype (hRle.trans inf_le_right)
  have hzC : z ∈ C := mem_centralizer_singleton_iff.mpr hc
  have hPC : (P : Subgroup G) ≤ C := hz ▸ zpowers_le_of_mem hzC
  let P' : Sylow p C := P.subtype hPC
  have hz' : zpowers (⟨z, hzC⟩ : C) = (P' : Subgroup C) := gen_subtype C P hPC z hz hzC
  refine (R'.isPGroup'.card_modEq_card_fixedPoints (Sylow p C)).trans ?_
  have hfix : ∀ S : Sylow p C, S ∈ MulAction.fixedPoints R' (Sylow p C) ↔ S = P' := by
    intro S
    constructor
    · intro hS
      have h2 := (Subgroup.sylow_mem_fixedPoints_iff (R' : Subgroup C)).mp hS
      have _ := inherited_cyclic hcp C S
      have h3 := normalizes_centralizes hp ht htp.symm (parity ht hp hn hnt (by omega) hnp)
        (R' : Subgroup C) (S : Subgroup C) R'.isPGroup' S.isPGroup' h2
      have h4 : (S : Subgroup C) ≤ normalizer ((P' : Subgroup C) : Set C) := by
        refine le_trans ?_ (centralizer_le_normalizer _)
        rw [← centralizer_gen _ _ hz']
        intro s hs
        have h5 : (s : G) ∈ centralizer {w} ⊓ centralizer ((R : Subgroup G) : Set G) := by
          refine ⟨s.2, mem_centralizer_iff.mpr fun r hr => ?_⟩
          have h6 : (⟨r, (hRle.trans inf_le_right) hr⟩ : C) ∈ (R' : Subgroup C) := by
            change _ ∈ ((R.subtype (hRle.trans inf_le_right) : Sylow t C) : Subgroup C)
            rw [Sylow.coe_subtype]; exact hr
          exact (congrArg Subtype.val (mem_centralizer_iff.mp (h3 h6) s hs)).symm
        exact mem_centralizer_singleton_iff.mpr
          (Subtype.ext (mem_centralizer_singleton_iff.mp (hY h5)))
      have h7 : (S : Subgroup C) ⊓ normalizer ((P' : Subgroup C) : Set C) =
          (S : Subgroup C) ⊓ (P' : Subgroup C) := S.isPGroup'.inf_normalizer_sylow P'
      rw [inf_eq_left.mpr h4] at h7
      have h8 : (S : Subgroup C) ≤ P' := by rw [h7]; exact inf_le_right
      exact Sylow.ext (S.is_maximal' P'.isPGroup' h8).symm
    · rintro rfl
      apply (Subgroup.sylow_mem_fixedPoints_iff (R' : Subgroup C)).mpr
      refine le_trans ?_ (centralizer_le_normalizer ((P' : Subgroup C) : Set C))
      rw [← centralizer_gen _ _ hz']
      intro r hr
      have h6 : (r : G) ∈ (R : Subgroup G) := by
        change _ ∈ ((R.subtype (hRle.trans inf_le_right) : Sylow t C) : Subgroup C) at hr
        rw [Sylow.coe_subtype] at hr; exact hr
      exact mem_centralizer_singleton_iff.mpr
        (Subtype.ext (mem_centralizer_singleton_iff.mp (hRle h6).1))
  have h9 : MulAction.fixedPoints R' (Sylow p C) = {P'} := Set.ext hfix
  rw [h9, Nat.card_unique]

private theorem class_sq {n t : ℕ} (ht : t.Prime) (htn : t ≤ n) (hnt : n < 2 * t)
    {G : Type} [Group G] [Finite G]
    (hN : classSizes G = classSizes (alternatingGroup (Fin n))) (g : G) :
    ¬ t ^ 2 ∣ (conjugatesOf g).ncard := by
  have hmem : (conjugatesOf g).ncard ∈ classSizes G := ⟨g, rfl⟩
  rw [hN] at hmem
  obtain ⟨u, hu⟩ := hmem
  intro h
  apply prime_sq_not_dvd_factorial ht htn hnt
  have hd : (conjugatesOf u).ncard ∣ Nat.card (alternatingGroup (Fin n)) :=
    Dvd.intro _ (class_mul_centralizer u)
  have hperm := (alternatingGroup (Fin n)).card_subgroup_dvd_card
  rw [Nat.card_perm, Nat.card_fin] at hperm
  rw [← hu] at h
  exact h.trans (hd.trans hperm)

/-- The common centralizer of `z` and `w` centralizes its Sylow `t`-subgroup. -/
private theorem third_central {n p q t : ℕ} (hp : p.Prime) (hq : q.Prime) (ht : t.Prime)
    (h2 : 2 < p) (h2t : 2 < t) (hpq : p < q) (htq : t < q) (hnp : n < 2 * p) (hnt : n < 2 * t)
    (hqn : q ≤ n) {G : Type} [Group G] [Finite G]
    (hN : classSizes G = classSizes (alternatingGroup (Fin n)))
    (P : Sylow p G) (Q : Sylow q G) (R : Sylow t G) (z w : G) (hz : zpowers z = (P : Subgroup G))
    (hw : zpowers w = (Q : Subgroup G)) (hc : Commute z w)
    (hRz : (R : Subgroup G) ≤ centralizer {z}) (hRw : (R : Subgroup G) ≤ centralizer {w}) :
    centralizer {z} ⊓ centralizer {w} ≤ centralizer ((R : Subgroup G) : Set G) := by
  have : Fact t.Prime := ⟨ht⟩
  let E := centralizer {z} ⊓ centralizer {w}
  have hRE : (R : Subgroup G) ≤ E := le_inf hRz hRw
  suffices hH : (centralizer ((R : Subgroup G) : Set G)).subgroupOf E = ⊤ from subgroupOf_eq_top.mp hH
  apply eq_top_of_conj
  rintro ⟨g, hgz, hgw⟩
  have hgz' : Commute g z := mem_centralizer_singleton_iff.mp hgz
  have hgw' : Commute g w := mem_centralizer_singleton_iff.mp hgw
  obtain ⟨u, hu⟩ := adjoin hq Q w g hw hgw'
  have hzu : Commute z u := by
    have h1 : z ∈ centralizer {u} := by
      rw [hu]
      exact ⟨mem_centralizer_singleton_iff.mpr hgz'.symm, mem_centralizer_singleton_iff.mpr hc⟩
    exact mem_centralizer_singleton_iff.mp h1
  obtain ⟨v, hv⟩ := adjoin hp P z u hz hzu.symm
  have hvz : Commute z v := by
    have h1 : z ∈ centralizer {v} := by
      rw [hv]; exact ⟨mem_centralizer_singleton_iff.mpr hzu, mem_centralizer_singleton_iff.mpr rfl⟩
    exact mem_centralizer_singleton_iff.mp h1
  have hvw : Commute w v := by
    have h1 : w ∈ centralizer {v} := by
      rw [hv, hu]
      exact ⟨⟨mem_centralizer_singleton_iff.mpr hgw'.symm, mem_centralizer_singleton_iff.mpr rfl⟩,
        mem_centralizer_singleton_iff.mpr hc.symm⟩
    exact mem_centralizer_singleton_iff.mp h1
  have hvt : ¬ t ∣ (conjugatesOf v).ncard :=
    model_third hq hp ht h2 h2t hpq htq.le hnp hnt hqn hN v (not_dvd_class hp P z v hz hvz.symm)
      (not_dvd_class hq Q w v hw hvw.symm)
  rw [class_eq_index] at hvt
  obtain ⟨S, hS⟩ := map_sylow ht (centralizer {v}) hvt default
  have hSv : (S : Subgroup G) ≤ (centralizer {g} ⊓ centralizer {w}) ⊓ centralizer {z} := by
    rw [← hu, ← hv, hS]; exact map_subtype_le _
  have hSE : (S : Subgroup G) ≤ E := fun s hs => ⟨(hSv hs).2, (hSv hs).1.2⟩
  obtain ⟨c, hc'⟩ := MulAction.exists_smul_eq E (S.subtype hSE) (R.subtype hRE)
  refine ⟨c, ?_⟩
  rw [mem_subgroupOf, mem_centralizer_iff]
  intro r hr
  have h1 : (⟨r, hRE hr⟩ : E) ∈ ((c • (S.subtype hSE) : Sylow t E) : Subgroup E) := by
    rw [hc', Sylow.coe_subtype]; exact hr
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Sylow.coe_subtype,
    mem_subgroupOf] at h1
  have h2 : (c : G)⁻¹ * r * (c : G) ∈ (S : Subgroup G) := by
    have h3 : ((((MulAut.conj c)⁻¹ • (⟨r, hRE hr⟩ : E)) : E) : G) = (c : G)⁻¹ * r * (c : G) := by
      rw [← map_inv]
      change (((c⁻¹ * ⟨r, hRE hr⟩ * (c⁻¹)⁻¹ : E)) : G) = _
      simp
    rwa [h3] at h1
  have h4 : (c : G)⁻¹ * r * (c : G) * g = g * ((c : G)⁻¹ * r * (c : G)) :=
    mem_centralizer_singleton_iff.mp (hSv h2).1.1
  change r * ((c : G) * g * (c : G)⁻¹) = (c : G) * g * (c : G)⁻¹ * r
  calc r * ((c : G) * g * (c : G)⁻¹) = (c : G) * ((c : G)⁻¹ * r * (c : G) * g) * (c : G)⁻¹ := by group
    _ = (c : G) * (g * ((c : G)⁻¹ * r * (c : G))) * (c : G)⁻¹ := by rw [h4]
    _ = _ := by group

/-- Orbit counting for a finite group acting on a finite `t`-group so that every element
outside the kernel `Z` fixes exactly one `t`-th of the points. -/
private theorem orbit_divisibility {C X : Type*} [Group C] [Finite C] [MulAction C X] [Finite X]
    {t k : ℕ} (ht : t.Prime) (hX : Nat.card X = t ^ k) (Z : Subgroup C)
    (hm : Z.index.Coprime t)
    (h1 : ∀ c ∈ Z, ∀ x : X, c • x = x)
    (h2 : ∀ c, c ∉ Z → Nat.card (MulAction.fixedBy X c) * t = Nat.card X) : Z.index ∣ t - 1 := by
  classical
  let _ := Fintype.ofFinite C
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient C X)
  have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group C X
  have hsum : (∑ c : C, Fintype.card (MulAction.fixedBy X c)) * t =
      Nat.card X * (Nat.card Z * t + (Nat.card C - Nat.card Z)) := by
    rw [Finset.sum_mul]
    have hpt : ∀ c : C, Fintype.card (MulAction.fixedBy X c) * t =
        Nat.card X * (if c ∈ Z then t else 1) := by
      intro c
      rw [← Nat.card_eq_fintype_card]
      by_cases hc : c ∈ Z
      · rw [if_pos hc]
        have h3 : MulAction.fixedBy X c = Set.univ := Set.eq_univ_of_forall fun x => h1 c hc x
        rw [h3, Nat.card_congr (Equiv.Set.univ X)]
      · rw [if_neg hc, mul_one, h2 c hc]
    rw [Finset.sum_congr rfl fun c _ => hpt c, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const,
      Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]
    have hZ : (Finset.univ.filter fun c : C => c ∈ Z).card = Nat.card Z := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hZ' : (Finset.univ.filter fun c : C => ¬ c ∈ Z).card = Nat.card C - Nat.card Z := by
      have h4 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset C)) (fun c => c ∈ Z)
      rw [hZ, Finset.card_univ, ← Nat.card_eq_fintype_card] at h4
      omega
    rw [hZ, hZ']
  rw [hb, ← Nat.card_eq_fintype_card (α := C), ← Z.index_mul_card] at hsum
  have hZpos : 0 < Nat.card Z := Nat.card_pos
  have hipos : 0 < Z.index := Nat.pos_of_ne_zero index_ne_zero_of_finite
  set o := Fintype.card (MulAction.orbitRel.Quotient C X)
  have h5 : Nat.card Z * t + (Z.index * Nat.card Z - Nat.card Z) =
      Nat.card Z * (t - 1 + Z.index) := by
    have h6 := ht.one_lt
    obtain ⟨i, hi⟩ : ∃ i, Z.index = i + 1 := ⟨Z.index - 1, by omega⟩
    obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [hi, hs, Nat.add_mul, one_mul, Nat.add_sub_cancel, Nat.add_sub_cancel]
    ring
  rw [h5, hX] at hsum
  have h7 : o * Z.index * t = t ^ k * (t - 1 + Z.index) := by
    apply Nat.eq_of_mul_eq_mul_left hZpos
    calc Nat.card Z * (o * Z.index * t) = o * (Z.index * Nat.card Z) * t := by ring
      _ = _ := hsum
      _ = _ := by ring
  have h8 : Z.index ∣ t ^ k * (t - 1 + Z.index) := h7 ▸ ⟨o * t, by ring⟩
  have h9 := (hm.pow_right k).dvd_of_dvd_mul_left h8
  exact (Nat.dvd_add_left (dvd_refl _)).mp h9

/-- If `P` is the only Sylow `p`-subgroup of the centralizer of `w`, then the index `m` of the
common centralizer divides `t - 1` for every other prime `t` of the range below `q`. -/
private theorem index_dvd_third {n p q t : ℕ} (hp : p.Prime) (hq : q.Prime) (ht : t.Prime) (hn : 8 ≤ n)
    (hpq : p < q) (htq : t < q) (htp : t ≠ p) (hnp : n < 2 * p) (hnt : n < 2 * t)
    (hqn : q < n) {G : Type} [Group G] [Finite G]
    (hN : classSizes G = classSizes (alternatingGroup (Fin n)))
    (hcp : ∀ P : Sylow p G, IsCyclic P)
    (P : Sylow p G) (Q : Sylow q G) (z w : G) (hz : zpowers z = (P : Subgroup G))
    (hw : zpowers w = (Q : Subgroup G)) (hc : Commute z w)
    (hone : Nat.card (Sylow p (centralizer {w})) = 1) :
    ((centralizer {z}).subgroupOf (centralizer {w})).index ∣ t - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact t.Prime := ⟨ht⟩
  have hco := coprime_orders hp hq hpq.ne P Q z w hz hw
  have h1 : ¬ t ∣ (conjugatesOf (z * w)).ncard :=
    model_third hq hp ht (by omega) (by omega) hpq htq.le hnp hnt hqn.le hN (z * w)
      (not_dvd_class hp P z _ hz ((Commute.refl z).mul_left hc.symm))
      (not_dvd_class hq Q w _ hw (hc.mul_left (Commute.refl w)))
  rw [class_eq_index] at h1
  obtain ⟨R, hR⟩ := map_sylow ht _ h1 default
  have hRle : (R : Subgroup G) ≤ centralizer {z} ⊓ centralizer {w} := by
    rw [← centralizer_mul z w hc hco, hR]; exact map_subtype_le _
  have hY := third_sylow hp hq ht (by omega) (by omega) hpq htq hnp hnt hqn.le hN hcp P Q R z w hz hw hc
    (hRle.trans inf_le_left) (hRle.trans inf_le_right)
  have hE := third_central hp hq ht (by omega) (by omega) hpq htq hnp hnt hqn.le hN P Q R z w hz hw hc
    (hRle.trans inf_le_left) (hRle.trans inf_le_right)
  let C := centralizer {w}
  have hRC : (R : Subgroup G) ≤ C := hRle.trans inf_le_right
  let R' : Sylow t C := R.subtype hRC
  have memR : ∀ c : C, c ∈ (R' : Subgroup C) ↔ (c : G) ∈ (R : Subgroup G) := by
    intro c
    change c ∈ ((R.subtype hRC : Sylow t C) : Subgroup C) ↔ _
    rw [Sylow.coe_subtype]; exact mem_subgroupOf
  have hzC : z ∈ C := mem_centralizer_singleton_iff.mpr hc
  have hPC : (P : Subgroup G) ≤ C := hz ▸ zpowers_le_of_mem hzC
  let P' : Sylow p C := P.subtype hPC
  have hz' : zpowers (⟨z, hzC⟩ : C) = (P' : Subgroup C) := gen_subtype C P hPC z hz hzC
  let Z : Subgroup C := (centralizer {z}).subgroupOf C
  have hZeq : Z = centralizer ((P' : Subgroup C) : Set C) := by
    rw [← centralizer_gen _ _ hz']
    ext g
    rw [mem_subgroupOf, mem_centralizer_singleton_iff, mem_centralizer_singleton_iff, Subtype.ext_iff]
    rfl
  have hPn : (P' : Subgroup C).Normal := by
    have _ : Subsingleton (Sylow p C) := (Nat.card_eq_one_iff_unique.mp hone).1
    exact Sylow.normal_of_subsingleton P'
  have hZn : Z.Normal := by rw [hZeq]; exact normal_centralizer
  have hZR : Z ≤ centralizer ((R' : Subgroup C) : Set C) := by
    intro g hg
    rw [mem_centralizer_iff]
    intro r hr
    exact Subtype.ext (mem_centralizer_iff.mp (hE ⟨hg, g.2⟩) r ((memR r).mp hr))
  have hRZ : (R' : Subgroup C) ≤ Z := fun r hr => (hRle ((memR r).mp hr)).1
  have hRn : (R' : Subgroup C).Normal := by
    constructor
    intro r hr c
    have h2 : c * r * c⁻¹ ∈ Z := hZn.conj_mem r (hRZ hr) c
    have h3 : IsPGroup t (zpowers (c * r * c⁻¹)) := by
      have h4 := (R'.isPGroup'.to_le (zpowers_le_of_mem hr : zpowers r ≤ (R' : Subgroup C))).map
        (MulAut.conj c).toMonoidHom
      rwa [MonoidHom.map_zpowers] at h4
    have h5 : zpowers (c * r * c⁻¹) ⊓ normalizer ((R' : Subgroup C) : Set C) =
        zpowers (c * r * c⁻¹) ⊓ (R' : Subgroup C) := h3.inf_normalizer_sylow R'
    have h6 : c * r * c⁻¹ ∈ zpowers (c * r * c⁻¹) ⊓ normalizer ((R' : Subgroup C) : Set C) :=
      ⟨mem_zpowers _, centralizer_le_normalizer _ (hZR h2)⟩
    rw [h5] at h6
    exact h6.2
  obtain ⟨k, hk⟩ := R'.isPGroup'.exists_card_eq
  have hk' : Nat.card (R' : Subgroup C) = t ^ k := hk
  have hcopr : Z.index.Coprime t := by
    rw [Nat.coprime_comm, ht.coprime_iff_not_dvd]
    exact fun h => R'.not_dvd_index (h.trans (index_dvd_of_le hRZ))
  let act : MulAction C (R' : Subgroup C) := MulAction.compHom _ (MulAut.conjNormal : C →* MulAut (R' : Subgroup C))
  have hact : ∀ (c : C) (r : (R' : Subgroup C)), ((c • r : (R' : Subgroup C)) : C) = c * r * c⁻¹ :=
    fun c r => MulAut.conjNormal_apply c r
  refine orbit_divisibility (X := (R' : Subgroup C)) ht hk' Z hcopr ?_ ?_
  · intro c hc x
    apply Subtype.ext
    rw [hact, ← mem_centralizer_iff.mp (hZR hc) x x.2, mul_inv_cancel_right]
  · intro c hcZ
    let B := centralizer {c}
    have hfix : Nat.card (MulAction.fixedBy (R' : Subgroup C) c) = Nat.card (B.subgroupOf (R' : Subgroup C)) := by
      apply Nat.card_congr
      refine Equiv.subtypeEquivRight fun x => ?_
      change c • x = x ↔ x ∈ B.subgroupOf (R' : Subgroup C)
      rw [Subtype.ext_iff, hact, mem_subgroupOf, mem_centralizer_singleton_iff, mul_inv_eq_iff_eq_mul]
      exact eq_comm
    have hcardR : Nat.card (R' : Subgroup C) =
        B.relIndex (R' : Subgroup C) * Nat.card (B.subgroupOf (R' : Subgroup C)) :=
      (B.subgroupOf (R' : Subgroup C)).index_mul_card.symm
    have hdvd : B.relIndex (R' : Subgroup C) ∣ t ^ k := hk' ▸ relIndex_dvd_card _ _
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow ht).mp hdvd
    have hj1 : j ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hj
      have h6 := relIndex_eq_one.mp hj
      apply hcZ
      apply hY
      refine ⟨c.2, mem_centralizer_iff.mpr fun r hr => ?_⟩
      have h7 : (⟨r, hRC hr⟩ : C) ∈ (R' : Subgroup C) := (memR _).mpr hr
      exact congrArg Subtype.val (mem_centralizer_singleton_iff.mp (h6 h7))
    have hj2 : j < 2 := by
      by_contra hj2
      obtain ⟨u, hu⟩ := adjoin hq Q w (c : G) hw (mem_centralizer_singleton_iff.mp c.2)
      apply class_sq ht (by omega) hnt hN u
      have hBidx : B.index ∣ (conjugatesOf u).ncard := by
        rw [class_eq_index, hu, ← relIndex_mul_index (inf_le_right :
          centralizer {(c : G)} ⊓ centralizer {w} ≤ centralizer {w}), inf_relIndex_right]
        have h8 : B = (centralizer {(c : G)}).subgroupOf C := by
          ext g
          rw [mem_subgroupOf, mem_centralizer_singleton_iff, mem_centralizer_singleton_iff,
            Subtype.ext_iff]
          rfl
        rw [h8]
        exact dvd_mul_right _ _
      refine Dvd.dvd.trans ?_ hBidx
      have h9 : ¬ t ∣ (R' : Subgroup C).relIndex B := fun h =>
        R'.not_dvd_index (h.trans (relIndex_dvd_index_of_normal _ _))
      have h10 : B.relIndex (R' : Subgroup C) * (R' : Subgroup C).index =
          (R' : Subgroup C).relIndex B * B.index := by
        rw [← inf_relIndex_right B, ← inf_relIndex_right (R' : Subgroup C) B,
          relIndex_mul_index inf_le_right, relIndex_mul_index inf_le_right, inf_comm]
      have h11 : t ^ 2 ∣ (R' : Subgroup C).relIndex B * B.index := by
        rw [← h10, hj]
        exact (pow_dvd_pow t (not_lt.mp hj2)).mul_right _
      exact ((ht.coprime_iff_not_dvd.mpr h9).pow_left 2).dvd_of_dvd_mul_left h11
    have hj3 : j = 1 := by omega
    rw [hj3, pow_one] at hj
    rw [hfix, hcardR, hj, mul_comm]

private theorem cen_split (v : Multiset ℕ) (c : ℕ) :
    ((v).prod * ∏ k ∈ (v).toFinset, ((v).count k).factorial) = (c ^ v.count c * (v.count c).factorial) * ((v.filter (fun x => ¬ x = c)).prod * ∏ k ∈ (v.filter (fun x => ¬ x = c)).toFinset, ((v.filter (fun x => ¬ x = c)).count k).factorial) := by
  have hp : v.prod = c ^ v.count c * (v.filter (fun x => ¬ x = c)).prod := by
    conv_lhs => rw [split_count v c]
    rw [Multiset.prod_add, Multiset.prod_replicate]
  have hs : v.toFinset ⊆ insert c (v.filter (fun x => ¬ x = c)).toFinset := by
    intro x hx
    rw [Finset.mem_insert, Multiset.mem_toFinset, Multiset.mem_filter]
    by_cases h : x = c
    · exact Or.inl h
    · exact Or.inr ⟨Multiset.mem_toFinset.mp hx, h⟩
  have h1 : ∏ k ∈ v.toFinset, (v.count k).factorial =
      ∏ k ∈ insert c (v.filter (fun x => ¬ x = c)).toFinset, (v.count k).factorial := by
    apply Finset.prod_subset hs
    intro x _ hx
    rw [Multiset.count_eq_zero.mpr (fun h => hx (Multiset.mem_toFinset.mpr h)), Nat.factorial_zero]
  have h2 : c ∉ (v.filter (fun x => ¬ x = c)).toFinset := by
    rw [Multiset.mem_toFinset, Multiset.mem_filter]
    exact fun h => h.2 rfl
  have h3 : ∏ k ∈ (v.filter (fun x => ¬ x = c)).toFinset, (v.count k).factorial =
      ∏ k ∈ (v.filter (fun x => ¬ x = c)).toFinset,
        ((v.filter (fun x => ¬ x = c)).count k).factorial := by
    apply Finset.prod_congr rfl
    intro x hx
    have h4 : ¬ x = c := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hx)).2
    rw [Multiset.count_filter, if_pos h4]
  rw [h1, Finset.prod_insert h2, h3, hp]
  ring

/-- The list records sum, number of parts and centralizer order for every multiset of parts
between `2` and `k` with sum at most `b`. -/
private theorem mem_enum (k : ℕ) : ∀ (b : ℕ) (v : Multiset ℕ), (∀ x ∈ v, 2 ≤ x ∧ x ≤ k) → v.sum ≤ b →
    (v.sum, Multiset.card v, ((v).prod * ∏ k ∈ (v).toFinset, ((v).count k).factorial)) ∈ (fun (m : ℕ) => (Nat.rec (motive := fun _ => ℕ → List (ℕ × ℕ × ℕ)) (fun _ => [(0, 0, 1)]) (fun k ih b => if k = 0 then [(0, 0, 1)] else (List.range (b / (k + 1) + 1)).flatMap fun a => (ih (b - a * (k + 1))).map fun x => (x.1 + a * (k + 1), x.2.1 + a, x.2.2 * ((k + 1) ^ a * a.factorial))) m : ℕ → List (ℕ × ℕ × ℕ))) k b := by
  induction k with
  | zero =>
    intro b v hv _
    have h0 : v = 0 := Multiset.eq_zero_of_forall_notMem fun x hx => by have := hv x hx; omega
    subst h0
    simp
  | succ k ih =>
    intro b v hv hb
    change _ ∈ (if k = 0 then [(0, 0, 1)] else (List.range (b / (k + 1) + 1)).flatMap fun a =>
      ((fun (m : ℕ) => (Nat.rec (motive := fun _ => ℕ → List (ℕ × ℕ × ℕ)) (fun _ => [(0, 0, 1)]) (fun k ih b => if k = 0 then [(0, 0, 1)] else (List.range (b / (k + 1) + 1)).flatMap fun a => (ih (b - a * (k + 1))).map fun x => (x.1 + a * (k + 1), x.2.1 + a, x.2.2 * ((k + 1) ^ a * a.factorial))) m : ℕ → List (ℕ × ℕ × ℕ))) k (b - a * (k + 1))).map fun x =>
        (x.1 + a * (k + 1), x.2.1 + a, x.2.2 * ((k + 1) ^ a * a.factorial)))
    by_cases hk : k = 0
    · have h0 : v = 0 := Multiset.eq_zero_of_forall_notMem fun x hx => by have := hv x hx; omega
      subst h0
      simp [hk]
    · rw [if_neg hk, List.mem_flatMap]
      have hsum := congrArg Multiset.sum (split_count v (k + 1))
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hsum
      have hcard := congrArg Multiset.card (split_count v (k + 1))
      rw [Multiset.card_add, Multiset.card_replicate] at hcard
      have hm := ih (b - v.count (k + 1) * (k + 1)) (v.filter (fun x => ¬ x = k + 1))
        (fun x hx => by
          have h1 := Multiset.mem_filter.mp hx
          have h2 := hv x h1.1
          have h3 := h1.2
          omega) (by omega)
      refine ⟨v.count (k + 1), ?_, ?_⟩
      · rw [List.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by omega : 0 < k + 1)]
        omega
      · rw [List.mem_map]
        refine ⟨_, hm, ?_⟩
        rw [cen_split v (k + 1)]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · exact (Nat.add_comm _ _).trans hsum.symm
        · exact (Nat.add_comm _ _).trans hcard.symm
        · exact mul_comm _ _

private theorem table_one : (((fun (m : ℕ) => (Nat.rec (motive := fun _ => ℕ → List (ℕ × ℕ × ℕ)) (fun _ => [(0, 0, 1)]) (fun k ih b => if k = 0 then [(0, 0, 1)] else (List.range (b / (k + 1) + 1)).flatMap fun a => (ih (b - a * (k + 1))).map fun x => (x.1 + a * (k + 1), x.2.1 + a, x.2.2 * ((k + 1) ^ a * a.factorial))) m : ℕ → List (ℕ × ℕ × ℕ))) 14 14).all fun x => !((x.1 + x.2.1) % 2 == 0) ||
    ([(0, 1), (3, 3), (4, 8), (5, 5), (6, 8), (6, 18), (7, 7), (7, 24), (8, 12), (8, 15), (8, 32), (8, 384), (9, 9), (9, 24), (9, 40), (9, 162), (10, 16), (10, 21), (10, 24), (10, 50), (10, 144), (10, 192), (11, 11), (11, 36), (11, 40), (11, 56), (11, 90), (11, 96), (11, 1152), (12, 20), (12, 27), (12, 32), (12, 35), (12, 72), (12, 120), (12, 144), (12, 256), (12, 288), (12, 1944), (12, 46080), (13, 13), (13, 48), (13, 56), (13, 60), (13, 72), (13, 126), (13, 150), (13, 160), (13, 576), (13, 1296), (13, 1920), (14, 24), (14, 33), (14, 40), (14, 45), (14, 48), (14, 98), (14, 120), (14, 168), (14, 192), (14, 216), (14, 384), (14, 400), (14, 576), (14, 768), (14, 810), (14, 6912), (14, 15360)] : List (ℕ × ℕ)).contains (x.1, x.2.2)) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem check_one_0 : ([79, 83, 89, 97, 101, 103, 107].all fun q => (List.range 14).all fun i =>
    !(Nat.blt 150 (q + (i + 1)) && Nat.ble (q + (i + 1)) 300) || ((fun (T : List ℕ) => T.all fun b => !((q - 1) % (b % q) == 0 && b % (b % q) == 0) || T.all fun c => !(Nat.blt b c && c % b == 0) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun p => !(Nat.blt (q + (i + 1)) (2 * p) && Nat.blt p q &&
        [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun t => !(Nat.blt (q + (i + 1)) (2 * t) && Nat.blt t q) || (t - 1) % (c / b) == 0) ||
      T.all fun a => !(Nat.blt a c && c % a == 0 && ((q - 1) % ((c / a) % q) == 0 && (c / a) % ((c / a) % q) == 0) && Nat.ble c (a * b) &&
        ((p - 1) % (a % p) == 0 && a % (a % p) == 0) && (a / (a % p)) % q == 1 % q)) (((([(0, 1), (3, 3), (4, 8), (5, 5), (6, 8), (6, 18), (7, 7), (7, 24), (8, 12), (8, 15), (8, 32), (8, 384), (9, 9), (9, 24), (9, 40), (9, 162), (10, 16), (10, 21), (10, 24), (10, 50), (10, 144), (10, 192), (11, 11), (11, 36), (11, 40), (11, 56), (11, 90), (11, 96), (11, 1152), (12, 20), (12, 27), (12, 32), (12, 35), (12, 72), (12, 120), (12, 144), (12, 256), (12, 288), (12, 1944), (12, 46080), (13, 13), (13, 48), (13, 56), (13, 60), (13, 72), (13, 126), (13, 150), (13, 160), (13, 576), (13, 1296), (13, 1920), (14, 24), (14, 33), (14, 40), (14, 45), (14, 48), (14, 98), (14, 120), (14, 168), (14, 192), (14, 216), (14, 384), (14, 400), (14, 576), (14, 768), (14, 810), (14, 6912), (14, 15360)] : List (ℕ × ℕ)).filter fun x => Nat.ble x.1 (i + 1)).map fun x => Nat.descFactorial (q + (i + 1)) x.1 / x.2)))) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem check_one_1 : ([109, 113, 127, 131, 137, 139, 149].all fun q => (List.range 14).all fun i =>
    !(Nat.blt 150 (q + (i + 1)) && Nat.ble (q + (i + 1)) 300) || ((fun (T : List ℕ) => T.all fun b => !((q - 1) % (b % q) == 0 && b % (b % q) == 0) || T.all fun c => !(Nat.blt b c && c % b == 0) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun p => !(Nat.blt (q + (i + 1)) (2 * p) && Nat.blt p q &&
        [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun t => !(Nat.blt (q + (i + 1)) (2 * t) && Nat.blt t q) || (t - 1) % (c / b) == 0) ||
      T.all fun a => !(Nat.blt a c && c % a == 0 && ((q - 1) % ((c / a) % q) == 0 && (c / a) % ((c / a) % q) == 0) && Nat.ble c (a * b) &&
        ((p - 1) % (a % p) == 0 && a % (a % p) == 0) && (a / (a % p)) % q == 1 % q)) (((([(0, 1), (3, 3), (4, 8), (5, 5), (6, 8), (6, 18), (7, 7), (7, 24), (8, 12), (8, 15), (8, 32), (8, 384), (9, 9), (9, 24), (9, 40), (9, 162), (10, 16), (10, 21), (10, 24), (10, 50), (10, 144), (10, 192), (11, 11), (11, 36), (11, 40), (11, 56), (11, 90), (11, 96), (11, 1152), (12, 20), (12, 27), (12, 32), (12, 35), (12, 72), (12, 120), (12, 144), (12, 256), (12, 288), (12, 1944), (12, 46080), (13, 13), (13, 48), (13, 56), (13, 60), (13, 72), (13, 126), (13, 150), (13, 160), (13, 576), (13, 1296), (13, 1920), (14, 24), (14, 33), (14, 40), (14, 45), (14, 48), (14, 98), (14, 120), (14, 168), (14, 192), (14, 216), (14, 384), (14, 400), (14, 576), (14, 768), (14, 810), (14, 6912), (14, 15360)] : List (ℕ × ℕ)).filter fun x => Nat.ble x.1 (i + 1)).map fun x => Nat.descFactorial (q + (i + 1)) x.1 / x.2)))) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem check_one_2 : ([151, 157, 163, 167, 173, 179, 181].all fun q => (List.range 14).all fun i =>
    !(Nat.blt 150 (q + (i + 1)) && Nat.ble (q + (i + 1)) 300) || ((fun (T : List ℕ) => T.all fun b => !((q - 1) % (b % q) == 0 && b % (b % q) == 0) || T.all fun c => !(Nat.blt b c && c % b == 0) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun p => !(Nat.blt (q + (i + 1)) (2 * p) && Nat.blt p q &&
        [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun t => !(Nat.blt (q + (i + 1)) (2 * t) && Nat.blt t q) || (t - 1) % (c / b) == 0) ||
      T.all fun a => !(Nat.blt a c && c % a == 0 && ((q - 1) % ((c / a) % q) == 0 && (c / a) % ((c / a) % q) == 0) && Nat.ble c (a * b) &&
        ((p - 1) % (a % p) == 0 && a % (a % p) == 0) && (a / (a % p)) % q == 1 % q)) (((([(0, 1), (3, 3), (4, 8), (5, 5), (6, 8), (6, 18), (7, 7), (7, 24), (8, 12), (8, 15), (8, 32), (8, 384), (9, 9), (9, 24), (9, 40), (9, 162), (10, 16), (10, 21), (10, 24), (10, 50), (10, 144), (10, 192), (11, 11), (11, 36), (11, 40), (11, 56), (11, 90), (11, 96), (11, 1152), (12, 20), (12, 27), (12, 32), (12, 35), (12, 72), (12, 120), (12, 144), (12, 256), (12, 288), (12, 1944), (12, 46080), (13, 13), (13, 48), (13, 56), (13, 60), (13, 72), (13, 126), (13, 150), (13, 160), (13, 576), (13, 1296), (13, 1920), (14, 24), (14, 33), (14, 40), (14, 45), (14, 48), (14, 98), (14, 120), (14, 168), (14, 192), (14, 216), (14, 384), (14, 400), (14, 576), (14, 768), (14, 810), (14, 6912), (14, 15360)] : List (ℕ × ℕ)).filter fun x => Nat.ble x.1 (i + 1)).map fun x => Nat.descFactorial (q + (i + 1)) x.1 / x.2)))) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem check_one_3 : ([191, 193, 197, 199, 211, 223, 227].all fun q => (List.range 14).all fun i =>
    !(Nat.blt 150 (q + (i + 1)) && Nat.ble (q + (i + 1)) 300) || ((fun (T : List ℕ) => T.all fun b => !((q - 1) % (b % q) == 0 && b % (b % q) == 0) || T.all fun c => !(Nat.blt b c && c % b == 0) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun p => !(Nat.blt (q + (i + 1)) (2 * p) && Nat.blt p q &&
        [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun t => !(Nat.blt (q + (i + 1)) (2 * t) && Nat.blt t q) || (t - 1) % (c / b) == 0) ||
      T.all fun a => !(Nat.blt a c && c % a == 0 && ((q - 1) % ((c / a) % q) == 0 && (c / a) % ((c / a) % q) == 0) && Nat.ble c (a * b) &&
        ((p - 1) % (a % p) == 0 && a % (a % p) == 0) && (a / (a % p)) % q == 1 % q)) (((([(0, 1), (3, 3), (4, 8), (5, 5), (6, 8), (6, 18), (7, 7), (7, 24), (8, 12), (8, 15), (8, 32), (8, 384), (9, 9), (9, 24), (9, 40), (9, 162), (10, 16), (10, 21), (10, 24), (10, 50), (10, 144), (10, 192), (11, 11), (11, 36), (11, 40), (11, 56), (11, 90), (11, 96), (11, 1152), (12, 20), (12, 27), (12, 32), (12, 35), (12, 72), (12, 120), (12, 144), (12, 256), (12, 288), (12, 1944), (12, 46080), (13, 13), (13, 48), (13, 56), (13, 60), (13, 72), (13, 126), (13, 150), (13, 160), (13, 576), (13, 1296), (13, 1920), (14, 24), (14, 33), (14, 40), (14, 45), (14, 48), (14, 98), (14, 120), (14, 168), (14, 192), (14, 216), (14, 384), (14, 400), (14, 576), (14, 768), (14, 810), (14, 6912), (14, 15360)] : List (ℕ × ℕ)).filter fun x => Nat.ble x.1 (i + 1)).map fun x => Nat.descFactorial (q + (i + 1)) x.1 / x.2)))) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem check_one_4 : ([229, 233, 239, 241, 251, 257, 263].all fun q => (List.range 14).all fun i =>
    !(Nat.blt 150 (q + (i + 1)) && Nat.ble (q + (i + 1)) 300) || ((fun (T : List ℕ) => T.all fun b => !((q - 1) % (b % q) == 0 && b % (b % q) == 0) || T.all fun c => !(Nat.blt b c && c % b == 0) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun p => !(Nat.blt (q + (i + 1)) (2 * p) && Nat.blt p q &&
        [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun t => !(Nat.blt (q + (i + 1)) (2 * t) && Nat.blt t q) || (t - 1) % (c / b) == 0) ||
      T.all fun a => !(Nat.blt a c && c % a == 0 && ((q - 1) % ((c / a) % q) == 0 && (c / a) % ((c / a) % q) == 0) && Nat.ble c (a * b) &&
        ((p - 1) % (a % p) == 0 && a % (a % p) == 0) && (a / (a % p)) % q == 1 % q)) (((([(0, 1), (3, 3), (4, 8), (5, 5), (6, 8), (6, 18), (7, 7), (7, 24), (8, 12), (8, 15), (8, 32), (8, 384), (9, 9), (9, 24), (9, 40), (9, 162), (10, 16), (10, 21), (10, 24), (10, 50), (10, 144), (10, 192), (11, 11), (11, 36), (11, 40), (11, 56), (11, 90), (11, 96), (11, 1152), (12, 20), (12, 27), (12, 32), (12, 35), (12, 72), (12, 120), (12, 144), (12, 256), (12, 288), (12, 1944), (12, 46080), (13, 13), (13, 48), (13, 56), (13, 60), (13, 72), (13, 126), (13, 150), (13, 160), (13, 576), (13, 1296), (13, 1920), (14, 24), (14, 33), (14, 40), (14, 45), (14, 48), (14, 98), (14, 120), (14, 168), (14, 192), (14, 216), (14, 384), (14, 400), (14, 576), (14, 768), (14, 810), (14, 6912), (14, 15360)] : List (ℕ × ℕ)).filter fun x => Nat.ble x.1 (i + 1)).map fun x => Nat.descFactorial (q + (i + 1)) x.1 / x.2)))) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem check_one_5 : ([269, 271, 277, 281, 283, 293].all fun q => (List.range 14).all fun i =>
    !(Nat.blt 150 (q + (i + 1)) && Nat.ble (q + (i + 1)) 300) || ((fun (T : List ℕ) => T.all fun b => !((q - 1) % (b % q) == 0 && b % (b % q) == 0) || T.all fun c => !(Nat.blt b c && c % b == 0) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun p => !(Nat.blt (q + (i + 1)) (2 * p) && Nat.blt p q &&
        [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun t => !(Nat.blt (q + (i + 1)) (2 * t) && Nat.blt t q) || (t - 1) % (c / b) == 0) ||
      T.all fun a => !(Nat.blt a c && c % a == 0 && ((q - 1) % ((c / a) % q) == 0 && (c / a) % ((c / a) % q) == 0) && Nat.ble c (a * b) &&
        ((p - 1) % (a % p) == 0 && a % (a % p) == 0) && (a / (a % p)) % q == 1 % q)) (((([(0, 1), (3, 3), (4, 8), (5, 5), (6, 8), (6, 18), (7, 7), (7, 24), (8, 12), (8, 15), (8, 32), (8, 384), (9, 9), (9, 24), (9, 40), (9, 162), (10, 16), (10, 21), (10, 24), (10, 50), (10, 144), (10, 192), (11, 11), (11, 36), (11, 40), (11, 56), (11, 90), (11, 96), (11, 1152), (12, 20), (12, 27), (12, 32), (12, 35), (12, 72), (12, 120), (12, 144), (12, 256), (12, 288), (12, 1944), (12, 46080), (13, 13), (13, 48), (13, 56), (13, 60), (13, 72), (13, 126), (13, 150), (13, 160), (13, 576), (13, 1296), (13, 1920), (14, 24), (14, 33), (14, 40), (14, 45), (14, 48), (14, 98), (14, 120), (14, 168), (14, 192), (14, 216), (14, 384), (14, 400), (14, 576), (14, 768), (14, 810), (14, 6912), (14, 15360)] : List (ℕ × ℕ)).filter fun x => Nat.ble x.1 (i + 1)).map fun x => Nat.descFactorial (q + (i + 1)) x.1 / x.2)))) = true := by
  decide +kernel

private theorem check_one (q i : ℕ) (hq : q ∈ [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]) (hi : i < 14)
    (hr : (Nat.blt 150 (q + (i + 1)) && Nat.ble (q + (i + 1)) 300) = true) :
    ((fun (T : List ℕ) => T.all fun b => !((q - 1) % (b % q) == 0 && b % (b % q) == 0) || T.all fun c => !(Nat.blt b c && c % b == 0) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun p => !(Nat.blt (q + (i + 1)) (2 * p) && Nat.blt p q &&
        [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun t => !(Nat.blt (q + (i + 1)) (2 * t) && Nat.blt t q) || (t - 1) % (c / b) == 0) ||
      T.all fun a => !(Nat.blt a c && c % a == 0 && ((q - 1) % ((c / a) % q) == 0 && (c / a) % ((c / a) % q) == 0) && Nat.ble c (a * b) &&
        ((p - 1) % (a % p) == 0 && a % (a % p) == 0) && (a / (a % p)) % q == 1 % q)) (((([(0, 1), (3, 3), (4, 8), (5, 5), (6, 8), (6, 18), (7, 7), (7, 24), (8, 12), (8, 15), (8, 32), (8, 384), (9, 9), (9, 24), (9, 40), (9, 162), (10, 16), (10, 21), (10, 24), (10, 50), (10, 144), (10, 192), (11, 11), (11, 36), (11, 40), (11, 56), (11, 90), (11, 96), (11, 1152), (12, 20), (12, 27), (12, 32), (12, 35), (12, 72), (12, 120), (12, 144), (12, 256), (12, 288), (12, 1944), (12, 46080), (13, 13), (13, 48), (13, 56), (13, 60), (13, 72), (13, 126), (13, 150), (13, 160), (13, 576), (13, 1296), (13, 1920), (14, 24), (14, 33), (14, 40), (14, 45), (14, 48), (14, 98), (14, 120), (14, 168), (14, 192), (14, 216), (14, 384), (14, 400), (14, 576), (14, 768), (14, 810), (14, 6912), (14, 15360)] : List (ℕ × ℕ)).filter fun x => Nat.ble x.1 (i + 1)).map fun x => Nat.descFactorial (q + (i + 1)) x.1 / x.2))) = true := by
  have h : ([79, 83, 89, 97, 101, 103, 107] ++ [109, 113, 127, 131, 137, 139, 149] ++ [151, 157, 163, 167, 173, 179, 181] ++ [191, 193, 197, 199, 211, 223, 227] ++ [229, 233, 239, 241, 251, 257, 263] ++ [269, 271, 277, 281, 283, 293] : List ℕ) = [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293] := rfl
  rw [← h] at hq
  simp only [List.mem_append] at hq
  have key : ∀ l : List ℕ, (l.all fun q => (List.range 14).all fun i =>
      !(Nat.blt 150 (q + (i + 1)) && Nat.ble (q + (i + 1)) 300) || ((fun (T : List ℕ) => T.all fun b => !((q - 1) % (b % q) == 0 && b % (b % q) == 0) || T.all fun c => !(Nat.blt b c && c % b == 0) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun p => !(Nat.blt (q + (i + 1)) (2 * p) && Nat.blt p q &&
        [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun t => !(Nat.blt (q + (i + 1)) (2 * t) && Nat.blt t q) || (t - 1) % (c / b) == 0) ||
      T.all fun a => !(Nat.blt a c && c % a == 0 && ((q - 1) % ((c / a) % q) == 0 && (c / a) % ((c / a) % q) == 0) && Nat.ble c (a * b) &&
        ((p - 1) % (a % p) == 0 && a % (a % p) == 0) && (a / (a % p)) % q == 1 % q)) (((([(0, 1), (3, 3), (4, 8), (5, 5), (6, 8), (6, 18), (7, 7), (7, 24), (8, 12), (8, 15), (8, 32), (8, 384), (9, 9), (9, 24), (9, 40), (9, 162), (10, 16), (10, 21), (10, 24), (10, 50), (10, 144), (10, 192), (11, 11), (11, 36), (11, 40), (11, 56), (11, 90), (11, 96), (11, 1152), (12, 20), (12, 27), (12, 32), (12, 35), (12, 72), (12, 120), (12, 144), (12, 256), (12, 288), (12, 1944), (12, 46080), (13, 13), (13, 48), (13, 56), (13, 60), (13, 72), (13, 126), (13, 150), (13, 160), (13, 576), (13, 1296), (13, 1920), (14, 24), (14, 33), (14, 40), (14, 45), (14, 48), (14, 98), (14, 120), (14, 168), (14, 192), (14, 216), (14, 384), (14, 400), (14, 576), (14, 768), (14, 810), (14, 6912), (14, 15360)] : List (ℕ × ℕ)).filter fun x => Nat.ble x.1 (i + 1)).map fun x => Nat.descFactorial (q + (i + 1)) x.1 / x.2)))) = true → q ∈ l →
      ((fun (T : List ℕ) => T.all fun b => !((q - 1) % (b % q) == 0 && b % (b % q) == 0) || T.all fun c => !(Nat.blt b c && c % b == 0) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun p => !(Nat.blt (q + (i + 1)) (2 * p) && Nat.blt p q &&
        [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun t => !(Nat.blt (q + (i + 1)) (2 * t) && Nat.blt t q) || (t - 1) % (c / b) == 0) ||
      T.all fun a => !(Nat.blt a c && c % a == 0 && ((q - 1) % ((c / a) % q) == 0 && (c / a) % ((c / a) % q) == 0) && Nat.ble c (a * b) &&
        ((p - 1) % (a % p) == 0 && a % (a % p) == 0) && (a / (a % p)) % q == 1 % q)) (((([(0, 1), (3, 3), (4, 8), (5, 5), (6, 8), (6, 18), (7, 7), (7, 24), (8, 12), (8, 15), (8, 32), (8, 384), (9, 9), (9, 24), (9, 40), (9, 162), (10, 16), (10, 21), (10, 24), (10, 50), (10, 144), (10, 192), (11, 11), (11, 36), (11, 40), (11, 56), (11, 90), (11, 96), (11, 1152), (12, 20), (12, 27), (12, 32), (12, 35), (12, 72), (12, 120), (12, 144), (12, 256), (12, 288), (12, 1944), (12, 46080), (13, 13), (13, 48), (13, 56), (13, 60), (13, 72), (13, 126), (13, 150), (13, 160), (13, 576), (13, 1296), (13, 1920), (14, 24), (14, 33), (14, 40), (14, 45), (14, 48), (14, 98), (14, 120), (14, 168), (14, 192), (14, 216), (14, 384), (14, 400), (14, 576), (14, 768), (14, 810), (14, 6912), (14, 15360)] : List (ℕ × ℕ)).filter fun x => Nat.ble x.1 (i + 1)).map fun x => Nat.descFactorial (q + (i + 1)) x.1 / x.2))) = true := by
    intro l hl hql
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hl q hql) i (List.mem_range.mpr hi)
    rw [hr, Bool.not_true, Bool.false_or] at h1
    exact h1
  rcases hq with ((((hq | hq) | hq) | hq) | hq) | hq
  · exact key _ check_one_0 hq
  · exact key _ check_one_1 hq
  · exact key _ check_one_2 hq
  · exact key _ check_one_3 hq
  · exact key _ check_one_4 hq
  · exact key _ check_one_5 hq


private theorem table_two : (((fun (m : ℕ) => (Nat.rec (motive := fun _ => ℕ → List (ℕ × ℕ × ℕ)) (fun _ => [(0, 0, 1)]) (fun k ih b => if k = 0 then [(0, 0, 1)] else (List.range (b / (k + 1) + 1)).flatMap fun a => (ih (b - a * (k + 1))).map fun x => (x.1 + a * (k + 1), x.2.1 + a, x.2.2 * ((k + 1) ^ a * a.factorial))) m : ℕ → List (ℕ × ℕ × ℕ))) 14 14).all fun x => !((x.1 + x.2.1) % 2 == 0) ||
    ([(0, 1), (3, 3), (4, 8), (5, 5), (6, 8), (6, 18), (7, 7), (7, 24), (8, 12), (8, 15), (8, 32), (8, 384), (9, 9), (9, 24), (9, 40), (9, 162), (10, 16), (10, 21), (10, 24), (10, 50), (10, 144), (10, 192), (11, 11), (11, 36), (11, 40), (11, 56), (11, 90), (11, 96), (11, 1152), (12, 20), (12, 27), (12, 32), (12, 35), (12, 72), (12, 120), (12, 144), (12, 256), (12, 288), (12, 1944), (12, 46080), (13, 13), (13, 48), (13, 56), (13, 60), (13, 72), (13, 126), (13, 150), (13, 160), (13, 576), (13, 1296), (13, 1920), (14, 24), (14, 33), (14, 40), (14, 45), (14, 48), (14, 98), (14, 120), (14, 168), (14, 192), (14, 216), (14, 384), (14, 400), (14, 576), (14, 768), (14, 810), (14, 6912), (14, 15360)] : List (ℕ × ℕ)).contains (x.1, x.2.2)) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem check_two_0 : ([79, 83, 89, 97, 101, 103, 107].all fun q => (List.range 14).all fun i =>
    !(Nat.blt 150 (q + (i + 1)) && Nat.ble (q + (i + 1)) 300) || ((fun (T : List ℕ) => T.all fun b => !((q - 1) % (b % q) == 0 && b % (b % q) == 0) || T.all fun c => !(Nat.blt b c && c % b == 0) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun p => !(Nat.blt (q + (i + 1)) (2 * p) && Nat.blt p q && ((p - 1) % ((c / b) % p) == 0 && (c / b) % ((c / b) % p) == 0) &&
        !((c / b) / (c / b % p) == 1)) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].any fun t => Nat.blt (q + (i + 1)) (2 * t) && Nat.blt t q &&
        !(((c / b) / (c / b % p)) % t == 1 % t)) (((([(0, 1), (3, 3), (4, 8), (5, 5), (6, 8), (6, 18), (7, 7), (7, 24), (8, 12), (8, 15), (8, 32), (8, 384), (9, 9), (9, 24), (9, 40), (9, 162), (10, 16), (10, 21), (10, 24), (10, 50), (10, 144), (10, 192), (11, 11), (11, 36), (11, 40), (11, 56), (11, 90), (11, 96), (11, 1152), (12, 20), (12, 27), (12, 32), (12, 35), (12, 72), (12, 120), (12, 144), (12, 256), (12, 288), (12, 1944), (12, 46080), (13, 13), (13, 48), (13, 56), (13, 60), (13, 72), (13, 126), (13, 150), (13, 160), (13, 576), (13, 1296), (13, 1920), (14, 24), (14, 33), (14, 40), (14, 45), (14, 48), (14, 98), (14, 120), (14, 168), (14, 192), (14, 216), (14, 384), (14, 400), (14, 576), (14, 768), (14, 810), (14, 6912), (14, 15360)] : List (ℕ × ℕ)).filter fun x => Nat.ble x.1 (i + 1)).map fun x => Nat.descFactorial (q + (i + 1)) x.1 / x.2)))) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem check_two_1 : ([109, 113, 127, 131, 137, 139, 149].all fun q => (List.range 14).all fun i =>
    !(Nat.blt 150 (q + (i + 1)) && Nat.ble (q + (i + 1)) 300) || ((fun (T : List ℕ) => T.all fun b => !((q - 1) % (b % q) == 0 && b % (b % q) == 0) || T.all fun c => !(Nat.blt b c && c % b == 0) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun p => !(Nat.blt (q + (i + 1)) (2 * p) && Nat.blt p q && ((p - 1) % ((c / b) % p) == 0 && (c / b) % ((c / b) % p) == 0) &&
        !((c / b) / (c / b % p) == 1)) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].any fun t => Nat.blt (q + (i + 1)) (2 * t) && Nat.blt t q &&
        !(((c / b) / (c / b % p)) % t == 1 % t)) (((([(0, 1), (3, 3), (4, 8), (5, 5), (6, 8), (6, 18), (7, 7), (7, 24), (8, 12), (8, 15), (8, 32), (8, 384), (9, 9), (9, 24), (9, 40), (9, 162), (10, 16), (10, 21), (10, 24), (10, 50), (10, 144), (10, 192), (11, 11), (11, 36), (11, 40), (11, 56), (11, 90), (11, 96), (11, 1152), (12, 20), (12, 27), (12, 32), (12, 35), (12, 72), (12, 120), (12, 144), (12, 256), (12, 288), (12, 1944), (12, 46080), (13, 13), (13, 48), (13, 56), (13, 60), (13, 72), (13, 126), (13, 150), (13, 160), (13, 576), (13, 1296), (13, 1920), (14, 24), (14, 33), (14, 40), (14, 45), (14, 48), (14, 98), (14, 120), (14, 168), (14, 192), (14, 216), (14, 384), (14, 400), (14, 576), (14, 768), (14, 810), (14, 6912), (14, 15360)] : List (ℕ × ℕ)).filter fun x => Nat.ble x.1 (i + 1)).map fun x => Nat.descFactorial (q + (i + 1)) x.1 / x.2)))) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem check_two_2 : ([151, 157, 163, 167, 173, 179, 181].all fun q => (List.range 14).all fun i =>
    !(Nat.blt 150 (q + (i + 1)) && Nat.ble (q + (i + 1)) 300) || ((fun (T : List ℕ) => T.all fun b => !((q - 1) % (b % q) == 0 && b % (b % q) == 0) || T.all fun c => !(Nat.blt b c && c % b == 0) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun p => !(Nat.blt (q + (i + 1)) (2 * p) && Nat.blt p q && ((p - 1) % ((c / b) % p) == 0 && (c / b) % ((c / b) % p) == 0) &&
        !((c / b) / (c / b % p) == 1)) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].any fun t => Nat.blt (q + (i + 1)) (2 * t) && Nat.blt t q &&
        !(((c / b) / (c / b % p)) % t == 1 % t)) (((([(0, 1), (3, 3), (4, 8), (5, 5), (6, 8), (6, 18), (7, 7), (7, 24), (8, 12), (8, 15), (8, 32), (8, 384), (9, 9), (9, 24), (9, 40), (9, 162), (10, 16), (10, 21), (10, 24), (10, 50), (10, 144), (10, 192), (11, 11), (11, 36), (11, 40), (11, 56), (11, 90), (11, 96), (11, 1152), (12, 20), (12, 27), (12, 32), (12, 35), (12, 72), (12, 120), (12, 144), (12, 256), (12, 288), (12, 1944), (12, 46080), (13, 13), (13, 48), (13, 56), (13, 60), (13, 72), (13, 126), (13, 150), (13, 160), (13, 576), (13, 1296), (13, 1920), (14, 24), (14, 33), (14, 40), (14, 45), (14, 48), (14, 98), (14, 120), (14, 168), (14, 192), (14, 216), (14, 384), (14, 400), (14, 576), (14, 768), (14, 810), (14, 6912), (14, 15360)] : List (ℕ × ℕ)).filter fun x => Nat.ble x.1 (i + 1)).map fun x => Nat.descFactorial (q + (i + 1)) x.1 / x.2)))) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem check_two_3 : ([191, 193, 197, 199, 211, 223, 227].all fun q => (List.range 14).all fun i =>
    !(Nat.blt 150 (q + (i + 1)) && Nat.ble (q + (i + 1)) 300) || ((fun (T : List ℕ) => T.all fun b => !((q - 1) % (b % q) == 0 && b % (b % q) == 0) || T.all fun c => !(Nat.blt b c && c % b == 0) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun p => !(Nat.blt (q + (i + 1)) (2 * p) && Nat.blt p q && ((p - 1) % ((c / b) % p) == 0 && (c / b) % ((c / b) % p) == 0) &&
        !((c / b) / (c / b % p) == 1)) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].any fun t => Nat.blt (q + (i + 1)) (2 * t) && Nat.blt t q &&
        !(((c / b) / (c / b % p)) % t == 1 % t)) (((([(0, 1), (3, 3), (4, 8), (5, 5), (6, 8), (6, 18), (7, 7), (7, 24), (8, 12), (8, 15), (8, 32), (8, 384), (9, 9), (9, 24), (9, 40), (9, 162), (10, 16), (10, 21), (10, 24), (10, 50), (10, 144), (10, 192), (11, 11), (11, 36), (11, 40), (11, 56), (11, 90), (11, 96), (11, 1152), (12, 20), (12, 27), (12, 32), (12, 35), (12, 72), (12, 120), (12, 144), (12, 256), (12, 288), (12, 1944), (12, 46080), (13, 13), (13, 48), (13, 56), (13, 60), (13, 72), (13, 126), (13, 150), (13, 160), (13, 576), (13, 1296), (13, 1920), (14, 24), (14, 33), (14, 40), (14, 45), (14, 48), (14, 98), (14, 120), (14, 168), (14, 192), (14, 216), (14, 384), (14, 400), (14, 576), (14, 768), (14, 810), (14, 6912), (14, 15360)] : List (ℕ × ℕ)).filter fun x => Nat.ble x.1 (i + 1)).map fun x => Nat.descFactorial (q + (i + 1)) x.1 / x.2)))) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem check_two_4 : ([229, 233, 239, 241, 251, 257, 263].all fun q => (List.range 14).all fun i =>
    !(Nat.blt 150 (q + (i + 1)) && Nat.ble (q + (i + 1)) 300) || ((fun (T : List ℕ) => T.all fun b => !((q - 1) % (b % q) == 0 && b % (b % q) == 0) || T.all fun c => !(Nat.blt b c && c % b == 0) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun p => !(Nat.blt (q + (i + 1)) (2 * p) && Nat.blt p q && ((p - 1) % ((c / b) % p) == 0 && (c / b) % ((c / b) % p) == 0) &&
        !((c / b) / (c / b % p) == 1)) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].any fun t => Nat.blt (q + (i + 1)) (2 * t) && Nat.blt t q &&
        !(((c / b) / (c / b % p)) % t == 1 % t)) (((([(0, 1), (3, 3), (4, 8), (5, 5), (6, 8), (6, 18), (7, 7), (7, 24), (8, 12), (8, 15), (8, 32), (8, 384), (9, 9), (9, 24), (9, 40), (9, 162), (10, 16), (10, 21), (10, 24), (10, 50), (10, 144), (10, 192), (11, 11), (11, 36), (11, 40), (11, 56), (11, 90), (11, 96), (11, 1152), (12, 20), (12, 27), (12, 32), (12, 35), (12, 72), (12, 120), (12, 144), (12, 256), (12, 288), (12, 1944), (12, 46080), (13, 13), (13, 48), (13, 56), (13, 60), (13, 72), (13, 126), (13, 150), (13, 160), (13, 576), (13, 1296), (13, 1920), (14, 24), (14, 33), (14, 40), (14, 45), (14, 48), (14, 98), (14, 120), (14, 168), (14, 192), (14, 216), (14, 384), (14, 400), (14, 576), (14, 768), (14, 810), (14, 6912), (14, 15360)] : List (ℕ × ℕ)).filter fun x => Nat.ble x.1 (i + 1)).map fun x => Nat.descFactorial (q + (i + 1)) x.1 / x.2)))) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem check_two_5 : ([269, 271, 277, 281, 283, 293].all fun q => (List.range 14).all fun i =>
    !(Nat.blt 150 (q + (i + 1)) && Nat.ble (q + (i + 1)) 300) || ((fun (T : List ℕ) => T.all fun b => !((q - 1) % (b % q) == 0 && b % (b % q) == 0) || T.all fun c => !(Nat.blt b c && c % b == 0) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun p => !(Nat.blt (q + (i + 1)) (2 * p) && Nat.blt p q && ((p - 1) % ((c / b) % p) == 0 && (c / b) % ((c / b) % p) == 0) &&
        !((c / b) / (c / b % p) == 1)) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].any fun t => Nat.blt (q + (i + 1)) (2 * t) && Nat.blt t q &&
        !(((c / b) / (c / b % p)) % t == 1 % t)) (((([(0, 1), (3, 3), (4, 8), (5, 5), (6, 8), (6, 18), (7, 7), (7, 24), (8, 12), (8, 15), (8, 32), (8, 384), (9, 9), (9, 24), (9, 40), (9, 162), (10, 16), (10, 21), (10, 24), (10, 50), (10, 144), (10, 192), (11, 11), (11, 36), (11, 40), (11, 56), (11, 90), (11, 96), (11, 1152), (12, 20), (12, 27), (12, 32), (12, 35), (12, 72), (12, 120), (12, 144), (12, 256), (12, 288), (12, 1944), (12, 46080), (13, 13), (13, 48), (13, 56), (13, 60), (13, 72), (13, 126), (13, 150), (13, 160), (13, 576), (13, 1296), (13, 1920), (14, 24), (14, 33), (14, 40), (14, 45), (14, 48), (14, 98), (14, 120), (14, 168), (14, 192), (14, 216), (14, 384), (14, 400), (14, 576), (14, 768), (14, 810), (14, 6912), (14, 15360)] : List (ℕ × ℕ)).filter fun x => Nat.ble x.1 (i + 1)).map fun x => Nat.descFactorial (q + (i + 1)) x.1 / x.2)))) = true := by
  decide +kernel

private theorem check_two (q i : ℕ) (hq : q ∈ [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]) (hi : i < 14)
    (hr : (Nat.blt 150 (q + (i + 1)) && Nat.ble (q + (i + 1)) 300) = true) :
    ((fun (T : List ℕ) => T.all fun b => !((q - 1) % (b % q) == 0 && b % (b % q) == 0) || T.all fun c => !(Nat.blt b c && c % b == 0) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun p => !(Nat.blt (q + (i + 1)) (2 * p) && Nat.blt p q && ((p - 1) % ((c / b) % p) == 0 && (c / b) % ((c / b) % p) == 0) &&
        !((c / b) / (c / b % p) == 1)) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].any fun t => Nat.blt (q + (i + 1)) (2 * t) && Nat.blt t q &&
        !(((c / b) / (c / b % p)) % t == 1 % t)) (((([(0, 1), (3, 3), (4, 8), (5, 5), (6, 8), (6, 18), (7, 7), (7, 24), (8, 12), (8, 15), (8, 32), (8, 384), (9, 9), (9, 24), (9, 40), (9, 162), (10, 16), (10, 21), (10, 24), (10, 50), (10, 144), (10, 192), (11, 11), (11, 36), (11, 40), (11, 56), (11, 90), (11, 96), (11, 1152), (12, 20), (12, 27), (12, 32), (12, 35), (12, 72), (12, 120), (12, 144), (12, 256), (12, 288), (12, 1944), (12, 46080), (13, 13), (13, 48), (13, 56), (13, 60), (13, 72), (13, 126), (13, 150), (13, 160), (13, 576), (13, 1296), (13, 1920), (14, 24), (14, 33), (14, 40), (14, 45), (14, 48), (14, 98), (14, 120), (14, 168), (14, 192), (14, 216), (14, 384), (14, 400), (14, 576), (14, 768), (14, 810), (14, 6912), (14, 15360)] : List (ℕ × ℕ)).filter fun x => Nat.ble x.1 (i + 1)).map fun x => Nat.descFactorial (q + (i + 1)) x.1 / x.2))) = true := by
  have h : ([79, 83, 89, 97, 101, 103, 107] ++ [109, 113, 127, 131, 137, 139, 149] ++ [151, 157, 163, 167, 173, 179, 181] ++ [191, 193, 197, 199, 211, 223, 227] ++ [229, 233, 239, 241, 251, 257, 263] ++ [269, 271, 277, 281, 283, 293] : List ℕ) = [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293] := rfl
  rw [← h] at hq
  simp only [List.mem_append] at hq
  have key : ∀ l : List ℕ, (l.all fun q => (List.range 14).all fun i =>
      !(Nat.blt 150 (q + (i + 1)) && Nat.ble (q + (i + 1)) 300) || ((fun (T : List ℕ) => T.all fun b => !((q - 1) % (b % q) == 0 && b % (b % q) == 0) || T.all fun c => !(Nat.blt b c && c % b == 0) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun p => !(Nat.blt (q + (i + 1)) (2 * p) && Nat.blt p q && ((p - 1) % ((c / b) % p) == 0 && (c / b) % ((c / b) % p) == 0) &&
        !((c / b) / (c / b % p) == 1)) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].any fun t => Nat.blt (q + (i + 1)) (2 * t) && Nat.blt t q &&
        !(((c / b) / (c / b % p)) % t == 1 % t)) (((([(0, 1), (3, 3), (4, 8), (5, 5), (6, 8), (6, 18), (7, 7), (7, 24), (8, 12), (8, 15), (8, 32), (8, 384), (9, 9), (9, 24), (9, 40), (9, 162), (10, 16), (10, 21), (10, 24), (10, 50), (10, 144), (10, 192), (11, 11), (11, 36), (11, 40), (11, 56), (11, 90), (11, 96), (11, 1152), (12, 20), (12, 27), (12, 32), (12, 35), (12, 72), (12, 120), (12, 144), (12, 256), (12, 288), (12, 1944), (12, 46080), (13, 13), (13, 48), (13, 56), (13, 60), (13, 72), (13, 126), (13, 150), (13, 160), (13, 576), (13, 1296), (13, 1920), (14, 24), (14, 33), (14, 40), (14, 45), (14, 48), (14, 98), (14, 120), (14, 168), (14, 192), (14, 216), (14, 384), (14, 400), (14, 576), (14, 768), (14, 810), (14, 6912), (14, 15360)] : List (ℕ × ℕ)).filter fun x => Nat.ble x.1 (i + 1)).map fun x => Nat.descFactorial (q + (i + 1)) x.1 / x.2)))) = true → q ∈ l →
      ((fun (T : List ℕ) => T.all fun b => !((q - 1) % (b % q) == 0 && b % (b % q) == 0) || T.all fun c => !(Nat.blt b c && c % b == 0) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun p => !(Nat.blt (q + (i + 1)) (2 * p) && Nat.blt p q && ((p - 1) % ((c / b) % p) == 0 && (c / b) % ((c / b) % p) == 0) &&
        !((c / b) / (c / b % p) == 1)) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].any fun t => Nat.blt (q + (i + 1)) (2 * t) && Nat.blt t q &&
        !(((c / b) / (c / b % p)) % t == 1 % t)) (((([(0, 1), (3, 3), (4, 8), (5, 5), (6, 8), (6, 18), (7, 7), (7, 24), (8, 12), (8, 15), (8, 32), (8, 384), (9, 9), (9, 24), (9, 40), (9, 162), (10, 16), (10, 21), (10, 24), (10, 50), (10, 144), (10, 192), (11, 11), (11, 36), (11, 40), (11, 56), (11, 90), (11, 96), (11, 1152), (12, 20), (12, 27), (12, 32), (12, 35), (12, 72), (12, 120), (12, 144), (12, 256), (12, 288), (12, 1944), (12, 46080), (13, 13), (13, 48), (13, 56), (13, 60), (13, 72), (13, 126), (13, 150), (13, 160), (13, 576), (13, 1296), (13, 1920), (14, 24), (14, 33), (14, 40), (14, 45), (14, 48), (14, 98), (14, 120), (14, 168), (14, 192), (14, 216), (14, 384), (14, 400), (14, 576), (14, 768), (14, 810), (14, 6912), (14, 15360)] : List (ℕ × ℕ)).filter fun x => Nat.ble x.1 (i + 1)).map fun x => Nat.descFactorial (q + (i + 1)) x.1 / x.2))) = true := by
    intro l hl hql
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hl q hql) i (List.mem_range.mpr hi)
    rw [hr, Bool.not_true, Bool.false_or] at h1
    exact h1
  rcases hq with ((((hq | hq) | hq) | hq) | hq) | hq
  · exact key _ check_two_0 hq
  · exact key _ check_two_1 hq
  · exact key _ check_two_2 hq
  · exact key _ check_two_3 hq
  · exact key _ check_two_4 hq
  · exact key _ check_two_5 hq


private theorem primes_prime : ∀ t ∈ [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293], t.Prime := by decide +kernel

private theorem small_factor : ∀ k < 300, 75 < k → k ∉ [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293] → ∃ d < 18, 2 ≤ d ∧ d ∣ k := by
  decide +kernel

private theorem mem_primes {k : ℕ} (hk : k.Prime) (h1 : 75 < k) (h2 : k < 300) : k ∈ [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293] := by
  by_contra h
  obtain ⟨d, hd, hd2, hdk⟩ := small_factor k h2 h1 h
  rcases (Nat.dvd_prime hk).mp hdk with h3 | h3 <;> omega

private theorem use_one {n q : ℕ} {T : List ℕ} (h : ((fun (T : List ℕ) => T.all fun b => !((q - 1) % (b % q) == 0 && b % (b % q) == 0) || T.all fun c => !(Nat.blt b c && c % b == 0) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun p => !(Nat.blt (n) (2 * p) && Nat.blt p q &&
        [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun t => !(Nat.blt (n) (2 * t) && Nat.blt t q) || (t - 1) % (c / b) == 0) ||
      T.all fun a => !(Nat.blt a c && c % a == 0 && ((q - 1) % ((c / a) % q) == 0 && (c / a) % ((c / a) % q) == 0) && Nat.ble c (a * b) &&
        ((p - 1) % (a % p) == 0 && a % (a % p) == 0) && (a / (a % p)) % q == 1 % q)) (T)) = true) {p a b c : ℕ}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hp : p ∈ [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293])
    (h1 : ((q - 1) % (b % q) == 0 && b % (b % q) == 0) = true) (h2 : b < c) (h3 : c % b = 0) (h4 : a < c) (h5 : c % a = 0)
    (h6 : ((q - 1) % ((c / a) % q) == 0 && (c / a) % ((c / a) % q) == 0) = true) (h7 : c ≤ a * b) (h8 : n < 2 * p) (h9 : p < q)
    (h10 : ((p - 1) % (a % p) == 0 && a % (a % p) == 0) = true) (h12 : (a / (a % p)) % q = 1 % q)
    (h13 : ∀ t ∈ [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293], n < 2 * t → t < q → (t - 1) % (c / b) = 0) : False := by
  have e1 := List.all_eq_true.mp h b hb
  simp only [h1, Bool.not_true, Bool.false_or] at e1
  have e2 := List.all_eq_true.mp e1 c hc
  have e2' : (Nat.blt b c && c % b == 0) = true := by
    rw [Bool.and_eq_true, beq_iff_eq]; exact ⟨Nat.ble_eq.mpr h2, h3⟩
  simp only [e2', Bool.not_true, Bool.false_or] at e2
  have e3 := List.all_eq_true.mp e2 p hp
  have e4a : Nat.blt n (2 * p) = true := Nat.ble_eq.mpr h8
  have e4b : Nat.blt p q = true := Nat.ble_eq.mpr h9
  have e4c : ([79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun t => !(Nat.blt n (2 * t) && Nat.blt t q) || (t - 1) % (c / b) == 0) = true := by
    rw [List.all_eq_true]
    intro t ht
    by_cases h20 : n < 2 * t
    · by_cases h21 : t < q
      · rw [beq_iff_eq.mpr (h13 t ht h20 h21), Bool.or_true]
      · rw [show Nat.blt t q = false from Bool.eq_false_iff.mpr fun h => h21 (Nat.ble_eq.mp h),
          Bool.and_false, Bool.not_false, Bool.true_or]
    · rw [show Nat.blt n (2 * t) = false from Bool.eq_false_iff.mpr fun h => h20 (Nat.ble_eq.mp h),
        Bool.false_and, Bool.not_false, Bool.true_or]
  rw [e4a, e4b, e4c, Bool.and_self, Bool.and_self, Bool.not_true, Bool.false_or] at e3
  have e5 := List.all_eq_true.mp e3 a ha
  have e3a : Nat.blt a c = true := Nat.ble_eq.mpr h4
  have e3b : (c % a == 0) = true := beq_iff_eq.mpr h5
  have e3c : Nat.ble c (a * b) = true := Nat.ble_eq.mpr h7
  have e3d := beq_iff_eq.mpr h12
  rw [e3a, e3b, e3c, h6, h10, e3d] at e5
  exact absurd e5 (by decide)

private theorem use_two {n q : ℕ} {T : List ℕ} (h : ((fun (T : List ℕ) => T.all fun b => !((q - 1) % (b % q) == 0 && b % (b % q) == 0) || T.all fun c => !(Nat.blt b c && c % b == 0) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].all fun p => !(Nat.blt (n) (2 * p) && Nat.blt p q && ((p - 1) % ((c / b) % p) == 0 && (c / b) % ((c / b) % p) == 0) &&
        !((c / b) / (c / b % p) == 1)) ||
      [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293].any fun t => Nat.blt (n) (2 * t) && Nat.blt t q &&
        !(((c / b) / (c / b % p)) % t == 1 % t)) (T)) = true) {p b c : ℕ}
    (hb : b ∈ T) (hc : c ∈ T) (hp : p ∈ [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293])
    (h1 : ((q - 1) % (b % q) == 0 && b % (b % q) == 0) = true) (h2 : b < c) (h3 : c % b = 0) (h8 : n < 2 * p) (h9 : p < q)
    (h11 : ((p - 1) % ((c / b) % p) == 0 && (c / b) % ((c / b) % p) == 0) = true) (h12 : (c / b) / (c / b % p) ≠ 1)
    (h13 : ∀ t ∈ [79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293], n < 2 * t → t < q → ((c / b) / (c / b % p)) % t = 1 % t) : False := by
  have e1 := List.all_eq_true.mp h b hb
  simp only [h1, Bool.not_true, Bool.false_or] at e1
  have e2 := List.all_eq_true.mp e1 c hc
  have e2' : (Nat.blt b c && c % b == 0) = true := by
    rw [Bool.and_eq_true, beq_iff_eq]; exact ⟨Nat.ble_eq.mpr h2, h3⟩
  simp only [e2', Bool.not_true, Bool.false_or] at e2
  have e3 := List.all_eq_true.mp e2 p hp
  have e4a : Nat.blt n (2 * p) = true := Nat.ble_eq.mpr h8
  have e4b : Nat.blt p q = true := Nat.ble_eq.mpr h9
  have e4c : ((c / b) / (c / b % p) == 1) = false := beq_eq_false_iff_ne.mpr h12
  rw [e4a, e4b, h11, e4c, Bool.not_false, Bool.and_self, Bool.and_self, Bool.and_self, Bool.not_true,
    Bool.false_or] at e3
  obtain ⟨t, ht, h20⟩ := List.any_eq_true.mp e3
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h20
  exact h20.2 (h13 t ht (Nat.ble_eq.mp h20.1.1) (Nat.ble_eq.mp h20.1.2))

private theorem mem_table {n q : ℕ} (hq : 2 ≤ q) (hqn : q ≤ n) (hr : n - q ≤ 14)
    (u : alternatingGroup (Fin n)) (h : q ≤ n - (u : Equiv.Perm (Fin n)).cycleType.sum) :
    (conjugatesOf u).ncard ∈ ((([(0, 1), (3, 3), (4, 8), (5, 5), (6, 8), (6, 18), (7, 7), (7, 24), (8, 12), (8, 15), (8, 32), (8, 384), (9, 9), (9, 24), (9, 40), (9, 162), (10, 16), (10, 21), (10, 24), (10, 50), (10, 144), (10, 192), (11, 11), (11, 36), (11, 40), (11, 56), (11, 90), (11, 96), (11, 1152), (12, 20), (12, 27), (12, 32), (12, 35), (12, 72), (12, 120), (12, 144), (12, 256), (12, 288), (12, 1944), (12, 46080), (13, 13), (13, 48), (13, 56), (13, 60), (13, 72), (13, 126), (13, 150), (13, 160), (13, 576), (13, 1296), (13, 1920), (14, 24), (14, 33), (14, 40), (14, 45), (14, 48), (14, 98), (14, 120), (14, 168), (14, 192), (14, 216), (14, 384), (14, 400), (14, 576), (14, 768), (14, 810), (14, 6912), (14, 15360)] : List (ℕ × ℕ)).filter fun x => Nat.ble x.1 (n - q)).map fun x => Nat.descFactorial (n) x.1 / x.2) := by
  have hs := moved_le (u : Equiv.Perm (Fin n))
  have hsize := alt_size (by omega) u (by omega)
  have hm := mem_enum 14 14 (u : Equiv.Perm (Fin n)).cycleType (fun x hx =>
    ⟨Equiv.Perm.two_le_of_mem_cycleType hx, by have := Multiset.le_sum_of_mem hx; omega⟩) (by omega)
  have hpos : 0 < (((u : Equiv.Perm (Fin n)).cycleType).prod * ∏ k ∈ ((u : Equiv.Perm (Fin n)).cycleType).toFinset, (((u : Equiv.Perm (Fin n)).cycleType).count k).factorial) := by
    have h1 := card_cent (u : Equiv.Perm (Fin n))
    have h2 : 0 < Nat.card (centralizer {(u : Equiv.Perm (Fin n))}) := Nat.card_pos
    rw [h1] at h2
    exact Nat.pos_of_mul_pos_left h2
  have heven : ((u : Equiv.Perm (Fin n)).cycleType.sum +
      Multiset.card (u : Equiv.Perm (Fin n)).cycleType) % 2 = 0 := by
    have h1 := Equiv.Perm.mem_alternatingGroup.mp u.2
    rw [Equiv.Perm.sign_of_cycleType] at h1
    by_contra h2
    rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))] at h1
    exact absurd h1 (by decide)
  have ht := List.all_eq_true.mp table_one _ hm
  rw [beq_iff_eq.mpr heven, Bool.not_true, Bool.false_or, List.contains_iff_mem] at ht
  rw [List.mem_map]
  refine ⟨_, List.mem_filter.mpr ⟨ht, Nat.ble_eq.mpr (by change _ ≤ _; omega)⟩, ?_⟩
  exact Nat.div_eq_of_eq_mul_left hpos hsize.symm

private theorem quot_index {G : Type*} [Group G] [Finite G] (z w : G) (hc : Commute z w)
    (ho : (orderOf z).Coprime (orderOf w)) :
    (conjugatesOf (z * w)).ncard =
      (conjugatesOf w).ncard * ((centralizer {z}).subgroupOf (centralizer {w})).index := by
  rw [class_eq_index, class_eq_index, centralizer_mul z w hc ho,
    ← relIndex_mul_index (inf_le_right : centralizer {z} ⊓ centralizer {w} ≤ centralizer {w}),
    inf_relIndex_right, mul_comm]
  rfl

private theorem good_of {x N e t : ℕ} (ht : t.Prime) (hx : x = N * e) (he : e ∣ t - 1)
    (hN : N ≡ 1 [MOD t]) : ((t - 1) % (x % t) == 0 && x % (x % t) == 0) = true ∧ x / (x % t) = N := by
  have h1 := ht.one_lt
  have he0 : 0 < e := Nat.pos_of_dvd_of_pos he (by omega)
  have hle := Nat.le_of_dvd (by omega) he
  have hmod : x % t = e := by
    have h2 : N * e ≡ 1 * e [MOD t] := hN.mul_right e
    rw [one_mul] at h2
    rw [hx]
    exact (show N * e % t = e % t from h2).trans (Nat.mod_eq_of_lt (by omega))
  rw [hmod]
  refine ⟨?_, by rw [hx, Nat.mul_div_cancel _ he0]⟩
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  exact ⟨Nat.mod_eq_zero_of_dvd he, Nat.mod_eq_zero_of_dvd (hx ▸ dvd_mul_left _ _)⟩

/-- No commuting pair of Sylow generators exists when the larger prime is at least `n - 14`. -/
private theorem no_close {n p q : ℕ} (hlo : 150 < n) (hhi : n ≤ 300) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hnp : n < 2 * p) (hqn : q < n) (hclose : n ≤ q + 14)
    {G : Type} [Group G] [Finite G]
    (hN : classSizes G = classSizes (alternatingGroup (Fin n)))
    (hcp : ∀ P : Sylow p G, IsCyclic P) (hcq : ∀ P : Sylow q G, IsCyclic P)
    (P : Sylow p G) (Q : Sylow q G) (z w : G) (hz : zpowers z = (P : Subgroup G))
    (hw : zpowers w = (Q : Subgroup G)) (hc : Commute z w) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hco := coprime_orders hp hq hpq.ne P Q z w hz hw
  have model := fixing_model hp hq hpq (by omega) hnp hqn.le hN P Q z w
  have mem : ∀ g : G, Commute g z → Commute g w → (conjugatesOf g).ncard ∈ ((([(0, 1), (3, 3), (4, 8), (5, 5), (6, 8), (6, 18), (7, 7), (7, 24), (8, 12), (8, 15), (8, 32), (8, 384), (9, 9), (9, 24), (9, 40), (9, 162), (10, 16), (10, 21), (10, 24), (10, 50), (10, 144), (10, 192), (11, 11), (11, 36), (11, 40), (11, 56), (11, 90), (11, 96), (11, 1152), (12, 20), (12, 27), (12, 32), (12, 35), (12, 72), (12, 120), (12, 144), (12, 256), (12, 288), (12, 1944), (12, 46080), (13, 13), (13, 48), (13, 56), (13, 60), (13, 72), (13, 126), (13, 150), (13, 160), (13, 576), (13, 1296), (13, 1920), (14, 24), (14, 33), (14, 40), (14, 45), (14, 48), (14, 98), (14, 120), (14, 168), (14, 192), (14, 216), (14, 384), (14, 400), (14, 576), (14, 768), (14, 810), (14, 6912), (14, 15360)] : List (ℕ × ℕ)).filter fun x => Nat.ble x.1 (n - q)).map fun x => Nat.descFactorial (n) x.1 / x.2) := by
    intro g h1 h2
    obtain ⟨u, hu, hf⟩ := model g hz hw h1 h2
    rw [← hu]
    exact mem_table (by omega) hqn.le (by omega) u hf
  have ha := mem z (Commute.refl z) hc
  have hb := mem w hc.symm (Commute.refl w)
  have hcc := mem (z * w) ((Commute.refl z).mul_left hc.symm) (hc.mul_left (Commute.refl w))
  have hs1 := class_strict hp hq hpq.ne (by omega) (by omega) hnp (by omega) (by omega) hqn.le hN hcp
    P Q z w hz hw hc
  have hs2 := class_strict hq hp hpq.ne' (by omega) (by omega) (by omega) hqn.le hnp (by omega) hN hcq
    Q P w z hw hz hc.symm
  rw [← hc.eq] at hs2
  obtain ⟨e1, he1, hc1⟩ := cyc_class hp P z hz
  obtain ⟨e2, he2, hc2⟩ := cyc_class hq Q w hw
  obtain ⟨e3, he3, hc3⟩ := quot_class hp P z w hz hc hco
  obtain ⟨e4, he4, hc4⟩ := quot_class hq Q w z hw hc.symm hco.symm
  rw [← hc.eq] at hc4
  have hcount := sylow_count_mod hp hq hpq.ne (parity hq hp (by omega) (by omega) (by omega) hnp) hcp w Q hw
    (by rw [← class_eq_index]; exact not_dvd_class hp P z w hz hc.symm)
  have hle : (conjugatesOf (z * w)).ncard ≤ (conjugatesOf z).ncard * (conjugatesOf w).ncard := by
    rw [class_eq_index, class_eq_index, class_eq_index, centralizer_mul z w hc hco]
    exact index_inf_le
  have hpos : ∀ g : G, 0 < (conjugatesOf g).ncard := by
    intro g
    rw [class_eq_index]
    exact Nat.pos_of_ne_zero index_ne_zero_of_finite
  have g1 := good_of hp hc1 he1 (card_sylow_modEq_one p G)
  have g2 := good_of hq hc2 he2 (card_sylow_modEq_one q G)
  have d3 : (conjugatesOf (z * w)).ncard / (conjugatesOf w).ncard =
      Nat.card (Sylow p (centralizer {w})) * e3 := by
    rw [hc3, Nat.mul_div_cancel_left _ (hpos w)]
  have d4 : (conjugatesOf (z * w)).ncard / (conjugatesOf z).ncard =
      Nat.card (Sylow q (centralizer {z})) * e4 := by
    rw [hc4, Nat.mul_div_cancel_left _ (hpos z)]
  have d5 : (conjugatesOf (z * w)).ncard / (conjugatesOf w).ncard =
      ((centralizer {z}).subgroupOf (centralizer {w})).index := by
    rw [quot_index z w hc hco, Nat.mul_div_cancel_left _ (hpos w)]
  have g3 := good_of hp d3 he3 (card_sylow_modEq_one p _)
  have g4 := good_of hq d4 he4 (card_sylow_modEq_one q _)
  have f2 : (conjugatesOf w).ncard < (conjugatesOf (z * w)).ncard :=
    lt_of_le_of_ne (Nat.le_of_dvd (hpos _) (hc3 ▸ dvd_mul_right _ _)) hs2
  have f3 : (conjugatesOf (z * w)).ncard % (conjugatesOf w).ncard = 0 :=
    Nat.mod_eq_zero_of_dvd (hc3 ▸ dvd_mul_right _ _)
  have f4 : (conjugatesOf z).ncard < (conjugatesOf (z * w)).ncard :=
    lt_of_le_of_ne (Nat.le_of_dvd (hpos _) (hc4 ▸ dvd_mul_right _ _)) hs1
  have f5 : (conjugatesOf (z * w)).ncard % (conjugatesOf z).ncard = 0 :=
    Nat.mod_eq_zero_of_dvd (hc4 ▸ dvd_mul_right _ _)
  have hqm := mem_primes hq (by omega) (by omega)
  have hpm := mem_primes hp (by omega) (by omega)
  have hthird := fun (t : ℕ) (ht : t.Prime) (h1 : n < 2 * t) (h2 : t < q) (h3 : t ≠ p) =>
    omega_count hp hq ht (by omega) hpq h2 h3 hnp h1 hqn hN hcp P Q z w hz hw hc
  have hindex := fun (t : ℕ) (ht : t.Prime) (h1 : n < 2 * t) (h2 : t < q) (h3 : t ≠ p) =>
    index_dvd_third hp hq ht (by omega) hpq h2 h3 hnp h1 hqn hN hcp P Q z w hz hw hc
  obtain ⟨i, rfl⟩ : ∃ i, n = q + (i + 1) := ⟨n - q - 1, by omega⟩
  have hr : q + (i + 1) - q = i + 1 := by omega
  rw [hr] at ha hb hcc
  have k2 : (Nat.blt 150 (q + (i + 1)) && Nat.ble (q + (i + 1)) 300) = true := by
    rw [Bool.and_eq_true]; exact ⟨Nat.ble_eq.mpr hlo, Nat.ble_eq.mpr hhi⟩
  by_cases hone : Nat.card (Sylow p (centralizer {w})) = 1
  · refine use_one (check_one q i hqm (by omega) k2) ha hb hcc hpm g2.1 f2 f3 f4 f5 g4.1 hle hnp hpq
      g1.1 ?_ ?_
    · rw [g1.2]
      rw [hone] at hcount
      exact hcount
    · intro t ht h1 h2
      by_cases h3 : t = p
      · subst h3
        rw [d3, hone, one_mul]
        exact Nat.mod_eq_zero_of_dvd he3
      · rw [d5]
        exact Nat.mod_eq_zero_of_dvd (hindex t (primes_prime t ht) h1 h2 h3 hone)
  · refine use_two (check_two q i hqm (by omega) k2) hb hcc hpm g2.1 f2 f3 hnp hpq g3.1 ?_ ?_
    · rw [g3.2]; exact hone
    · intro t ht h1 h2
      rw [g3.2]
      by_cases h3 : t = p
      · subst h3; exact card_sylow_modEq_one t _
      · exact hthird t (primes_prime t ht) h1 h2 h3

private theorem common_primes {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hn : 8 ≤ n)
    (hnp : n < 2 * p) (hpn : p < n) (hnq : n < 2 * q) (hqn : q < n) {G : Type} [Group G] [Finite G]
    (hN : classSizes G = classSizes (alternatingGroup (Fin n)))
    (P : Sylow p G) (Q : Sylow q G) (z w : G) (hz : zpowers z = (P : Subgroup G))
    (hw : zpowers w = (Q : Subgroup G)) :
    ∀ g : G, Commute g z → Commute g w → ∀ t : ℕ, t.Prime → n < 2 * t → t ≤ max p q →
      ¬ t ∣ (conjugatesOf g).ncard := by
  intro g hgz hgw t ht hnt htm
  rcases lt_or_gt_of_ne hpq with h | h
  · rw [max_eq_right h.le] at htm
    obtain ⟨u, hu, hf⟩ := fixing_model hp hq h (by omega) hnp hqn.le hN P Q z w g hz hw hgz hgw
    rw [← hu]
    exact alt_small_primes ht htm (by omega) hnt hqn.le u hf
  · rw [max_eq_left h.le] at htm
    obtain ⟨u, hu, hf⟩ := fixing_model hq hp h (by omega) hnq hpn.le hN Q P w z g hw hz hgw hgz
    rw [← hu]
    exact alt_small_primes ht htm (by omega) hnt hpn.le u hf

/-- Case 1. The Sylow `p`-subgroup generated by `z` is the only one in the centralizer of `w`.
The class of `z * w` is then larger than that of `w` by a factor `m > 1` dividing `t - 1` for
every prime `t` with `n / 2 < t < q`. -/
def H1 : Prop :=
  ∀ n p q : ℕ, 150 < n → n ≤ 300 → p.Prime → q.Prime → p < q → n < 2 * p → q + 14 < n →
    ∀ (G : Type) [Group G] [Finite G],
      classSizes G = classSizes (alternatingGroup (Fin n)) →
      (∀ P : Sylow p G, IsCyclic P) → (∀ Q : Sylow q G, IsCyclic Q) →
      ∀ (a b : G) (K : Subgroup G) [K.Normal], K = zpowers ⁅a, b⁆ → K ≤ center G →
      (Nat.card K).Prime → Nat.card K ≠ p → Nat.card K ≠ q →
      Nat.card K ≤ n → (∀ T : Sylow (Nat.card K) G, ¬ IsMulCommutative T) →
      (conjugatesOf b).ncard = Nat.card K * (conjugatesOf (QuotientGroup.mk' K b)).ncard →
      ((∀ (D : Subgroup G) [D.Normal], 1 < Nat.card D → ¬ p ∣ Nat.card D →
          classSizes (G ⧸ D) ≠ classSizes (alternatingGroup (Fin n))) ∨
        (∀ (D : Subgroup G) [D.Normal], 1 < Nat.card D → ¬ q ∣ Nat.card D →
          classSizes (G ⧸ D) ≠ classSizes (alternatingGroup (Fin n)))) →
      (∀ (H : Subgroup G), H.IsSubnormal → ∀ (S : Type) [Group S] [Finite S]
        (f : H →* S), Function.Surjective f → commutator S = ⊤ →
        p ∣ Nat.card S → q ∣ Nat.card S → ∃ s : S, orderOf s = p * q) →
      ∀ z w : G, Commute z w →
      (∃ P : Sylow p G, zpowers z = (P : Subgroup G)) →
      (∃ Q : Sylow q G, zpowers w = (Q : Subgroup G)) →
      (∀ g : G, Commute g z → Commute g w → ∀ t : ℕ, t.Prime → n < 2 * t → t ≤ q →
        ¬ t ∣ (conjugatesOf g).ncard) →
      (conjugatesOf z).ncard ≠ (conjugatesOf (z * w)).ncard →
      (conjugatesOf w).ncard ≠ (conjugatesOf (z * w)).ncard →
      Nat.card (Sylow p G) ≡ 1 [MOD p * q] →
      (∃ m, 1 < m ∧ (∀ t : ℕ, t.Prime → n < 2 * t → t < q → m ∣ t - 1) ∧
        (conjugatesOf (z * w)).ncard = (conjugatesOf w).ncard * m) →
      False

/-- Case 2. The centralizer of `w` has several Sylow `p`-subgroups. Their number is then one
modulo every prime `t` with `n / 2 < t < q`. -/
def H2 : Prop :=
  ∀ n p q : ℕ, 150 < n → n ≤ 300 → p.Prime → q.Prime → p < q → n < 2 * p → q + 14 < n →
    ∀ (G : Type) [Group G] [Finite G],
      classSizes G = classSizes (alternatingGroup (Fin n)) →
      (∀ P : Sylow p G, IsCyclic P) → (∀ Q : Sylow q G, IsCyclic Q) →
      ∀ (a b : G) (K : Subgroup G) [K.Normal], K = zpowers ⁅a, b⁆ → K ≤ center G →
      (Nat.card K).Prime → Nat.card K ≠ p → Nat.card K ≠ q →
      Nat.card K ≤ n → (∀ T : Sylow (Nat.card K) G, ¬ IsMulCommutative T) →
      (conjugatesOf b).ncard = Nat.card K * (conjugatesOf (QuotientGroup.mk' K b)).ncard →
      ((∀ (D : Subgroup G) [D.Normal], 1 < Nat.card D → ¬ p ∣ Nat.card D →
          classSizes (G ⧸ D) ≠ classSizes (alternatingGroup (Fin n))) ∨
        (∀ (D : Subgroup G) [D.Normal], 1 < Nat.card D → ¬ q ∣ Nat.card D →
          classSizes (G ⧸ D) ≠ classSizes (alternatingGroup (Fin n)))) →
      (∀ (H : Subgroup G), H.IsSubnormal → ∀ (S : Type) [Group S] [Finite S]
        (f : H →* S), Function.Surjective f → commutator S = ⊤ →
        p ∣ Nat.card S → q ∣ Nat.card S → ∃ s : S, orderOf s = p * q) →
      ∀ z w : G, Commute z w →
      (∃ P : Sylow p G, zpowers z = (P : Subgroup G)) →
      (∃ Q : Sylow q G, zpowers w = (Q : Subgroup G)) →
      (∀ g : G, Commute g z → Commute g w → ∀ t : ℕ, t.Prime → n < 2 * t → t ≤ q →
        ¬ t ∣ (conjugatesOf g).ncard) →
      (conjugatesOf z).ncard ≠ (conjugatesOf (z * w)).ncard →
      (conjugatesOf w).ncard ≠ (conjugatesOf (z * w)).ncard →
      1 < Nat.card (Sylow p (centralizer {w})) →
      (∀ t : ℕ, t.Prime → n < 2 * t → t < q →
        Nat.card (Sylow p (centralizer {w})) ≡ 1 [MOD t]) →
      Nat.card (Sylow p G) ≡ Nat.card (Sylow p (centralizer {w})) [MOD q] →
      (∃ m, m ∣ p - 1 ∧ (conjugatesOf (z * w)).ncard =
        (conjugatesOf w).ncard * (Nat.card (Sylow p (centralizer {w})) * m)) →
      False

theorem main : H1 → H2 → OMA.R_mo_209953_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2
  have core : ∀ n p q : ℕ, 150 < n → n ≤ 300 → p.Prime → q.Prime → p < q → n < 2 * p → q < n →
    ∀ (G : Type) [Group G] [Finite G],
      classSizes G = classSizes (alternatingGroup (Fin n)) →
      (∀ P : Sylow p G, IsCyclic P) → (∀ Q : Sylow q G, IsCyclic Q) →
      ∀ (a b : G) (K : Subgroup G) [K.Normal], K = zpowers ⁅a, b⁆ → K ≤ center G →
      (Nat.card K).Prime → Nat.card K ≠ p → Nat.card K ≠ q →
      Nat.card K ≤ n → (∀ T : Sylow (Nat.card K) G, ¬ IsMulCommutative T) →
      (conjugatesOf b).ncard = Nat.card K * (conjugatesOf (QuotientGroup.mk' K b)).ncard →
      ((∀ (D : Subgroup G) [D.Normal], 1 < Nat.card D → ¬ p ∣ Nat.card D →
          classSizes (G ⧸ D) ≠ classSizes (alternatingGroup (Fin n))) ∨
        (∀ (D : Subgroup G) [D.Normal], 1 < Nat.card D → ¬ q ∣ Nat.card D →
          classSizes (G ⧸ D) ≠ classSizes (alternatingGroup (Fin n)))) →
      (∀ (H : Subgroup G), H.IsSubnormal → ∀ (S : Type) [Group S] [Finite S]
        (f : H →* S), Function.Surjective f → commutator S = ⊤ →
        p ∣ Nat.card S → q ∣ Nat.card S → ∃ s : S, orderOf s = p * q) →
      ∀ z w : G, Commute z w →
      (∃ P : Sylow p G, zpowers z = (P : Subgroup G)) →
      (∃ Q : Sylow q G, zpowers w = (Q : Subgroup G)) →
      (∀ g : G, Commute g z → Commute g w → ∀ t : ℕ, t.Prime → n < 2 * t → t ≤ q →
        ¬ t ∣ (conjugatesOf g).ncard) →
      (conjugatesOf z).ncard ≠ (conjugatesOf (z * w)).ncard →
      (conjugatesOf w).ncard ≠ (conjugatesOf (z * w)).ncard →
      False := by
    intro n p q hlo hhi hp hq hpq hnp hqn G _ _ hN hcp hcq a b K _ hKz hKc hKp hKnp hKnq hKn hKT hratio
      hD hS z w hc hP' hQ' hclass hs1 hs2
    obtain ⟨P, hP⟩ := hP'
    obtain ⟨Q, hQ⟩ := hQ'
    have : Fact p.Prime := ⟨hp⟩
    have : Fact q.Prime := ⟨hq⟩
    have hco := coprime_orders hp hq hpq.ne P Q z w hP hQ
    have hrange : q + 14 < n := by
      by_contra hfar
      exact no_close hlo hhi hp hq hpq hnp hqn (by omega) hN hcp hcq P Q z w hP hQ hc
    obtain ⟨m, hm, hcl⟩ := quot_class hp P z w hP hc hco
    have hcount := sylow_count_mod hp hq hpq.ne (parity hq hp (by omega) (by omega) (by omega) hnp) hcp w Q hQ
      (by rw [← class_eq_index]; exact not_dvd_class hp P z w hP hc.symm)
    have hpos : 0 < (conjugatesOf w).ncard := by
      rw [class_eq_index]
      exact Nat.pos_of_ne_zero index_ne_zero_of_finite
    by_cases hone : Nat.card (Sylow p (centralizer {w})) = 1
    · rw [hone] at hcount
      have hqi := quot_index z w hc hco
      have hmi : m = ((centralizer {z}).subgroupOf (centralizer {w})).index := by
        rw [hone, one_mul, hqi] at hcl
        exact (Nat.eq_of_mul_eq_mul_left hpos hcl).symm
      refine h1 n p q hlo hhi hp hq hpq hnp hrange G hN hcp hcq a b K hKz hKc hKp hKnp hKnq
        hKn hKT hratio hD hS z w hc ⟨P, hP⟩ ⟨Q, hQ⟩ hclass hs1 hs2
        ((Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes hp hq).mpr hpq.ne)).mp
          ⟨card_sylow_modEq_one p G, hcount⟩)
        ⟨((centralizer {z}).subgroupOf (centralizer {w})).index, ?_, ?_, hqi⟩
      · have h3 : 0 < ((centralizer {z}).subgroupOf (centralizer {w})).index :=
          Nat.pos_of_ne_zero index_ne_zero_of_finite
        have h4 : ((centralizer {z}).subgroupOf (centralizer {w})).index ≠ 1 := by
          intro h5
          rw [h5, mul_one] at hqi
          exact hs2 hqi.symm
        omega
      · intro t ht hnt htq
        by_cases h3 : t = p
        · subst h3; exact hmi ▸ hm
        · exact index_dvd_third hp hq ht (by omega) hpq htq h3 hnp hnt hqn hN hcp P Q z w hP hQ hc hone
    · have hgt : 1 < Nat.card (Sylow p (centralizer {w})) := by
        have h3 : 0 < Nat.card (Sylow p (centralizer {w})) := Nat.card_pos
        omega
      refine h2 n p q hlo hhi hp hq hpq hnp hrange G hN hcp hcq a b K hKz hKc hKp hKnp hKnq
        hKn hKT hratio hD hS z w hc ⟨P, hP⟩ ⟨Q, hQ⟩ hclass hs1 hs2 hgt ?_ hcount ⟨m, hm, hcl⟩
      intro t ht hnt htq
      by_cases h3 : t = p
      · subst h3; exact card_sylow_modEq_one t _
      · exact omega_count hp hq ht (by omega) hpq htq h3 hnp hnt hqn hN hcp P Q z w hP hQ hc
  intro n p q hlo hhi _ hn8 hp hq hpq hnp hpn hnq hqn G _ _ hN hcp hcq a b K _
    hKz hKc hKp hKnp hKnq hKn hKT hratio hD hS x hx
  by_contra hbad
  obtain ⟨z, w, hc, ⟨P, hP⟩, ⟨Q, hQ⟩⟩ := commuting hp hq hpq (parity hp hq hn8 hnp hqn hnq)
    hcp hcq x hx hbad
  have hclass := common_primes hp hq hpq hn8 hnp hpn hnq hqn hN P Q z w hP hQ
  have hs1 := class_strict hp hq hpq (by omega) (by omega) hnp hpn.le hnq hqn.le hN hcp P Q z w hP hQ hc
  have hs2 := class_strict hq hp hpq.symm (by omega) (by omega) hnq hqn.le hnp hpn.le hN hcq Q P w z
    hQ hP hc.symm
  rcases lt_or_gt_of_ne hpq with h | h
  · rw [max_eq_right h.le] at hclass
    rw [← hc.eq] at hs2
    exact core n p q hlo hhi hp hq h hnp hqn G hN hcp hcq a b K hKz hKc hKp hKnp hKnq hKn hKT
      hratio (Or.inl hD) hS z w hc ⟨P, hP⟩ ⟨Q, hQ⟩ hclass hs1 hs2
  · rw [max_eq_left h.le] at hclass
    rw [hc.eq] at hs1
    exact core n q p hlo hhi hq hp h hnq hpn G hN hcq hcp a b K hKz hKc hKp hKnq hKnp hKn hKT
      hratio (Or.inr hD) (fun H hH S _ _ f hf hS' hqS hpS => by
        rw [mul_comm]; exact hS H hH S f hf hS' hpS hqS) w z hc.symm ⟨Q, hQ⟩ ⟨P, hP⟩
      (fun g h3 h4 => hclass g h4 h3) hs2 hs1

end OMA.R_mo_209953_R1_H2_R1_H1_R1_H2_R1_H1_R1
