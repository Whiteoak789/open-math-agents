import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R2_H2_R1_H2_R1_H2_R1

/-
Proof of `H1` for `Erdos1162.erdos_1162.variants.roney_dougal_tracey.R2.H2.R1.H2.R1.H2.R1`:
orbit-stratified counting, generation, and element-movement bounds for `3`-subgroups `J ≤ Q`
of a Sylow `3`-subgroup of `Equiv.Perm (Fin t)`.

Based on Colva M. Roney-Dougal and Gareth Tracey,
"Subgroups of symmetric groups: enumeration and asymptotic properties",
https://arxiv.org/abs/2503.05416 (Section 4, Proposition 4.9 and Theorem 4.10).
-/

namespace OMA_H1_Proof

open Finset

/- Section 1: Orbit sizes, pigeonhole, and alternatingGroup on 3-element types -/

lemma exists_ge_of_mul_le_sum {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℕ) (c : ℕ)
    (h : c * Fintype.card ι ≤ ∑ i : ι, f i) : ∃ i : ι, c ≤ f i := by
  by_contra hlt
  push Not at hlt
  have hsum : ∑ i : ι, f i < ∑ _i : ι, c :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hlt i)
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hsum
  omega

lemma card_orbit_is_three_pow {G α : Type*} [Group G] [Finite G] [MulAction G α] [Finite α]
    (hG : IsPGroup 3 G) (x : α) :
    ∃ k : ℕ, Nat.card (MulAction.orbit G x) = 3 ^ k := by
  have : Fintype G := Fintype.ofFinite G
  have : Fintype α := Fintype.ofFinite α
  classical
  have hmul : Nat.card (MulAction.orbit G x) * Nat.card (MulAction.stabilizer G x) = Nat.card G := by
    simpa [Nat.card_eq_fintype_card] using
      MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
  have hdvd : Nat.card (MulAction.orbit G x) ∣ Nat.card G := ⟨_, hmul.symm⟩
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := 3) (G := G)).mp hG
  rw [hn] at hdvd
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd
  exact ⟨k, hk⟩

lemma three_pow_trichotomy {m : ℕ} (hm : ∃ k : ℕ, m = 3 ^ k) :
    m = 1 ∨ m = 3 ∨ (9 ≤ m ∧ 9 ∣ m) := by
  obtain ⟨k, rfl⟩ := hm
  match k with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | k + 2 =>
    right; right
    have hpow : 3 ^ (k + 2) = 9 * 3 ^ k := by ring
    refine ⟨?_, ⟨3 ^ k, hpow⟩⟩
    rw [hpow]
    have hpos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    omega

lemma mem_alternatingGroup_of_three_pow {α : Type*} [Fintype α] [DecidableEq α]
    (g : Equiv.Perm α) (n : ℕ) (hg : g ^ (3 ^ n) = 1) :
    g ∈ alternatingGroup α := by
  rw [Equiv.Perm.mem_alternatingGroup]
  have hpow : (Equiv.Perm.sign g) ^ (3 ^ n) = 1 := by
    rw [← map_pow, hg, map_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h
  · exact h
  · exfalso
    rw [h] at hpow
    have hodd : Odd (3 ^ n) := Odd.pow (by decide : Odd 3)
    rw [Odd.neg_one_pow hodd] at hpow
    exact absurd hpow (by decide)

lemma card_alternatingGroup_three {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 3) :
    Nat.card (alternatingGroup α) = 3 := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hsurj : Function.Surjective (Equiv.Perm.sign (α := α)) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · obtain ⟨a, b, hab⟩ := exists_pair_ne α
      exact ⟨Equiv.swap a b, Equiv.Perm.sign_swap hab⟩
  have hquot : Nat.card (Equiv.Perm α ⧸ Equiv.Perm.sign.ker) = 2 := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv]
    rw [Nat.card_eq_fintype_card]
    decide
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (Equiv.Perm.sign (α := α)).ker
  change Nat.card (Equiv.Perm α) = Nat.card (Equiv.Perm α ⧸ Equiv.Perm.sign.ker) * Nat.card (alternatingGroup α) at hlag
  have h6 : Nat.card (Equiv.Perm α) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, hα]; decide
  rw [h6, hquot] at hlag
  omega

lemma alternatingGroup_three_comm {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 3) (a b : alternatingGroup α) : a * b = b * a := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : Nat.card (alternatingGroup α) = 3 := card_alternatingGroup_three hα
  have hcyc : IsCyclic (alternatingGroup α) := isCyclic_of_prime_card hcard
  let _ : CommGroup (alternatingGroup α) := IsCyclic.commGroup
  exact mul_comm a b

lemma alternatingGroup_three_pow_three {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 3) (a : alternatingGroup α) : a ^ 3 = 1 := by
  have hcard : Fintype.card (alternatingGroup α) = 3 := by
    rw [← Nat.card_eq_fintype_card]
    exact card_alternatingGroup_three hα
  rw [← hcard]
  exact pow_card_eq_one (x := a)

lemma alternatingGroup_three_no_fixed_of_ne_one {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 3) (a : alternatingGroup α) (ha : a ≠ 1) (x : α) :
    a.1 x ≠ x := by
  intro hfix
  apply ha
  apply Subtype.ext
  have h3 : a.1 ^ 3 = 1 := by
    have := congrArg Subtype.val (alternatingGroup_three_pow_three hα a)
    simpa using this
  have h2 : a.1 ^ 2 = 1 := by
    have hcard_compl : (Finset.univ.erase x).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hα]
    obtain ⟨u, v, huv, hset⟩ := Finset.card_eq_two.mp hcard_compl
    have hu_ne : u ≠ x := (Finset.mem_erase.mp (by rw [hset]; simp)).1
    have hv_ne : v ≠ x := (Finset.mem_erase.mp (by rw [hset]; simp)).1
    have hmem : ∀ z : α, z = x ∨ z = u ∨ z = v := by
      intro z
      by_cases hzx : z = x
      · exact Or.inl hzx
      · have hz : z ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ z⟩
        rw [hset] at hz
        simpa using Or.inr hz
    have hau : a.1 u = u ∨ a.1 u = v := by
      rcases hmem (a.1 u) with h | h | h
      · exfalso; exact hu_ne (a.1.injective (h.trans hfix.symm))
      · exact Or.inl h
      · exact Or.inr h
    have hav : a.1 v = u ∨ a.1 v = v := by
      rcases hmem (a.1 v) with h | h | h
      · exfalso; exact hv_ne (a.1.injective (h.trans hfix.symm))
      · exact Or.inl h
      · exact Or.inr h
    ext z
    simp only [sq, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    rcases hmem z with rfl | rfl | rfl
    · simp [hfix]
    · rcases hau with h1 | h1
      · simp [h1]
      · rcases hav with h2 | h2
        · simp [h1, h2]
        · exfalso; exact huv (a.1.injective (h1.trans h2.symm))
    · rcases hav with h1 | h1
      · rcases hau with h2 | h2
        · exfalso; exact huv (a.1.injective (h2.trans h1.symm))
        · simp [h1, h2]
      · simp [h1]
  calc a.1 = a.1 ^ 3 * (a.1 ^ 2)⁻¹ := by group
    _ = 1 * 1⁻¹ := by rw [h3, h2]
    _ = 1 := by simp

noncomputable def alternatingGroupThreeEquiv {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 3) :
    alternatingGroup α ≃* Multiplicative (ZMod 3) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : Nat.card (alternatingGroup α) = 3 := card_alternatingGroup_three hα
  have hcyc : IsCyclic (alternatingGroup α) := isCyclic_of_prime_card hcard
  let g : alternatingGroup α := (IsCyclic.exists_generator (α := alternatingGroup α)).choose
  have hg : ∀ x : alternatingGroup α, x ∈ Subgroup.zpowers g :=
    (IsCyclic.exists_generator (α := alternatingGroup α)).choose_spec
  have hord : orderOf g = 3 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard]
  let φ : Multiplicative (ZMod 3) →* alternatingGroup α :=
    { toFun := fun k => g ^ (Multiplicative.toAdd k).val
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, ZMod.val_add]
        rw [← pow_add]; simpa [hord] using (pow_mod_orderOf g ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val)) }
  have hbij : Function.Bijective φ := by
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_one]
      intro k hk
      have hdv : orderOf g ∣ (Multiplicative.toAdd k).val := orderOf_dvd_of_pow_eq_one hk
      rw [hord] at hdv
      have hlt : (Multiplicative.toAdd k).val < 3 := ZMod.val_lt _
      have hz : (Multiplicative.toAdd k).val = 0 := Nat.eq_zero_of_dvd_of_lt hdv hlt
      have : Multiplicative.toAdd k = 0 := (ZMod.val_eq_zero _).mp hz
      simpa using congrArg Multiplicative.ofAdd this
    have hcard_eq : Fintype.card (Multiplicative (ZMod 3)) = Fintype.card (alternatingGroup α) := by
      rw [Fintype.card_of_bijective (Equiv.bijective Multiplicative.toAdd), ZMod.card 3,
          ← Nat.card_eq_fintype_card, hcard]
    exact (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_eq⟩
  exact (MulEquiv.ofBijective φ hbij).symm

/- Section 2: General movement element `g` via double counting (Burnside) -/

lemma exists_element_moving_many {t : ℕ} (Q : Sylow 3 (Equiv.Perm (Fin t)))
    (S₁ S₂ : Finset (Fin t)) (hdisj : Disjoint S₁ S₂)
    (J : Subgroup (Q : Subgroup (Equiv.Perm (Fin t))))
    (hS₁ : ∀ x : Fin t, x ∈ S₁ ↔ Nat.card (MulAction.orbit (J.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype) x) = 3)
    (hS₂ : ∀ x : Fin t, x ∈ S₂ ↔ 9 ≤ Nat.card (MulAction.orbit (J.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype) x)) :
    ∃ (g : (Q : Subgroup (Equiv.Perm (Fin t)))) (M : ℕ),
      g ∈ J ∧ (Finset.univ.filter (fun x : Fin t => g.1 x ≠ x)).card = M ∧
      6 * S₁.card + 8 * S₂.card ≤ 9 * M := by
  classical
  let J' : Subgroup (Equiv.Perm (Fin t)) := J.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype
  have hmove_x : ∀ x : Fin t,
      (Finset.univ.filter (fun g : J' => g.1 x ≠ x)).card +
      Nat.card (MulAction.stabilizer J' x) = Fintype.card J' := by
    intro x
    have hstab : Nat.card (MulAction.stabilizer J' x) =
        (Finset.univ.filter (fun g : J' => g.1 x = x)).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
    rw [hstab, add_comm]
    simpa [Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset J'))
        (p := fun g : J' => g.1 x = x)
  have hS1_pt : ∀ x ∈ S₁, 9 * (Finset.univ.filter (fun g : J' => g.1 x ≠ x)).card = 6 * Fintype.card J' := by
    intro x hx
    have horb : Nat.card (MulAction.orbit J' x) = 3 := (hS₁ x).mp hx
    have hmul : Nat.card (MulAction.orbit J' x) * Nat.card (MulAction.stabilizer J' x) = Fintype.card J' := by
      simpa [Nat.card_eq_fintype_card] using
        MulAction.card_orbit_mul_card_stabilizer_eq_card_group J' x
    rw [horb] at hmul
    have hm := hmove_x x
    omega
  have hS2_pt : ∀ x ∈ S₂, 8 * Fintype.card J' ≤ 9 * (Finset.univ.filter (fun g : J' => g.1 x ≠ x)).card := by
    intro x hx
    have horb : 9 ≤ Nat.card (MulAction.orbit J' x) := (hS₂ x).mp hx
    have hmul : Nat.card (MulAction.orbit J' x) * Nat.card (MulAction.stabilizer J' x) = Fintype.card J' := by
      simpa [Nat.card_eq_fintype_card] using
        MulAction.card_orbit_mul_card_stabilizer_eq_card_group J' x
    have hle : 9 * Nat.card (MulAction.stabilizer J' x) ≤ Fintype.card J' := by
      calc 9 * Nat.card (MulAction.stabilizer J' x)
          ≤ Nat.card (MulAction.orbit J' x) * Nat.card (MulAction.stabilizer J' x) :=
            Nat.mul_le_mul_right _ horb
        _ = Fintype.card J' := hmul
    have hm := hmove_x x
    omega
  have hsum : (6 * S₁.card + 8 * S₂.card) * Fintype.card J' ≤
      ∑ g : J', 9 * (Finset.univ.filter (fun x : Fin t => g.1 x ≠ x)).card := by
    calc (6 * S₁.card + 8 * S₂.card) * Fintype.card J'
        = (∑ _x ∈ S₁, 6 * Fintype.card J') + (∑ _x ∈ S₂, 8 * Fintype.card J') := by
          simp [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ (∑ x ∈ S₁, 9 * (Finset.univ.filter (fun g : J' => g.1 x ≠ x)).card) +
          (∑ x ∈ S₂, 9 * (Finset.univ.filter (fun g : J' => g.1 x ≠ x)).card) := by
          apply Nat.add_le_add
          · exact Finset.sum_le_sum (fun x hx => le_of_eq (hS1_pt x hx).symm)
          · exact Finset.sum_le_sum hS2_pt
      _ = ∑ x ∈ S₁ ∪ S₂, 9 * (Finset.univ.filter (fun g : J' => g.1 x ≠ x)).card := by
          rw [Finset.sum_union hdisj]
      _ ≤ ∑ x : Fin t, 9 * (Finset.univ.filter (fun g : J' => g.1 x ≠ x)).card := by
          exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = ∑ g : J', 9 * (Finset.univ.filter (fun x : Fin t => g.1 x ≠ x)).card := by
          simp only [← Finset.mul_sum]
          congr 1
          simp only [Finset.card_filter]
          exact Finset.sum_comm
  obtain ⟨g', hg'⟩ := exists_ge_of_mul_le_sum
    (fun g : J' => 9 * (Finset.univ.filter (fun x : Fin t => g.1 x ≠ x)).card)
    (6 * S₁.card + 8 * S₂.card) hsum
  obtain ⟨g, hgJ, hgeq⟩ := Subgroup.mem_map.mp g'.2
  refine ⟨g, (Finset.univ.filter (fun x : Fin t => g.1 x ≠ x)).card, hgJ, rfl, ?_⟩
  have hval : g.1 = g'.1 := hgeq
  rwa [hval]

/- Section 3: Orbit partitions of S₁ and S₂, d₁ ≤ |S₁|/3, and central element z -/

noncomputable def orbitFinset {α : Type*} [Fintype α] (G : Subgroup (Equiv.Perm α)) (x : α) :
    Finset α := by
  classical
  exact Finset.univ.filter (fun y : α => y ∈ MulAction.orbit G x)

lemma mem_orbitFinset {α : Type*} [Fintype α] (G : Subgroup (Equiv.Perm α)) (x y : α) :
    y ∈ orbitFinset G x ↔ y ∈ MulAction.orbit G x := by
  classical
  simp [orbitFinset]

lemma card_orbitFinset {α : Type*} [Fintype α] (G : Subgroup (Equiv.Perm α)) (x : α) :
    (orbitFinset G x).card = Nat.card (MulAction.orbit G x) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

lemma orbitFinset_eq_of_mem {α : Type*} [Fintype α] (G : Subgroup (Equiv.Perm α)) {x y : α}
    (h : y ∈ MulAction.orbit G x) : orbitFinset G y = orbitFinset G x := by
  ext z
  rw [mem_orbitFinset, mem_orbitFinset, MulAction.orbit_eq_iff.mpr h]

lemma orbit_partition_S1 {t : ℕ} (J' : Subgroup (Equiv.Perm (Fin t)))
    (S₁ : Finset (Fin t))
    (hS₁ : ∀ x : Fin t, x ∈ S₁ ↔ Nat.card (MulAction.orbit J' x) = 3) :
    let Orb₁ : Finset (Finset (Fin t)) := S₁.image (orbitFinset J')
    (∀ O ∈ Orb₁, O.card = 3 ∧ O ⊆ S₁ ∧ ∃ x ∈ S₁, O = orbitFinset J' x) ∧
    (Orb₁ : Set (Finset (Fin t))).PairwiseDisjoint id ∧
    Orb₁.biUnion id = S₁ ∧
    S₁.card = 3 * Orb₁.card := by
  classical
  intro Orb₁
  have hO_props : ∀ O ∈ Orb₁, O.card = 3 ∧ O ⊆ S₁ ∧ ∃ x ∈ S₁, O = orbitFinset J' x := by
    intro O hO
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hO
    refine ⟨?_, ?_, ⟨x, hxS, rfl⟩⟩
    · rw [card_orbitFinset]; exact (hS₁ x).mp hxS
    · intro y hy
      rw [mem_orbitFinset] at hy
      rw [hS₁ y, MulAction.orbit_eq_iff.mpr hy]
      exact (hS₁ x).mp hxS
  have hdisj : (Orb₁ : Set (Finset (Fin t))).PairwiseDisjoint id := by
    intro O₁ hO₁ O₂ hO₂ hne
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hO₁
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hO₂
    rw [mem_orbitFinset] at hy₁ hy₂
    exact hne ((orbitFinset_eq_of_mem J' hy₁).symm.trans (orbitFinset_eq_of_mem J' hy₂))
  have hbiU : Orb₁.biUnion id = S₁ := by
    ext y
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨O, hO, hyO⟩
      exact (hO_props O hO).2.1 hyO
    · intro hyS
      refine ⟨orbitFinset J' y, Finset.mem_image_of_mem (orbitFinset J') hyS, ?_⟩
      rw [mem_orbitFinset]
      exact MulAction.mem_orbit_self y
  have hcard : S₁.card = 3 * Orb₁.card := by
    rw [← hbiU, Finset.card_biUnion hdisj]
    calc ∑ O ∈ Orb₁, O.card = ∑ _O ∈ Orb₁, 3 := Finset.sum_congr rfl (fun O hO => (hO_props O hO).1)
      _ = 3 * Orb₁.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact ⟨hO_props, hdisj, hbiU, hcard⟩

lemma nine_dvd_card_S2 {t : ℕ} (J' : Subgroup (Equiv.Perm (Fin t))) (hJ' : IsPGroup 3 J')
    (S₂ : Finset (Fin t))
    (hS₂ : ∀ x : Fin t, x ∈ S₂ ↔ 9 ≤ Nat.card (MulAction.orbit J' x)) :
    9 ∣ S₂.card := by
  classical
  let Orb₂ : Finset (Finset (Fin t)) := S₂.image (orbitFinset J')
  have hdisj : (Orb₂ : Set (Finset (Fin t))).PairwiseDisjoint id := by
    intro O₁ hO₁ O₂ hO₂ hne
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hO₁
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hO₂
    rw [mem_orbitFinset] at hy₁ hy₂
    exact hne ((orbitFinset_eq_of_mem J' hy₁).symm.trans (orbitFinset_eq_of_mem J' hy₂))
  have hbiU : Orb₂.biUnion id = S₂ := by
    ext y
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨O, hO, hyO⟩
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hO
      rw [mem_orbitFinset] at hyO
      rw [hS₂ y, MulAction.orbit_eq_iff.mpr hyO]
      exact (hS₂ x).mp hxS
    · intro hyS
      refine ⟨orbitFinset J' y, Finset.mem_image_of_mem (orbitFinset J') hyS, ?_⟩
      rw [mem_orbitFinset]
      exact MulAction.mem_orbit_self y
  rw [← hbiU, Finset.card_biUnion hdisj]
  apply Finset.dvd_sum
  intro O hO
  obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hO
  dsimp only [id]
  rw [card_orbitFinset]
  have h9le : 9 ≤ Nat.card (MulAction.orbit J' x) := (hS₂ x).mp hxS
  have hpow := card_orbit_is_three_pow hJ' x
  rcases three_pow_trichotomy hpow with h | h | ⟨_, hd⟩ <;> omega

/-- Restriction of a permutation subgroup preserving a subset `s` to `Equiv.Perm s`. -/
def restrictToInvariant {α : Type*} (G : Subgroup (Equiv.Perm α)) (s : Set α)
    (hs : ∀ g ∈ G, ∀ x ∈ s, g x ∈ s) :
    G →* Equiv.Perm s where
  toFun g :=
    { toFun := fun x => ⟨g.1 x.1, hs g.1 g.2 x.1 x.2⟩
      invFun := fun x => ⟨g.1⁻¹ x.1, hs g.1⁻¹ (G.inv_mem g.2) x.1 x.2⟩
      left_inv := fun x => by ext; simp
      right_inv := fun x => by ext; simp }
  map_one' := by ext x; simp
  map_mul' := fun g₁ g₂ => by ext x; simp

lemma restrictToInvariant_mem_alt {α : Type*} [Fintype α] [DecidableEq α]
    (G : Subgroup (Equiv.Perm α)) (hG : IsPGroup 3 G) (s : Finset α)
    (hs : ∀ g ∈ G, ∀ x ∈ (s : Set α), g x ∈ (s : Set α)) (g : G) :
    restrictToInvariant G (s : Set α) hs g ∈ alternatingGroup s := by
  obtain ⟨n, hn⟩ := hG g
  apply mem_alternatingGroup_of_three_pow _ n
  rw [← map_pow, hn, map_one]

/-- Homomorphism from `J'` to the product of `alternatingGroup O` over orbits `O ∈ Orb₁`. -/
def altProjS1 {t : ℕ} (J' : Subgroup (Equiv.Perm (Fin t))) (hJ' : IsPGroup 3 J')
    (Orb₁ : Finset (Finset (Fin t)))
    (hinv : ∀ O ∈ Orb₁, ∀ g ∈ J', ∀ x ∈ (O : Set (Fin t)), g x ∈ (O : Set (Fin t))) :
    J' →* ∀ O : Orb₁, alternatingGroup O.1 where
  toFun g O := ⟨restrictToInvariant J' (O.1 : Set (Fin t)) (hinv O.1 O.2) g,
    restrictToInvariant_mem_alt J' hJ' O.1 (hinv O.1 O.2) g⟩
  map_one' := by ext O x; simp [restrictToInvariant]
  map_mul' := fun g₁ g₂ => by ext O x; simp [restrictToInvariant]

lemma d1_le_and_central_z {t : ℕ} (Q : Sylow 3 (Equiv.Perm (Fin t)))
    (S₁ S₂ : Finset (Fin t)) (d₁ : ℕ)
    (J : Subgroup (Q : Subgroup (Equiv.Perm (Fin t))))
    (hS₁ : ∀ x : Fin t, x ∈ S₁ ↔ Nat.card (MulAction.orbit (J.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype) x) = 3)
    (hS₂ : ∀ x : Fin t, x ∈ S₂ ↔ 9 ≤ Nat.card (MulAction.orbit (J.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype) x))
    (hd₁ : Nat.card {g : J.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype // ∀ x ∈ S₂, g.1 x = x} = 3 ^ d₁) :
    d₁ ≤ S₁.card / 3 ∧
    ∃ (z : (Q : Subgroup (Equiv.Perm (Fin t)))) (r : ℕ),
      z ∈ J ∧ (∀ g ∈ J, z * g = g * z) ∧ z.1 ^ 3 = 1 ∧
      (Finset.univ.filter (fun x : Fin t => z.1 x ≠ x)).card = 3 * r ∧
      2 * d₁ ≤ 3 * r := by
  classical
  let J' : Subgroup (Equiv.Perm (Fin t)) := J.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype
  have hJ' : IsPGroup 3 J' := (Q.isPGroup'.to_subgroup J).map _
  let Orb₁ : Finset (Finset (Fin t)) := S₁.image (orbitFinset J')
  obtain ⟨hO_props, hO_disj, hO_biU, hS1_card⟩ := orbit_partition_S1 J' S₁ hS₁
  have hinv : ∀ O ∈ Orb₁, ∀ g ∈ J', ∀ x ∈ (O : Set (Fin t)), g x ∈ (O : Set (Fin t)) := by
    intro O hO g hg x hx
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hO
    simp only [Finset.mem_coe, mem_orbitFinset] at hx ⊢
    obtain ⟨h, rfl⟩ := hx
    exact ⟨⟨g, hg⟩ * h, rfl⟩
  let ρ := altProjS1 J' hJ' Orb₁ hinv
  let K : Subgroup J' :=
    { carrier := {g : J' | ∀ x ∈ S₂, g.1 x = x}
      mul_mem' := fun {a b} ha hb x hx => by
        change a.1 (b.1 x) = x
        rw [hb x hx, ha x hx]
      one_mem' := fun x _ => rfl
      inv_mem' := fun {a} ha x hx => by
        change (a.1 : Equiv.Perm (Fin t))⁻¹ x = x
        simpa using congrArg (fun y => a.1⁻¹ y) (ha x hx).symm }
  have hcardK : Nat.card K = 3 ^ d₁ := hd₁
  have hfix_outside : ∀ (g : J') (x : Fin t), x ∉ S₁ → x ∉ S₂ → g.1 x = x := by
    intro g x hx1 hx2
    have hpow := card_orbit_is_three_pow hJ' x
    have h1 : Fintype.card (MulAction.orbit J' x) = 1 := by
      rw [← Nat.card_eq_fintype_card]
      rcases three_pow_trichotomy hpow with h | h | ⟨h, _⟩
      · exact h
      · exact absurd ((hS₁ x).mpr h) hx1
      · exact absurd ((hS₂ x).mpr h) hx2
    have : Subsingleton (MulAction.orbit J' x) :=
      Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hmem : g.1 x ∈ MulAction.orbit J' x := ⟨g, rfl⟩
    exact congrArg Subtype.val
      (Subsingleton.elim (⟨g.1 x, hmem⟩ : MulAction.orbit J' x) ⟨x, MulAction.mem_orbit_self x⟩)
  let Active : Finset (Finset (Fin t)) := Orb₁.filter (fun O => ∃ k : K, ∃ x ∈ O, k.1.1 x ≠ x)
  let ρAct : K →* ∀ O : Active, alternatingGroup O.1 :=
    { toFun := fun k O => ρ k.1 ⟨O.1, (Finset.mem_filter.mp O.2).1⟩
      map_one' := by ext O x; simp [ρ, altProjS1, restrictToInvariant]
      map_mul' := fun a b => by ext O x; simp [ρ, altProjS1, restrictToInvariant] }
  have hρAct_inj : Function.Injective ρAct := by
    rw [injective_iff_map_eq_one]
    intro k hk
    apply Subtype.ext; apply Subtype.ext; apply Equiv.Perm.ext; intro x
    change k.1.1 x = x
    by_cases hx2 : x ∈ S₂
    · exact k.2 x hx2
    · by_cases hx1 : x ∈ S₁
      · let O := orbitFinset J' x
        have hO : O ∈ Orb₁ := Finset.mem_image_of_mem (orbitFinset J') hx1
        have hxO : x ∈ O := (mem_orbitFinset J' x x).mpr (MulAction.mem_orbit_self x)
        by_cases hact : O ∈ Active
        · have h1 := congrFun hk ⟨O, hact⟩
          have h2 := congrArg (fun p : alternatingGroup O => (p.1 ⟨x, hxO⟩).1) h1
          simpa [ρAct, ρ, altProjS1, restrictToInvariant] using h2
        · simp only [Active, Finset.mem_filter, hO, true_and, not_exists] at hact
          by_contra hne
          exact hact k x ⟨hxO, hne⟩
      · exact hfix_outside k.1 x hx1 hx2
  have hcard_prod : Nat.card (∀ O : Active, alternatingGroup O.1) = 3 ^ Active.card := by
    rw [Nat.card_pi]
    have hO3 : ∀ O : Active, Nat.card (alternatingGroup O.1) = 3 := by
      intro O
      apply card_alternatingGroup_three
      rw [Fintype.card_coe]
      exact (hO_props O.1 (Finset.mem_filter.mp O.2).1).1
    calc ∏ O : Active, Nat.card (alternatingGroup O.1)
        = ∏ _O : Active, 3 := Finset.prod_congr rfl (fun O _ => hO3 O)
      _ = 3 ^ Active.card := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have hd1_le_act : d₁ ≤ Active.card := by
    have hle : Nat.card K ≤ Nat.card (∀ O : Active, alternatingGroup O.1) :=
      Nat.card_le_card_of_injective ρAct hρAct_inj
    rw [hcardK, hcard_prod] at hle
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hle
  have hd1_le_S1 : d₁ ≤ S₁.card / 3 := by
    have hact_le : Active.card ≤ Orb₁.card := Finset.card_filter_le _ _
    have hS1' : S₁.card = 3 * Orb₁.card := hS1_card
    omega
  refine ⟨hd1_le_S1, ?_⟩
  have hO_count : ∀ O : Active,
      3 * (Finset.univ.filter (fun k : K => ρAct k O ≠ 1)).card = 2 * Fintype.card K := by
    intro O
    let φO : K →* alternatingGroup O.1 :=
      { toFun := fun k => ρAct k O
        map_one' := by simp
        map_mul' := fun a b => by simp }
    have hO3 : Fintype.card O.1 = 3 := by
      rw [Fintype.card_coe]
      exact (hO_props O.1 (Finset.mem_filter.mp O.2).1).1
    have hcard_alt : Nat.card (alternatingGroup O.1) = 3 := card_alternatingGroup_three hO3
    have hne_bot : φO.range ≠ ⊥ := by
      intro hbot
      obtain ⟨_, ⟨k, x, hxO, hkx⟩⟩ := Finset.mem_filter.mp O.2
      have hmem : φO k ∈ (⊥ : Subgroup (alternatingGroup O.1)) := hbot ▸ ⟨k, rfl⟩
      rw [Subgroup.mem_bot] at hmem
      have := congrArg (fun p : alternatingGroup O.1 => (p.1 ⟨x, hxO⟩).1) hmem
      exact hkx (by simpa [φO, ρAct, ρ, altProjS1, restrictToInvariant] using this)
    have hrange_top : φO.range = ⊤ := by
      have hdvd : Nat.card φO.range ∣ 3 := by
        rw [← hcard_alt]
        exact Subgroup.card_subgroup_dvd_card φO.range
      rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
      · exfalso
        apply hne_bot
        rw [Subgroup.eq_bot_iff_forall]
        have : Subsingleton φO.range :=
          Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
        intro y hy
        exact congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : φO.range) 1)
      · exact Subgroup.eq_top_of_card_eq _ (by rw [h3, hcard_alt])
    have hsurj : Function.Surjective φO := MonoidHom.range_eq_top.mp hrange_top
    have hker_mul : Nat.card φO.ker * 3 = Fintype.card K := by
      have hquot : Nat.card (K ⧸ φO.ker) = 3 := by
        rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φO hsurj).toEquiv, hcard_alt]
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup φO.ker
      rw [Nat.card_eq_fintype_card, hquot, mul_comm] at hlag
      exact hlag.symm
    have hker_card : Nat.card φO.ker = (Finset.univ.filter (fun k : K => ρAct k O = 1)).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext k; simp [φO]
    have hadd : (Finset.univ.filter (fun k : K => ρAct k O = 1)).card +
        (Finset.univ.filter (fun k : K => ρAct k O ≠ 1)).card = Fintype.card K := by
      simpa [Finset.card_univ] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K))
          (p := fun k : K => ρAct k O = 1)
    omega
  have hsum : 2 * d₁ * Fintype.card K ≤
      ∑ k : K, 3 * (Finset.univ.filter (fun O : Active => ρAct k O ≠ 1)).card := by
    calc 2 * d₁ * Fintype.card K
        ≤ 2 * Active.card * Fintype.card K := by gcongr
      _ = ∑ _O : Active, 2 * Fintype.card K := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]; ring
      _ = ∑ O : Active, 3 * (Finset.univ.filter (fun k : K => ρAct k O ≠ 1)).card :=
          Finset.sum_congr rfl (fun O _ => (hO_count O).symm)
      _ = ∑ k : K, 3 * (Finset.univ.filter (fun O : Active => ρAct k O ≠ 1)).card := by
          simp only [← Finset.mul_sum]
          congr 1
          simp only [Finset.card_filter]
          exact Finset.sum_comm
  obtain ⟨k, hk_bd⟩ := exists_ge_of_mul_le_sum
    (fun k : K => 3 * (Finset.univ.filter (fun O : Active => ρAct k O ≠ 1)).card)
    (2 * d₁) hsum
  obtain ⟨z, hzJ, hzeq⟩ := Subgroup.mem_map.mp k.1.2
  have hz1 : z.1 = k.1.1 := hzeq
  refine ⟨z, (Finset.univ.filter (fun O : Active => ρAct k O ≠ 1)).card, hzJ, ?_, ?_, ?_, hk_bd⟩
  · intro g hgJ
    apply Subtype.ext; apply Equiv.Perm.ext; intro x
    change z.1 (g.1 x) = g.1 (z.1 x)
    have hgJ' : g.1 ∈ J' := Subgroup.mem_map.mpr ⟨g, hgJ, rfl⟩
    by_cases hx2 : x ∈ S₂
    · have hgx2 : g.1 x ∈ S₂ := by
        rw [hS₂] at hx2 ⊢
        have horb : MulAction.orbit J' (g.1 x) = MulAction.orbit J' x :=
          MulAction.orbit_eq_iff.mpr ⟨⟨g.1, hgJ'⟩, rfl⟩
        rw [horb]; exact hx2
      rw [hz1, k.2 x hx2, k.2 (g.1 x) hgx2]
    · by_cases hx1 : x ∈ S₁
      · let O := orbitFinset J' x
        have hO : O ∈ Orb₁ := Finset.mem_image_of_mem (orbitFinset J') hx1
        have hxO : x ∈ O := (mem_orbitFinset J' x x).mpr (MulAction.mem_orbit_self x)
        have hO3 : Fintype.card O = 3 := by
          rw [Fintype.card_coe]; exact (hO_props O hO).1
        have hcomm := alternatingGroup_three_comm hO3 (ρ k.1 ⟨O, hO⟩) (ρ ⟨g.1, hgJ'⟩ ⟨O, hO⟩)
        have hpt := congrArg (fun p : alternatingGroup O => (p.1 ⟨x, hxO⟩).1) hcomm
        simpa [hz1, ρ, altProjS1, restrictToInvariant] using hpt
      · have hgx1 : g.1 x = x := hfix_outside ⟨g.1, hgJ'⟩ x hx1 hx2
        have hzx1 : z.1 x = x := hz1 ▸ hfix_outside k.1 x hx1 hx2
        rw [hgx1, hzx1, hgx1]
  · apply Equiv.Perm.ext; intro x
    simp only [Equiv.Perm.one_apply]
    by_cases hx1 : x ∈ S₁
    · let O := orbitFinset J' x
      have hO : O ∈ Orb₁ := Finset.mem_image_of_mem (orbitFinset J') hx1
      have hxO : x ∈ O := (mem_orbitFinset J' x x).mpr (MulAction.mem_orbit_self x)
      have hO3 : Fintype.card O = 3 := by
        rw [Fintype.card_coe]; exact (hO_props O hO).1
      have hpow := alternatingGroup_three_pow_three hO3 (ρ k.1 ⟨O, hO⟩)
      have hpow3 : (ρ k.1 ⟨O, hO⟩) ^ 3 = ρ (k.1 ^ 3) ⟨O, hO⟩ := by
        rw [map_pow]; rfl
      rw [hpow3] at hpow
      have hpt := congrArg (fun p : alternatingGroup O => (p.1 ⟨x, hxO⟩).1) hpow
      simpa [hz1, ρ, altProjS1, restrictToInvariant] using hpt
    · by_cases hx2 : x ∈ S₂
      · have hfix : z.1 x = x := hz1 ▸ k.2 x hx2
        simp [pow_succ, Equiv.Perm.mul_apply, hfix]
      · have hfix : z.1 x = x := hz1 ▸ hfix_outside k.1 x hx1 hx2
        simp [pow_succ, Equiv.Perm.mul_apply, hfix]
  · let movedAct : Finset (Finset (Fin t)) :=
      (Finset.univ.filter (fun O : Active => ρAct k O ≠ 1)).image Subtype.val
    have hcard_movedAct : movedAct.card = (Finset.univ.filter (fun O : Active => ρAct k O ≠ 1)).card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hsupp_eq : Finset.univ.filter (fun x : Fin t => z.1 x ≠ x) = movedAct.biUnion id := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, id_eq,
        movedAct, Finset.mem_image, Subtype.exists]
      constructor
      · intro hzx
        have hx1 : x ∈ S₁ := by
          by_contra hx1
          by_cases hx2 : x ∈ S₂
          · exact hzx (hz1 ▸ k.2 x hx2)
          · exact hzx (hz1 ▸ hfix_outside k.1 x hx1 hx2)
        let O := orbitFinset J' x
        have hO : O ∈ Orb₁ := Finset.mem_image_of_mem (orbitFinset J') hx1
        have hxO : x ∈ O := (mem_orbitFinset J' x x).mpr (MulAction.mem_orbit_self x)
        have hact : O ∈ Active := Finset.mem_filter.mpr ⟨hO, ⟨k, x, hxO, hz1 ▸ hzx⟩⟩
        refine ⟨O, ⟨O, hact, ?_, rfl⟩, hxO⟩
        intro h1
        have := congrArg (fun p : alternatingGroup O => (p.1 ⟨x, hxO⟩).1) h1
        exact hzx (by simpa [hz1, ρAct, ρ, altProjS1, restrictToInvariant] using this)
      · rintro ⟨_, ⟨O, hact, hne1, rfl⟩, hxO⟩
        have hO : O ∈ Orb₁ := (Finset.mem_filter.mp hact).1
        have hO3 : Fintype.card O = 3 := by
          rw [Fintype.card_coe]; exact (hO_props O hO).1
        have hne := alternatingGroup_three_no_fixed_of_ne_one hO3 (ρAct k ⟨O, hact⟩) hne1 ⟨x, hxO⟩
        intro hfix
        apply hne
        apply Subtype.ext
        simpa [hz1, ρAct, ρ, altProjS1, restrictToInvariant] using hfix
    rw [hsupp_eq, Finset.card_biUnion]
    · calc ∑ O ∈ movedAct, O.card
          = ∑ _O ∈ movedAct, 3 := by
            apply Finset.sum_congr rfl
            intro O hO
            obtain ⟨O', _, rfl⟩ := Finset.mem_image.mp hO
            exact (hO_props O'.1 (Finset.mem_filter.mp O'.2).1).1
        _ = 3 * movedAct.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = 3 * (Finset.univ.filter (fun O : Active => ρAct k O ≠ 1)).card := by rw [hcard_movedAct]
    · intro O₁ hO₁ O₂ hO₂ hne
      obtain ⟨O₁', _, rfl⟩ := Finset.mem_image.mp hO₁
      obtain ⟨O₂', _, rfl⟩ := Finset.mem_image.mp hO₂
      exact hO_disj (Finset.mem_filter.mp O₁'.2).1 (Finset.mem_filter.mp O₂'.2).1 hne


/- Section 4: Generator bound `d(P) ≤ 2 * (|α| / 9)` for 3-subgroups with all orbits ≥ 9 -/

lemma isPGroup_range {G H : Type*} [Group G] [Group H] (f : G →* H) (hG : IsPGroup 3 G) :
    IsPGroup 3 f.range := by
  rintro ⟨y, g, rfl⟩
  obtain ⟨n, hn⟩ := hG g
  refine ⟨n, ?_⟩
  apply Subtype.ext
  change f g ^ 3 ^ n = 1
  rw [← map_pow, hn, map_one]

noncomputable def groupOfCardThreeEquiv {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 3) : G ≃* Multiplicative (ZMod 3) := by
  have : Fintype G := Fintype.ofFinite G
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcyc : IsCyclic G := isCyclic_of_prime_card hcard
  let g : G := (IsCyclic.exists_generator (α := G)).choose
  have hg : ∀ x : G, x ∈ Subgroup.zpowers g :=
    (IsCyclic.exists_generator (α := G)).choose_spec
  have hord : orderOf g = 3 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard]
  let φ : Multiplicative (ZMod 3) →* G :=
    { toFun := fun k => g ^ (Multiplicative.toAdd k).val
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, ZMod.val_add]
        rw [← pow_add]
        simpa [hord] using pow_mod_orderOf g ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) }
  have hbij : Function.Bijective φ := by
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_one]
      intro k hk
      have hdv : orderOf g ∣ (Multiplicative.toAdd k).val := orderOf_dvd_of_pow_eq_one hk
      rw [hord] at hdv
      have hlt : (Multiplicative.toAdd k).val < 3 := ZMod.val_lt _
      have hz : (Multiplicative.toAdd k).val = 0 := Nat.eq_zero_of_dvd_of_lt hdv hlt
      have : Multiplicative.toAdd k = 0 := (ZMod.val_eq_zero _).mp hz
      simpa using congrArg Multiplicative.ofAdd this
    have hcard_eq : Fintype.card (Multiplicative (ZMod 3)) = Fintype.card G := by
      rw [Fintype.card_of_bijective (Equiv.bijective Multiplicative.toAdd), ZMod.card 3,
          ← Nat.card_eq_fintype_card, hcard]
    exact (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_eq⟩
  exact (MulEquiv.ofBijective φ hbij).symm

/-- `N` can be generated as a `G`-normal subgroup by at most `k` elements. -/
def NormalGenBound (G : Type*) [Group G] (N : Subgroup G) (k : ℕ) : Prop :=
  ∃ f : Fin k → G, (∀ i, f i ∈ N) ∧ Subgroup.normalClosure (Set.range f) = N

lemma normalGenBound_mono {G : Type*} [Group G] {N : Subgroup G} (hN : N.Normal)
    {a b : ℕ} (hab : a ≤ b) (h : NormalGenBound G N a) : NormalGenBound G N b := by
  obtain ⟨f, hfN, hcl⟩ := h
  refine ⟨fun i => if hi : i.1 < a then f ⟨i.1, hi⟩ else 1, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs
    · exact hfN _
    · exact N.one_mem
  · apply le_antisymm
    · apply Subgroup.normalClosure_le_normal
      rintro x ⟨i, rfl⟩
      dsimp only
      split_ifs
      · exact hfN _
      · exact N.one_mem
    · rw [← hcl]
      apply Subgroup.normalClosure_mono
      rintro x ⟨i, rfl⟩
      refine ⟨⟨i.1, lt_of_lt_of_le i.2 hab⟩, ?_⟩
      simp [i.2]

lemma normalGenBound_bot {G : Type*} [Group G] : NormalGenBound G ⊥ 0 := by
  refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro x ⟨i, _⟩
    exact Fin.elim0 i
  · exact bot_le

lemma normalGenBound_of_card_le_three {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G ≤ 3) (N : Subgroup G) (hN : N.Normal) :
    NormalGenBound G N 1 := by
  have : Fintype G := Fintype.ofFinite G
  have : Fintype N := Fintype.ofFinite N
  by_cases hbot : N = ⊥
  · subst hbot
    exact normalGenBound_mono inferInstance (by decide : 0 ≤ 1) normalGenBound_bot
  · have hcardN : Nat.card N ≤ 3 :=
      le_trans (Subgroup.card_le_card_group N) hcard
    have hgt1 : 1 < Nat.card N := by
      by_contra hle
      apply hbot
      rw [Subgroup.eq_bot_iff_forall]
      have : Subsingleton N :=
        Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
      intro x hx
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : N) 1)
    have hcyc : IsCyclic N := by
      rcases (by omega : Nat.card N = 2 ∨ Nat.card N = 3) with h2 | h3
      · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact isCyclic_of_prime_card h2
      · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        exact isCyclic_of_prime_card h3
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := N)
    refine ⟨fun _ => g.1, fun _ => g.2, ?_⟩
    apply le_antisymm
    · apply Subgroup.normalClosure_le_normal
      rintro x ⟨_, rfl⟩
      exact g.2
    · intro x hx
      obtain ⟨k, hk⟩ := hg ⟨x, hx⟩
      have hxk : g.1 ^ k = x := congrArg Subtype.val hk
      rw [← hxk]
      have hgmem : g.1 ∈ Subgroup.normalClosure (Set.range (fun _ : Fin 1 => g.1)) :=
        Subgroup.subset_normalClosure ⟨(0 : Fin 1), rfl⟩
      exact zpow_mem hgmem k

lemma normalGenBound_extension {G S : Type*} [Group G] [Group S]
    (φ : G →* S) (hsurj : Function.Surjective φ)
    (N : Subgroup G) (hN : N.Normal) {a b : ℕ}
    (hker : NormalGenBound G (N ⊓ φ.ker) a)
    (hmap : NormalGenBound S (N.map φ) b) :
    NormalGenBound G N (a + b) := by
  classical
  obtain ⟨f₁, hf₁_mem, hf₁_cl⟩ := hker
  obtain ⟨f₂, hf₂_mem, hf₂_cl⟩ := hmap
  have hlift : ∀ j : Fin b, ∃ g : G, g ∈ N ∧ φ g = f₂ j := fun j =>
    Subgroup.mem_map.mp (hf₂_mem j)
  let g₂ : Fin b → G := fun j => (hlift j).choose
  have hg₂_mem : ∀ j : Fin b, g₂ j ∈ N := fun j => (hlift j).choose_spec.1
  have hg₂_map : ∀ j : Fin b, φ (g₂ j) = f₂ j := fun j => (hlift j).choose_spec.2
  let f : Fin (a + b) → G := Fin.addCases f₁ g₂
  have hf_mem : ∀ i, f i ∈ N := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [f, Fin.addCases_left]; exact (hf₁_mem j).1
    · simp only [f, Fin.addCases_right]; exact hg₂_mem j
  refine ⟨f, hf_mem, ?_⟩
  let H := Subgroup.normalClosure (Set.range f)
  apply le_antisymm
  · exact Subgroup.normalClosure_le_normal (by rintro x ⟨i, rfl⟩; exact hf_mem i)
  · have hker_le : N ⊓ φ.ker ≤ H := by
      rw [← hf₁_cl]
      apply Subgroup.normalClosure_mono
      rintro x ⟨j, rfl⟩
      exact ⟨Fin.castAdd b j, by simp [f]⟩
    have hHmap_norm : (H.map φ).Normal := by
      constructor
      intro y hy s
      obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hy
      obtain ⟨g, rfl⟩ := hsurj s
      refine Subgroup.mem_map.mpr ⟨g * h * g⁻¹, Subgroup.Normal.conj_mem inferInstance h hh g, ?_⟩
      simp
    have hmap_le : N.map φ ≤ H.map φ := by
      rw [← hf₂_cl]
      apply Subgroup.normalClosure_le_normal
      rintro y ⟨j, rfl⟩
      refine Subgroup.mem_map.mpr ⟨g₂ j, Subgroup.subset_normalClosure ⟨Fin.natAdd a j, by simp [f]⟩, hg₂_map j⟩
    intro x hxN
    have hxmap : φ x ∈ H.map φ := hmap_le (Subgroup.mem_map.mpr ⟨x, hxN, rfl⟩)
    obtain ⟨h, hhH, hφh⟩ := Subgroup.mem_map.mp hxmap
    have hhN : h ∈ N := Subgroup.normalClosure_le_normal (by rintro z ⟨i, rfl⟩; exact hf_mem i) hhH
    have hdiff : h⁻¹ * x ∈ N ⊓ φ.ker := by
      refine ⟨N.mul_mem (N.inv_mem hhN) hxN, ?_⟩
      simp [hφh]
    have hdiffH : h⁻¹ * x ∈ H := hker_le hdiff
    have heq : x = h * (h⁻¹ * x) := by group
    rw [heq]
    exact H.mul_mem hhH hdiffH

lemma normalGenBound_eq_gen_of_isPGroup {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 3 G) {k : ℕ} (h : NormalGenBound G ⊤ k) :
    ∃ f : Fin k → G, Subgroup.closure (Set.range f) = ⊤ := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hnilp : Group.IsNilpotent G := hG.isNilpotent
  have hnc : NormalizerCondition G := Group.normalizerCondition_of_isNilpotent
  obtain ⟨f, _, hcl⟩ := h
  refine ⟨f, ?_⟩
  by_contra hne
  let H := Subgroup.closure (Set.range f)
  let S : Finset (Subgroup G) := Finset.univ.filter (fun M : Subgroup G => H ≤ M ∧ M ≠ ⊤)
  have hHS : H ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hne⟩
  obtain ⟨M, hMS, hMmax⟩ := Finset.exists_max_image S (fun M => Nat.card M) ⟨H, hHS⟩
  obtain ⟨_, hHM, hMne⟩ := Finset.mem_filter.mp hMS
  have hMlt : M < ⊤ := lt_top_iff_ne_top.mpr hMne
  have hMlt_norm : M < Subgroup.normalizer (M : Set G) := hnc M hMlt
  have hMnorm_top : Subgroup.normalizer (M : Set G) = ⊤ := by
    by_contra hntop
    have hnormS : Subgroup.normalizer (M : Set G) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hHM (le_of_lt hMlt_norm), hntop⟩
    have hle_card : Nat.card (Subgroup.normalizer (M : Set G)) ≤ Nat.card M :=
      hMmax (Subgroup.normalizer (M : Set G)) hnormS
    have hlt_card : Nat.card M < Nat.card (Subgroup.normalizer (M : Set G)) := by
      have : Fintype M := Fintype.ofFinite M
      have : Fintype (Subgroup.normalizer (M : Set G)) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Set.card_lt_card hMlt_norm
    omega
  have hMnorm : M.Normal := Subgroup.normalizer_eq_top_iff.mp hMnorm_top
  have htop_le : (⊤ : Subgroup G) ≤ M := by
    rw [← hcl]
    apply Subgroup.normalClosure_le_normal
    intro x hx
    exact hHM (Subgroup.subset_closure hx)
  exact hMne (top_unique htop_le)

lemma exists_derangement_of_transitive {G β : Type*} [Group G] [Finite G]
    [MulAction G β] [Finite β]
    (htrans : MulAction.IsPretransitive G β) (hβ : 2 ≤ Nat.card β) :
    ∃ σ : G, ∀ b : β, σ • b ≠ b := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype β := Fintype.ofFinite β
  have hcardβ : 2 ≤ Fintype.card β := by rwa [← Nat.card_eq_fintype_card]
  have hsum : ∑ g : G, (Finset.univ.filter (fun b : β => g • b = b)).card = Fintype.card G := by
    calc ∑ g : G, (Finset.univ.filter (fun b : β => g • b = b)).card
        = ∑ b : β, (Finset.univ.filter (fun g : G => g • b = b)).card := by
          simp only [Finset.card_filter]; exact Finset.sum_comm
      _ = ∑ b : β, Nat.card (MulAction.stabilizer G b) := by
          apply Finset.sum_congr rfl
          intro b _
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          rfl
      _ = Fintype.card G := by
          have hconst : ∀ b : β, Fintype.card β * Nat.card (MulAction.stabilizer G b) = Fintype.card G := by
            intro b
            have horb : MulAction.orbit G b = Set.univ := MulAction.orbit_eq_univ G b
            have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G b
            have horb_card : Nat.card (MulAction.orbit G b) = Nat.card β := by
              rw [horb, Nat.card_coe_set_eq, Set.ncard_univ]
            rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hmul
            rw [horb_card, Nat.card_eq_fintype_card (α := β), Nat.card_eq_fintype_card (α := G)] at hmul
            exact hmul
          have hmul_sum : Fintype.card β * ∑ b : β, Nat.card (MulAction.stabilizer G b) =
              Fintype.card β * Fintype.card G := by
            rw [Finset.mul_sum]
            calc ∑ b : β, Fintype.card β * Nat.card (MulAction.stabilizer G b)
                = ∑ _b : β, Fintype.card G := Finset.sum_congr rfl (fun b _ => hconst b)
              _ = Fintype.card β * Fintype.card G := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Fintype.card β) hmul_sum
  by_contra hno
  push Not at hno
  have hge1 : ∀ g : G, 1 ≤ (Finset.univ.filter (fun b : β => g • b = b)).card := by
    intro g
    obtain ⟨b, hb⟩ := hno g
    exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  have h1 : (Finset.univ.filter (fun b : β => (1 : G) • b = b)).card = Fintype.card β := by
    simp
  have hsplit : ∑ g : G, (Finset.univ.filter (fun b : β => g • b = b)).card =
      (Finset.univ.filter (fun b : β => (1 : G) • b = b)).card +
      ∑ g ∈ Finset.univ.erase (1 : G), (Finset.univ.filter (fun b : β => g • b = b)).card :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : G))).symm
  have herase : Fintype.card G - 1 ≤
      ∑ g ∈ Finset.univ.erase (1 : G), (Finset.univ.filter (fun b : β => g • b = b)).card := by
    calc Fintype.card G - 1
        = (Finset.univ.erase (1 : G)).card := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      _ = ∑ _g ∈ Finset.univ.erase (1 : G), 1 := by simp
      _ ≤ ∑ g ∈ Finset.univ.erase (1 : G), (Finset.univ.filter (fun b : β => g • b = b)).card :=
          Finset.sum_le_sum (fun g _ => hge1 g)
  have hposG : 1 ≤ Fintype.card G := Fintype.card_pos
  omega

lemma normalGenBound_of_equivariant_embed {G β : Type*} [Group G] [Finite G]
    (hG : IsPGroup 3 G) [MulAction G β] [Finite β]
    (htrans : MulAction.IsPretransitive G β) (hβ3 : 3 ≤ Nat.card β)
    (U : Subgroup G) (hU : U.Normal)
    (ι : U → (β → ZMod 3))
    (hadd : ∀ u v : U, ι (u * v) = ι u + ι v)
    (hinj : Function.Injective ι)
    (hequiv : ∀ (g : G) (u : U) (b : β), ι ⟨g * u.1 * g⁻¹, hU.conj_mem _ u.2 g⟩ b = ι u (g⁻¹ • b)) :
    NormalGenBound G U (Nat.card β / 3) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype β := Fintype.ofFinite β
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hι1 : ι 1 = 0 := by
    have h := hadd 1 1
    rw [mul_one] at h
    exact add_left_cancel (a := ι 1) (by rw [← h, add_zero])
  have hιinv : ∀ u : U, ι u⁻¹ = -ι u := by
    intro u
    have h := hadd u u⁻¹
    rw [mul_inv_cancel, hι1] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have hsmul_mem : ∀ (c : ZMod 3) (v : β → ZMod 3), v ∈ Set.range ι → c • v ∈ Set.range ι := by
    rintro c _ ⟨u, rfl⟩
    refine ⟨u ^ c.val, ?_⟩
    have hpow : ∀ n : ℕ, ι (u ^ n) = (n : ZMod 3) • ι u := by
      intro n
      induction n with
      | zero => simp [hι1]
      | succ n ih =>
        rw [pow_succ, hadd, ih, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    rw [hpow c.val, ZMod.natCast_zmod_val]
  let W : Submodule (ZMod 3) (β → ZMod 3) :=
    { carrier := Set.range ι
      zero_mem' := ⟨1, hι1⟩
      add_mem' := by rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨u * v, hadd u v⟩
      smul_mem' := hsmul_mem }
  let commSet : Set W :=
    {w : W | ∃ (g : G) (u : U),
      w.1 = ι ⟨g * u.1 * g⁻¹ * u.1⁻¹, U.mul_mem (hU.conj_mem _ u.2 g) (U.inv_mem u.2)⟩}
  let K_G : Submodule (ZMod 3) W := Submodule.span (ZMod 3) commSet
  obtain ⟨σ, hσ⟩ := exists_derangement_of_transitive htrans (by omega : 2 ≤ Nat.card β)
  let T : (β → ZMod 3) →ₗ[ZMod 3] (β → ZMod 3) :=
    { toFun := fun v b => v (σ⁻¹ • b) - v b
      map_add' := fun v₁ v₂ => by ext b; simp; ring
      map_smul' := fun c v => by ext b; simp [mul_sub] }
  have hkerT_le : Module.finrank (ZMod 3) (LinearMap.ker T) ≤ Nat.card β / 3 := by
    let σOrbs : Finset (Finset β) :=
      Finset.univ.image (fun b : β => Finset.univ.filter (fun y : β => y ∈ MulAction.orbit (Subgroup.zpowers σ) b))
    have hdisj : (σOrbs : Set (Finset β)).PairwiseDisjoint id := by
      intro O₁ hO₁ O₂ hO₂ hne
      rw [Function.onFun, id, id, Finset.disjoint_left]
      intro y hy₁ hy₂
      obtain ⟨b₁, _, rfl⟩ := Finset.mem_image.mp hO₁
      obtain ⟨b₂, _, rfl⟩ := Finset.mem_image.mp hO₂
      rw [Finset.mem_filter] at hy₁ hy₂
      apply hne
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← MulAction.orbit_eq_iff.mpr hy₁.2, MulAction.orbit_eq_iff.mpr hy₂.2]
    have hbiU : σOrbs.biUnion id = Finset.univ := by
      ext y
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      exact ⟨Finset.univ.filter (fun z => z ∈ MulAction.orbit (Subgroup.zpowers σ) y),
        Finset.mem_image_of_mem _ (Finset.mem_univ y),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, MulAction.mem_orbit_self y⟩⟩
    have hge3 : ∀ O ∈ σOrbs, 3 ≤ O.card := by
      intro O hO
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hO
      have hP : IsPGroup 3 (Subgroup.zpowers σ) := hG.to_subgroup _
      have hpow := card_orbit_is_three_pow hP b
      have hcard_eq : (Finset.univ.filter (fun y : β => y ∈ MulAction.orbit (Subgroup.zpowers σ) b)).card =
          Nat.card (MulAction.orbit (Subgroup.zpowers σ) b) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [hcard_eq]
      have hne1 : Nat.card (MulAction.orbit (Subgroup.zpowers σ) b) ≠ 1 := by
        intro h1
        have : Subsingleton (MulAction.orbit (Subgroup.zpowers σ) b) :=
          Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; omega)
        have hmem : σ • b ∈ MulAction.orbit (Subgroup.zpowers σ) b :=
          ⟨⟨σ, Subgroup.mem_zpowers σ⟩, rfl⟩
        exact hσ b (congrArg Subtype.val
          (Subsingleton.elim (⟨σ • b, hmem⟩ : MulAction.orbit (Subgroup.zpowers σ) b)
            ⟨b, MulAction.mem_orbit_self b⟩))
      rcases three_pow_trichotomy hpow with h | h | ⟨h, _⟩ <;> omega
    have hcard_orbs : 3 * σOrbs.card ≤ Nat.card β := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← hbiU, Finset.card_biUnion hdisj]
      calc 3 * σOrbs.card = ∑ _O ∈ σOrbs, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ O ∈ σOrbs, O.card := Finset.sum_le_sum hge3
    have hrep_ex : ∀ O : σOrbs, ∃ b : β, O.1 = Finset.univ.filter (fun y : β => y ∈ MulAction.orbit (Subgroup.zpowers σ) b) := by
      intro O
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp O.2
      exact ⟨b, hb.symm⟩
    let rep : σOrbs → β := fun O => (hrep_ex O).choose
    let evalC : LinearMap.ker T →ₗ[ZMod 3] (σOrbs → ZMod 3) :=
      { toFun := fun v O => v.1 (rep O)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have heval_inj : Function.Injective evalC := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      apply Subtype.ext; ext b
      have hfix : ∀ x : β, v.1 (σ⁻¹ • x) = v.1 x := fun x =>
        sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp v.2) x)
      have hfix_pos : ∀ x : β, v.1 (σ • x) = v.1 x := fun x => by
        simpa [inv_smul_smul] using (hfix (σ • x)).symm
      have hfix_zpow : ∀ (n : ℤ) (x : β), v.1 ((σ ^ n) • x) = v.1 x := by
        intro n
        induction n with
        | zero => intro x; simp
        | succ n ih => intro x; rw [zpow_add, zpow_one, mul_smul, ih, hfix_pos]
        | pred n ih => intro x; rw [zpow_sub, zpow_one, mul_smul, ih, hfix]
      let O : σOrbs :=
        ⟨Finset.univ.filter (fun y : β => y ∈ MulAction.orbit (Subgroup.zpowers σ) b),
         Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩
      have hbO : b ∈ O.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, MulAction.mem_orbit_self b⟩
      rw [(hrep_ex O).choose_spec] at hbO
      have hb_orb : b ∈ MulAction.orbit (Subgroup.zpowers σ) (rep O) := (Finset.mem_filter.mp hbO).2
      obtain ⟨⟨g, hg⟩, hgb⟩ := hb_orb
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      have hrep0 : v.1 (rep O) = 0 := congrFun hv O
      change (σ ^ n) • rep O = b at hgb
      change v.1 b = 0
      rw [← hgb, hfix_zpow n (rep O), hrep0]
    have hle := LinearMap.finrank_le_finrank_of_injective heval_inj
    rw [Module.finrank_pi, Fintype.card_coe] at hle
    omega
  have hTW_mem : ∀ w : W, T w.1 ∈ W := by
    rintro ⟨_, u, rfl⟩
    refine ⟨⟨σ * u.1 * σ⁻¹ * u.1⁻¹, U.mul_mem (hU.conj_mem _ u.2 σ) (U.inv_mem u.2)⟩, ?_⟩
    ext b
    have h1 := hadd ⟨σ * u.1 * σ⁻¹, hU.conj_mem _ u.2 σ⟩ u⁻¹
    change ι (⟨σ * u.1 * σ⁻¹, hU.conj_mem _ u.2 σ⟩ * u⁻¹) b = T (ι u) b
    rw [h1, Pi.add_apply, hequiv σ u b, hιinv u, Pi.neg_apply]
    simp [T, sub_eq_add_neg]
  let TW : W →ₗ[ZMod 3] W :=
    { toFun := fun w => ⟨T w.1, hTW_mem w⟩
      map_add' := fun w₁ w₂ => by apply Subtype.ext; exact T.map_add w₁.1 w₂.1
      map_smul' := fun c w => by apply Subtype.ext; exact T.map_smul c w.1 }
  have hrange_le_KG : LinearMap.range TW ≤ K_G := by
    rintro _ ⟨⟨_, u, rfl⟩, rfl⟩
    apply Submodule.subset_span
    refine ⟨σ, u, ?_⟩
    ext b
    change T (ι u) b = ι (⟨σ * u.1 * σ⁻¹, hU.conj_mem _ u.2 σ⟩ * u⁻¹) b
    rw [hadd, Pi.add_apply, hequiv σ u b, hιinv u, Pi.neg_apply]
    simp [T, sub_eq_add_neg]
  have hkerTW_le : Module.finrank (ZMod 3) (LinearMap.ker TW) ≤ Nat.card β / 3 := by
    let incl : LinearMap.ker TW →ₗ[ZMod 3] LinearMap.ker T :=
      { toFun := fun x => ⟨x.1.1, by
          rw [LinearMap.mem_ker]
          exact congrArg Subtype.val (LinearMap.mem_ker.mp x.2)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hincl_inj : Function.Injective incl := fun a b hab =>
      Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker T => z.1) hab))
    exact le_trans (LinearMap.finrank_le_finrank_of_injective hincl_inj) hkerT_le
  have hquot_le : Module.finrank (ZMod 3) (W ⧸ K_G) ≤ Nat.card β / 3 := by
    have h1 := Submodule.finrank_quotient_add_finrank K_G
    have h2 := LinearMap.finrank_range_add_finrank_ker TW
    have h3 : Module.finrank (ZMod 3) (LinearMap.range TW) ≤ Module.finrank (ZMod 3) K_G :=
      Submodule.finrank_mono hrange_le_KG
    omega
  let d := Module.finrank (ZMod 3) (W ⧸ K_G)
  let bas := Module.finBasis (ZMod 3) (W ⧸ K_G)
  have hlift_bas : ∀ i : Fin d, ∃ u : U, Submodule.Quotient.mk (p := K_G) ⟨ι u, ⟨u, rfl⟩⟩ = bas i := by
    intro i
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective K_G (bas i)
    obtain ⟨u, hu⟩ := w.2
    refine ⟨u, ?_⟩
    have : (⟨ι u, ⟨u, rfl⟩⟩ : W) = w := Subtype.ext hu
    rw [this, hw]
  let f : Fin d → G := fun i => ((hlift_bas i).choose).1
  have hf_mem : ∀ i, f i ∈ U := fun i => ((hlift_bas i).choose).2
  let H := Subgroup.normalClosure (Set.range f)
  have hH_le : H ≤ U := Subgroup.normalClosure_le_normal (by rintro _ ⟨i, rfl⟩; exact hf_mem i)
  have hH_eq : H = U := by
    by_contra hne
    let W_H : Submodule (ZMod 3) W :=
      { carrier := {w : W | ∃ h : H, ι ⟨h.1, hH_le h.2⟩ = w.1}
        zero_mem' := ⟨1, hι1⟩
        add_mem' := by
          rintro w₁ w₂ ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩
          refine ⟨h₁ * h₂, ?_⟩
          have : (⟨(h₁ * h₂).1, hH_le (h₁ * h₂).2⟩ : U) = ⟨h₁.1, hH_le h₁.2⟩ * ⟨h₂.1, hH_le h₂.2⟩ := rfl
          rw [this, hadd, hh₁, hh₂]; rfl
        smul_mem' := by
          rintro c w ⟨h, hh⟩
          refine ⟨h ^ c.val, ?_⟩
          have hpow : ∀ n : ℕ, ι ⟨(h ^ n).1, hH_le (h ^ n).2⟩ = (n : ZMod 3) • ι ⟨h.1, hH_le h.2⟩ := by
            intro n
            induction n with
            | zero =>
              have h1 : (⟨((h ^ 0 : H) : G), hH_le (h ^ 0).2⟩ : U) = 1 := by
                apply Subtype.ext; simp
              rw [h1, hι1]; simp
            | succ n ih =>
              have : (⟨(h ^ (n + 1)).1, hH_le (h ^ (n + 1)).2⟩ : U) =
                  ⟨(h ^ n).1, hH_le (h ^ n).2⟩ * ⟨h.1, hH_le h.2⟩ := by
                apply Subtype.ext; simp [pow_succ]
              rw [this, hadd, ih, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
          rw [hpow c.val, ZMod.natCast_zmod_val, hh]; rfl }
    have hWH_sup : W_H ⊔ K_G = ⊤ := by
      rw [eq_top_iff]
      intro w _
      have hspan : Submodule.Quotient.mk (p := K_G) w ∈
          Submodule.span (ZMod 3) (Set.range (fun i : Fin d => Submodule.Quotient.mk (p := K_G) ⟨ι (hlift_bas i).choose, ⟨_, rfl⟩⟩)) := by
        have hrg : Set.range (fun i : Fin d => Submodule.Quotient.mk (p := K_G) ⟨ι (hlift_bas i).choose, ⟨_, rfl⟩⟩) =
            Set.range bas := by
          ext x
          simp only [Set.mem_range]
          exact ⟨fun ⟨i, hi⟩ => ⟨i, by rw [← hi, (hlift_bas i).choose_spec]⟩,
                 fun ⟨i, hi⟩ => ⟨i, by rw [(hlift_bas i).choose_spec, hi]⟩⟩
        rw [hrg, bas.span_eq]
        trivial
      rw [Submodule.mem_span_range_iff_exists_fun] at hspan
      obtain ⟨c, hc⟩ := hspan
      let w₁ : W := ∑ i : Fin d, c i • ⟨ι (hlift_bas i).choose, ⟨_, rfl⟩⟩
      have hw₁_mem : w₁ ∈ W_H := by
        apply Submodule.sum_mem
        intro i _
        apply Submodule.smul_mem
        exact ⟨⟨f i, Subgroup.subset_normalClosure ⟨i, rfl⟩⟩, rfl⟩
      have hdiff_mem : w - w₁ ∈ K_G := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change Submodule.mkQ K_G (w - w₁) = 0
        rw [map_sub, sub_eq_zero]
        change Submodule.Quotient.mk (p := K_G) w = Submodule.mkQ K_G w₁
        rw [← hc]
        simp [w₁, map_sum, map_smul]
      have : w = w₁ + (w - w₁) := by abel
      rw [this]
      exact Submodule.add_mem_sup hw₁_mem hdiff_mem
    have hWH_ne_top : W_H ≠ ⊤ := by
      intro htop
      apply hne
      apply le_antisymm hH_le
      intro u hu
      have hmem : (⟨ι ⟨u, hu⟩, ⟨⟨u, hu⟩, rfl⟩⟩ : W) ∈ W_H := htop ▸ Submodule.mem_top
      obtain ⟨h, hh⟩ := hmem
      have heq := hinj hh
      have : h.1 = u := congrArg Subtype.val heq
      rw [← this]
      exact h.2
    let V := W ⧸ W_H
    have hV_nontriv : Nontrivial V := Submodule.Quotient.nontrivial_iff.mpr hWH_ne_top
    have : Finite V := Quotient.finite _
    let actW : G → W →ₗ[ZMod 3] W := fun g =>
      { toFun := fun w => ⟨fun b => w.1 (g⁻¹ • b), by
          obtain ⟨u, hu⟩ := w.2
          refine ⟨⟨g * u.1 * g⁻¹, hU.conj_mem _ u.2 g⟩, ?_⟩
          ext b; rw [hequiv g u b, hu]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hactW_WH : ∀ (g : G) (w : W), w ∈ W_H → actW g w ∈ W_H := by
      rintro g w ⟨h, hh⟩
      refine ⟨⟨g * h.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance h.1 h.2 g⟩, ?_⟩
      ext b
      have := hequiv g ⟨h.1, hH_le h.2⟩ b
      rw [hh] at this
      exact this
    let actV : G → V →ₗ[ZMod 3] V := fun g =>
      Submodule.mapQ W_H W_H (actW g) (fun w hw => hactW_WH g w hw)
    have hactV_one : ∀ v : V, actV 1 v = v := by
      intro v
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective W_H v
      change Submodule.Quotient.mk (actW 1 w) = Submodule.Quotient.mk w
      congr 1; apply Subtype.ext; ext b; simp [actW]
    have hactV_mul : ∀ (g₁ g₂ : G) (v : V), actV (g₁ * g₂) v = actV g₁ (actV g₂ v) := by
      intro g₁ g₂ v
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective W_H v
      change Submodule.Quotient.mk (actW (g₁ * g₂) w) = Submodule.Quotient.mk (actW g₁ (actW g₂ w))
      congr 1; apply Subtype.ext; ext b
      simp [actW, mul_inv_rev, mul_smul]
    let D := V →ₗ[ZMod 3] ZMod 3
    have : Finite D := Finite.of_injective (fun φ : D => (φ : V → ZMod 3)) DFunLike.coe_injective
    have : Fintype D := Fintype.ofFinite D
    let _ : MulAction G D :=
      { smul := fun g φ => φ.comp (actV g⁻¹)
        one_smul := fun φ => LinearMap.ext fun v => by
          change φ (actV (1 : G)⁻¹ v) = φ v; rw [inv_one, hactV_one]
        mul_smul := fun g₁ g₂ φ => LinearMap.ext fun v => by
          change φ (actV (g₁ * g₂)⁻¹ v) = φ (actV g₂⁻¹ (actV g₁⁻¹ v))
          rw [mul_inv_rev, hactV_mul] }
    have hcardD : 3 ∣ Nat.card D := by
      have hrank_pos : 0 < Module.finrank (ZMod 3) V := Module.finrank_pos
      have hrankD : Module.finrank (ZMod 3) D = Module.finrank (ZMod 3) V :=
        Subspace.dual_finrank_eq
      have hcard_eq : Nat.card D = 3 ^ Module.finrank (ZMod 3) D := by
        rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 3) (V := D), ZMod.card 3]
      rw [hcard_eq, hrankD]
      exact dvd_pow_self 3 (by omega)
    have hmod := IsPGroup.card_modEq_card_fixedPoints hG D
    have h3dvd_fix : 3 ∣ Nat.card (MulAction.fixedPoints G D) := by
      have h0 : Nat.card D % 3 = 0 := Nat.mod_eq_zero_of_dvd hcardD
      have hmod' : Nat.card D % 3 = Nat.card (MulAction.fixedPoints G D) % 3 := hmod
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have hzero_fix : (0 : D) ∈ MulAction.fixedPoints G D := by
      intro g; apply LinearMap.ext; intro v; rfl
    have : Finite (MulAction.fixedPoints G D) := Subtype.finite
    have hpos_fix : 0 < Nat.card (MulAction.fixedPoints G D) := by
      have : Nonempty (MulAction.fixedPoints G D) := ⟨⟨0, hzero_fix⟩⟩
      exact Nat.card_pos
    have hge2_fix : 2 ≤ Nat.card (MulAction.fixedPoints G D) := by
      obtain ⟨k, hk⟩ := h3dvd_fix
      omega
    have hnt_fix : Nontrivial (MulAction.fixedPoints G D) := by
      have : Fintype (MulAction.fixedPoints G D) := Fintype.ofFinite _
      exact Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card]; omega)
    obtain ⟨⟨φ, hφ_fix⟩, hφ_ne⟩ := exists_ne (⟨0, hzero_fix⟩ : MulAction.fixedPoints G D)
    have hφ_ne0 : φ ≠ 0 := fun h0 => hφ_ne (Subtype.ext h0)
    apply hφ_ne0
    apply LinearMap.ext; intro v
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective W_H v
    have hw_mem : w ∈ W_H ⊔ K_G := hWH_sup ▸ Submodule.mem_top
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hw_mem
    have h1 : φ (Submodule.Quotient.mk w₁) = 0 := by
      rw [(Submodule.Quotient.mk_eq_zero W_H).mpr hw₁, map_zero]
    have h2 : φ (Submodule.Quotient.mk w₂) = 0 := by
      have hsub : K_G ≤ LinearMap.ker (φ.comp (Submodule.mkQ W_H)) := by
        rw [Submodule.span_le]
        rintro x ⟨g, u, hx⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
        have hx_eq : x = actW g ⟨ι u, ⟨u, rfl⟩⟩ - ⟨ι u, ⟨u, rfl⟩⟩ := by
          apply Subtype.ext; ext b
          rw [hx]
          change ι (⟨g * u.1 * g⁻¹, hU.conj_mem _ u.2 g⟩ * u⁻¹) b = _
          rw [hadd, Pi.add_apply, hequiv g u b, hιinv u, Pi.neg_apply]
          simp [actW, sub_eq_add_neg]
        rw [hx_eq]
        change φ (Submodule.mkQ W_H (actW g ⟨ι u, ⟨u, rfl⟩⟩ - ⟨ι u, ⟨u, rfl⟩⟩)) = 0
        rw [map_sub, map_sub, sub_eq_zero]
        have hfixg : g⁻¹ • φ = φ := hφ_fix g⁻¹
        have happ := congrArg (fun ψ : D => ψ (Submodule.Quotient.mk ⟨ι u, ⟨u, rfl⟩⟩)) hfixg
        change φ (actV (g⁻¹)⁻¹ (Submodule.Quotient.mk ⟨ι u, ⟨u, rfl⟩⟩)) =
          φ (Submodule.Quotient.mk ⟨ι u, ⟨u, rfl⟩⟩) at happ
        rw [inv_inv] at happ
        exact happ
      exact hsub hw₂
    change φ (Submodule.mkQ W_H (w₁ + w₂)) = 0
    rw [map_add, map_add]
    exact by rw [show φ (Submodule.mkQ W_H w₁) = 0 from h1,
                 show φ (Submodule.mkQ W_H w₂) = 0 from h2, add_zero]
  have hd_gen : NormalGenBound G U d := ⟨f, hf_mem, hH_eq⟩
  exact normalGenBound_mono hU hquot_le hd_gen

/-- Every proper subgroup `H` of a finite `3`-group `G` is contained in a subgroup `M`
    with `H ◁ M` and `|M / H| = 3`. -/
lemma exists_overgroup_index_three {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 3 G) (H : Subgroup G) (hHlt : H < ⊤) :
    ∃ M : Subgroup G, H ≤ M ∧ (H.subgroupOf M).Normal ∧
      Nat.card (M ⧸ H.subgroupOf M) = 3 ∧ 3 * M.index = H.index := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hnilp : Group.IsNilpotent G := hG.isNilpotent
  let N := Subgroup.normalizer (H : Set G)
  have hH_lt_N : H < N := Group.normalizerCondition_of_isNilpotent H hHlt
  let Hn : Subgroup N := H.subgroupOf N
  have hHn_norm : Hn.Normal := Subgroup.normal_in_normalizer
  let QH := N ⧸ Hn
  have : Fintype QH := Fintype.ofFinite QH
  have hQH_p : IsPGroup 3 QH := (hG.to_subgroup N).to_quotient Hn
  have hQH_gt1 : 1 < Nat.card QH := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup Hn
    have hcard_Hn : Nat.card Hn = Nat.card H :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_of_lt hH_lt_N)).toEquiv
    have hlt_card : Nat.card H < Nat.card N := by
      have : Fintype H := Fintype.ofFinite H
      have : Fintype N := Fintype.ofFinite N
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Set.card_lt_card hH_lt_N
    have hposH : 0 < Nat.card H := Nat.card_pos
    rw [hcard_Hn] at hlag
    nlinarith
  have h3dvd_QH : 3 ∣ Fintype.card QH := by
    obtain ⟨r, hr⟩ := (IsPGroup.iff_card (p := 3) (G := QH)).mp hQH_p
    rw [← Nat.card_eq_fintype_card, hr]
    have hr0 : r ≠ 0 := by intro h0; rw [h0, pow_zero] at hr; omega
    exact dvd_pow_self 3 hr0
  obtain ⟨y, hy_ord⟩ := exists_prime_orderOf_dvd_card 3 h3dvd_QH
  let M₀ : Subgroup N := (Subgroup.zpowers y).comap (QuotientGroup.mk' Hn)
  let M : Subgroup G := M₀.map N.subtype
  have hHM : H ≤ M := by
    intro g hg
    refine Subgroup.mem_map.mpr ⟨⟨g, le_of_lt hH_lt_N hg⟩, ?_, rfl⟩
    show QuotientGroup.mk' Hn ⟨g, le_of_lt hH_lt_N hg⟩ ∈ Subgroup.zpowers y
    have : QuotientGroup.mk' Hn ⟨g, le_of_lt hH_lt_N hg⟩ = 1 :=
      (QuotientGroup.eq_one_iff (N := Hn) _).mpr hg
    rw [this]
    exact Subgroup.one_mem _
  have hM_le_N : M ≤ N := by
    rintro g ⟨⟨x, hx⟩, _, rfl⟩; exact hx
  have hHM_norm : (H.subgroupOf M).Normal := by
    constructor
    intro n hn m
    have hm_norm : m.1 ∈ N := hM_le_N m.2
    exact (Subgroup.mem_normalizer_iff.mp hm_norm n.1).mp hn
  let ψM : M →* Subgroup.zpowers y :=
    { toFun := fun m => ⟨QuotientGroup.mk' Hn ⟨m.1, hM_le_N m.2⟩, by
        obtain ⟨⟨x, hx⟩, hxM, hxm⟩ := Subgroup.mem_map.mp m.2
        have : (⟨m.1, hM_le_N m.2⟩ : N) = ⟨x, hx⟩ := Subtype.ext hxm.symm
        rw [this]; exact hxM⟩
      map_one' := by apply Subtype.ext; exact map_one (QuotientGroup.mk' Hn)
      map_mul' := fun a b => by apply Subtype.ext; exact map_mul (QuotientGroup.mk' Hn) ⟨a.1, hM_le_N a.2⟩ ⟨b.1, hM_le_N b.2⟩ }
  have hψM_surj : Function.Surjective ψM := by
    rintro ⟨q, hq⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Hn q
    refine ⟨⟨x.1, Subgroup.mem_map.mpr ⟨x, hq, rfl⟩⟩, ?_⟩
    apply Subtype.ext; rfl
  have hψM_ker : ψM.ker = H.subgroupOf M := by
    ext m
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, ψM]
    constructor
    · intro h
      have h1 : QuotientGroup.mk' Hn ⟨m.1, hM_le_N m.2⟩ = 1 := congrArg Subtype.val h
      exact (QuotientGroup.eq_one_iff (N := Hn) ⟨m.1, hM_le_N m.2⟩).mp h1
    · intro hm
      apply Subtype.ext
      exact (QuotientGroup.eq_one_iff (N := Hn) ⟨m.1, hM_le_N m.2⟩).mpr hm
  have hcard_MH : Nat.card (M ⧸ H.subgroupOf M) = 3 := by
    rw [← hψM_ker,
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψM hψM_surj).toEquiv,
        Nat.card_zpowers, hy_ord]
  have hidx : 3 * M.index = H.index := by
    have hrel : H.relIndex M = 3 := by
      rw [Subgroup.relIndex, ← hcard_MH]; rfl
    have hmul := Subgroup.relIndex_mul_index hHM
    rw [hrel] at hmul
    exact hmul
  exact ⟨M, hHM, hHM_norm, hcard_MH, hidx⟩

/-- Given a transitive `3`-group `G ≤ Perm α`, point stabilizer `H`, and overgroup `M` with `|M / H| = 3`,
    the kernel of the action on `G ⧸ M` intersected with `E ◁ G` is normally generated by `|G ⧸ M| / 3` elements. -/
lemma kernel_normalGenBound_over_cosets {α : Type*} [Finite α]
    (G : Subgroup (Equiv.Perm α)) (hG : IsPGroup 3 G)
    (htrans : MulAction.IsPretransitive G α) (x₀ : α)
    (M : Subgroup G) (hHM_norm : ((MulAction.stabilizer G x₀).subgroupOf M).Normal)
    (hcard_MH : Nat.card (M ⧸ (MulAction.stabilizer G x₀).subgroupOf M) = 3)
    (hβ3 : 3 ≤ Nat.card (G ⧸ M))
    (E : Subgroup G) (hE : E.Normal) :
    NormalGenBound G (E ⊓ (MulAction.toPermHom G (G ⧸ M)).rangeRestrict.ker) (Nat.card (G ⧸ M) / 3) := by
  classical
  let H := MulAction.stabilizer G x₀
  let β := G ⧸ M
  let π : G →* Equiv.Perm β := MulAction.toPermHom G β
  let π' := π.rangeRestrict
  let U := E ⊓ π'.ker
  have hU_norm : U.Normal := Subgroup.normal_inf_normal E π'.ker
  let eMH : (M ⧸ H.subgroupOf M) ≃* Multiplicative (ZMod 3) := groupOfCardThreeEquiv hcard_MH
  have hU_conjM : ∀ (u : U) (g : G), g⁻¹ * u.1 * g ∈ M := by
    intro u g
    have hker : π u.1 = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp u.2.2)
    have hfix : QuotientGroup.mk (s := M) (u.1 * g) = QuotientGroup.mk (s := M) g := by
      have h1 : (π u.1) (QuotientGroup.mk g : β) = (QuotientGroup.mk g : β) := by
        rw [hker]; rfl
      exact h1
    rw [QuotientGroup.eq] at hfix
    simpa [mul_assoc] using M.inv_mem hfix
  let ι : U → (β → ZMod 3) := fun u =>
    Quotient.lift
      (fun g : G => Multiplicative.toAdd (eMH (QuotientGroup.mk (s := H.subgroupOf M) ⟨g⁻¹ * u.1 * g, hU_conjM u g⟩)))
      (fun g₁ g₂ hrel => by
        have hrelM : g₁⁻¹ * g₂ ∈ M := QuotientGroup.leftRel_apply.mp hrel
        congr 2
        let m : M := ⟨g₁⁻¹ * g₂, hrelM⟩
        let a : M := ⟨g₁⁻¹ * u.1 * g₁, hU_conjM u g₁⟩
        let b : M := ⟨g₂⁻¹ * u.1 * g₂, hU_conjM u g₂⟩
        change QuotientGroup.mk (s := H.subgroupOf M) a = QuotientGroup.mk (s := H.subgroupOf M) b
        have heq : b = m⁻¹ * a * m := by
          apply Subtype.ext; simp [m, a, b, mul_assoc]
        rw [heq]
        have hcomm : ∀ x y : M ⧸ H.subgroupOf M, x * y = y * x := fun x y =>
          eMH.injective (by rw [map_mul, map_mul, mul_comm])
        have hmk : QuotientGroup.mk (s := H.subgroupOf M) (m⁻¹ * a * m) =
            QuotientGroup.mk m⁻¹ * QuotientGroup.mk a * QuotientGroup.mk m := rfl
        rw [hmk, hcomm (QuotientGroup.mk m⁻¹) (QuotientGroup.mk a), mul_assoc]
        have hinv : QuotientGroup.mk (s := H.subgroupOf M) m⁻¹ * QuotientGroup.mk m = 1 := by
          change QuotientGroup.mk (m⁻¹ * m) = 1; simp
        rw [hinv, mul_one])
  have hι_add : ∀ u v : U, ι (u * v) = ι u + ι v := by
    intro u v; ext q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    let a : M := ⟨g⁻¹ * u.1 * g, hU_conjM u g⟩
    let b : M := ⟨g⁻¹ * v.1 * g, hU_conjM v g⟩
    let c : M := ⟨g⁻¹ * (u.1 * v.1) * g, hU_conjM (u * v) g⟩
    change Multiplicative.toAdd (eMH (QuotientGroup.mk (s := H.subgroupOf M) c)) =
      Multiplicative.toAdd (eMH (QuotientGroup.mk (s := H.subgroupOf M) a)) +
      Multiplicative.toAdd (eMH (QuotientGroup.mk (s := H.subgroupOf M) b))
    rw [← toAdd_mul, ← map_mul]
    congr 2
    have hcab : c = a * b := by apply Subtype.ext; simp [a, b, c]; group
    rw [hcab]; rfl
  have hι_inj : Function.Injective ι := by
    intro u v huv
    have hdiff : ι (u * v⁻¹) = 0 := by
      have h1 := hι_add (u * v⁻¹) v
      rw [inv_mul_cancel_right, huv] at h1
      exact add_right_cancel (b := ι v) (by rw [← h1, zero_add])
    suffices h1 : u * v⁻¹ = 1 by
      calc u = u * v⁻¹ * v := by group
        _ = 1 * v := by rw [h1]
        _ = v := one_mul v
    apply Subtype.ext; apply Subtype.ext; apply Equiv.Perm.ext; intro x
    obtain ⟨g, rfl⟩ := htrans.exists_smul_eq x₀ x
    have hq := congrFun hdiff (QuotientGroup.mk g : β)
    let c : M := ⟨g⁻¹ * (u * v⁻¹).1 * g, hU_conjM (u * v⁻¹) g⟩
    change Multiplicative.toAdd (eMH (QuotientGroup.mk (s := H.subgroupOf M) c)) = 0 at hq
    have hmk1 : QuotientGroup.mk (s := H.subgroupOf M) c = 1 := by
      apply eMH.injective; rw [map_one]
      simpa using congrArg Multiplicative.ofAdd hq
    have hmemH : g⁻¹ * (u * v⁻¹).1 * g ∈ H :=
      (QuotientGroup.eq_one_iff (N := H.subgroupOf M) c).mp hmk1
    have hfix : (g⁻¹ * (u * v⁻¹).1 * g) • x₀ = x₀ := hmemH
    have hact := congrArg (fun z => g • z) hfix
    rw [← mul_smul] at hact
    have hsimp : g * (g⁻¹ * (u * v⁻¹).1 * g) = (u * v⁻¹).1 * g := by group
    rw [hsimp, mul_smul] at hact
    exact hact
  have hι_equiv : ∀ (g : G) (u : U) (b : β),
      ι ⟨g * u.1 * g⁻¹, hU_norm.conj_mem _ u.2 g⟩ b = ι u (g⁻¹ • b) := by
    intro g u b; obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective b
    let a : M := ⟨h⁻¹ * (g * u.1 * g⁻¹) * h, hU_conjM ⟨g * u.1 * g⁻¹, hU_norm.conj_mem _ u.2 g⟩ h⟩
    let c : M := ⟨(g⁻¹ * h)⁻¹ * u.1 * (g⁻¹ * h), hU_conjM u (g⁻¹ * h)⟩
    change Multiplicative.toAdd (eMH (QuotientGroup.mk (s := H.subgroupOf M) a)) =
      Multiplicative.toAdd (eMH (QuotientGroup.mk (s := H.subgroupOf M) c))
    have hac : a = c := by apply Subtype.ext; simp [a, c]; group
    rw [hac]
  exact normalGenBound_of_equivariant_embed hG (by infer_instance) hβ3 U hU_norm ι hι_add hι_inj hι_equiv

universe u

lemma normalGenBound_transitive :
    ∀ (k : ℕ) {α : Type u} [Finite α] (G : Subgroup (Equiv.Perm α)),
      IsPGroup 3 G → MulAction.IsPretransitive G α →
      Nat.card α = 3 ^ (k + 2) →
      ∀ (E : Subgroup G), E.Normal → NormalGenBound G E (2 * 3 ^ k) := by
  intro k
  induction k with
  | zero =>
    intro α _ G hG htrans hcardα E hE
    classical
    have : Fintype α := Fintype.ofFinite α
    have : Fintype G := Fintype.ofFinite G
    have hα_nonempty : Nonempty α := (Nat.card_pos_iff.mp (by rw [hcardα]; decide)).1
    obtain ⟨x₀⟩ := hα_nonempty
    let H := MulAction.stabilizer G x₀
    have hH_index : H.index = 9 := by
      have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x₀
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hmul
      have horb : Nat.card (MulAction.orbit G x₀) = 9 := by
        rw [MulAction.orbit_eq_univ G x₀, Nat.card_coe_set_eq, Set.ncard_univ, hcardα]; decide
      rw [horb] at hmul
      have hlag := Subgroup.index_mul_card H
      exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (hlag.trans hmul.symm)
    have hH_lt : H < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      rw [htop, Subgroup.index_top] at hH_index
      omega
    obtain ⟨M, _, hHM_norm, hcard_MH, hidx⟩ := exists_overgroup_index_three hG H hH_lt
    let β : Type u := G ⧸ M
    have hcardβ : Nat.card β = 3 := by change M.index = 3; omega
    let π : G →* Equiv.Perm β := MulAction.toPermHom G β
    let S : Subgroup (Equiv.Perm β) := π.range
    let π' : G →* S := π.rangeRestrict
    have hπ'_surj : Function.Surjective π' := π.rangeRestrict_surjective
    have hS_card : Nat.card S ≤ 3 := by
      have hSp : IsPGroup 3 S := isPGroup_range π hG
      have hSle : S ≤ alternatingGroup β := by
        intro s hs
        obtain ⟨n, hn⟩ := hSp ⟨s, hs⟩
        exact mem_alternatingGroup_of_three_pow s n (congrArg Subtype.val hn)
      have halt3 : Nat.card (alternatingGroup β) = 3 :=
        card_alternatingGroup_three (by rw [← Nat.card_eq_fintype_card]; exact hcardβ)
      rw [← halt3]
      exact Nat.card_le_card_of_injective (Subgroup.inclusion hSle) (Subgroup.inclusion_injective hSle)
    have hmap_bd : NormalGenBound S (E.map π') 1 := by
      have hEnorm : (E.map π').Normal := by
        constructor
        intro y hy s
        obtain ⟨e, he, rfl⟩ := Subgroup.mem_map.mp hy
        obtain ⟨g, rfl⟩ := hπ'_surj s
        exact Subgroup.mem_map.mpr ⟨g * e * g⁻¹, hE.conj_mem e he g, by simp⟩
      exact normalGenBound_of_card_le_three hS_card (E.map π') hEnorm
    have hker_bd := kernel_normalGenBound_over_cosets G hG htrans x₀ M hHM_norm hcard_MH (by change 3 ≤ Nat.card β; omega) E hE
    rw [hcardβ] at hker_bd
    simpa using normalGenBound_extension π' hπ'_surj E hE hker_bd hmap_bd
  | succ k ih =>
    intro α _ G hG htrans hcardα E hE
    classical
    have : Fintype α := Fintype.ofFinite α
    have : Fintype G := Fintype.ofFinite G
    have hα_nonempty : Nonempty α := (Nat.card_pos_iff.mp (by rw [hcardα]; positivity)).1
    obtain ⟨x₀⟩ := hα_nonempty
    let H := MulAction.stabilizer G x₀
    have hH_index : H.index = 3 ^ (k + 3) := by
      have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x₀
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hmul
      have horb : Nat.card (MulAction.orbit G x₀) = 3 ^ (k + 3) := by
        rw [MulAction.orbit_eq_univ G x₀, Nat.card_coe_set_eq, Set.ncard_univ, hcardα]
      rw [horb] at hmul
      have hlag := Subgroup.index_mul_card H
      exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (hlag.trans hmul.symm)
    have hH_lt : H < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      rw [htop, Subgroup.index_top] at hH_index
      have hge : 27 ≤ 3 ^ (k + 3) := by
        calc 27 = 3 ^ 3 := by decide
          _ ≤ 3 ^ (k + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    obtain ⟨M, _, hHM_norm, hcard_MH, hidx⟩ := exists_overgroup_index_three hG H hH_lt
    let β : Type u := G ⧸ M
    have hcardβ : Nat.card β = 3 ^ (k + 2) := by
      change M.index = 3 ^ (k + 2)
      have hpow : 3 ^ (k + 3) = 3 * 3 ^ (k + 2) := by ring
      omega
    let π : G →* Equiv.Perm β := MulAction.toPermHom G β
    let S : Subgroup (Equiv.Perm β) := π.range
    let π' : G →* S := π.rangeRestrict
    have hπ'_surj : Function.Surjective π' := π.rangeRestrict_surjective
    have hSp : IsPGroup 3 S := isPGroup_range π hG
    have hS_trans : MulAction.IsPretransitive S β := by
      constructor
      intro b₁ b₂
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G b₁ b₂
      exact ⟨π' g, hg⟩
    have hEnorm : (E.map π').Normal := by
      constructor
      intro y hy s
      obtain ⟨e, he, rfl⟩ := Subgroup.mem_map.mp hy
      obtain ⟨g, rfl⟩ := hπ'_surj s
      exact Subgroup.mem_map.mpr ⟨g * e * g⁻¹, hE.conj_mem e he g, by simp⟩
    have hmap_bd : NormalGenBound S (E.map π') (2 * 3 ^ k) :=
      ih S hSp hS_trans hcardβ (E.map π') hEnorm
    have hβ3 : 3 ≤ Nat.card β := by
      rw [hcardβ]
      calc 3 = 3 ^ 1 := by decide
        _ ≤ 3 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hker_bd := kernel_normalGenBound_over_cosets G hG htrans x₀ M hHM_norm hcard_MH hβ3 E hE
    have hdiv : Nat.card β / 3 = 3 ^ (k + 1) := by
      rw [hcardβ]
      have : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by ring
      omega
    rw [hdiv] at hker_bd
    have hcomb := normalGenBound_extension π' hπ'_surj E hE hker_bd hmap_bd
    have hle : 3 ^ (k + 1) + 2 * 3 ^ k ≤ 2 * 3 ^ (k + 1) := by
      have : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
      omega
    exact normalGenBound_mono hE hle hcomb

lemma gen_bound_of_orbits_ge_nine {α : Type u} [Finite α]
    (P : Subgroup (Equiv.Perm α)) (hP : IsPGroup 3 P)
    (horb9 : ∀ x : α, 9 ≤ Nat.card (MulAction.orbit P x)) :
    ∃ gen : Fin (2 * (Nat.card α / 9)) → P, Subgroup.closure (Set.range gen) = ⊤ := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let Orbs : Finset (Finset α) := Finset.univ.image (orbitFinset P)
  have hO_props : ∀ O ∈ Orbs, ∃ k : ℕ, O.card = 3 ^ (k + 2) := by
    intro O hO
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hO
    rw [card_orbitFinset]
    obtain ⟨m, hm⟩ := card_orbit_is_three_pow hP x
    have h9 := horb9 x
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hle : m ≤ 1 := by omega
      have : 3 ^ m ≤ 3 := by
        calc 3 ^ m ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) hle
          _ = 3 := by decide
      omega
    exact ⟨m - 2, by rw [hm, Nat.sub_add_cancel hm2]⟩
  have hO_disj : (Orbs : Set (Finset α)).PairwiseDisjoint id := by
    intro O₁ hO₁ O₂ hO₂ hne
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hO₁
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hO₂
    rw [mem_orbitFinset] at hy₁ hy₂
    exact hne ((orbitFinset_eq_of_mem P hy₁).symm.trans (orbitFinset_eq_of_mem P hy₂))
  have hO_biU : Orbs.biUnion id = Finset.univ := by
    ext y
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨orbitFinset P y, Finset.mem_image_of_mem (orbitFinset P) (Finset.mem_univ y),
      (mem_orbitFinset P y y).mpr (MulAction.mem_orbit_self y)⟩
  let L : Finset (Finset α) → Subgroup P := fun F =>
    { carrier := {g : P | ∀ O ∈ F, ∀ x ∈ O, g.1 x = x}
      mul_mem' := fun {a b} ha hb O hO x hx => by
        change a.1 (b.1 x) = x; rw [hb O hO x hx, ha O hO x hx]
      one_mem' := fun _ _ _ _ => rfl
      inv_mem' := fun {a} ha O hO x hx => by
        change a.1⁻¹ x = x
        simpa using congrArg (fun y => a.1⁻¹ y) (ha O hO x hx).symm }
  have hL_norm : ∀ F ⊆ Orbs, (L F).Normal := by
    intro F hF
    constructor
    intro n hn g O hO x hx
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp (hF hO)
    have hginv_mem : g.1⁻¹ x ∈ orbitFinset P x₀ := by
      rw [mem_orbitFinset] at hx ⊢
      obtain ⟨h, rfl⟩ := hx
      exact ⟨g⁻¹ * h, rfl⟩
    change g.1 (n.1 (g.1⁻¹ x)) = x
    rw [hn _ hO _ hginv_mem]
    simp
  have hind : ∀ F : Finset (Finset α), F ⊆ Orbs →
      NormalGenBound P (L (Orbs \ F)) (∑ O ∈ F, 2 * (O.card / 9)) := by
    intro F
    induction F using Finset.induction with
    | empty =>
      intro _
      simp only [sdiff_empty, Finset.sum_empty]
      have hLbot : L Orbs = ⊥ := by
        rw [Subgroup.eq_bot_iff_forall]
        intro g hg
        apply Subtype.ext; apply Equiv.Perm.ext; intro x
        exact hg (orbitFinset P x) (Finset.mem_image_of_mem _ (Finset.mem_univ x)) x
          ((mem_orbitFinset P x x).mpr (MulAction.mem_orbit_self x))
      rw [hLbot]
      exact normalGenBound_bot
    | @insert O F hOF ih =>
      intro hsub
      have hO : O ∈ Orbs := hsub (Finset.mem_insert_self O F)
      have hFsub : F ⊆ Orbs := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      have hIH := ih hFsub
      have hOinv : ∀ g ∈ P, ∀ x ∈ (O : Set α), g x ∈ (O : Set α) := by
        intro g hg x hx
        obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hO
        simp only [Finset.mem_coe, mem_orbitFinset] at hx ⊢
        obtain ⟨h, rfl⟩ := hx
        exact ⟨⟨g, hg⟩ * h, rfl⟩
      let πO : P →* Equiv.Perm O := restrictToInvariant P (O : Set α) hOinv
      let GO : Subgroup (Equiv.Perm O) := πO.range
      let πO' : P →* GO := πO.rangeRestrict
      have hπO'_surj : Function.Surjective πO' := πO.rangeRestrict_surjective
      have hGO_p : IsPGroup 3 GO := isPGroup_range πO hP
      have hGO_trans : MulAction.IsPretransitive GO O := by
        constructor
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hO
        rw [mem_orbitFinset] at hx hy
        obtain ⟨g₁, rfl⟩ := hx
        obtain ⟨g₂, rfl⟩ := hy
        refine ⟨πO' (g₂ * g₁⁻¹), ?_⟩
        apply Subtype.ext
        change (g₂.1 * g₁.1⁻¹) (g₁.1 x₀) = g₂.1 x₀
        simp
      obtain ⟨k, hk⟩ := hO_props O hO
      have hcardO : Nat.card O = 3 ^ (k + 2) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe, hk]
      have hdivO : O.card / 9 = 3 ^ k := by
        rw [hk]
        have : 3 ^ (k + 2) = 9 * 3 ^ k := by ring
        omega
      have hL1_norm : (L (Orbs \ insert O F)).Normal := hL_norm _ Finset.sdiff_subset
      have hmap_norm : ((L (Orbs \ insert O F)).map πO').Normal := by
        constructor
        intro y hy s
        obtain ⟨e, he, rfl⟩ := Subgroup.mem_map.mp hy
        obtain ⟨g, rfl⟩ := hπO'_surj s
        exact Subgroup.mem_map.mpr ⟨g * e * g⁻¹, hL1_norm.conj_mem e he g, by simp⟩
      have hmap_bd : NormalGenBound GO ((L (Orbs \ insert O F)).map πO') (2 * (O.card / 9)) := by
        rw [hdivO]
        exact normalGenBound_transitive k GO hGO_p hGO_trans hcardO _ hmap_norm
      have hinf_eq : L (Orbs \ insert O F) ⊓ πO'.ker = L (Orbs \ F) := by
        ext g
        simp only [Subgroup.mem_inf, MonoidHom.mem_ker, L, Subgroup.mem_mk,
          Finset.mem_sdiff, Finset.mem_insert, not_or]
        constructor
        · rintro ⟨h1, hker⟩ O' ⟨hO'mem, hO'nF⟩ x hx
          by_cases hO'O : O' = O
          · subst O'
            have hker' : πO g = 1 := congrArg Subtype.val hker
            have := congrArg (fun p : Equiv.Perm O => (p ⟨x, hx⟩).1) hker'
            simpa [πO, restrictToInvariant] using this
          · exact h1 O' ⟨hO'mem, hO'O, hO'nF⟩ x hx
        · intro h2
          refine ⟨fun O' ⟨hO'mem, _, hO'nF⟩ x hx => h2 O' ⟨hO'mem, hO'nF⟩ x hx, ?_⟩
          apply Subtype.ext; apply Equiv.Perm.ext; rintro ⟨x, hx⟩
          apply Subtype.ext
          exact h2 O ⟨hO, hOF⟩ x hx
      rw [← hinf_eq] at hIH
      have hcomb := normalGenBound_extension πO' hπO'_surj (L (Orbs \ insert O F)) hL1_norm hIH hmap_bd
      rw [Finset.sum_insert hOF, add_comm]
      exact hcomb
  have htop := hind Orbs (Subset.refl Orbs)
  rw [Finset.sdiff_self] at htop
  have hLempty : L ∅ = ⊤ := by ext g; simp [L]
  rw [hLempty] at htop
  have hsum_eq : ∑ O ∈ Orbs, 2 * (O.card / 9) = 2 * (Nat.card α / 9) := by
    rw [← Finset.mul_sum]
    congr 1
    have hdvd9 : ∀ O ∈ Orbs, 9 ∣ O.card := by
      intro O hO
      obtain ⟨k, hk⟩ := hO_props O hO
      exact ⟨3 ^ k, by rw [hk]; ring⟩
    have hmul9 : 9 * ∑ O ∈ Orbs, O.card / 9 = Nat.card α := by
      rw [Finset.mul_sum]
      calc ∑ O ∈ Orbs, 9 * (O.card / 9)
          = ∑ O ∈ Orbs, O.card := Finset.sum_congr rfl (fun O hO => Nat.mul_div_cancel' (hdvd9 O hO))
        _ = (Orbs.biUnion id).card := (Finset.card_biUnion hO_disj).symm
        _ = Nat.card α := by rw [hO_biU, Finset.card_univ, Nat.card_eq_fintype_card]
    omega
  rw [hsum_eq] at htop
  exact normalGenBound_eq_gen_of_isPGroup hP htop

/-- Any finite `3`-group of cardinality `3 ^ d` is generated by `d` elements. -/
lemma exists_gen_of_card_pow_three {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 3 G) {d : ℕ} (hcard : Nat.card G = 3 ^ d) :
    ∃ gen : Fin d → G, Subgroup.closure (Set.range gen) = ⊤ := by
  classical
  have hstep : ∀ k : ℕ, ∃ (gen : Fin k → G),
      min (3 ^ k) (3 ^ d) ≤ Nat.card (Subgroup.closure (Set.range gen)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨Fin.elim0, ?_⟩
      have hpos : 1 ≤ Nat.card (Subgroup.closure (Set.range (Fin.elim0 : Fin 0 → G))) := Nat.card_pos
      omega
    | succ k ih =>
      obtain ⟨gen, hgen⟩ := ih
      let H := Subgroup.closure (Set.range gen)
      by_cases htop : H = ⊤
      · refine ⟨Fin.snoc (α := fun _ => G) gen 1, ?_⟩
        have htop' : Subgroup.closure (Set.range (Fin.snoc (α := fun _ => G) gen 1)) = ⊤ := by
          apply top_unique
          rw [← htop]
          apply Subgroup.closure_mono
          rintro x ⟨i, rfl⟩
          exact ⟨Fin.castSucc i, by simp⟩
        rw [htop', Subgroup.card_top, hcard]
        exact min_le_right _ _
      · obtain ⟨x, hx⟩ : ∃ x : G, x ∉ H := by
          by_contra hall
          push Not at hall
          exact htop (top_unique fun x _ => hall x)
        let gen' : Fin (k + 1) → G := Fin.snoc (α := fun _ => G) gen x
        let H' := Subgroup.closure (Set.range gen')
        have hHH' : H < H' := by
          refine lt_of_le_of_ne ?_ ?_
          · apply Subgroup.closure_mono
            rintro y ⟨i, rfl⟩
            exact ⟨Fin.castSucc i, by simp [gen']⟩
          · intro heq
            apply hx
            rw [heq]
            exact Subgroup.subset_closure ⟨Fin.last k, by simp [gen']⟩
        have hcardH'_3 : ∃ m, Nat.card H' = 3 ^ m :=
          (IsPGroup.iff_card (p := 3) (G := H')).mp (hG.to_subgroup H')
        have hcardH_3 : ∃ m, Nat.card H = 3 ^ m :=
          (IsPGroup.iff_card (p := 3) (G := H)).mp (hG.to_subgroup H)
        have hlt_card : Nat.card H < Nat.card H' := by
          have : Fintype H := Fintype.ofFinite H
          have : Fintype H' := Fintype.ofFinite H'
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Set.card_lt_card hHH'
        have h3mul : 3 * Nat.card H ≤ Nat.card H' := by
          obtain ⟨a, ha⟩ := hcardH_3
          obtain ⟨b, hb⟩ := hcardH'_3
          rw [ha, hb] at hlt_card ⊢
          have hab : a < b := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hlt_card
          calc 3 * 3 ^ a = 3 ^ (a + 1) := by ring
            _ ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) hab
        refine ⟨gen', ?_⟩
        have hgenH : min (3 ^ k) (3 ^ d) ≤ Nat.card H := hgen
        by_cases hle : 3 ^ k ≤ 3 ^ d
        · rw [min_eq_left hle] at hgenH
          have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
          exact le_trans (min_le_left _ _) (by change 3 ^ (k + 1) ≤ Nat.card H'; omega)
        · rw [min_eq_right (le_of_not_ge hle)] at hgenH
          exact le_trans (min_le_right _ _) (by change 3 ^ d ≤ Nat.card H'; omega)
  obtain ⟨gen, hgen⟩ := hstep d
  rw [min_self] at hgen
  refine ⟨gen, Subgroup.eq_top_of_card_eq _ ?_⟩
  have hle : Nat.card (Subgroup.closure (Set.range gen)) ≤ Nat.card G :=
    Subgroup.card_le_card_group _
  omega

lemma exists_gen_J {t : ℕ} (Q : Sylow 3 (Equiv.Perm (Fin t)))
    (S₂ : Finset (Fin t)) (d₁ : ℕ)
    (J : Subgroup (Q : Subgroup (Equiv.Perm (Fin t))))
    (hS₂ : ∀ x : Fin t, x ∈ S₂ ↔ 9 ≤ Nat.card (MulAction.orbit (J.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype) x))
    (hd₁ : Nat.card {g : J.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype // ∀ x ∈ S₂, g.1 x = x} = 3 ^ d₁) :
    ∃ gen : Fin (d₁ + 2 * (S₂.card / 9)) → (Q : Subgroup (Equiv.Perm (Fin t))),
      Subgroup.closure (Set.range gen) = J := by
  classical
  let J' : Subgroup (Equiv.Perm (Fin t)) := J.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype
  have hJ' : IsPGroup 3 J' := (Q.isPGroup'.to_subgroup J).map _
  have hS2_inv : ∀ g ∈ J', ∀ x ∈ (S₂ : Set (Fin t)), g x ∈ (S₂ : Set (Fin t)) := by
    intro g hg x hx
    simp only [Finset.mem_coe] at hx ⊢
    rw [hS₂] at hx ⊢
    have horb : MulAction.orbit J' (g x) = MulAction.orbit J' x :=
      MulAction.orbit_eq_iff.mpr ⟨⟨g, hg⟩, rfl⟩
    rw [horb]; exact hx
  let π₂ : J' →* Equiv.Perm S₂ := restrictToInvariant J' (S₂ : Set (Fin t)) hS2_inv
  let P : Subgroup (Equiv.Perm S₂) := π₂.range
  let π₂' : J' →* P := π₂.rangeRestrict
  have hP : IsPGroup 3 P := isPGroup_range π₂ hJ'
  have horbP : ∀ x : S₂, 9 ≤ Nat.card (MulAction.orbit P x) := by
    intro x
    have heq : Nat.card (MulAction.orbit P x) = Nat.card (MulAction.orbit J' x.1) := by
      let e : MulAction.orbit P x ≃ MulAction.orbit J' x.1 :=
        { toFun := fun y => ⟨y.1.1, by
            obtain ⟨⟨_, g, rfl⟩, hy⟩ := y.2
            exact ⟨g, congrArg Subtype.val hy⟩⟩
          invFun := fun y => ⟨⟨y.1, by
            obtain ⟨g, hy⟩ := y.2
            have hy' : g.1 x.1 = y.1 := hy
            rw [← hy']
            exact hS2_inv g.1 g.2 x.1 x.2⟩, by
            obtain ⟨g, hy⟩ := y.2
            refine ⟨π₂' g, ?_⟩
            apply Subtype.ext
            exact hy⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Nat.card_congr e
    rw [heq]
    exact (hS₂ x.1).mp x.2
  obtain ⟨genP, hgenP⟩ := gen_bound_of_orbits_ge_nine P hP horbP
  have hcardS2 : Nat.card S₂ = S₂.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hker_card : Nat.card π₂'.ker = 3 ^ d₁ := by
    rw [← hd₁]
    apply Nat.card_congr
    exact
      { toFun := fun g => ⟨g.1, fun x hx => by
          have h1 : π₂ g.1 = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp g.2)
          have := congrArg (fun p : Equiv.Perm S₂ => (p ⟨x, hx⟩).1) h1
          simpa [π₂, restrictToInvariant] using this⟩
        invFun := fun g => ⟨g.1, by
          rw [MonoidHom.mem_ker]
          apply Subtype.ext; apply Equiv.Perm.ext; rintro ⟨x, hx⟩
          apply Subtype.ext
          exact g.2 x hx⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  obtain ⟨genK, hgenK⟩ := exists_gen_of_card_pow_three (hJ'.to_subgroup π₂'.ker) hker_card
  have hliftP : ∀ j : Fin (2 * (S₂.card / 9)), ∃ g : J', π₂' g = genP (Fin.cast (by rw [hcardS2]) j) := fun j =>
    π₂.rangeRestrict_surjective _
  let genJ' : Fin (d₁ + 2 * (S₂.card / 9)) → J' :=
    Fin.addCases (fun i => (genK i).1) (fun j => (hliftP j).choose)
  have hgenJ'_top : Subgroup.closure (Set.range genJ') = ⊤ := by
    rw [eq_top_iff]
    intro g _
    let H := Subgroup.closure (Set.range genJ')
    have hK_le : π₂'.ker ≤ H := by
      intro x hx
      have hx' : (⟨x, hx⟩ : π₂'.ker) ∈ Subgroup.closure (Set.range genK) := hgenK ▸ Subgroup.mem_top _
      have hmap : Subgroup.map π₂'.ker.subtype (Subgroup.closure (Set.range genK)) ≤ H := by
        rw [MonoidHom.map_closure]
        apply Subgroup.closure_mono
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨Fin.castAdd _ i, by simp [genJ']⟩
      exact hmap (Subgroup.mem_map.mpr ⟨⟨x, hx⟩, hx', rfl⟩)
    have hHmap_top : H.map π₂' = ⊤ := by
      apply top_unique
      rw [← hgenP, Subgroup.closure_le]
      rintro _ ⟨j, rfl⟩
      let j' : Fin (2 * (S₂.card / 9)) := Fin.cast (by rw [hcardS2]) j
      refine Subgroup.mem_map.mpr ⟨(hliftP j').choose,
        Subgroup.subset_closure ⟨Fin.natAdd d₁ j', by simp [genJ']⟩, ?_⟩
      simpa [j'] using (hliftP j').choose_spec
    have hg_map : π₂' g ∈ H.map π₂' := hHmap_top ▸ Subgroup.mem_top _
    obtain ⟨h, hhH, hφh⟩ := Subgroup.mem_map.mp hg_map
    have hdiff : h⁻¹ * g ∈ π₂'.ker := by simp [hφh]
    have : g = h * (h⁻¹ * g) := by group
    rw [this]
    exact H.mul_mem hhH (hK_le hdiff)
  let eJJ' : J ≃* J' := Subgroup.equivMapOfInjective _ _ Subtype.val_injective
  refine ⟨fun i => (eJJ'.symm (genJ' i)).1, ?_⟩
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact (eJJ'.symm (genJ' i)).2
  · intro q hq
    have hmem : eJJ' ⟨q, hq⟩ ∈ Subgroup.closure (Set.range genJ') := hgenJ'_top ▸ Subgroup.mem_top _
    let ψ : J' →* (Q : Subgroup (Equiv.Perm (Fin t))) := J.subtype.comp eJJ'.symm.toMonoidHom
    have hmap : q ∈ Subgroup.map ψ (Subgroup.closure (Set.range genJ')) :=
      Subgroup.mem_map.mpr ⟨eJJ' ⟨q, hq⟩, hmem, by change (eJJ'.symm (eJJ' ⟨q, hq⟩)).1 = q; simp⟩
    rw [MonoidHom.map_closure] at hmap
    have hrg : ψ '' Set.range genJ' = Set.range (fun i => (eJJ'.symm (genJ' i)).1) := by
      ext x; simp [ψ]
    rw [hrg] at hmap
    exact hmap


/- Section 5: Gaussian binomial upper bound for subspaces of `(ZMod 3)^m` -/

lemma prod_one_sub_inv_three_pow (n : ℕ) :
    (1 + ((3 : ℝ)⁻¹) ^ n) / 2 ≤ ∏ j ∈ Finset.range n, (1 - ((3 : ℝ)⁻¹) ^ (j + 1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ]
    set a : ℝ := ((3 : ℝ)⁻¹) ^ n
    have ha0 : 0 ≤ a := by positivity
    have ha1 : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hsucc : ((3 : ℝ)⁻¹) ^ (n + 1) = a / 3 := by
      rw [pow_succ]; ring
    rw [hsucc]
    have hnonneg : 0 ≤ 1 - a / 3 := by linarith
    calc (1 + a / 3) / 2
        ≤ (1 + a) / 2 * (1 - a / 3) := by nlinarith
      _ ≤ (∏ j ∈ Finset.range n, (1 - ((3 : ℝ)⁻¹) ^ (j + 1))) * (1 - a / 3) :=
          mul_le_mul_of_nonneg_right ih hnonneg

lemma linearIndependent_fin_snoc_iff {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    {d : ℕ} (w : Fin d → V) (x : V) :
    LinearIndependent (ZMod 3) (Fin.snoc (α := fun _ => V) w x) ↔
      LinearIndependent (ZMod 3) w ∧ x ∉ Submodule.span (ZMod 3) (Set.range w) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hcomp := h.comp Fin.castSucc (Fin.castSucc_injective d)
      convert hcomp using 1
      ext i; simp
    · intro hx
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨c, hc⟩ := hx
      let c' : Fin (d + 1) → ZMod 3 := Fin.snoc (α := fun _ => ZMod 3) c (-1)
      have hsum : ∑ i : Fin (d + 1), c' i • Fin.snoc (α := fun _ => V) w x i = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [c', Fin.snoc_castSucc, Fin.snoc_last, neg_smul, one_smul, hc, add_neg_cancel]
      have h0 := (Fintype.linearIndependent_iff.mp h) c' hsum (Fin.last d)
      simp only [c', Fin.snoc_last] at h0
      exact absurd h0 (by decide)
  · rintro ⟨hw, hx⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_castSucc] at hc
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
    have hclast : c (Fin.last d) = 0 := by
      by_contra hne
      apply hx
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun i => -(c (Fin.last d))⁻¹ * c (Fin.castSucc i), ?_⟩
      have h1 : c (Fin.last d) • x = -(∑ i : Fin d, c (Fin.castSucc i) • w i) :=
        eq_neg_of_add_eq_zero_right hc
      have h2 := congrArg (fun v : V => (c (Fin.last d))⁻¹ • v) h1
      rw [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
      rw [h2]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only; rw [smul_smul, neg_mul, neg_smul]
    rw [hclast, zero_smul, add_zero] at hc
    have hw0 := Fintype.linearIndependent_iff.mp hw (fun i => c (Fin.castSucc i)) hc
    intro j
    refine Fin.lastCases hclast (fun i => hw0 i) j

lemma card_linIndep_zmod3 {V : Type*} [AddCommGroup V] [Module (ZMod 3) V] [Finite V] (d : ℕ) :
    Nat.card {v : Fin d → V // LinearIndependent (ZMod 3) v} =
      ∏ i ∈ Finset.range d, (3 ^ Module.finrank (ZMod 3) V - 3 ^ i) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  induction d with
  | zero =>
    rw [Finset.prod_range_zero]
    have : Unique {v : Fin 0 → V // LinearIndependent (ZMod 3) v} :=
      { default := ⟨Fin.elim0, linearIndependent_empty_type⟩
        uniq := fun ⟨v, _⟩ => by apply Subtype.ext; ext i; exact Fin.elim0 i }
    exact Nat.card_unique
  | succ d ih =>
    rw [Finset.prod_range_succ, ← ih]
    let e : {v : Fin (d + 1) → V // LinearIndependent (ZMod 3) v} ≃
        Σ (w : {w : Fin d → V // LinearIndependent (ZMod 3) w}),
          {x : V // x ∉ Submodule.span (ZMod 3) (Set.range w.1)} :=
      { toFun := fun v =>
          let w := Fin.init v.1
          let x := v.1 (Fin.last d)
          have hsnoc : Fin.snoc (α := fun _ => V) w x = v.1 := Fin.snoc_init_self v.1
          have hpair := (linearIndependent_fin_snoc_iff w x).mp (hsnoc.symm ▸ v.2)
          ⟨⟨w, hpair.1⟩, ⟨x, hpair.2⟩⟩
        invFun := fun ⟨w, x⟩ =>
          ⟨Fin.snoc (α := fun _ => V) w.1 x.1,
           (linearIndependent_fin_snoc_iff w.1 x.1).mpr ⟨w.2, x.2⟩⟩
        left_inv := fun v => by
          apply Subtype.ext; exact Fin.snoc_init_self v.1
        right_inv := fun ⟨w, x⟩ => by
          ext
          · simp [Fin.init_snoc]
          · simp [Fin.snoc_last] }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfiber : ∀ w : {w : Fin d → V // LinearIndependent (ZMod 3) w},
        Fintype.card {x : V // x ∉ Submodule.span (ZMod 3) (Set.range w.1)} =
          3 ^ Module.finrank (ZMod 3) V - 3 ^ d := by
      intro w
      have hV : Fintype.card V = 3 ^ Module.finrank (ZMod 3) V := by
        rw [Module.card_eq_pow_finrank (K := ZMod 3) (V := V), ZMod.card 3]
      have hspan : Fintype.card (Submodule.span (ZMod 3) (Set.range w.1)) = 3 ^ d := by
        rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card 3,
            finrank_span_eq_card w.2, Fintype.card_fin]
      have hadd : (Finset.univ.filter (fun x : V => x ∈ Submodule.span (ZMod 3) (Set.range w.1))).card +
          (Finset.univ.filter (fun x : V => x ∉ Submodule.span (ZMod 3) (Set.range w.1))).card =
          Fintype.card V := by
        simpa [Finset.card_univ] using
          Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
            (p := fun x : V => x ∈ Submodule.span (ZMod 3) (Set.range w.1))
      rw [Fintype.card_subtype] at hspan ⊢
      omega
    calc ∑ w : {w : Fin d → V // LinearIndependent (ZMod 3) w},
            Fintype.card {x : V // x ∉ Submodule.span (ZMod 3) (Set.range w.1)}
        = ∑ _w : {w : Fin d → V // LinearIndependent (ZMod 3) w},
            (3 ^ Module.finrank (ZMod 3) V - 3 ^ d) := Finset.sum_congr rfl (fun w _ => hfiber w)
      _ = Nat.card {w : Fin d → V // LinearIndependent (ZMod 3) w} *
            (3 ^ Module.finrank (ZMod 3) V - 3 ^ d) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

lemma card_submodules_finrank_bound (m d : ℕ) (hdm : d ≤ m) :
    (Nat.card {K : Submodule (ZMod 3) (Fin m → ZMod 3) // Module.finrank (ZMod 3) K = d} : ℝ) ≤
      2 * (3 : ℝ) ^ (d * (m - d)) := by
  classical
  let V := Fin m → ZMod 3
  have hrankV : Module.finrank (ZMod 3) V = m := by
    simp [V]
  let SubD := {K : Submodule (ZMod 3) V // Module.finrank (ZMod 3) K = d}
  -- Bijection between LI V d and Σ (K : SubD), LI K d
  let e : {v : Fin d → V // LinearIndependent (ZMod 3) v} ≃
      Σ (K : SubD), {w : Fin d → K.1 // LinearIndependent (ZMod 3) w} :=
    { toFun := fun v =>
        let K : Submodule (ZMod 3) V := Submodule.span (ZMod 3) (Set.range v.1)
        have hKrank : Module.finrank (ZMod 3) K = d := by
          rw [finrank_span_eq_card v.2, Fintype.card_fin]
        let w : Fin d → K := fun i => ⟨v.1 i, Submodule.subset_span ⟨i, rfl⟩⟩
        have hw : LinearIndependent (ZMod 3) w := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          apply Fintype.linearIndependent_iff.mp v.2 c
          have := congrArg Subtype.val hc
          simpa [w, Submodule.coe_sum] using this
        ⟨⟨K, hKrank⟩, ⟨w, hw⟩⟩
      invFun := fun ⟨K, w⟩ =>
        ⟨fun i => (w.1 i).1, by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          apply Fintype.linearIndependent_iff.mp w.2 c
          apply Subtype.ext
          simpa [Submodule.coe_sum] using hc⟩
      left_inv := fun v => by apply Subtype.ext; ext i; rfl
      right_inv := fun ⟨K, w⟩ => by
        have hspan : Submodule.span (ZMod 3) (Set.range (fun i => (w.1 i).1)) = K.1 := by
          apply Submodule.eq_of_le_of_finrank_eq
          · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (w.1 i).2
          · have hli : LinearIndependent (ZMod 3) (fun i => (w.1 i).1) := by
              rw [Fintype.linearIndependent_iff]
              intro c hc
              apply Fintype.linearIndependent_iff.mp w.2 c
              apply Subtype.ext; simpa [Submodule.coe_sum] using hc
            rw [finrank_span_eq_card hli, Fintype.card_fin, K.2]
        have hsig : ∀ (K₁ K₂ : SubD) (h : K₁.1 = K₂.1)
            (w₁ : {w : Fin d → K₁.1 // LinearIndependent (ZMod 3) w})
            (w₂ : {w : Fin d → K₂.1 // LinearIndependent (ZMod 3) w}),
            (∀ i, (w₁.1 i).1 = (w₂.1 i).1) →
            (⟨K₁, w₁⟩ : Σ K : SubD, {w : Fin d → K.1 // LinearIndependent (ZMod 3) w}) = ⟨K₂, w₂⟩ := by
          rintro ⟨K₁, h₁⟩ ⟨K₂, h₂⟩ rfl w₁ w₂ hw
          congr 1; apply Subtype.ext; funext i; exact Subtype.ext (hw i)
        exact hsig _ K hspan _ w (fun _ => rfl) }
  have hnat_eq : Nat.card SubD * (∏ i ∈ Finset.range d, (3 ^ d - 3 ^ i)) =
      ∏ i ∈ Finset.range d, (3 ^ m - 3 ^ i) := by
    have h1 := card_linIndep_zmod3 (V := V) d
    rw [hrankV] at h1
    rw [← h1, Nat.card_congr e, Nat.card_eq_fintype_card (α := Σ K : SubD, {w : Fin d → K.1 // LinearIndependent (ZMod 3) w}), Fintype.card_sigma]
    have hfib : ∀ K : SubD, Fintype.card {w : Fin d → K.1 // LinearIndependent (ZMod 3) w} =
        ∏ i ∈ Finset.range d, (3 ^ d - 3 ^ i) := by
      intro K
      rw [← Nat.card_eq_fintype_card, card_linIndep_zmod3 (V := K.1) d, K.2]
    symm
    calc (∑ K : SubD, Fintype.card {w : Fin d → K.1 // LinearIndependent (ZMod 3) w})
        = ∑ _K : SubD, ∏ i ∈ Finset.range d, (3 ^ d - 3 ^ i) := Finset.sum_congr rfl (fun K _ => hfib K)
      _ = Nat.card SubD * (∏ i ∈ Finset.range d, (3 ^ d - 3 ^ i)) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  have hreal_eq : (Nat.card SubD : ℝ) * (∏ i ∈ Finset.range d, ((3 : ℝ) ^ d - (3 : ℝ) ^ i)) =
      ∏ i ∈ Finset.range d, ((3 : ℝ) ^ m - (3 : ℝ) ^ i) := by
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hnat_eq
    push_cast at hcast
    have hsub : ∀ (n : ℕ), d ≤ n →
        (∏ i ∈ Finset.range d, ((3 ^ n - 3 ^ i : ℕ) : ℝ)) =
          ∏ i ∈ Finset.range d, ((3 : ℝ) ^ n - (3 : ℝ) ^ i) := by
      intro n hdn
      apply Finset.prod_congr rfl
      intro i hi
      have hid : i < d := Finset.mem_range.mp hi
      have hle : 3 ^ i ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.cast_sub hle]
      push_cast; rfl
    rw [hsub d le_rfl, hsub m hdm] at hcast
    exact hcast
  have hnum_le : ∏ i ∈ Finset.range d, ((3 : ℝ) ^ m - (3 : ℝ) ^ i) ≤ (3 : ℝ) ^ (d * m) := by
    calc ∏ i ∈ Finset.range d, ((3 : ℝ) ^ m - (3 : ℝ) ^ i)
        ≤ ∏ _i ∈ Finset.range d, (3 : ℝ) ^ m := by
          apply Finset.prod_le_prod
          · intro i hi
            have hid : i < d := Finset.mem_range.mp hi
            have : (3 : ℝ) ^ i ≤ (3 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
          · intro i _
            have : (0 : ℝ) ≤ (3 : ℝ) ^ i := by positivity
            linarith
      _ = ((3 : ℝ) ^ m) ^ d := by rw [Finset.prod_const, Finset.card_range]
      _ = (3 : ℝ) ^ (d * m) := by rw [← pow_mul, mul_comm]
  have hden_ge : (1 / 2 : ℝ) * (3 : ℝ) ^ (d * d) ≤
      ∏ i ∈ Finset.range d, ((3 : ℝ) ^ d - (3 : ℝ) ^ i) := by
    have hfac : ∏ i ∈ Finset.range d, ((3 : ℝ) ^ d - (3 : ℝ) ^ i) =
        (3 : ℝ) ^ (d * d) * ∏ i ∈ Finset.range d, (1 - ((3 : ℝ)⁻¹) ^ (d - i)) := by
      rw [show (3 : ℝ) ^ (d * d) = ∏ _i ∈ Finset.range d, (3 : ℝ) ^ d by
        rw [Finset.prod_const, Finset.card_range, ← pow_mul]]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      have hid : i < d := Finset.mem_range.mp hi
      have h3pow : (3 : ℝ) ^ d * ((3 : ℝ)⁻¹) ^ (d - i) = (3 : ℝ) ^ i := by
        rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (by positivity), ← pow_add, Nat.add_sub_of_le (le_of_lt hid)]
      linarith
    have hrefl : ∏ i ∈ Finset.range d, (1 - ((3 : ℝ)⁻¹) ^ (d - i)) =
        ∏ j ∈ Finset.range d, (1 - ((3 : ℝ)⁻¹) ^ (j + 1)) := by
      rw [← Finset.prod_range_reflect (fun j => 1 - ((3 : ℝ)⁻¹) ^ (j + 1)) d]
      apply Finset.prod_congr rfl
      intro i hi
      have hid : i < d := Finset.mem_range.mp hi
      congr 2; omega
    have hprod_ge : (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.range d, (1 - ((3 : ℝ)⁻¹) ^ (j + 1)) := by
      have h1 := prod_one_sub_inv_three_pow d
      have hpos : (0 : ℝ) ≤ ((3 : ℝ)⁻¹) ^ d := by positivity
      linarith
    rw [hfac, hrefl]
    nlinarith [show (0 : ℝ) ≤ (3 : ℝ) ^ (d * d) by positivity]
  have hpow_split : (3 : ℝ) ^ (d * m) = (3 : ℝ) ^ (d * (m - d)) * (3 : ℝ) ^ (d * d) := by
    rw [← pow_add]
    congr 1
    have : d * (m - d) + d * d = d * m := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hdm]
    exact this.symm
  have hpos3 : (0 : ℝ) < (3 : ℝ) ^ (d * d) := by positivity
  have hkey : (Nat.card SubD : ℝ) * ((1 / 2 : ℝ) * (3 : ℝ) ^ (d * d)) ≤
      (3 : ℝ) ^ (d * (m - d)) * (3 : ℝ) ^ (d * d) := by
    calc (Nat.card SubD : ℝ) * ((1 / 2 : ℝ) * (3 : ℝ) ^ (d * d))
        ≤ (Nat.card SubD : ℝ) * (∏ i ∈ Finset.range d, ((3 : ℝ) ^ d - (3 : ℝ) ^ i)) :=
          mul_le_mul_of_nonneg_left hden_ge (Nat.cast_nonneg _)
      _ = ∏ i ∈ Finset.range d, ((3 : ℝ) ^ m - (3 : ℝ) ^ i) := hreal_eq
      _ ≤ (3 : ℝ) ^ (d * m) := hnum_le
      _ = (3 : ℝ) ^ (d * (m - d)) * (3 : ℝ) ^ (d * d) := hpow_split
  nlinarith

/- Section 6: Counting bound and final assembly of `OMA.solution` -/

lemma card_partitions_into_threes_le_factorial (t : ℕ) (S₁ : Finset (Fin t)) (m₁ : ℕ)
    (hS₁ : S₁.card = 3 * m₁) :
    Nat.card {Part : Finset (Finset (Fin t)) //
      (∀ B ∈ Part, B.card = 3) ∧ (Part : Set (Finset (Fin t))).PairwiseDisjoint id ∧ Part.biUnion id = S₁} ≤
      Nat.factorial t := by
  classical
  let Parts := {Part : Finset (Finset (Fin t)) //
    (∀ B ∈ Part, B.card = 3) ∧ (Part : Set (Finset (Fin t))).PairwiseDisjoint id ∧ Part.biUnion id = S₁}
  have hcardS1 : Fintype.card S₁ = Fintype.card (Fin m₁ × Fin 3) := by
    rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hS₁, mul_comm]
  let eRef : S₁ ≃ Fin m₁ × Fin 3 := Fintype.equivOfCardEq hcardS1
  have hmkPerm : ∀ Part : Parts, ∃ σ : Equiv.Perm (Fin t),
      Finset.univ.image (fun i : Fin m₁ => Finset.univ.image (fun j : Fin 3 => σ (eRef.symm (i, j)).1)) = Part.1 := by
    intro Part
    have hPartcard : Part.1.card = m₁ := by
      have h1 : S₁.card = ∑ B ∈ Part.1, B.card := by
        have hbiU : Part.1.biUnion id = S₁ := Part.2.2.2
        calc S₁.card = (Part.1.biUnion id).card := by rw [hbiU]
          _ = ∑ B ∈ Part.1, B.card := Finset.card_biUnion Part.2.2.1
      have h2 : ∑ B ∈ Part.1, B.card = 3 * Part.1.card := by
        calc ∑ B ∈ Part.1, B.card = ∑ _B ∈ Part.1, 3 := Finset.sum_congr rfl (fun B hB => Part.2.1 B hB)
          _ = 3 * Part.1.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    let ePart : Fin m₁ ≃ Part.1 := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hPartcard])
    let eB : ∀ i : Fin m₁, Fin 3 ≃ (ePart i).1 := fun i =>
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, Part.2.1 (ePart i).1 (ePart i).2])
    have hmemS1 : ∀ (i : Fin m₁) (j : Fin 3), (eB i j).1 ∈ S₁ := by
      intro i j
      have hmem : (eB i j).1 ∈ Part.1.biUnion id :=
        Finset.mem_biUnion.mpr ⟨(ePart i).1, (ePart i).2, (eB i j).2⟩
      exact (Finset.ext_iff.mp Part.2.2.2 _).mp hmem
    let fwd : Fin m₁ × Fin 3 → S₁ := fun p => ⟨(eB p.1 p.2).1, hmemS1 p.1 p.2⟩
    have hfwd_inj : Function.Injective fwd := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
      have hval : (eB i₁ j₁).1 = (eB i₂ j₂).1 := congrArg Subtype.val h
      have hi : i₁ = i₂ := by
        by_contra hne
        have hBne : (ePart i₁).1 ≠ (ePart i₂).1 := fun heq => hne (ePart.injective (Subtype.ext heq))
        have hdisj : Disjoint (ePart i₁).1 (ePart i₂).1 := Part.2.2.1 (ePart i₁).2 (ePart i₂).2 hBne
        rw [Finset.disjoint_left] at hdisj
        exact hdisj (eB i₁ j₁).2 (hval ▸ (eB i₂ j₂).2)
      subst hi
      have hj : j₁ = j₂ := (eB i₁).injective (Subtype.ext hval)
      rw [hj]
    have hfwd_bij : Function.Bijective fwd :=
      (Fintype.bijective_iff_injective_and_card fwd).mpr ⟨hfwd_inj, hcardS1.symm⟩
    let τ : Equiv.Perm S₁ := eRef.trans (Equiv.ofBijective fwd hfwd_bij)
    let σ : Equiv.Perm (Fin t) := Equiv.Perm.ofSubtype τ
    refine ⟨σ, ?_⟩
    ext B
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      have hBeq : Finset.univ.image (fun j : Fin 3 => σ (eRef.symm (i, j)).1) = (ePart i).1 := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, rfl⟩
          have hσ : σ (eRef.symm (i, j)).1 = (τ (eRef.symm (i, j))).1 :=
            Equiv.Perm.ofSubtype_apply_of_mem τ (eRef.symm (i, j)).2
          rw [hσ]
          simp only [τ, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.ofBijective_apply, fwd]
          exact (eB i j).2
        · intro hx
          let j := (eB i).symm ⟨x, hx⟩
          refine ⟨j, ?_⟩
          have hσ : σ (eRef.symm (i, j)).1 = (τ (eRef.symm (i, j))).1 :=
            Equiv.Perm.ofSubtype_apply_of_mem τ (eRef.symm (i, j)).2
          rw [hσ]
          simp [τ, fwd, j]
      rw [hBeq]
      exact (ePart i).2
    · intro hB
      let i := ePart.symm ⟨B, hB⟩
      refine ⟨i, ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hBi : (ePart i).1 = B := congrArg Subtype.val (ePart.apply_symm_apply ⟨B, hB⟩)
      constructor
      · rintro ⟨j, rfl⟩
        have hσ : σ (eRef.symm (i, j)).1 = (τ (eRef.symm (i, j))).1 :=
          Equiv.Perm.ofSubtype_apply_of_mem τ (eRef.symm (i, j)).2
        rw [hσ]
        simp only [τ, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.ofBijective_apply, fwd]
        rw [← hBi]; exact (eB i j).2
      · intro hx
        have hx' : x ∈ (ePart i).1 := hBi ▸ hx
        let j := (eB i).symm ⟨x, hx'⟩
        refine ⟨j, ?_⟩
        have hσ : σ (eRef.symm (i, j)).1 = (τ (eRef.symm (i, j))).1 :=
          Equiv.Perm.ofSubtype_apply_of_mem τ (eRef.symm (i, j)).2
        rw [hσ]
        simp [τ, fwd, j]
  let f : Parts → Equiv.Perm (Fin t) := fun Part => (hmkPerm Part).choose
  have hf_inj : Function.Injective f := by
    intro Part₁ Part₂ heq
    apply Subtype.ext
    change (hmkPerm Part₁).choose = (hmkPerm Part₂).choose at heq
    rw [← (hmkPerm Part₁).choose_spec, ← (hmkPerm Part₂).choose_spec, heq]
  calc Nat.card Parts
      ≤ Nat.card (Equiv.Perm (Fin t)) := Nat.card_le_card_of_injective f hf_inj
    _ = Nat.factorial t := by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

lemma card_hom_le_of_gen {G H : Type*} [Group G] [Group H] [Finite H] {k : ℕ}
    (gen : Fin k → G) (hgen : Subgroup.closure (Set.range gen) = ⊤) :
    Nat.card (G →* H) ≤ (Nat.card H) ^ k := by
  let eval : (G →* H) → (Fin k → H) := fun φ i => φ (gen i)
  have heval_inj : Function.Injective eval := by
    intro φ₁ φ₂ h
    ext g
    have hmem : g ∈ MonoidHom.eqLocus φ₁ φ₂ := by
      have hle : Subgroup.closure (Set.range gen) ≤ MonoidHom.eqLocus φ₁ φ₂ := by
        rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        exact congrFun h i
      rw [hgen] at hle
      exact hle (Subgroup.mem_top g)
    exact hmem
  calc Nat.card (G →* H)
      ≤ Nat.card (Fin k → H) := Nat.card_le_card_of_injective eval heval_inj
    _ = (Nat.card H) ^ k := by rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin]

lemma card_JProp_bound {t : ℕ} (Q : Sylow 3 (Equiv.Perm (Fin t)))
    (S₁ S₂ : Finset (Fin t)) (d₁ : ℕ)
    (hS1_dvd : 3 ∣ S₁.card) (hd1_le : d₁ ≤ S₁.card / 3) :
    let JProp (J : Subgroup (Q : Subgroup (Equiv.Perm (Fin t)))) : Prop :=
      (∀ x : Fin t, x ∈ S₁ ↔ Nat.card (MulAction.orbit (J.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype) x) = 3) ∧
      (∀ x : Fin t, x ∈ S₂ ↔ 9 ≤ Nat.card (MulAction.orbit (J.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype) x)) ∧
      Nat.card {g : J.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype // ∀ x ∈ S₂, g.1 x = x} = 3 ^ d₁
    (Nat.card {J : Subgroup (Q : Subgroup (Equiv.Perm (Fin t))) // JProp J} : ℝ) ≤
      (Nat.factorial t : ℝ) *
        (2 * (3 : ℝ) ^ (d₁ * (S₁.card / 3 - d₁) + (S₁.card / 3 - d₁) * (2 * (S₂.card / 9)))) *
        (Nat.card {P : Subgroup (Equiv.Perm (Fin S₂.card)) // IsPGroup 3 P} : ℝ) := by
  classical
  intro JProp
  let m₁ := S₁.card / 3
  have hm1 : S₁.card = 3 * m₁ := (Nat.mul_div_cancel' hS1_dvd).symm
  let Parts := {Part : Finset (Finset (Fin t)) //
    (∀ B ∈ Part, B.card = 3) ∧ (Part : Set (Finset (Fin t))).PairwiseDisjoint id ∧ Part.biUnion id = S₁}
  let P3 := {P : Subgroup (Equiv.Perm (Fin S₂.card)) // IsPGroup 3 P}
  let e₂ : S₂ ≃ Fin S₂.card := Fintype.equivFinOfCardEq (Fintype.card_coe S₂)
  let c₂ : Equiv.Perm S₂ ≃* Equiv.Perm (Fin S₂.card) :=
    { toEquiv := Equiv.permCongr e₂
      map_mul' := fun a b => by ext x; simp }
  -- Helper: S₂ is invariant under any J' satisfying JProp
  have hS2_inv : ∀ (J : {J : Subgroup (Q : Subgroup (Equiv.Perm (Fin t))) // JProp J}),
      ∀ g ∈ J.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype,
        ∀ x ∈ (S₂ : Set (Fin t)), g x ∈ (S₂ : Set (Fin t)) := by
    intro J g hg x hx
    simp only [Finset.mem_coe] at hx ⊢
    rw [J.2.2.1] at hx ⊢
    have horb : MulAction.orbit (J.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype) (g x) =
        MulAction.orbit (J.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype) x :=
      MulAction.orbit_eq_iff.mpr ⟨⟨g, hg⟩, rfl⟩
    rw [horb]; exact hx
  -- Map each J to (partOf J, projOf J) : Parts × P3
  let partOf : {J : Subgroup (Q : Subgroup (Equiv.Perm (Fin t))) // JProp J} → Parts := fun J =>
    let J' := J.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype
    have hP := orbit_partition_S1 J' S₁ J.2.1
    ⟨S₁.image (orbitFinset J'), fun B hB => (hP.1 B hB).1, hP.2.1, hP.2.2.1⟩
  let projOf : {J : Subgroup (Q : Subgroup (Equiv.Perm (Fin t))) // JProp J} → P3 := fun J =>
    let J' := J.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype
    have hJ' : IsPGroup 3 J' := (Q.isPGroup'.to_subgroup J.1).map _
    let π₂ : J' →* Equiv.Perm (Fin S₂.card) :=
      c₂.toMonoidHom.comp (restrictToInvariant J' (S₂ : Set (Fin t)) (hS2_inv J))
    ⟨π₂.range, isPGroup_range π₂ hJ'⟩
  -- Bound each fiber over (Part, P)
  have hfiber_bd : ∀ (Part : Parts) (P : P3),
      (Nat.card {J : {J : Subgroup (Q : Subgroup (Equiv.Perm (Fin t))) // JProp J} //
        partOf J = Part ∧ projOf J = P} : ℝ) ≤
        2 * (3 : ℝ) ^ (d₁ * (m₁ - d₁) + (m₁ - d₁) * (2 * (S₂.card / 9))) := by
    intro Part P
    let Fib := {J : {J : Subgroup (Q : Subgroup (Equiv.Perm (Fin t))) // JProp J} //
      partOf J = Part ∧ projOf J = P}
    by_cases hne : IsEmpty Fib
    · rw [Nat.card_eq_zero.mpr (Or.inl hne), Nat.cast_zero]; positivity
    · rw [not_isEmpty_iff] at hne
      obtain ⟨⟨J₀, hpart₀, hproj₀⟩⟩ := hne
      -- Show P.1 has all orbits of size ≥ 9, hence is generated by 2 * (S₂.card / 9) elements
      have horbP : ∀ y : Fin S₂.card, 9 ≤ Nat.card (MulAction.orbit P.1 y) := by
        intro y
        let x : S₂ := e₂.symm y
        let J₀' := J₀.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype
        let π₂₀ : J₀' →* Equiv.Perm (Fin S₂.card) :=
          c₂.toMonoidHom.comp (restrictToInvariant J₀' (S₂ : Set (Fin t)) (hS2_inv J₀))
        have hP_eq : P.1 = π₂₀.range := (congrArg Subtype.val hproj₀).symm
        have heq : Nat.card (MulAction.orbit P.1 y) = Nat.card (MulAction.orbit J₀' x.1) := by
          rw [hP_eq]
          let eOrb : MulAction.orbit π₂₀.range y ≃ MulAction.orbit J₀' x.1 :=
            { toFun := fun z => ⟨(e₂.symm z.1).1, by
                obtain ⟨⟨_, g, rfl⟩, hz⟩ := z.2
                refine ⟨g, ?_⟩
                have hz' : e₂ (restrictToInvariant J₀' (S₂ : Set (Fin t)) (hS2_inv J₀) g (e₂.symm y)) = z.1 := hz
                have hpt := congrArg (fun w => (e₂.symm w).1) hz'
                rw [e₂.symm_apply_apply] at hpt
                exact hpt⟩
              invFun := fun z => ⟨e₂ ⟨z.1, by
                obtain ⟨g, hz⟩ := z.2
                have hz' : g.1 x.1 = z.1 := hz
                rw [← hz']; exact hS2_inv J₀ g.1 g.2 x.1 x.2⟩, by
                obtain ⟨g, hz⟩ := z.2
                refine ⟨π₂₀.rangeRestrict g, ?_⟩
                have hz' : g.1 x.1 = z.1 := hz
                change (c₂ (restrictToInvariant J₀' (S₂ : Set (Fin t)) (hS2_inv J₀) g)) y = _
                change e₂ ⟨g.1 (e₂.symm y).1, _⟩ = e₂ ⟨z.1, _⟩
                congr 1; apply Subtype.ext; exact hz'⟩
              left_inv := fun z => by apply Subtype.ext; simp
              right_inv := fun z => by apply Subtype.ext; simp }
          exact Nat.card_congr eOrb
        rw [heq]
        exact (J₀.2.2.1 x.1).mp x.2
      obtain ⟨genP, hgenP⟩ := gen_bound_of_orbits_ge_nine P.1 P.2 horbP
      have hcardFin : Nat.card (Fin S₂.card) = S₂.card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fin]
      -- Fix ordering of blocks of Part and isomorphism of each alternatingGroup B with ZMod 3
      have hPartcard : Part.1.card = m₁ := by
        have h1 : S₁.card = ∑ B ∈ Part.1, B.card := by
          have hbiU : Part.1.biUnion id = S₁ := Part.2.2.2
          calc S₁.card = (Part.1.biUnion id).card := by rw [hbiU]
            _ = ∑ B ∈ Part.1, B.card := Finset.card_biUnion Part.2.2.1
        have h2 : ∑ B ∈ Part.1, B.card = 3 * Part.1.card := by
          calc ∑ B ∈ Part.1, B.card = ∑ _B ∈ Part.1, 3 := Finset.sum_congr rfl (fun B hB => Part.2.1 B hB)
            _ = 3 * Part.1.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        omega
      let ePart : Fin m₁ ≃ Part.1 := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hPartcard])
      let eB : ∀ i : Fin m₁, alternatingGroup (ePart i).1 ≃* Multiplicative (ZMod 3) := fun i =>
        alternatingGroupThreeEquiv (by rw [Fintype.card_coe]; exact Part.2.1 (ePart i).1 (ePart i).2)
      -- For each J ∈ Fib, construct (K(J), φ(J))
      have hBinv : ∀ (J : Fib) (i : Fin m₁) (g : Equiv.Perm (Fin t)),
          g ∈ J.1.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype →
            ∀ x ∈ ((ePart i).1 : Set (Fin t)), g x ∈ ((ePart i).1 : Set (Fin t)) := by
        intro J i g hg x hx
        have hBi : (ePart i).1 ∈ (partOf J.1).1 := J.2.1.symm ▸ (ePart i).2
        obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.mp hBi
        simp only [Finset.mem_coe] at hx ⊢
        rw [← hx₀, mem_orbitFinset] at hx ⊢
        obtain ⟨h, rfl⟩ := hx
        exact ⟨⟨g, hg⟩ * h, rfl⟩
      let αJ : ∀ J : Fib, J.1.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype →*
          Multiplicative (Fin m₁ → ZMod 3) := fun J =>
        let J' := J.1.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype
        have hJ' : IsPGroup 3 J' := (Q.isPGroup'.to_subgroup J.1.1).map _
        { toFun := fun g => Multiplicative.ofAdd (fun i : Fin m₁ =>
            Multiplicative.toAdd (eB i ⟨restrictToInvariant J' ((ePart i).1 : Set (Fin t)) (hBinv J i) g,
              restrictToInvariant_mem_alt J' hJ' (ePart i).1 (hBinv J i) g⟩))
          map_one' := by
            change Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
            congr 1; ext i
            have : (⟨restrictToInvariant J' ((ePart i).1 : Set (Fin t)) (hBinv J i) 1,
                restrictToInvariant_mem_alt J' hJ' (ePart i).1 (hBinv J i) 1⟩ : alternatingGroup (ePart i).1) = 1 := by
              apply Subtype.ext; exact map_one _
            rw [this, map_one]; rfl
          map_mul' := fun g₁ g₂ => by
            rw [← ofAdd_add]; congr 1; ext i
            have : (⟨restrictToInvariant J' ((ePart i).1 : Set (Fin t)) (hBinv J i) (g₁ * g₂),
                restrictToInvariant_mem_alt J' hJ' (ePart i).1 (hBinv J i) (g₁ * g₂)⟩ : alternatingGroup (ePart i).1) =
              ⟨restrictToInvariant J' ((ePart i).1 : Set (Fin t)) (hBinv J i) g₁,
                restrictToInvariant_mem_alt J' hJ' (ePart i).1 (hBinv J i) g₁⟩ *
              ⟨restrictToInvariant J' ((ePart i).1 : Set (Fin t)) (hBinv J i) g₂,
                restrictToInvariant_mem_alt J' hJ' (ePart i).1 (hBinv J i) g₂⟩ := by
              apply Subtype.ext; exact map_mul _ _ _
            rw [this, map_mul, toAdd_mul]; rfl }
      let βJ : ∀ J : Fib, J.1.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype →* P.1 := fun J =>
        let J' := J.1.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype
        let π₂ : J' →* Equiv.Perm (Fin S₂.card) :=
          c₂.toMonoidHom.comp (restrictToInvariant J' (S₂ : Set (Fin t)) (hS2_inv J.1))
        have hP_eq : π₂.range = P.1 := congrArg Subtype.val J.2.2
        (MulEquiv.subgroupCongr hP_eq).toMonoidHom.comp π₂.rangeRestrict
      have hβJ_surj : ∀ J : Fib, Function.Surjective (βJ J) := by
        intro J
        exact (MulEquiv.subgroupCongr (congrArg Subtype.val J.2.2)).surjective.comp (MonoidHom.rangeRestrict_surjective _)
      have hfix_out : ∀ (J : Fib) (g : J.1.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype)
          (x : Fin t), x ∉ S₁ → x ∉ S₂ → g.1 x = x := by
        intro J g x hx1 hx2
        let J' := J.1.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype
        have hJ' : IsPGroup 3 J' := (Q.isPGroup'.to_subgroup J.1.1).map _
        have hpow := card_orbit_is_three_pow hJ' x
        have h1 : Fintype.card (MulAction.orbit J' x) = 1 := by
          rw [← Nat.card_eq_fintype_card]
          rcases three_pow_trichotomy hpow with h | h | ⟨h, _⟩
          · exact h
          · exact absurd ((J.1.2.1 x).mpr h) hx1
          · exact absurd ((J.1.2.2.1 x).mpr h) hx2
        have : Subsingleton (MulAction.orbit J' x) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact congrArg Subtype.val
          (Subsingleton.elim (⟨g.1 x, ⟨g, rfl⟩⟩ : MulAction.orbit J' x) ⟨x, MulAction.mem_orbit_self x⟩)
      have hβ_apply : ∀ (J : Fib) (g : J.1.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype)
          (x : Fin t) (hx : x ∈ S₂),
          (βJ J g).1 (e₂ ⟨x, hx⟩) = e₂ ⟨g.1 x, hS2_inv J.1 g.1 g.2 x hx⟩ := by
        intro J g x hx
        change e₂ ⟨g.1 (e₂.symm (e₂ ⟨x, hx⟩)).1, _⟩ = _
        congr 1; apply Subtype.ext; simp
      -- Elements in two fibers with the same (αJ, βJ) are identical permutations
      have hperm_eq_of_proj : ∀ (J₁ J₂ : Fib)
          (g₁ : J₁.1.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype)
          (g₂ : J₂.1.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype),
          αJ J₁ g₁ = αJ J₂ g₂ → βJ J₁ g₁ = βJ J₂ g₂ → g₁.1 = g₂.1 := by
        intro J₁ J₂ g₁ g₂ hα hβ
        apply Equiv.Perm.ext; intro x
        by_cases hx2 : x ∈ S₂
        · have hβval : (βJ J₁ g₁).1 = (βJ J₂ g₂).1 := congrArg Subtype.val hβ
          have happ := congrArg (fun p : Equiv.Perm (Fin S₂.card) => p (e₂ ⟨x, hx2⟩)) hβval
          rw [hβ_apply, hβ_apply] at happ
          exact congrArg Subtype.val (e₂.injective happ)
        · by_cases hx1 : x ∈ S₁
          · have hbiU : Part.1.biUnion id = S₁ := Part.2.2.2
            rw [← hbiU, Finset.mem_biUnion] at hx1
            obtain ⟨B, hBPart, hxB⟩ := hx1
            let i := ePart.symm ⟨B, hBPart⟩
            have hBi : (ePart i).1 = B := congrArg Subtype.val (ePart.apply_symm_apply ⟨B, hBPart⟩)
            have hxBi : x ∈ (ePart i).1 := hBi ▸ hxB
            have hαi := congrFun (congrArg Multiplicative.toAdd hα) i
            simp only [αJ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at hαi
            have heB_eq := (eB i).injective (Multiplicative.toAdd.injective hαi)
            have happ := congrArg (fun p : alternatingGroup (ePart i).1 => (p.1 ⟨x, hxBi⟩).1) heB_eq
            simpa [restrictToInvariant] using happ
          · rw [hfix_out J₁ g₁ x hx1 hx2, hfix_out J₂ g₂ x hx1 hx2]
      -- Kernel submodule KJ ≤ (Fin m₁ → ZMod 3) has finrank d₁
      let SubD := {K : Submodule (ZMod 3) (Fin m₁ → ZMod 3) // Module.finrank (ZMod 3) K = d₁}
      let KJ_sub : Fib → SubD := fun J =>
        let kerJ := (βJ J).ker
        let ι : kerJ → (Fin m₁ → ZMod 3) := fun k => Multiplicative.toAdd (αJ J k.1)
        have hι_add : ∀ a b : kerJ, ι (a * b) = ι a + ι b := fun a b => by
          simp [ι, map_mul]
        have hι_one : ι 1 = 0 := by simp [ι]
        have hι_inj : Function.Injective ι := by
          intro a b hab
          have hαeq : αJ J a.1 = αJ J b.1 := by
            simpa [ι] using congrArg Multiplicative.ofAdd hab
          have hβeq : βJ J a.1 = βJ J b.1 := by
            rw [MonoidHom.mem_ker.mp a.2, MonoidHom.mem_ker.mp b.2]
          apply Subtype.ext; apply Subtype.ext
          exact hperm_eq_of_proj J J a.1 b.1 hαeq hβeq
        let K : Submodule (ZMod 3) (Fin m₁ → ZMod 3) :=
          { carrier := Set.range ι
            zero_mem' := ⟨1, hι_one⟩
            add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, hι_add a b⟩
            smul_mem' := by
              rintro c _ ⟨a, rfl⟩
              refine ⟨a ^ c.val, ?_⟩
              have hpow : ∀ n : ℕ, ι (a ^ n) = (n : ZMod 3) • ι a := by
                intro n; induction n with
                | zero => simp [hι_one]
                | succ n ih => rw [pow_succ, hι_add, ih, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
              rw [hpow c.val, ZMod.natCast_zmod_val] }
        have hker_card : Nat.card kerJ = 3 ^ d₁ := by
          rw [← J.1.2.2.2]
          apply Nat.card_congr
          exact
            { toFun := fun k => ⟨k.1, fun x hx => by
                have h1 : (βJ J k.1).1 = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp k.2)
                have happ := congrArg (fun p : Equiv.Perm (Fin S₂.card) => p (e₂ ⟨x, hx⟩)) h1
                rw [hβ_apply] at happ
                exact congrArg Subtype.val (e₂.injective happ)⟩
              invFun := fun k => ⟨k.1, by
                rw [MonoidHom.mem_ker]
                apply Subtype.ext; apply Equiv.Perm.ext; intro y
                let x := e₂.symm y
                change (c₂ (restrictToInvariant _ (S₂ : Set (Fin t)) (hS2_inv J.1) k.1)) y = y
                simp only [c₂, restrictToInvariant]
                have hfix : k.1.1 x.1 = x.1 := k.2 x.1 x.2
                have : (⟨k.1.1 x.1, hS2_inv J.1 k.1.1 k.1.2 x.1 x.2⟩ : S₂) = x := Subtype.ext hfix
                change e₂ ⟨k.1.1 x.1, _⟩ = y
                rw [this]; exact e₂.apply_symm_apply y⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have hKcard : Nat.card K = 3 ^ d₁ := by
          rw [← hker_card]
          exact (Nat.card_congr (Equiv.ofInjective ι hι_inj)).symm
        have hKrank : Module.finrank (ZMod 3) K = d₁ := by
          have hpow : Nat.card K = 3 ^ Module.finrank (ZMod 3) K := by
            rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 3) (V := K), ZMod.card 3]
          rw [hpow] at hKcard
          exact Nat.pow_right_injective (by decide : 2 ≤ 3) hKcard
        ⟨K, hKrank⟩
      -- Homomorphism φJ : P.1 →* Multiplicative ((Fin m₁ → ZMod 3) ⧸ (KJ_sub J).1)
      let φJ : ∀ J : Fib, P.1 →* Multiplicative ((Fin m₁ → ZMod 3) ⧸ (KJ_sub J).1) := fun J =>
        let liftP : P.1 → J.1.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype :=
          fun p => (hβJ_surj J p).choose
        { toFun := fun p =>
            Multiplicative.ofAdd (Submodule.Quotient.mk (p := (KJ_sub J).1) (Multiplicative.toAdd (αJ J (liftP p))))
          map_one' := by
            change Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
            congr 1
            rw [Submodule.Quotient.mk_eq_zero]
            exact ⟨⟨liftP 1, (hβJ_surj J 1).choose_spec⟩, rfl⟩
          map_mul' := fun p₁ p₂ => by
            rw [← ofAdd_add]
            congr 1
            rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
            have hdiff_ker : liftP (p₁ * p₂) * (liftP p₁ * liftP p₂)⁻¹ ∈ (βJ J).ker := by
              rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul,
                  (hβJ_surj J (p₁ * p₂)).choose_spec, (hβJ_surj J p₁).choose_spec,
                  (hβJ_surj J p₂).choose_spec, mul_inv_cancel]
            refine ⟨⟨liftP (p₁ * p₂) * (liftP p₁ * liftP p₂)⁻¹, hdiff_ker⟩, ?_⟩
            change Multiplicative.toAdd (αJ J (liftP (p₁ * p₂) * (liftP p₁ * liftP p₂)⁻¹)) =
              Multiplicative.toAdd (αJ J (liftP (p₁ * p₂))) -
              (Multiplicative.toAdd (αJ J (liftP p₁)) + Multiplicative.toAdd (αJ J (liftP p₂)))
            rw [MonoidHom.map_mul, MonoidHom.map_inv, MonoidHom.map_mul,
                toAdd_mul, toAdd_inv, toAdd_mul, sub_eq_add_neg] }
      -- Encode Fib into Σ (K : SubD), (P.1 →* Multiplicative ((Fin m₁ → ZMod 3) ⧸ K.1))
      let enc : Fib → Σ (K : SubD), (P.1 →* Multiplicative ((Fin m₁ → ZMod 3) ⧸ K.1)) :=
        fun J => ⟨KJ_sub J, φJ J⟩
      have henc_inj : Function.Injective enc := by
        intro J₁ J₂ heq
        have hKeq : KJ_sub J₁ = KJ_sub J₂ := congrArg Sigma.fst heq
        have hφ_eq : ∀ p : P.1,
            ∀ (g₁ : J₁.1.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype)
              (g₂ : J₂.1.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype),
              βJ J₁ g₁ = p → βJ J₂ g₂ = p →
              Multiplicative.toAdd (αJ J₁ g₁) - Multiplicative.toAdd (αJ J₂ g₂) ∈ (KJ_sub J₂).1 := by
          intro p g₁ g₂ hg₁ hg₂
          -- Express both in terms of liftP and compare via hφ
          have h1 : Submodule.Quotient.mk (p := (KJ_sub J₁).1) (Multiplicative.toAdd (αJ J₁ g₁)) =
              Multiplicative.toAdd (φJ J₁ p) := by
            change Submodule.Quotient.mk (p := (KJ_sub J₁).1) (Multiplicative.toAdd (αJ J₁ g₁)) =
              Submodule.Quotient.mk (p := (KJ_sub J₁).1) (Multiplicative.toAdd (αJ J₁ (hβJ_surj J₁ p).choose))
            rw [Submodule.Quotient.eq]
            have hker : g₁ * (hβJ_surj J₁ p).choose⁻¹ ∈ (βJ J₁).ker := by
              rw [MonoidHom.mem_ker, map_mul, map_inv, hg₁, (hβJ_surj J₁ p).choose_spec, mul_inv_cancel]
            refine ⟨⟨g₁ * (hβJ_surj J₁ p).choose⁻¹, hker⟩, ?_⟩
            change Multiplicative.toAdd (αJ J₁ (g₁ * (hβJ_surj J₁ p).choose⁻¹)) = _
            rw [map_mul, map_inv, toAdd_mul, toAdd_inv, sub_eq_add_neg]
          have h2 : Submodule.Quotient.mk (p := (KJ_sub J₂).1) (Multiplicative.toAdd (αJ J₂ g₂)) =
              Multiplicative.toAdd (φJ J₂ p) := by
            change Submodule.Quotient.mk (p := (KJ_sub J₂).1) (Multiplicative.toAdd (αJ J₂ g₂)) =
              Submodule.Quotient.mk (p := (KJ_sub J₂).1) (Multiplicative.toAdd (αJ J₂ (hβJ_surj J₂ p).choose))
            rw [Submodule.Quotient.eq]
            have hker : g₂ * (hβJ_surj J₂ p).choose⁻¹ ∈ (βJ J₂).ker := by
              rw [MonoidHom.mem_ker, map_mul, map_inv, hg₂, (hβJ_surj J₂ p).choose_spec, mul_inv_cancel]
            refine ⟨⟨g₂ * (hβJ_surj J₂ p).choose⁻¹, hker⟩, ?_⟩
            change Multiplicative.toAdd (αJ J₂ (g₂ * (hβJ_surj J₂ p).choose⁻¹)) = _
            rw [map_mul, map_inv, toAdd_mul, toAdd_inv, sub_eq_add_neg]
          have hquot_eq : Submodule.Quotient.mk (p := (KJ_sub J₂).1) (Multiplicative.toAdd (αJ J₁ g₁)) =
              Submodule.Quotient.mk (p := (KJ_sub J₂).1) (Multiplicative.toAdd (αJ J₂ g₂)) := by
            have haux : ∀ (K₁ K₂ : SubD) (hK : K₁ = K₂)
                (f₁ : P.1 →* Multiplicative ((Fin m₁ → ZMod 3) ⧸ K₁.1))
                (f₂ : P.1 →* Multiplicative ((Fin m₁ → ZMod 3) ⧸ K₂.1)),
                HEq f₁ f₂ →
                ∀ (x y : Fin m₁ → ZMod 3),
                  Submodule.Quotient.mk (p := K₁.1) x = Multiplicative.toAdd (f₁ p) →
                  Submodule.Quotient.mk (p := K₂.1) y = Multiplicative.toAdd (f₂ p) →
                  Submodule.Quotient.mk (p := K₂.1) x = Submodule.Quotient.mk (p := K₂.1) y := by
              rintro K₁ _ rfl f₁ f₂ hf x y hx hy
              rw [eq_of_heq hf] at hx
              exact hx.trans hy.symm
            exact haux (KJ_sub J₁) (KJ_sub J₂) hKeq (φJ J₁) (φJ J₂) (Sigma.ext_iff.mp heq).2 _ _ h1 h2
          exact (Submodule.Quotient.eq (KJ_sub J₂).1).mp hquot_eq
        -- Show J₁.1.1 = J₂.1.1 by showing their maps in Perm (Fin t) coincide
        have hsub : ∀ (A B : Fib),
            (∀ p gA gB, βJ A gA = p → βJ B gB = p →
              Multiplicative.toAdd (αJ A gA) - Multiplicative.toAdd (αJ B gB) ∈ (KJ_sub B).1) →
            A.1.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype ≤
              B.1.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype := by
          intro A B hdiff g hgA
          let gA : A.1.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype := ⟨g, hgA⟩
          let p := βJ A gA
          obtain ⟨gB, hgB⟩ := hβJ_surj B p
          have hmemK := hdiff p gA gB rfl hgB
          obtain ⟨k, hk⟩ := hmemK
          let gB' := k.1 * gB
          have hαeq : αJ A gA = αJ B gB' := by
            apply Multiplicative.toAdd.injective
            change Multiplicative.toAdd (αJ A gA) = Multiplicative.toAdd (αJ B (k.1 * gB))
            rw [map_mul, toAdd_mul]
            have hk' : Multiplicative.toAdd (αJ B k.1) =
                Multiplicative.toAdd (αJ A gA) - Multiplicative.toAdd (αJ B gB) := hk
            rw [hk', sub_add_cancel]
          have hβeq : βJ A gA = βJ B gB' := by
            change p = βJ B (k.1 * gB)
            rw [map_mul, MonoidHom.mem_ker.mp k.2, one_mul, hgB]
          have hperm := hperm_eq_of_proj A B gA gB' hαeq hβeq
          change g = gB'.1 at hperm
          rw [hperm]
          exact gB'.2
        have hle12 := hsub J₁ J₂ hφ_eq
        have hle21 : J₂.1.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype ≤
            J₁.1.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype := by
          apply hsub J₂ J₁
          intro p g₂ g₁ hg₂ hg₁
          have h := hφ_eq p g₁ g₂ hg₁ hg₂
          have hK12 : (KJ_sub J₁).1 = (KJ_sub J₂).1 := congrArg Subtype.val hKeq
          rw [hK12]
          have : Multiplicative.toAdd (αJ J₂ g₂) - Multiplicative.toAdd (αJ J₁ g₁) =
              -(Multiplicative.toAdd (αJ J₁ g₁) - Multiplicative.toAdd (αJ J₂ g₂)) := by abel
          rw [this]
          exact (KJ_sub J₂).1.neg_mem h
        have hmap_eq : J₁.1.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype =
            J₂.1.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype := le_antisymm hle12 hle21
        apply Subtype.ext; apply Subtype.ext
        ext q
        have hiff : q.1 ∈ J₁.1.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype ↔
            q.1 ∈ J₂.1.1.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype := by rw [hmap_eq]
        simp only [Subgroup.mem_map, Subgroup.coe_subtype, Subtype.val_injective.eq_iff, exists_eq_right] at hiff
        exact hiff
      -- Bound Nat.card Fib using enc
      have hcard_hom : ∀ K : SubD,
          Nat.card (P.1 →* Multiplicative ((Fin m₁ → ZMod 3) ⧸ K.1)) ≤
            3 ^ ((m₁ - d₁) * (2 * (S₂.card / 9))) := by
        intro K
        have hgen := card_hom_le_of_gen (H := Multiplicative ((Fin m₁ → ZMod 3) ⧸ K.1)) genP hgenP
        rw [hcardFin] at hgen
        have hcardQ : Nat.card (Multiplicative ((Fin m₁ → ZMod 3) ⧸ K.1)) = 3 ^ (m₁ - d₁) := by
          rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card,
              Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card 3]
          congr 1
          have h1 := Submodule.finrank_quotient_add_finrank K.1
          have h2 : Module.finrank (ZMod 3) (Fin m₁ → ZMod 3) = m₁ := by simp
          rw [K.2, h2] at h1
          omega
        rw [hcardQ, ← pow_mul] at hgen
        exact hgen
      have hFib_nat : Nat.card Fib ≤ Nat.card SubD * 3 ^ ((m₁ - d₁) * (2 * (S₂.card / 9))) := by
        have : ∀ K : SubD, Finite (P.1 →* Multiplicative ((Fin m₁ → ZMod 3) ⧸ K.1)) := fun K =>
          Finite.of_injective (fun φ => (φ : P.1 → _)) DFunLike.coe_injective
        have : ∀ K : SubD, Fintype (P.1 →* Multiplicative ((Fin m₁ → ZMod 3) ⧸ K.1)) := fun K =>
          Fintype.ofFinite _
        have hle := Nat.card_le_card_of_injective enc henc_inj
        rw [Nat.card_eq_fintype_card (α := Σ K : SubD, _), Fintype.card_sigma] at hle
        calc Nat.card Fib
            ≤ ∑ K : SubD, Fintype.card (P.1 →* Multiplicative ((Fin m₁ → ZMod 3) ⧸ K.1)) := hle
          _ ≤ ∑ _K : SubD, 3 ^ ((m₁ - d₁) * (2 * (S₂.card / 9))) := by
              apply Finset.sum_le_sum
              intro K _
              rw [← Nat.card_eq_fintype_card]
              exact hcard_hom K
          _ = Nat.card SubD * 3 ^ ((m₁ - d₁) * (2 * (S₂.card / 9))) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
      have hSubD_bd := card_submodules_finrank_bound m₁ d₁ hd1_le
      calc (Nat.card Fib : ℝ)
          ≤ (Nat.card SubD : ℝ) * (3 : ℝ) ^ ((m₁ - d₁) * (2 * (S₂.card / 9))) := by
            exact_mod_cast hFib_nat
        _ ≤ (2 * (3 : ℝ) ^ (d₁ * (m₁ - d₁))) * (3 : ℝ) ^ ((m₁ - d₁) * (2 * (S₂.card / 9))) :=
            mul_le_mul_of_nonneg_right hSubD_bd (by positivity)
        _ = 2 * (3 : ℝ) ^ (d₁ * (m₁ - d₁) + (m₁ - d₁) * (2 * (S₂.card / 9))) := by
            rw [mul_assoc, ← pow_add]
  -- Sum fibers over Parts × P3
  let JType := {J : Subgroup (Q : Subgroup (Equiv.Perm (Fin t))) // JProp J}
  let eSum : JType ≃ Σ p : Parts × P3, {J : JType // partOf J = p.1 ∧ projOf J = p.2} :=
    { toFun := fun J => ⟨(partOf J, projOf J), ⟨J, rfl, rfl⟩⟩
      invFun := fun x => x.2.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨Part, P⟩, ⟨J, h1, h2⟩⟩
        have hp : (partOf J, projOf J) = (Part, P) := Prod.ext h1 h2
        have haux : ∀ (p₁ p₂ : Parts × P3) (hp : p₁ = p₂)
            (x₁ : {J : JType // partOf J = p₁.1 ∧ projOf J = p₁.2})
            (x₂ : {J : JType // partOf J = p₂.1 ∧ projOf J = p₂.2}),
            x₁.1 = x₂.1 → (⟨p₁, x₁⟩ : Σ p : Parts × P3, {J : JType // partOf J = p.1 ∧ projOf J = p.2}) = ⟨p₂, x₂⟩ := by
          rintro p₁ _ rfl x₁ x₂ hx
          congr 1; exact Subtype.ext hx
        exact haux _ _ hp _ _ rfl }
  have htotal : (Nat.card JType : ℝ) =
      ∑ p : Parts × P3, (Nat.card {J : JType // partOf J = p.1 ∧ projOf J = p.2} : ℝ) := by
    rw [Nat.card_congr eSum, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [Nat.card_eq_fintype_card]
  have hparts_le : (Nat.card Parts : ℝ) ≤ (Nat.factorial t : ℝ) := by
    exact_mod_cast card_partitions_into_threes_le_factorial t S₁ m₁ hm1
  calc (Nat.card JType : ℝ)
      = ∑ p : Parts × P3, (Nat.card {J : JType // partOf J = p.1 ∧ projOf J = p.2} : ℝ) := htotal
    _ ≤ ∑ _p : Parts × P3, (2 * (3 : ℝ) ^ (d₁ * (m₁ - d₁) + (m₁ - d₁) * (2 * (S₂.card / 9)))) :=
        Finset.sum_le_sum (fun p _ => hfiber_bd p.1 p.2)
    _ = ((Fintype.card (Parts × P3) : ℕ) : ℝ) *
          (2 * (3 : ℝ) ^ (d₁ * (m₁ - d₁) + (m₁ - d₁) * (2 * (S₂.card / 9)))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (Nat.card Parts : ℝ) * (Nat.card P3 : ℝ) *
          (2 * (3 : ℝ) ^ (d₁ * (m₁ - d₁) + (m₁ - d₁) * (2 * (S₂.card / 9)))) := by
        rw [Fintype.card_prod, Nat.cast_mul, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    _ = (Nat.card Parts : ℝ) *
          (2 * (3 : ℝ) ^ (d₁ * (m₁ - d₁) + (m₁ - d₁) * (2 * (S₂.card / 9)))) * (Nat.card P3 : ℝ) := by
        ring
    _ ≤ (Nat.factorial t : ℝ) *
          (2 * (3 : ℝ) ^ (d₁ * (m₁ - d₁) + (m₁ - d₁) * (2 * (S₂.card / 9)))) * (Nat.card P3 : ℝ) := by
        gcongr

end OMA_H1_Proof

theorem OMA.solution : OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro t Q S₁ S₂ d₁ hdisj JProp hne
  obtain ⟨J₀, hJ₀⟩ := hne
  let J₀' : Subgroup (Equiv.Perm (Fin t)) := J₀.map (Q : Subgroup (Equiv.Perm (Fin t))).subtype
  have hJ₀' : IsPGroup 3 J₀' := (Q.isPGroup'.to_subgroup J₀).map _
  have h3S1 : 3 ∣ S₁.card := by
    have hpart := OMA_H1_Proof.orbit_partition_S1 J₀' S₁ hJ₀.1
    exact ⟨_, hpart.2.2.2⟩
  have h3S2 : 3 ∣ S₂.card :=
    dvd_trans (by decide : 3 ∣ 9) (OMA_H1_Proof.nine_dvd_card_S2 J₀' hJ₀' S₂ hJ₀.2.1)
  have hd1_le : d₁ ≤ S₁.card / 3 :=
    (OMA_H1_Proof.d1_le_and_central_z Q S₁ S₂ d₁ J₀ hJ₀.1 hJ₀.2.1 hJ₀.2.2).1
  refine ⟨h3S1, h3S2, hd1_le, ?_, ?_⟩
  · exact OMA_H1_Proof.card_JProp_bound Q S₁ S₂ d₁ h3S1 hd1_le
  · intro J hJ
    refine ⟨?_, ?_, ?_⟩
    · exact OMA_H1_Proof.exists_gen_J Q S₂ d₁ J hJ.2.1 hJ.2.2
    · exact (OMA_H1_Proof.d1_le_and_central_z Q S₁ S₂ d₁ J hJ.1 hJ.2.1 hJ.2.2).2
    · exact OMA_H1_Proof.exists_element_moving_many Q S₁ S₂ hdisj J hJ.1 hJ.2.1
