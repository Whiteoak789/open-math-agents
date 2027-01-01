import OMAStatements.S_mo_376510_c2
import Mathlib

namespace W3eInvol

theorem comm_of_sq {G : Type} [Group G] {x y : G} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
    (hxy : (x * y) ^ 2 = 1) : x * y = y * x := by
  have ix : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by rw [← sq, hx])
  have iy : y⁻¹ = y := inv_eq_of_mul_eq_one_right (by rw [← sq, hy])
  have ixy : (x * y)⁻¹ = x * y := inv_eq_of_mul_eq_one_right (by rw [← sq, hxy])
  rw [← ixy, mul_inv_rev, ix, iy]

theorem top_of_big {G : Type} [Group G] [Finite G] (H : Subgroup G)
    (h : Nat.card G < 2 * Nat.card H) : H = ⊤ := by
  obtain ⟨k, hk⟩ := Subgroup.card_subgroup_dvd_card H
  have hpos : 0 < Nat.card G := Nat.card_pos
  apply Subgroup.eq_top_of_card_eq
  rcases k with _ | _ | k
  · omega
  · omega
  · rw [hk] at h
    nlinarith

theorem all_sq {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (h : 3 * Nat.card G < 4 * Nat.card {x : G // x ^ 2 = 1}) : ∀ x : G, x ^ 2 = 1 := by
  classical
  set X : Finset G := Finset.univ.filter (fun x : G => x ^ 2 = 1) with hXdef
  have hX : Nat.card {x : G // x ^ 2 = 1} = X.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hG : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
  rw [hX, hG] at h
  -- every involution is central
  have central : ∀ x ∈ X, ∀ g : G, x * g = g * x := by
    intro x hxX
    have hx : x ^ 2 = 1 := (Finset.mem_filter.mp hxX).2
    set T := X.image (fun z => x⁻¹ * z)
    have hT : T.card = X.card := Finset.card_image_of_injective _ (mul_right_injective x⁻¹)
    have hU : (X ∪ T).card ≤ Fintype.card G := Finset.card_le_univ _
    have hUI := Finset.card_union_add_card_inter X T
    have hsub : ((X ∩ T : Finset G) : Set G) ⊆ (Subgroup.centralizer {x} : Set G) := by
      intro y hy
      rw [Finset.coe_inter, Set.mem_inter_iff] at hy
      obtain ⟨hyX, hyT⟩ := hy
      have hy2 : y ^ 2 = 1 := (Finset.mem_filter.mp hyX).2
      obtain ⟨z, hzX, rfl⟩ := Finset.mem_image.mp hyT
      have hxy : (x * (x⁻¹ * z)) ^ 2 = 1 := by
        rw [mul_inv_cancel_left]; exact (Finset.mem_filter.mp hzX).2
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
      exact (comm_of_sq hx hy2 hxy).symm
    have hcard : (X ∩ T).card ≤ Nat.card (Subgroup.centralizer {x}) := by
      rw [← SetLike.coe_sort_coe, Nat.card_eq_card_toFinset]
      apply Finset.card_le_card
      intro y hy
      rw [Set.mem_toFinset]
      exact hsub hy
    have htop := top_of_big (Subgroup.centralizer {x}) (by rw [hG]; omega)
    intro g
    have hg : g ∈ Subgroup.centralizer {x} := by rw [htop]; exact Subgroup.mem_top g
    rw [Subgroup.mem_centralizer_singleton_iff] at hg
    exact hg.symm
  let K : Subgroup G :=
    { carrier := {x | x ^ 2 = 1}
      mul_mem' := by
        intro a b ha hb
        have ha' : a ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
        show (a * b) ^ 2 = 1
        rw [sq, mul_assoc, ← mul_assoc b a b, ← central a ha' b, mul_assoc, ← mul_assoc,
          ← sq, ← sq, ha, hb, one_mul]
      one_mem' := by show (1 : G) ^ 2 = 1; exact one_pow 2
      inv_mem' := by
        intro a ha
        show a⁻¹ ^ 2 = 1
        rw [inv_pow]; rw [show a ^ 2 = 1 from ha, inv_one] }
  have hK : Nat.card K = X.card := by
    rw [← hX]; rfl
  have htop := top_of_big K (by rw [hK, hG]; omega)
  intro x
  have : x ∈ K := by rw [htop]; exact Subgroup.mem_top x
  exact this

end W3eInvol

open OMA.S_mo_376510_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_376510_c2.main := by
  classical
  have part1 : ∀ (G : Type) [Group G] [Finite G],
      3 * Nat.card G < 4 * Nat.card {x : G // x ^ 2 = 1} → ∀ x : G, x ^ 2 = 1 := by
    intro G _ _ h
    have := Fintype.ofFinite G
    exact W3eInvol.all_sq h
  refine ⟨part1, ?_, ?_⟩
  · rintro r ⟨G, _, _, rfl⟩
    by_cases hle : (Nat.card {x : G // x ^ 2 = 1} : ℚ) / (Nat.card G : ℚ) ≤ 3 / 4
    · exact Or.inl hle
    · right
      have hpos : (0 : ℚ) < Nat.card G := by exact_mod_cast Nat.card_pos
      have hlt : 3 * Nat.card G < 4 * Nat.card {x : G // x ^ 2 = 1} := by
        rw [not_le, lt_div_iff₀ hpos] at hle
        exact_mod_cast (by linarith : (3 : ℚ) * Nat.card G < 4 * Nat.card {x : G // x ^ 2 = 1})
      have hall := part1 G hlt
      have heq : Nat.card {x : G // x ^ 2 = 1} = Nat.card G :=
        Nat.card_congr ⟨Subtype.val, fun x => ⟨x, hall x⟩, fun _ => rfl, fun _ => rfl⟩
      rw [heq, div_self hpos.ne']
  · refine ⟨DihedralGroup 4, inferInstance, inferInstance, ?_⟩
    have h1 : Nat.card {x : DihedralGroup 4 // x ^ 2 = 1} = 6 := by
      rw [Nat.card_eq_fintype_card]; decide
    have h2 : Nat.card (DihedralGroup 4) = 8 := by
      rw [DihedralGroup.nat_card]
    rw [h1, h2]; norm_num
