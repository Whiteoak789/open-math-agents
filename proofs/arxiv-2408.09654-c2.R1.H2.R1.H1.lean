import OMAReductions.R_arxiv_2408_09654_c2_R1_H2_R1

-- Step arxiv-2408.09654-c2.R1.H2.R1.H1
-- Credit: @Cube-Oakley

/-! Microlocal multiplicity of loopless matroids on at most three elements.
The invariant of Yiyu Wang (https://arxiv.org/abs/2408.09654) is transported to a
computable model given by a ground set and a rank function, and all rank functions
of loopless matroids on at most three elements are checked. -/

namespace CubeMicrolocalSmall

open Finset Polynomial OMA.S_arxiv_2408_09654_c2
open scoped Matroid

section model
variable {α : Type} [DecidableEq α]

def fl (G : Finset α) (r : Finset α → ℕ) : Finset (Finset α) :=
  G.powerset.filter fun F => ∀ e ∈ G, e ∉ F → r (insert e F) ≠ r F

def con (r : Finset α → ℕ) (F : Finset α) : Finset α → ℕ := fun S => r (S ∪ F) - r F

def klc : ℕ → Finset α → (Finset α → ℕ) → ℕ → ℤ
  | 0, _, _, k => if k = 0 then 1 else 0
  | f + 1, G, r, k =>
    if r G = 0 then (if k = 0 then 1 else 0) else
    if k < (r G + 1) / 2 then
      ∑ F ∈ (fl G r).filter Finset.Nonempty, ∑ S ∈ F.powerset,
        if r F - r S ≤ r G - k then
          (-1 : ℤ) ^ S.card * klc f (G \ F) (con r F) (r G - k - (r F - r S))
        else 0
    else 0

def kl1 (G : Finset α) (r : Finset α → ℕ) : ℤ :=
  ∑ k ∈ range (r G + 1), klc (r G) G r k

def ch2 (F : Finset α) (r : Finset α → ℕ) : ℤ :=
  ∑ S ∈ F.powerset, (-1 : ℤ) ^ S.card * 2 ^ r S

def mm (G : Finset α) (r : Finset α → ℕ) : ℤ :=
  (-1 : ℤ) ^ r G * ∑ F ∈ fl G r, ch2 F r * kl1 (G \ F) (con r F)

def tab (G : Finset α) (d : ℕ) (P : Finset (Finset α)) (S : Finset α) : ℕ :=
  if S = G then d else if S.card ≤ 1 then S.card else if S ∈ P then 2 else 1

def Valid (G : Finset α) (r : Finset α → ℕ) : Prop :=
  (∀ S ∈ G.powerset, r S ≤ S.card) ∧ (∀ e ∈ G, r {e} = 1) ∧
  (∀ S ∈ G.powerset, ∀ T ∈ G.powerset, S ⊆ T → r S ≤ r T) ∧
  (∀ S ∈ G.powerset, ∀ T ∈ G.powerset, r (S ∩ T) + r (S ∪ T) ≤ r S + r T)

def Goal (G : Finset α) (r : Finset α → ℕ) : Prop :=
  0 ≤ mm G r ∧ ((∀ e ∈ G, ∀ f ∈ G, e ≠ f → r {e, f} = 2) →
    (mm G r = 0 ↔ ∃ e ∈ G, r (G.erase e) < r G))

instance (G : Finset α) (r : Finset α → ℕ) : Decidable (Valid G r) := by
  unfold Valid; infer_instance
instance (G : Finset α) (r : Finset α → ℕ) : Decidable (Goal G r) := by
  unfold Goal; infer_instance

def Check (α : Type) [DecidableEq α] [Fintype α] : Prop :=
  ∀ G : Finset α, ∀ d ∈ range 4, ∀ P ∈ (G.powersetCard 2).powerset,
    Valid G (tab G d P) → Goal G (tab G d P)

instance [Fintype α] : Decidable (Check α) := by unfold Check; infer_instance

lemma fl_sub {G F : Finset α} {r : Finset α → ℕ} (hF : F ∈ fl G r) : F ⊆ G :=
  mem_powerset.1 (mem_filter.1 hF).1

end model

section bridge
variable {α : Type} [DecidableEq α] [Fintype α]

structure Rep (M : Matroid α) (G : Finset α) (r : Finset α → ℕ) : Prop where
  gr : M.E = G
  rk : ∀ S ⊆ G, M.eRk S = r S

lemma eRk_contract {M : Matroid α} {C X : Set α} (hC : C ⊆ M.E) (hX : X ⊆ M.E \ C) :
    (M ／ C).eRk X + M.eRk C = M.eRk (X ∪ C) := by
  obtain ⟨I, hI⟩ := M.exists_isBasis C hC
  obtain ⟨K, hK, hKI⟩ := hI.exists_isBasis_inter_eq_of_superset
    (Set.subset_union_right (s := X)) (Set.union_subset (hX.trans Set.sdiff_subset) hC)
  have hIK : I ⊆ K := hKI ▸ Set.inter_subset_left
  have h := hK.contract_isBasis hI (hK.indep.subset (Set.union_subset Set.sdiff_subset hIK))
  have hd : Disjoint X C := Set.disjoint_left.2 fun x hx hx' => (hX hx).2 hx'
  rw [Set.union_sdiff_cancel_right hd.inter_eq.le] at h
  rw [← h.encard_eq_eRk, ← hI.encard_eq_eRk, ← hK.encard_eq_eRk, ← hKI, Set.encard_sdiff_add_encard_inter]

variable {M : Matroid α} {G : Finset α} {r : Finset α → ℕ}

lemma Rep.ground_eq (h : Rep M G r) : ground M = G := by
  ext x; simp [ground, h.gr]

lemma Rep.rk' (h : Rep M G r) {S : Finset α} (hS : S ⊆ G) : (M.eRk S).toNat = r S := by
  rw [h.rk S hS]; rfl

lemma Rep.rank_eq (h : Rep M G r) : rank M = r G := by
  rw [rank, ← Matroid.eRk_ground, h.gr, h.rk' subset_rfl]

lemma mem_closure_iff_eRk {X : Set α} {e : α} (he : e ∈ M.E) :
    e ∈ M.closure X ↔ M.eRk (insert e X) = M.eRk X := by
  constructor
  · intro hc
    rw [← Matroid.eRk_closure_eq, Matroid.closure_insert_eq_of_mem_closure hc, Matroid.eRk_closure_eq]
  · intro hc
    by_contra hn
    rw [Matroid.eRk_insert_eq_add_one ⟨he, hn⟩] at hc
    have hfin : M.eRk X ≠ ⊤ := (M.isRkFinite_of_finite X.toFinite).eRk_lt_top.ne
    exact (ENat.lt_add_one_iff hfin |>.2 le_rfl).ne hc.symm

lemma Rep.fl_eq (h : Rep M G r) : flats M = fl G r := by
  ext F
  simp only [flats, fl, mem_filter, mem_powerset, h.ground_eq]
  refine and_congr_right fun hF => ?_
  have hFE : (F : Set α) ⊆ M.E := h.gr ▸ coe_subset.2 hF
  have key : ∀ e ∈ G, (e ∈ M.closure F ↔ r (insert e F) = r F) := by
    intro e he
    rw [mem_closure_iff_eRk (h.gr ▸ he), ← coe_insert, h.rk _ (insert_subset he hF), h.rk _ hF,
      Nat.cast_inj]
  rw [Matroid.isFlat_iff_closure_eq]
  constructor
  · intro hc e he hn heq
    exact hn (by simpa [hc] using (key e he).2 heq)
  · intro H
    refine Set.Subset.antisymm (fun e he => ?_) (M.subset_closure _ hFE)
    have heG : e ∈ G := by simpa [h.gr] using M.closure_subset_ground _ he
    by_contra hn
    exact H e heG hn ((key e heG).1 he)

lemma Rep.res (h : Rep M G r) {F : Finset α} (hF : F ⊆ G) : Rep (M.restrict F) F r :=
  ⟨rfl, fun S hS => by rw [Matroid.restrict_eRk_eq _ (coe_subset.2 hS), h.rk S (hS.trans hF)]⟩

lemma Rep.ctr (h : Rep M G r) {F : Finset α} (hF : F ⊆ G) : Rep (M.contract F) (G \ F) (con r F) := by
  have hFE : (F : Set α) ⊆ M.E := h.gr ▸ coe_subset.2 hF
  refine ⟨by rw [Matroid.contract_ground, h.gr, coe_sdiff], fun S hS => ?_⟩
  have hSE : (S : Set α) ⊆ M.E \ F := by
    rw [h.gr, ← coe_sdiff]; exact coe_subset.2 hS
  have := eRk_contract hFE hSE
  rw [← coe_union, h.rk _ (union_subset (hS.trans sdiff_subset) hF), h.rk _ hF] at this
  unfold con
  generalize (M ／ (F : Set α)).eRk S = x at this ⊢
  induction x using ENat.recTopCoe with
  | top => simp at this
  | coe x => norm_cast at this ⊢; omega

lemma coeff_mono_mul (i k : ℕ) (c : ℤ) (p : ℤ[X]) :
    (monomial i c * p).coeff k = if i ≤ k then c * p.coeff (k - i) else 0 := by
  split_ifs with hik
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hik
    simp [coeff_monomial_mul]
  · rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_neg hik, mul_zero]

lemma Rep.klc_eq (f : ℕ) : ∀ {M : Matroid α} {G : Finset α} {r : Finset α → ℕ}, Rep M G r →
    ∀ k, (kazhdanLusztigAux f M).coeff k = klc f G r k := by
  induction f with
  | zero => intro M G r h k; simp [kazhdanLusztigAux, klc, coeff_one]
  | succ f ih =>
    intro M G r h k
    simp only [kazhdanLusztigAux, klc, h.rank_eq]
    by_cases h0 : r G = 0
    · simp [h0, coeff_one]
    rw [if_neg h0, if_neg h0, finsetSum_coeff]
    simp only [coeff_monomial, sum_ite_eq', mem_range]
    by_cases hk : k < (r G + 1) / 2
    · rw [if_pos hk, if_pos hk, finsetSum_coeff]
      refine sum_congr (by rw [h.fl_eq]) fun F hF => ?_
      have hFG := fl_sub (mem_filter.1 hF).1
      have hR := h.res hFG
      rw [characteristic, hR.rank_eq, hR.ground_eq, sum_mul, finsetSum_coeff]
      refine sum_congr rfl fun S hS => ?_
      rw [coeff_mono_mul, hR.rk' (mem_powerset.1 hS)]
      simp only [ih (h.ctr hFG)]
    · rw [if_neg hk, if_neg hk]

lemma Rep.kl1_eq (h : Rep M G r) :
    (kazhdanLusztig M).eval₂ (Int.castRingHom ℚ) 1 = kl1 G r := by
  have hdeg : (kazhdanLusztig M).natDegree < r G + 1 := by
    rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [kazhdanLusztig, h.klc_eq]
    rw [h.rank_eq]
    cases r G with
    | zero => simp [klc]; omega
    | succ f =>
      simp only [klc]
      split_ifs <;> omega
  rw [eval₂_eq_sum_range' _ hdeg, kl1, Int.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [kazhdanLusztig, h.klc_eq, h.rank_eq]; simp

lemma Rep.ch2_eq {F : Finset α} (h : Rep M F r) (hmono : ∀ S ⊆ F, r S ≤ r F) :
    (2 : ℚ) ^ r F * (characteristic M).eval₂ (Int.castRingHom ℚ) (1 / 2) = ch2 F r := by
  rw [characteristic, h.rank_eq, h.ground_eq, eval₂_finsetSum, mul_sum, ch2, Int.cast_sum]
  refine sum_congr rfl fun S hS => ?_
  have hSF := mem_powerset.1 hS
  rw [h.rk' hSF, eval₂_monomial]
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (hmono S hSF)
  rw [hj, Nat.add_sub_cancel_left, pow_add, one_div, inv_pow]
  push_cast
  field_simp
  simp

lemma Rep.mm_eq (h : Rep M G r) : microlocalMultiplicity M = mm G r := by
  rw [microlocalMultiplicity, h.rank_eq, h.fl_eq, mm]
  push_cast
  congr 1
  refine sum_congr rfl fun F hF => ?_
  have hFG := fl_sub hF
  rw [h.rk' hFG, (h.res hFG).ch2_eq, (h.ctr hFG).kl1_eq]
  intro S hS
  have := M.eRk_mono (coe_subset.2 hS)
  rwa [h.rk _ (hS.trans hFG), h.rk _ hFG, Nat.cast_le] at this

lemma main_of_check (hc : Check α) (hα : Fintype.card α ≤ 3) (M : Matroid α) (hl : M.Loopless) :
    0 ≤ microlocalMultiplicity M ∧
      ((∀ e f : α, e ∈ M.E → f ∈ M.E → e ≠ f → M.Indep {e, f}) →
        (microlocalMultiplicity M = 0 ↔ ∃ e, M.IsColoop e)) := by
  set G := ground M
  have hG : M.E = G := by simp [G, ground]
  let q : Finset α → ℕ := fun S => (M.eRk S).toNat
  have hq : ∀ S : Finset α, M.eRk S = q S := fun S =>
    (ENat.natCast_toNat (M.isRkFinite_of_finite S.finite_toSet).eRk_lt_top.ne).symm
  have hle : ∀ S : Finset α, q S ≤ S.card := fun S => by
    have := M.eRk_le_encard S
    rwa [hq, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at this
  have hmono : ∀ S T : Finset α, S ⊆ T → q S ≤ q T := fun S T hST => by
    have := M.eRk_mono (coe_subset.2 hST)
    rwa [hq, hq, Nat.cast_le] at this
  have hsub : ∀ S T : Finset α, q (S ∩ T) + q (S ∪ T) ≤ q S + q T := fun S T => by
    have := M.eRk_inter_add_eRk_union_le S T
    rw [← coe_inter, ← coe_union, hq, hq, hq, hq] at this
    exact_mod_cast this
  have hone : ∀ e ∈ G, q {e} = 1 := fun e he => by
    simp only [q, coe_singleton]
    rw [(Matroid.isNonloop_of_loopless (M := M) (e := e) (hG ▸ he)).eRk_eq]; rfl
  have hcard : G.card ≤ 3 := (card_le_univ G).trans hα
  let P := (G.powersetCard 2).filter fun S => q S = 2
  have htab : ∀ S ⊆ G, tab G (q G) P S = q S := by
    intro S hS
    unfold tab
    split_ifs with h1 h2 h3
    · rw [h1]
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h2 with h0 | h0
      · rw [card_eq_zero.1 h0]; simp [q]
      · obtain ⟨e, rfl⟩ := card_eq_one.1 h0
        rw [hone e (hS (mem_singleton_self e))]; rfl
    · exact ((mem_filter.1 h3).2).symm
    · have hlt : S.card < G.card := card_lt_card (ssubset_of_subset_of_ne hS h1)
      have hS2 : S.card = 2 := by omega
      have := hle S
      obtain ⟨e, he⟩ : S.Nonempty := card_pos.1 (by omega)
      have := hmono {e} S (singleton_subset_iff.2 he)
      rw [hone e (hS he)] at this
      have : q S ≠ 2 := fun hh => h3 (mem_filter.2 ⟨mem_powersetCard.2 ⟨hS, hS2⟩, hh⟩)
      omega
  have hR : Rep M G (tab G (q G) P) := ⟨hG, fun S hS => by rw [htab S hS, hq]⟩
  have hgoal := hc G (q G) (mem_range.2 (by have := hle G; omega)) P
    (mem_powerset.2 (filter_subset _ _)) (by
      refine ⟨fun S hS => ?_, fun e he => ?_, fun S hS T hT hST => ?_, fun S hS T hT => ?_⟩
      · rw [mem_powerset] at hS; rw [htab S hS]; exact hle S
      · rw [htab _ (singleton_subset_iff.2 he)]; exact hone e he
      · rw [mem_powerset] at hS hT; rw [htab S hS, htab T hT]; exact hmono S T hST
      · rw [mem_powerset] at hS hT
        rw [htab S hS, htab T hT, htab _ (inter_subset_left.trans hS), htab _ (union_subset hS hT)]
        exact hsub S T)
  obtain ⟨g1, g2⟩ := hgoal
  rw [hR.mm_eq]
  refine ⟨by exact_mod_cast g1, fun hs => ?_⟩
  rw [Int.cast_eq_zero, g2]
  · constructor
    · rintro ⟨e, he, hlt⟩
      rw [htab _ (erase_subset _ _), htab _ subset_rfl] at hlt
      refine ⟨e, (Matroid.isColoop_iff_notMem_closure_compl (hG ▸ he)).2 fun hcl => ?_⟩
      rw [hG, ← coe_erase, mem_closure_iff_eRk (hG ▸ he), ← coe_insert, insert_erase he, hq, hq,
        Nat.cast_inj] at hcl
      omega
    · rintro ⟨e, hcol⟩
      have he : e ∈ G := by simpa [hG] using hcol.mem_ground
      refine ⟨e, he, ?_⟩
      rw [htab _ (erase_subset _ _), htab _ subset_rfl]
      refine lt_of_le_of_ne (hmono _ _ (erase_subset _ _)) fun heq => ?_
      apply hcol.notMem_closure_of_notMem (X := (G.erase e : Set α)) (by simp)
      rw [mem_closure_iff_eRk hcol.mem_ground, ← coe_insert, insert_erase he, hq, hq, heq]
  · intro e he f hf hef
    have hsub2 : ({e, f} : Finset α) ⊆ G := insert_subset he (singleton_subset_iff.2 hf)
    rw [htab _ hsub2]
    have := (hs e f (hG ▸ he) (hG ▸ hf) hef).eRk_eq_encard
    rw [Set.encard_pair hef, ← coe_pair, hq] at this
    exact_mod_cast this

end bridge

lemma check1 : Check (Fin 1) := by decide +kernel
lemma check3 : Check (Fin 3) := by decide +kernel

end CubeMicrolocalSmall

theorem OMA.solution : OMA.R_arxiv_2408_09654_c2_R1_H2_R1.H1 := by
  intro n M hodd hn hl
  obtain rfl | rfl : n = 1 ∨ n = 3 := by omega
  · exact CubeMicrolocalSmall.main_of_check CubeMicrolocalSmall.check1 (by simp) M hl
  · exact CubeMicrolocalSmall.main_of_check CubeMicrolocalSmall.check3 (by simp) M hl
