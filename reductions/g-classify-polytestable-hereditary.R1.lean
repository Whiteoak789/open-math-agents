import OMAStatements.S_g_classify_polytestable_hereditary
import Mathlib

/-!
# Reduction R1: Effective classification of polynomially testable hereditary graph properties

Proves unconditionally:
1. Subset monotonicity and double-counting incidence bounds (`contains_mono`, `exists_small_witness`,
   `cover_up`, `cover_down`).
2. Submultiplicativity of the avoidance probability `a(k₁ + k₂) ≤ a(k₁) * a(k₂)` via the union of
   two independent uniformly random samples and permutation invariance (`avoid_submul`, `avoid_mul_le`).
3. Full equivalence between `PolynomialSampling F` and a polynomial lower bound on the rejecting
   fraction of `t`-subsets (`sampling_iff_density`), and between that rational `ε`-quantified bound
   and the purely finite integer edit-distance bound `d^b * C(n, t) ≤ K * n^(2b) * rejects F G t`
   (`density_iff_removal`, `sampling_iff_removal`).
4. Complete unconditional proofs for all trivial families:
   - empty `F` (`polySampling_nil`),
   - any forbidden graph of order `≤ 1` (`polySampling_of_order_le_one`),
   - any forbidden graph of order `2`, i.e. `K_2` or `E_2` (`polyRemoval_of_order_two`),
   - Ramsey-unsatisfiable families containing both a clique and an independent set, via an explicit
     Erdos-Szekeres Ramsey bound (`ramsey_exists`, `polyRemoval_of_clique_and_indep`).
5. Computability of the classifier wrapper (`computable_isTrivial`, `computable_combine`).

The two remaining hypotheses (`H1`, `H2`) are strictly narrower, lossless, and purely
combinatorial (no rationals, no `ε`, no `Far`, no `PolynomialSampling`):
- `H1`: effective classification for a single forbidden induced subgraph of order `≥ 3`.
- `H2`: effective classification for multi-pattern (`≥ 2`), Ramsey-satisfiable families whose
  forbidden induced subgraphs all have order `≥ 3`.
-/

namespace OMA.R_g_classify_polytestable_hereditary_R1

open OMA.S_g_classify_polytestable_hereditary
open Finset

def H1 : Prop :=
  ∃ c : Input → Bool, Computable c ∧
    ∀ (k : ℕ) (H : Matrix k), 3 ≤ k → Simple H →
      (c (encodeList [⟨k, H⟩]) = true ↔
        ∃ K b : ℕ, 1 ≤ K ∧ 1 ≤ b ∧
          ∀ n : ℕ, k ≤ n →
          ∀ G : Matrix n, Simple G →
          ∀ d : ℕ, 1 ≤ d → d ≤ n ^ 2 →
            (∀ G' : Matrix n, Simple G' → ¬ Contains [⟨k, H⟩] G' Set.univ → d ≤ edits G G') →
            d ^ b * n.choose k ≤ K * n ^ (2 * b) * rejects [⟨k, H⟩] G k)

def H2 : Prop :=
  ∃ c : Input → Bool, Computable c ∧
    ∀ F : Patterns, 2 ≤ F.length →
      (∀ H ∈ F, Simple H.2 ∧ 3 ≤ H.1) →
      ¬ ((∃ H ∈ F, ∀ i j, i ≠ j → H.2 i j = true) ∧ (∃ H ∈ F, ∀ i j, H.2 i j = false)) →
      let t := F.foldr (fun H acc => max H.1 acc) 0
      (c (encodeList F) = true ↔
        ∃ K b : ℕ, 1 ≤ K ∧ 1 ≤ b ∧
          ∀ n : ℕ, t ≤ n →
          ∀ G : Matrix n, Simple G →
          ∀ d : ℕ, 1 ≤ d → d ≤ n ^ 2 →
            (∀ G' : Matrix n, Simple G' → ¬ Contains F G' Set.univ → d ≤ edits G G') →
            d ^ b * n.choose t ≤ K * n ^ (2 * b) * rejects F G t)

section Helpers

private def maxOrder (F : Patterns) : ℕ :=
  F.foldr (fun H acc => max H.1 acc) 0

private lemma le_maxOrder {F : Patterns} {H : (k : ℕ) × Matrix k} (hH : H ∈ F) :
    H.1 ≤ maxOrder F := by
  induction F with
  | nil => cases hH
  | cons a rest ih =>
    simp only [maxOrder, List.foldr_cons]
    rcases List.mem_cons.mp hH with rfl | hrest
    · exact le_max_left _ _
    · exact (ih hrest).trans (le_max_right _ _)

private lemma maxOrder_singleton (k : ℕ) (H : Matrix k) :
    maxOrder [⟨k, H⟩] = k := by
  simp [maxOrder]

private lemma maxOrder_pos_of_mem {F : Patterns} {H : (k : ℕ) × Matrix k}
    (hH : H ∈ F) (hpos : 1 ≤ H.1) : 1 ≤ maxOrder F :=
  hpos.trans (le_maxOrder hH)

private def PolyDensity (F : Patterns) : Prop :=
  let t := maxOrder F
  ∃ K b : ℕ, 1 ≤ K ∧ 1 ≤ b ∧ ∀ ε : ℚ, 0 < ε → ε < 1 →
    ∀ n : ℕ, t ≤ n → ∀ G : Matrix n, Simple G → Far F G ε →
      ε ^ b * (n.choose t : ℚ) ≤ (K : ℚ) * (rejects F G t : ℚ)

private def PolyRemoval (F : Patterns) : Prop :=
  let t := maxOrder F
  ∃ K b : ℕ, 1 ≤ K ∧ 1 ≤ b ∧
    ∀ n : ℕ, t ≤ n →
    ∀ G : Matrix n, Simple G →
    ∀ d : ℕ, 1 ≤ d → d ≤ n ^ 2 →
      (∀ G' : Matrix n, Simple G' → ¬ Contains F G' Set.univ → d ≤ edits G G') →
      d ^ b * n.choose t ≤ K * n ^ (2 * b) * rejects F G t

/-! ### Part 1: Basic properties of `Contains`, `edits`, `rejects`, and incidence bounds -/

private lemma contains_mono {n : ℕ} (F : Patterns) (G : Matrix n) {S T : Set (Fin n)}
    (hST : S ⊆ T) : Contains F G S → Contains F G T := by
  rintro ⟨H, hH, f, hfinj, hfS, hpres⟩
  exact ⟨H, hH, f, hfinj, fun i => hST (hfS i), hpres⟩

private lemma exists_small_witness {n : ℕ} (F : Patterns) (G : Matrix n) (S : Finset (Fin n))
    (t : ℕ) (hsize : ∀ H ∈ F, H.1 ≤ t) (htS : t ≤ S.card)
    (hcont : Contains F G (↑S : Set (Fin n))) :
    ∃ T : Finset (Fin n), T ⊆ S ∧ T.card = t ∧ Contains F G (↑T : Set (Fin n)) := by
  classical
  obtain ⟨H, hH, f, hfinj, hfS, hpres⟩ := hcont
  let Img : Finset (Fin n) := univ.image f
  have hImgSub : Img ⊆ S := by
    intro v hv
    obtain ⟨i, -, rfl⟩ := mem_image.mp hv
    exact hfS i
  have hImgCard : Img.card ≤ t := by
    calc Img.card ≤ (univ : Finset (Fin H.1)).card := card_image_le
      _ = H.1 := by simp
      _ ≤ t := hsize H hH
  have hdiff_card : t - Img.card ≤ (S \ Img).card := by
    rw [card_sdiff_of_subset hImgSub]; omega
  obtain ⟨U, hUs, hUc⟩ := exists_subset_card_eq hdiff_card
  have hdisj : Disjoint Img U := disjoint_sdiff.mono_right hUs
  refine ⟨Img ∪ U, union_subset hImgSub (hUs.trans sdiff_subset), ?_, H, hH, f, hfinj, ?_, hpres⟩
  · rw [card_union_of_disjoint hdisj, hUc]; omega
  · intro i
    exact subset_union_left (mem_image_of_mem f (mem_univ i))

private lemma rejects_eq {n : ℕ} (F : Patterns) (G : Matrix n) (m : ℕ)
    [DecidablePred fun S : Finset (Fin n) => Contains F G (↑S : Set (Fin n))] :
    rejects F G m = (((univ : Finset (Fin n)).powersetCard m).filter
      fun S : Finset (Fin n) => Contains F G (↑S : Set (Fin n))).card := by
  unfold rejects
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact congrArg Finset.card (Finset.ext fun S => by
    simp [mem_filter, mem_powersetCard, subset_univ])

private lemma rejects_le_choose {n : ℕ} (F : Patterns) (G : Matrix n) (m : ℕ) :
    rejects F G m ≤ n.choose m := by
  classical
  rw [rejects_eq]
  calc (((univ : Finset (Fin n)).powersetCard m).filter fun S : Finset (Fin n) => Contains F G (↑S : Set (Fin n))).card
      ≤ ((univ : Finset (Fin n)).powersetCard m).card := card_filter_le _ _
    _ = n.choose m := by simp [card_powersetCard]

private lemma card_superset_in_powersetCard {n : ℕ} (T : Finset (Fin n)) (m : ℕ)
    (hTm : T.card ≤ m) :
    (((univ : Finset (Fin n)).powersetCard m).filter fun S : Finset (Fin n) => T ⊆ S).card =
      (n - T.card).choose (m - T.card) := by
  classical
  have hbij : (((univ : Finset (Fin n)).powersetCard m).filter fun S : Finset (Fin n) => T ⊆ S).card =
      ((univ \ T).powersetCard (m - T.card)).card := by
    refine Finset.card_bij (fun S _ => S \ T) ?_ ?_ ?_
    · intro S hS
      obtain ⟨hSm, hTS⟩ := mem_filter.mp hS
      refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ S) Subset.rfl, ?_⟩
      rw [card_sdiff_of_subset hTS, (mem_powersetCard.mp hSm).2]
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (mem_filter.mp hS₁).2
      have h2 := (mem_filter.mp hS₂).2
      rw [← union_sdiff_of_subset h1, ← union_sdiff_of_subset h2, heq]
    · intro U hU
      obtain ⟨hUs, hUc⟩ := mem_powersetCard.mp hU
      have hdisj : Disjoint T U := disjoint_sdiff.mono_right hUs
      refine ⟨T ∪ U, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, subset_union_left⟩, ?_⟩
      · rw [card_union_of_disjoint hdisj, hUc]
        omega
      · rw [union_sdiff_cancel_left hdisj]
  rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin]

private lemma cover_down {n : ℕ} (F : Patterns) (G : Matrix n) (t m : ℕ)
    (hsize : ∀ H ∈ F, H.1 ≤ t) (htm : t ≤ m) :
    rejects F G m * n.choose t ≤ n.choose m * m.choose t * rejects F G t := by
  classical
  let A := fun k => (univ.powersetCard k).filter fun S : Finset (Fin n) => Contains F G (↑S : Set (Fin n))
  let B := fun T : Finset (Fin n) => (univ.powersetCard m).filter fun S => T ⊆ S
  have hsub : A m ⊆ (A t).biUnion B := by
    intro S hS
    obtain ⟨hSm, hcont⟩ := mem_filter.mp hS
    have hcard : t ≤ S.card := htm.trans_eq (mem_powersetCard.mp hSm).2.symm
    obtain ⟨T, hTS, hTcard, hTcont⟩ := exists_small_witness F G S t hsize hcard hcont
    exact mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ T, hTcard⟩, hTcont⟩,
      mem_filter.mpr ⟨hSm, hTS⟩⟩
  have hest : (A m).card ≤ (A t).card * (n - t).choose (m - t) := by
    calc (A m).card ≤ ((A t).biUnion B).card := card_le_card hsub
      _ ≤ ∑ T ∈ A t, (B T).card := card_biUnion_le
      _ = ∑ _T ∈ A t, (n - t).choose (m - t) := by
        refine sum_congr rfl fun T hT => ?_
        have hTcard : T.card = t := (mem_powersetCard.mp (mem_filter.mp hT).1).2
        have h := card_superset_in_powersetCard T m (hTcard.trans_le htm)
        simpa [B, hTcard] using h
      _ = (A t).card * (n - t).choose (m - t) := by simp
  rw [rejects_eq, rejects_eq]
  change (A m).card * n.choose t ≤ n.choose m * m.choose t * (A t).card
  calc (A m).card * n.choose t
      ≤ (A t).card * (n - t).choose (m - t) * n.choose t := Nat.mul_le_mul_right _ hest
    _ = (A t).card * (n.choose t * (n - t).choose (m - t)) := by ring
    _ = (A t).card * (n.choose m * m.choose t) := by rw [Nat.choose_mul htm]
    _ = n.choose m * m.choose t * (A t).card := by ring

private lemma cover_up {n : ℕ} (F : Patterns) (G : Matrix n) (j k : ℕ)
    (hjk : j ≤ k) (hkn : k ≤ n) :
    rejects F G j * n.choose k ≤ n.choose j * rejects F G k := by
  classical
  let A := fun r => (univ.powersetCard r).filter fun S : Finset (Fin n) => Contains F G (↑S : Set (Fin n))
  let D := (A j).biUnion fun T => ((univ.powersetCard k).filter fun S => T ⊆ S).image fun S => (T, S)
  have hD_left : D.card = (A j).card * (n - j).choose (k - j) := by
    rw [card_biUnion]
    · calc ∑ T ∈ A j, (((univ.powersetCard k).filter fun S => T ⊆ S).image fun S => (T, S)).card
          = ∑ T ∈ A j, ((univ.powersetCard k).filter fun S => T ⊆ S).card := by
            refine sum_congr rfl fun T _ => card_image_of_injective _ ?_
            intro x y h; exact (Prod.mk.inj h).2
        _ = ∑ _T ∈ A j, (n - j).choose (k - j) := by
            refine sum_congr rfl fun T hT => ?_
            have hTc : T.card = j := (mem_powersetCard.mp (mem_filter.mp hT).1).2
            simpa [hTc] using card_superset_in_powersetCard T k (hTc.trans_le hjk)
        _ = (A j).card * (n - j).choose (k - j) := by simp
    · intro T₁ _ T₂ _ hne
      refine Finset.disjoint_left.mpr ?_
      intro p hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := mem_image.mp hp₁
      obtain ⟨_, _, h⟩ := mem_image.mp hp₂
      exact hne (Prod.mk.inj h).1.symm
  have hD_sub : D ⊆ (A k).biUnion fun S => (S.powersetCard j).image fun T => (T, S) := by
    intro p hp
    obtain ⟨T, hT, hpT⟩ := mem_biUnion.mp hp
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hpT
    obtain ⟨hTj, hTcont⟩ := mem_filter.mp hT
    obtain ⟨hSk, hTS⟩ := mem_filter.mp hS
    have hScont : Contains F G (↑S : Set (Fin n)) :=
      contains_mono F G (by exact_mod_cast hTS) hTcont
    exact mem_biUnion.mpr ⟨S, mem_filter.mpr ⟨hSk, hScont⟩,
      mem_image.mpr ⟨T, mem_powersetCard.mpr ⟨hTS, (mem_powersetCard.mp hTj).2⟩, rfl⟩⟩
  have hD_right : D.card ≤ (A k).card * k.choose j := by
    calc D.card ≤ ((A k).biUnion fun S => (S.powersetCard j).image fun T => (T, S)).card :=
          card_le_card hD_sub
      _ ≤ ∑ S ∈ A k, ((S.powersetCard j).image fun T => (T, S)).card := card_biUnion_le
      _ ≤ ∑ S ∈ A k, (S.powersetCard j).card := sum_le_sum fun S _ => card_image_le
      _ = ∑ _S ∈ A k, k.choose j := by
          refine sum_congr rfl fun S hS => ?_
          rw [card_powersetCard, (mem_powersetCard.mp (mem_filter.mp hS).1).2]
      _ = (A k).card * k.choose j := by simp
  have hineq : (A j).card * (n - j).choose (k - j) ≤ (A k).card * k.choose j :=
    hD_left ▸ hD_right
  have hpos : 0 < k.choose j := Nat.choose_pos hjk
  have hmul : (A j).card * (n.choose j * (n - j).choose (k - j)) ≤
      n.choose j * (A k).card * k.choose j := by
    calc (A j).card * (n.choose j * (n - j).choose (k - j))
        = n.choose j * ((A j).card * (n - j).choose (k - j)) := by ring
      _ ≤ n.choose j * ((A k).card * k.choose j) := Nat.mul_le_mul_left _ hineq
      _ = n.choose j * (A k).card * k.choose j := by ring
  rw [← Nat.choose_mul hjk] at hmul
  have hmul' : (A j).card * n.choose k * k.choose j ≤ n.choose j * (A k).card * k.choose j := by
    linarith
  rw [rejects_eq, rejects_eq]
  exact Nat.le_of_mul_le_mul_right hmul' hpos

private lemma avoid_mono {n : ℕ} (F : Patterns) (G : Matrix n) (j k : ℕ)
    (hjk : j ≤ k) (hkn : k ≤ n) :
    (n.choose k - rejects F G k) * n.choose j ≤ (n.choose j - rejects F G j) * n.choose k := by
  classical
  let B := fun r => ((univ : Finset (Fin n)).powersetCard r).filter fun S : Finset (Fin n) => ¬ Contains F G (↑S : Set (Fin n))
  have hcardB : ∀ r, (B r).card = n.choose r - rejects F G r := by
    intro r
    rw [rejects_eq]
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)).powersetCard r)
      (p := fun S : Finset (Fin n) => Contains F G (↑S : Set (Fin n)))
    have hc : ((univ : Finset (Fin n)).powersetCard r).card = n.choose r := by simp [card_powersetCard]
    dsimp only [B]
    omega
  rw [← hcardB k, ← hcardB j]
  let D := (B k).biUnion fun S => (S.powersetCard j).image fun T => (T, S)
  have hD_left : D.card = (B k).card * k.choose j := by
    rw [card_biUnion]
    · calc ∑ S ∈ B k, ((S.powersetCard j).image fun T => (T, S)).card
          = ∑ S ∈ B k, (S.powersetCard j).card := by
            refine sum_congr rfl fun S _ => card_image_of_injective _ ?_
            intro x y h; exact (Prod.mk.inj h).1
        _ = ∑ _S ∈ B k, k.choose j := by
            refine sum_congr rfl fun S hS => ?_
            rw [card_powersetCard, (mem_powersetCard.mp (mem_filter.mp hS).1).2]
        _ = (B k).card * k.choose j := by simp
    · intro S₁ _ S₂ _ hne
      refine Finset.disjoint_left.mpr ?_
      intro p hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := mem_image.mp hp₁
      obtain ⟨_, _, h⟩ := mem_image.mp hp₂
      exact hne (Prod.mk.inj h).2.symm
  have hD_sub : D ⊆ (B j).biUnion fun T => ((univ.powersetCard k).filter fun S => T ⊆ S).image fun S => (T, S) := by
    intro p hp
    obtain ⟨S, hS, hpS⟩ := mem_biUnion.mp hp
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hpS
    obtain ⟨hSk, hSfree⟩ := mem_filter.mp hS
    obtain ⟨hTS, hTj⟩ := mem_powersetCard.mp hT
    have hTfree : ¬ Contains F G (↑T : Set (Fin n)) :=
      fun h => hSfree (contains_mono F G (by exact_mod_cast hTS) h)
    exact mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ T, hTj⟩, hTfree⟩,
      mem_image.mpr ⟨S, mem_filter.mpr ⟨hSk, hTS⟩, rfl⟩⟩
  have hD_right : D.card ≤ (B j).card * (n - j).choose (k - j) := by
    calc D.card ≤ ((B j).biUnion fun T => ((univ.powersetCard k).filter fun S => T ⊆ S).image fun S => (T, S)).card :=
          card_le_card hD_sub
      _ ≤ ∑ T ∈ B j, (((univ.powersetCard k).filter fun S => T ⊆ S).image fun S => (T, S)).card :=
          card_biUnion_le
      _ ≤ ∑ T ∈ B j, ((univ.powersetCard k).filter fun S => T ⊆ S).card :=
          sum_le_sum fun _ _ => card_image_le
      _ = ∑ _T ∈ B j, (n - j).choose (k - j) := by
          refine sum_congr rfl fun T hT => ?_
          have hTj : T.card = j := (mem_powersetCard.mp (mem_filter.mp hT).1).2
          simpa [hTj] using card_superset_in_powersetCard T k (hTj.trans_le hjk)
      _ = (B j).card * (n - j).choose (k - j) := by simp
  have hineq : (B k).card * k.choose j ≤ (B j).card * (n - j).choose (k - j) :=
    hD_left ▸ hD_right
  have hpos : 0 < k.choose j := Nat.choose_pos hjk
  have hmul2 : (B k).card * n.choose j * k.choose j ≤ (B j).card * n.choose k * k.choose j := by
    have := Nat.mul_le_mul_left (n.choose j) hineq
    calc (B k).card * n.choose j * k.choose j
        = n.choose j * ((B k).card * k.choose j) := by ring
      _ ≤ n.choose j * ((B j).card * (n - j).choose (k - j)) := this
      _ = (B j).card * (n.choose j * (n - j).choose (k - j)) := by ring
      _ = (B j).card * (n.choose k * k.choose j) := by rw [← Nat.choose_mul hjk]
      _ = (B j).card * n.choose k * k.choose j := by ring
  exact Nat.le_of_mul_le_mul_right hmul2 hpos

/-! ### Part 2: Submultiplicativity of avoidance probabilities via two independent samples -/

private lemma union_fiber_card_eq {n : ℕ} (k₁ k₂ : ℕ) (U₁ U₂ : Finset (Fin n))
    (hcard : U₁.card = U₂.card) :
    ((univ.powersetCard k₁ ×ˢ univ.powersetCard k₂).filter fun p => p.1 ∪ p.2 = U₁).card =
    ((univ.powersetCard k₁ ×ˢ univ.powersetCard k₂).filter fun p => p.1 ∪ p.2 = U₂).card := by
  classical
  have hcomp_card : Fintype.card {a : Fin n // a ∉ U₁} = Fintype.card {a : Fin n // a ∉ U₂} := by
    have h1 : Fintype.card {a : Fin n // a ∉ U₁} = (U₁ᶜ : Finset (Fin n)).card := by
      rw [Fintype.card_subtype]; congr 1; ext a; simp
    have h2 : Fintype.card {a : Fin n // a ∉ U₂} = (U₂ᶜ : Finset (Fin n)).card := by
      rw [Fintype.card_subtype]; congr 1; ext a; simp
    rw [h1, h2, card_compl, card_compl, hcard]
  obtain ⟨e₁⟩ := Fintype.card_eq.mp (by rw [Fintype.card_coe, Fintype.card_coe]; exact hcard :
    Fintype.card U₁ = Fintype.card U₂)
  obtain ⟨e₂⟩ := Fintype.card_eq.mp hcomp_card
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ U₁)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ U₂)))
  have hσU : U₁.map σ.toEmbedding = U₂ := by
    ext y
    simp only [mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp [σ, Equiv.sumCompl_symm_apply_of_pos hx]
    · intro hy
      refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
      by_contra h
      have h'' : σ (σ.symm y) ∉ U₂ := by
        simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg h,
          Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
        exact (e₂ ⟨σ.symm y, h⟩).2
      exact h'' (by simpa using hy)
  refine Finset.card_bij (fun p _ => (p.1.map σ.toEmbedding, p.2.map σ.toEmbedding)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp12, hpu⟩ := mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := mem_product.mp hp12
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact mem_powersetCard.mpr ⟨subset_univ _, by rw [card_map, (mem_powersetCard.mp hp1).2]⟩
    · exact mem_powersetCard.mpr ⟨subset_univ _, by rw [card_map, (mem_powersetCard.mp hp2).2]⟩
    · rw [← map_union, hpu, hσU]
  · intro p₁ _ p₂ _ heq
    have h1 := (Prod.mk.inj heq).1
    have h2 := (Prod.mk.inj heq).2
    ext x
    · exact ⟨fun hx => by simpa using (Finset.ext_iff.mp h1 (σ x)).mp (mem_map_of_mem _ hx),
             fun hx => by simpa using (Finset.ext_iff.mp h1 (σ x)).mpr (mem_map_of_mem _ hx)⟩
    · exact ⟨fun hx => by simpa using (Finset.ext_iff.mp h2 (σ x)).mp (mem_map_of_mem _ hx),
             fun hx => by simpa using (Finset.ext_iff.mp h2 (σ x)).mpr (mem_map_of_mem _ hx)⟩
  · intro q hq
    obtain ⟨hq12, hqu⟩ := mem_filter.mp hq
    obtain ⟨hq1, hq2⟩ := mem_product.mp hq12
    refine ⟨(q.1.map σ.symm.toEmbedding, q.2.map σ.symm.toEmbedding), ?_, ?_⟩
    · refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact mem_powersetCard.mpr ⟨subset_univ _, by rw [card_map, (mem_powersetCard.mp hq1).2]⟩
      · exact mem_powersetCard.mpr ⟨subset_univ _, by rw [card_map, (mem_powersetCard.mp hq2).2]⟩
      · rw [← map_union, hqu, ← hσU]
        ext x; simp
    · ext x <;> simp

private lemma avoid_submul {n : ℕ} (F : Patterns) (G : Matrix n) (k₁ k₂ : ℕ)
    (hsum : k₁ + k₂ ≤ n) :
    (n.choose (k₁ + k₂) - rejects F G (k₁ + k₂)) * (n.choose k₁ * n.choose k₂) ≤
    (n.choose k₁ - rejects F G k₁) * (n.choose k₂ - rejects F G k₂) * n.choose (k₁ + k₂) := by
  classical
  let free (r : ℕ) : Finset (Finset (Fin n)) :=
    ((univ : Finset (Fin n)).powersetCard r).filter fun S => ¬ Contains F G (↑S : Set (Fin n))
  have hcardFree : ∀ r, (free r).card = n.choose r - rejects F G r := by
    intro r
    rw [rejects_eq]
    have h := card_filter_add_card_filter_not
      (s := (univ : Finset (Fin n)).powersetCard r) (p := fun S : Finset (Fin n) => Contains F G (↑S : Set (Fin n)))
    have hc : ((univ : Finset (Fin n)).powersetCard r).card = n.choose r := by simp [card_powersetCard]
    dsimp only [free]
    omega
  rw [← hcardFree (k₁ + k₂), ← hcardFree k₁, ← hcardFree k₂]
  let P : Finset (Finset (Fin n) × Finset (Fin n)) := univ.powersetCard k₁ ×ˢ univ.powersetCard k₂
  let fib (U : Finset (Fin n)) : ℕ := (P.filter fun p => p.1 ∪ p.2 = U).card
  let cnt (j : ℕ) : ℕ :=
    if h : j ≤ n then
      fib ((univ.powersetCard j).toList.head? |>.getD ∅)
    else 0
  have hfib_eq : ∀ j (U : Finset (Fin n)), U.card = j → fib U = cnt j := by
    intro j U hU
    have hjn : j ≤ n := by
      calc j = U.card := hU.symm
        _ ≤ (univ : Finset (Fin n)).card := card_le_card (subset_univ U)
        _ = n := by simp
    have hne : (univ.powersetCard j : Finset (Finset (Fin n))).Nonempty :=
      card_pos.mp (by rw [card_powersetCard, card_univ, Fintype.card_fin]; exact Nat.choose_pos hjn)
    simp only [cnt, dif_pos hjn]
    have hlne : (univ.powersetCard j : Finset (Finset (Fin n))).toList ≠ [] := by
      intro he; obtain ⟨x, hx⟩ := hne
      have : x ∈ ([] : List (Finset (Fin n))) := he ▸ mem_toList.mpr hx
      simp at this
    cases hl : (univ.powersetCard j : Finset (Finset (Fin n))).toList with
    | nil => exact absurd hl hlne
    | cons V vs =>
      simp only [List.head?_cons, Option.getD_some]
      have hV : V ∈ univ.powersetCard j := mem_toList.mp (hl ▸ List.mem_cons_self ..)
      exact union_fiber_card_eq k₁ k₂ U V (hU.trans (mem_powersetCard.mp hV).2.symm)
  have hP_card : P.card = n.choose k₁ * n.choose k₂ := by
    simp [P, card_product, card_powersetCard]
  have hpart_all : ∑ j ∈ range (k₁ + k₂ + 1), cnt j * n.choose j = n.choose k₁ * n.choose k₂ := by
    rw [← hP_card]
    have h1 : P.card = ∑ j ∈ range (k₁ + k₂ + 1), (P.filter fun p => (p.1 ∪ p.2).card = j).card := by
      have hmaps : ∀ p ∈ P, (p.1 ∪ p.2).card ∈ range (k₁ + k₂ + 1) := by
        intro p hp
        obtain ⟨h1, h2⟩ := mem_product.mp hp
        rw [mem_range]
        have := card_union_le p.1 p.2
        rw [(mem_powersetCard.mp h1).2, (mem_powersetCard.mp h2).2] at this
        omega
      rw [← card_biUnion]
      · congr 1; ext p; simp only [mem_biUnion, mem_filter]
        exact ⟨fun hp => ⟨(p.1 ∪ p.2).card, hmaps p hp, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
      · intro i _ j _ hij
        refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
        exact hij ((mem_filter.mp hp₁).2.symm.trans (mem_filter.mp hp₂).2)
    rw [h1]
    refine sum_congr rfl fun j _ => ?_
    have h2 : (P.filter fun p => (p.1 ∪ p.2).card = j).card =
        ∑ U ∈ (univ : Finset (Fin n)).powersetCard j, fib U := by
      rw [← card_biUnion]
      · congr 1; ext p; simp only [mem_filter, mem_biUnion, mem_powersetCard, subset_univ, true_and]
        exact ⟨fun ⟨hp, hc⟩ => ⟨p.1 ∪ p.2, hc, hp, rfl⟩, fun ⟨U, hc, hp, hu⟩ => ⟨hp, hu ▸ hc⟩⟩
      · intro U₁ _ U₂ _ hne
        refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
        exact hne ((mem_filter.mp hp₁).2.symm.trans (mem_filter.mp hp₂).2)
    rw [h2]
    have hsum_eq : ∑ U ∈ (univ : Finset (Fin n)).powersetCard j, fib U =
        ∑ _U ∈ (univ : Finset (Fin n)).powersetCard j, cnt j :=
      sum_congr rfl fun U hU => hfib_eq j U (mem_powersetCard.mp hU).2
    rw [hsum_eq, sum_const, smul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin, mul_comm]
  have hpart_free : ∑ j ∈ range (k₁ + k₂ + 1), cnt j * (free j).card ≤
      (free k₁).card * (free k₂).card := by
    have hsub : P.filter (fun p => ¬ Contains F G (↑(p.1 ∪ p.2) : Set (Fin n))) ⊆
        free k₁ ×ˢ free k₂ := by
      intro p hp
      obtain ⟨hpP, hfree⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hpP
      refine mem_product.mpr ⟨mem_filter.mpr ⟨h1, ?_⟩, mem_filter.mpr ⟨h2, ?_⟩⟩
      · intro h; exact hfree (contains_mono F G (by exact_mod_cast subset_union_left) h)
      · intro h; exact hfree (contains_mono F G (by exact_mod_cast subset_union_right) h)
    have hLHS : ∑ j ∈ range (k₁ + k₂ + 1), cnt j * (free j).card =
        (P.filter (fun p => ¬ Contains F G (↑(p.1 ∪ p.2) : Set (Fin n)))).card := by
      have h1 : (P.filter (fun p => ¬ Contains F G (↑(p.1 ∪ p.2) : Set (Fin n)))).card =
          ∑ j ∈ range (k₁ + k₂ + 1),
            (P.filter fun p => (p.1 ∪ p.2).card = j ∧ ¬ Contains F G (↑(p.1 ∪ p.2) : Set (Fin n))).card := by
        rw [← card_biUnion]
        · congr 1; ext p; simp only [mem_filter, mem_biUnion]
          constructor
          · rintro ⟨hpP, hfree⟩
            obtain ⟨h1, h2⟩ := mem_product.mp hpP
            refine ⟨(p.1 ∪ p.2).card, ?_, hpP, rfl, hfree⟩
            rw [mem_range]
            have := card_union_le p.1 p.2
            rw [(mem_powersetCard.mp h1).2, (mem_powersetCard.mp h2).2] at this
            omega
          · rintro ⟨_, _, hpP, _, hfree⟩; exact ⟨hpP, hfree⟩
        · intro i _ j _ hij
          refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
          exact hij ((mem_filter.mp hp₁).2.1.symm.trans (mem_filter.mp hp₂).2.1)
      rw [h1]
      refine sum_congr rfl fun j _ => ?_
      have h2 : (P.filter fun p => (p.1 ∪ p.2).card = j ∧ ¬ Contains F G (↑(p.1 ∪ p.2) : Set (Fin n))).card =
          ∑ U ∈ free j, fib U := by
        rw [← card_biUnion]
        · congr 1; ext p
          simp only [mem_filter, mem_biUnion, free, mem_powersetCard, subset_univ, true_and]
          constructor
          · rintro ⟨hpP, hc, hf⟩
            exact ⟨p.1 ∪ p.2, ⟨hc, by rwa [Finset.coe_union]⟩, hpP, rfl⟩
          · rintro ⟨U, ⟨hc, hf⟩, hpP, hu⟩
            refine ⟨hpP, by rw [hu]; exact hc, ?_⟩
            rw [← Finset.coe_union, hu]
            exact hf
        · intro U₁ _ U₂ _ hne
          refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
          exact hne ((mem_filter.mp hp₁).2.symm.trans (mem_filter.mp hp₂).2)
      rw [h2]
      have hsum_eq : ∑ U ∈ free j, fib U = ∑ _U ∈ free j, cnt j :=
        sum_congr rfl fun U hU => hfib_eq j U (mem_powersetCard.mp (mem_filter.mp hU).1).2
      rw [hsum_eq, sum_const, smul_eq_mul, mul_comm]
    rw [hLHS]
    calc (P.filter (fun p => ¬ Contains F G (↑(p.1 ∪ p.2) : Set (Fin n)))).card
        ≤ (free k₁ ×ˢ free k₂).card := card_le_card hsub
      _ = (free k₁).card * (free k₂).card := card_product _ _
  calc (free (k₁ + k₂)).card * (n.choose k₁ * n.choose k₂)
      = (free (k₁ + k₂)).card * ∑ j ∈ range (k₁ + k₂ + 1), cnt j * n.choose j := by
          rw [hpart_all]
    _ = ∑ j ∈ range (k₁ + k₂ + 1), cnt j * ((free (k₁ + k₂)).card * n.choose j) := by
          rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j ∈ range (k₁ + k₂ + 1), cnt j * ((free j).card * n.choose (k₁ + k₂)) := by
          refine sum_le_sum fun j hj => ?_
          have hjk : j ≤ k₁ + k₂ := Nat.lt_succ_iff.mp (mem_range.mp hj)
          have h := avoid_mono F G j (k₁ + k₂) hjk hsum
          rw [← hcardFree (k₁ + k₂), ← hcardFree j] at h
          exact Nat.mul_le_mul_left _ h
    _ = (∑ j ∈ range (k₁ + k₂ + 1), cnt j * (free j).card) * n.choose (k₁ + k₂) := by
          rw [sum_mul]; refine sum_congr rfl fun j _ => by ring
    _ ≤ (free k₁).card * (free k₂).card * n.choose (k₁ + k₂) :=
          Nat.mul_le_mul_right _ hpart_free

private lemma avoid_mul_le {n : ℕ} (F : Patterns) (G : Matrix n) (t r : ℕ)
    (h : r * t ≤ n) :
    ((n.choose (r * t) - rejects F G (r * t) : ℕ) : ℚ) / (n.choose (r * t) : ℚ) ≤
    (((n.choose t - rejects F G t : ℕ) : ℚ) / (n.choose t : ℚ)) ^ r := by
  induction r with
  | zero =>
    simp only [zero_mul, Nat.choose_zero_right, pow_zero]
    have hle : rejects F G 0 ≤ 1 := by simpa using rejects_le_choose F G 0
    have : ((1 - rejects F G 0 : ℕ) : ℚ) ≤ 1 := by exact_mod_cast Nat.sub_le 1 _
    simpa using this
  | succ r ih =>
    have hr : r * t ≤ n := by nlinarith
    have hsum : r * t + t ≤ n := by simpa [Nat.succ_mul] using h
    have hsm := avoid_submul F G (r * t) t hsum
    have hp1 : (0 : ℚ) < (n.choose (r * t + t) : ℚ) := by exact_mod_cast Nat.choose_pos hsum
    have hp2 : (0 : ℚ) < (n.choose (r * t) : ℚ) := by exact_mod_cast Nat.choose_pos hr
    have hp3 : (0 : ℚ) < (n.choose t : ℚ) := by
      exact_mod_cast Nat.choose_pos (by nlinarith : t ≤ n)
    have hq : ((n.choose (r * t + t) - rejects F G (r * t + t) : ℕ) : ℚ) /
        (n.choose (r * t + t) : ℚ) ≤
        (((n.choose (r * t) - rejects F G (r * t) : ℕ) : ℚ) / (n.choose (r * t) : ℚ)) *
        (((n.choose t - rejects F G t : ℕ) : ℚ) / (n.choose t : ℚ)) := by
      have hcast : ((n.choose (r * t + t) - rejects F G (r * t + t) : ℕ) : ℚ) *
          ((n.choose (r * t) : ℚ) * (n.choose t : ℚ)) ≤
          ((n.choose (r * t) - rejects F G (r * t) : ℕ) : ℚ) *
          ((n.choose t - rejects F G t : ℕ) : ℚ) * (n.choose (r * t + t) : ℚ) := by
        exact_mod_cast hsm
      rw [div_mul_div_comm, div_le_div_iff₀ hp1 (mul_pos hp2 hp3)]
      exact hcast
    calc ((n.choose ((r + 1) * t) - rejects F G ((r + 1) * t) : ℕ) : ℚ) /
          (n.choose ((r + 1) * t) : ℚ)
        = ((n.choose (r * t + t) - rejects F G (r * t + t) : ℕ) : ℚ) /
          (n.choose (r * t + t) : ℚ) := by rw [Nat.succ_mul]
      _ ≤ (((n.choose (r * t) - rejects F G (r * t) : ℕ) : ℚ) / (n.choose (r * t) : ℚ)) *
          (((n.choose t - rejects F G t : ℕ) : ℚ) / (n.choose t : ℚ)) := hq
      _ ≤ (((n.choose t - rejects F G t : ℕ) : ℚ) / (n.choose t : ℚ)) ^ r *
          (((n.choose t - rejects F G t : ℕ) : ℚ) / (n.choose t : ℚ)) :=
          mul_le_mul_of_nonneg_right (ih hr) (by positivity)
      _ = (((n.choose t - rejects F G t : ℕ) : ℚ) / (n.choose t : ℚ)) ^ (r + 1) := by
          rw [pow_succ]

private lemma one_sub_pow_le_inv_add {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (r : ℕ) :
    (1 - x) ^ r ≤ 1 / (1 + (r : ℚ) * x) := by
  have hden : 0 < 1 + (r : ℚ) * x := by positivity
  rw [le_div_iff₀ hden]
  have hbern : 1 + (r : ℚ) * x ≤ (1 + x) ^ r := by
    have := one_add_mul_le_pow (show (-2 : ℚ) ≤ x by linarith) r
    simpa [mul_comm] using this
  have hsq : (1 - x) ^ r * (1 + x) ^ r ≤ 1 := by
    rw [← mul_pow]
    have h1 : 1 - x ^ 2 ≤ 1 := by nlinarith
    have h0 : 0 ≤ 1 - x ^ 2 := by nlinarith
    calc ((1 - x) * (1 + x)) ^ r = (1 - x ^ 2) ^ r := by ring
      _ ≤ 1 ^ r := pow_le_pow_left₀ h0 h1 r
      _ = 1 := one_pow r
  calc (1 - x) ^ r * (1 + (r : ℚ) * x)
      ≤ (1 - x) ^ r * (1 + x) ^ r := mul_le_mul_of_nonneg_left hbern (pow_nonneg (by linarith) r)
    _ ≤ 1 := hsq

/-! ### Part 3: `PolynomialSampling F ↔ PolyDensity F ↔ PolyRemoval F` -/

private lemma sampling_iff_density {F : Patterns} (hF : F ≠ []) (hpos : ∀ H ∈ F, 1 ≤ H.1) :
    PolynomialSampling F ↔ PolyDensity F := by
  have ht_pos : 1 ≤ maxOrder F := by
    cases F with
    | nil => exact absurd rfl hF
    | cons H rest => exact maxOrder_pos_of_mem (List.mem_cons_self ..) (hpos H (List.mem_cons_self ..))
  set t := maxOrder F with ht_def
  have hsize : ∀ H ∈ F, H.1 ≤ t := fun H hH => le_maxOrder hH
  constructor
  · rintro ⟨C, a, hC, ha, hspec⟩
    refine ⟨3 * (C + 1) ^ t, a * t, Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos C)), Nat.mul_pos ha ht_pos, ?_⟩
    intro ε hε0 hε1 n htn G hG hfar
    have h1n : 1 ≤ n := ht_pos.trans htn
    have hmain := hspec ε hε0 hε1 n h1n G hG hfar
    set m := min n ⌈(C : ℚ) / ε ^ a⌉₊ with hm_def
    have hmn : m ≤ n := Nat.min_le_left _ _
    have hcnm : 0 < n.choose m := Nat.choose_pos hmn
    have hεa_pos : 0 < ε ^ a := pow_pos hε0 a
    have hm_bound : (m : ℚ) ≤ (C + 1 : ℚ) / ε ^ a := by
      have h1 : (m : ℚ) ≤ (⌈(C : ℚ) / ε ^ a⌉₊ : ℚ) := by exact_mod_cast Nat.min_le_right _ _
      have h2 : (⌈(C : ℚ) / ε ^ a⌉₊ : ℚ) ≤ (C : ℚ) / ε ^ a + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h3 : (1 : ℚ) ≤ 1 / ε ^ a := by
        rw [le_div_iff₀ hεa_pos, one_mul]
        exact pow_le_one₀ hε0.le hε1.le
      calc (m : ℚ) ≤ (C : ℚ) / ε ^ a + 1 := h1.trans h2
        _ ≤ (C : ℚ) / ε ^ a + 1 / ε ^ a := by linarith
        _ = (C + 1 : ℚ) / ε ^ a := by ring
    by_cases htm : t ≤ m
    · have hcov := cover_down F G t m hsize htm
      have h2 : 2 * n.choose m * n.choose t ≤ 3 * (n.choose m * m.choose t * rejects F G t) := by
        calc 2 * n.choose m * n.choose t
            ≤ 3 * rejects F G m * n.choose t := Nat.mul_le_mul_right _ hmain
          _ = 3 * (rejects F G m * n.choose t) := by ring
          _ ≤ 3 * (n.choose m * m.choose t * rejects F G t) := Nat.mul_le_mul_left _ hcov
      have h2' : n.choose m * (2 * n.choose t) ≤ n.choose m * (3 * m.choose t * rejects F G t) := by
        linarith
      have hcancel : 2 * n.choose t ≤ 3 * m.choose t * rejects F G t :=
        Nat.le_of_mul_le_mul_left h2' hcnm
      have hmt : m.choose t ≤ m ^ t := Nat.choose_le_pow m t
      have hnat : n.choose t ≤ 3 * m ^ t * rejects F G t := by
        calc n.choose t ≤ 2 * n.choose t := by omega
          _ ≤ 3 * m.choose t * rejects F G t := hcancel
          _ ≤ 3 * m ^ t * rejects F G t := by nlinarith
      have hq : (n.choose t : ℚ) ≤ 3 * (m : ℚ) ^ t * (rejects F G t : ℚ) := by exact_mod_cast hnat
      have hmpow : (m : ℚ) ^ t ≤ ((C + 1 : ℚ) ^ t) / (ε ^ (a * t)) := by
        calc (m : ℚ) ^ t ≤ ((C + 1 : ℚ) / ε ^ a) ^ t :=
              pow_le_pow_left₀ (by positivity) hm_bound t
          _ = (C + 1 : ℚ) ^ t / (ε ^ a) ^ t := by rw [div_pow]
          _ = (C + 1 : ℚ) ^ t / ε ^ (a * t) := by rw [pow_mul]
      have hεat_pos : 0 < ε ^ (a * t) := pow_pos hε0 (a * t)
      calc ε ^ (a * t) * (n.choose t : ℚ)
          ≤ ε ^ (a * t) * (3 * (m : ℚ) ^ t * (rejects F G t : ℚ)) :=
              mul_le_mul_of_nonneg_left hq hεat_pos.le
        _ ≤ ε ^ (a * t) * (3 * ((C + 1 : ℚ) ^ t / ε ^ (a * t)) * (rejects F G t : ℚ)) := by
              have := mul_le_mul_of_nonneg_left hmpow (show (0 : ℚ) ≤ 3 by norm_num)
              have := mul_le_mul_of_nonneg_right this (show (0 : ℚ) ≤ (rejects F G t : ℚ) by positivity)
              exact mul_le_mul_of_nonneg_left this hεat_pos.le
        _ = (3 * (C + 1) ^ t : ℚ) * (rejects F G t : ℚ) := by
              field_simp
        _ = ((3 * (C + 1) ^ t : ℕ) : ℚ) * (rejects F G t : ℚ) := by push_cast; ring
    · have hmt : m ≤ t := Nat.le_of_not_ge htm
      have hcov := cover_up F G m t hmt htn
      have h2 : 2 * n.choose m * n.choose t ≤ 3 * (n.choose m * rejects F G t) := by
        calc 2 * n.choose m * n.choose t
            ≤ 3 * rejects F G m * n.choose t := Nat.mul_le_mul_right _ hmain
          _ = 3 * (rejects F G m * n.choose t) := by ring
          _ ≤ 3 * (n.choose m * rejects F G t) := Nat.mul_le_mul_left _ hcov
      have h2' : n.choose m * (2 * n.choose t) ≤ n.choose m * (3 * rejects F G t) := by linarith
      have hcancel : n.choose t ≤ 3 * rejects F G t := by
        have := Nat.le_of_mul_le_mul_left h2' hcnm
        omega
      have hεat : ε ^ (a * t) ≤ 1 := pow_le_one₀ hε0.le hε1.le
      have hK : (3 : ℚ) ≤ ((3 * (C + 1) ^ t : ℕ) : ℚ) := by
        have : 1 ≤ (C + 1) ^ t := Nat.one_le_pow t (C + 1) (by omega)
        exact_mod_cast (show 3 ≤ 3 * (C + 1) ^ t by nlinarith)
      calc ε ^ (a * t) * (n.choose t : ℚ)
          ≤ 1 * (n.choose t : ℚ) := mul_le_mul_of_nonneg_right hεat (by positivity)
        _ = (n.choose t : ℚ) := one_mul _
        _ ≤ 3 * (rejects F G t : ℚ) := by exact_mod_cast hcancel
        _ ≤ ((3 * (C + 1) ^ t : ℕ) : ℚ) * (rejects F G t : ℚ) :=
            mul_le_mul_of_nonneg_right hK (by positivity)
  · rintro ⟨K, b, hK, hb, hdens⟩
    refine ⟨(2 * K + 1) * t, b, by nlinarith, hb, ?_⟩
    intro ε hε0 hε1 n h1n G hG hfar
    set m := min n ⌈(((2 * K + 1) * t : ℕ) : ℚ) / ε ^ b⌉₊ with hm_def
    have hmn : m ≤ n := Nat.min_le_left _ _
    have hcontG : Contains F G Set.univ := by
      by_contra hn
      have h := hfar G hG hn
      have he0 : edits G G = 0 := by
        unfold edits
        rw [Nat.card_eq_zero]
        left
        exact ⟨fun ⟨_, _, hne⟩ => hne rfl⟩
      rw [he0, Nat.cast_zero] at h
      have : 0 < ε * (n : ℚ) ^ 2 := by positivity
      linarith
    by_cases hnm : n ≤ m
    · dsimp only
      have hmeq : m = n := le_antisymm hmn hnm
      rw [hmeq, Nat.choose_self]
      have hr : 1 ≤ rejects F G n := by
        classical
        rw [rejects_eq]
        exact card_pos.mpr ⟨(univ : Finset (Fin n)), mem_filter.mpr
          ⟨mem_powersetCard.mpr ⟨Subset.rfl, by rw [card_univ, Fintype.card_fin]⟩,
           by rw [coe_univ]; exact hcontG⟩⟩
      omega
    · have hmlt : m < n := Nat.lt_of_not_ge hnm
      have hmeq : m = ⌈(((2 * K + 1) * t : ℕ) : ℚ) / ε ^ b⌉₊ := by
        exact Nat.min_eq_right (le_of_lt (lt_of_not_ge fun hge => hnm (Nat.le_min.mpr ⟨le_rfl, hge⟩)))
      have hεb_pos : 0 < ε ^ b := pow_pos hε0 b
      have hεb_le : ε ^ b ≤ 1 := pow_le_one₀ hε0.le hε1.le
      have hm_ge : (((2 * K + 1) * t : ℕ) : ℚ) / ε ^ b ≤ (m : ℚ) := by
        rw [hmeq]; exact Nat.le_ceil _
      have htm : t ≤ m := by
        have h1 : (t : ℚ) ≤ (((2 * K + 1) * t : ℕ) : ℚ) := by
          exact_mod_cast (show t ≤ (2 * K + 1) * t by nlinarith)
        have h2 : (((2 * K + 1) * t : ℕ) : ℚ) ≤ (((2 * K + 1) * t : ℕ) : ℚ) / ε ^ b := by
          rw [le_div_iff₀ hεb_pos]
          nlinarith
        exact_mod_cast (h1.trans (h2.trans hm_ge))
      have htn : t ≤ n := htm.trans hmn
      set r := m / t with hr_def
      have hrt_le : r * t ≤ m := Nat.div_mul_le_self m t
      have hrt_n : r * t ≤ n := hrt_le.trans hmn
      have hm_lt : m < (r + 1) * t := by
        have := Nat.div_add_mod m t
        have := Nat.mod_lt m ht_pos
        nlinarith
      have hr_ge : 2 * (K : ℚ) / ε ^ b ≤ (r : ℚ) := by
        have h1 : (((2 * K + 1) * t : ℕ) : ℚ) / ε ^ b < ((r + 1) * t : ℚ) :=
          hm_ge.trans_lt (by exact_mod_cast hm_lt)
        have htq : (0 : ℚ) < (t : ℚ) := by exact_mod_cast ht_pos
        have h2 : (2 * (K : ℚ) + 1) / ε ^ b < (r : ℚ) + 1 := by
          have : (((2 * K + 1) * t : ℕ) : ℚ) / ε ^ b = ((2 * (K : ℚ) + 1) / ε ^ b) * (t : ℚ) := by
            push_cast; ring
          rw [this] at h1
          exact (lt_of_mul_lt_mul_right h1 htq.le)
        have h3 : (1 : ℚ) ≤ 1 / ε ^ b := by
          rw [le_div_iff₀ hεb_pos, one_mul]; exact hεb_le
        rw [add_div] at h2
        linarith
      have hd := hdens ε hε0 hε1 n htn G hG hfar
      have hcnt_pos : (0 : ℚ) < (n.choose t : ℚ) := by exact_mod_cast Nat.choose_pos htn
      have hcnm_pos : (0 : ℚ) < (n.choose m : ℚ) := by exact_mod_cast Nat.choose_pos hmn
      have hcnrt_pos : (0 : ℚ) < (n.choose (r * t) : ℚ) := by exact_mod_cast Nat.choose_pos hrt_n
      set x : ℚ := ε ^ b / (K : ℚ) with hx_def
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℚ) < (K : ℚ))]
        exact hεb_le.trans (by exact_mod_cast hK)
      have hrt_le_choose : rejects F G t ≤ n.choose t := rejects_le_choose F G t
      have ha_t : ((n.choose t - rejects F G t : ℕ) : ℚ) / (n.choose t : ℚ) ≤ 1 - x := by
        rw [Nat.cast_sub hrt_le_choose, sub_div, div_self hcnt_pos.ne']
        have hfrac : x ≤ (rejects F G t : ℚ) / (n.choose t : ℚ) := by
          rw [hx_def, div_le_div_iff₀ (by positivity : (0 : ℚ) < (K : ℚ)) hcnt_pos]
          linarith
        linarith
      have ha_m_le_rt : ((n.choose m - rejects F G m : ℕ) : ℚ) / (n.choose m : ℚ) ≤
          ((n.choose (r * t) - rejects F G (r * t) : ℕ) : ℚ) / (n.choose (r * t) : ℚ) := by
        rw [div_le_div_iff₀ hcnm_pos hcnrt_pos]
        exact_mod_cast avoid_mono F G (r * t) m hrt_le hmn
      have ha_m : ((n.choose m - rejects F G m : ℕ) : ℚ) / (n.choose m : ℚ) ≤ 1 / 3 := by
        calc ((n.choose m - rejects F G m : ℕ) : ℚ) / (n.choose m : ℚ)
            ≤ ((n.choose (r * t) - rejects F G (r * t) : ℕ) : ℚ) / (n.choose (r * t) : ℚ) :=
                ha_m_le_rt
          _ ≤ (((n.choose t - rejects F G t : ℕ) : ℚ) / (n.choose t : ℚ)) ^ r :=
                avoid_mul_le F G t r hrt_n
          _ ≤ (1 - x) ^ r := pow_le_pow_left₀ (by positivity) ha_t r
          _ ≤ 1 / (1 + (r : ℚ) * x) := one_sub_pow_le_inv_add hx0 hx1 r
          _ ≤ 1 / 3 := by
              have hrx : (2 : ℚ) ≤ (r : ℚ) * x := by
                have := mul_le_mul_of_nonneg_right hr_ge hx0
                have hsimp : 2 * (K : ℚ) / ε ^ b * x = 2 := by
                  rw [hx_def]; field_simp
                linarith
              exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      have hrm_le : rejects F G m ≤ n.choose m := rejects_le_choose F G m
      rw [Nat.cast_sub hrm_le, sub_div, div_self hcnm_pos.ne'] at ha_m
      have hq : 2 * (n.choose m : ℚ) ≤ 3 * (rejects F G m : ℚ) := by
        have : (2 : ℚ) / 3 ≤ (rejects F G m : ℚ) / (n.choose m : ℚ) := by linarith
        rw [div_le_div_iff₀ (by norm_num) hcnm_pos] at this
        linarith
      exact_mod_cast hq

private lemma density_iff_removal {F : Patterns} (hF : F ≠ []) (hpos : ∀ H ∈ F, 1 ≤ H.1) :
    PolyDensity F ↔ PolyRemoval F := by
  have ht_pos : 1 ≤ maxOrder F := by
    cases F with
    | nil => exact absurd rfl hF
    | cons H rest => exact maxOrder_pos_of_mem (List.mem_cons_self ..) (hpos H (List.mem_cons_self ..))
  set t := maxOrder F with ht_def
  constructor
  · rintro ⟨K, b, hK, hb, hdens⟩
    refine ⟨2 ^ b * K, b, Nat.mul_pos (Nat.pow_pos (by decide)) hK, hb, ?_⟩
    intro n htn G hG d hd1 hdn hdist
    have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (ht_pos.trans htn)
    have hn2_pos : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
    set ε : ℚ := (2 * (d : ℚ) - 1) / (2 * (n : ℚ) ^ 2) with hε_def
    have hε0 : 0 < ε := by
      rw [hε_def]
      apply div_pos
      · have : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd1
        linarith
      · positivity
    have hε1 : ε < 1 := by
      rw [hε_def, div_lt_one (by positivity)]
      have : (d : ℚ) ≤ (n : ℚ) ^ 2 := by exact_mod_cast hdn
      linarith
    have hfar : Far F G ε := by
      intro H hH hfree
      have hdH : (d : ℚ) ≤ (edits G H : ℚ) := by exact_mod_cast hdist H hH hfree
      have he : ε * (n : ℚ) ^ 2 = (d : ℚ) - 1 / 2 := by
        rw [hε_def]; field_simp
      linarith
    have hd_ineq := hdens ε hε0 hε1 n htn G hG hfar
    have hε_lb : (d : ℚ) / (2 * (n : ℚ) ^ 2) ≤ ε := by
      rw [hε_def]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd1
      linarith
    have hpow_lb : ((d : ℚ) / (2 * (n : ℚ) ^ 2)) ^ b ≤ ε ^ b :=
      pow_le_pow_left₀ (by positivity) hε_lb b
    have hq : ((d : ℚ) / (2 * (n : ℚ) ^ 2)) ^ b * (n.choose t : ℚ) ≤
        (K : ℚ) * (rejects F G t : ℚ) :=
      (mul_le_mul_of_nonneg_right hpow_lb (by positivity)).trans hd_ineq
    rw [div_pow, mul_pow, ← pow_mul] at hq
    have hq2 : (d : ℚ) ^ b * (n.choose t : ℚ) ≤
        (2 : ℚ) ^ b * (n : ℚ) ^ (2 * b) * ((K : ℚ) * (rejects F G t : ℚ)) := by
      have hden : (0 : ℚ) < (2 : ℚ) ^ b * (n : ℚ) ^ (2 * b) := by positivity
      rwa [div_mul_eq_mul_div, div_le_iff₀ hden, mul_comm ((K : ℚ) * _)] at hq
    have hq3 : ((d ^ b * n.choose t : ℕ) : ℚ) ≤
        ((2 ^ b * K * n ^ (2 * b) * rejects F G t : ℕ) : ℚ) := by
      push_cast; linarith
    exact_mod_cast hq3
  · rintro ⟨K, b, hK, hb, hrem⟩
    refine ⟨K, b, hK, hb, ?_⟩
    intro ε hε0 hε1 n htn G hG hfar
    have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (ht_pos.trans htn)
    have hn2_pos : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
    set d := ⌈ε * (n : ℚ) ^ 2⌉₊ with hd_def
    have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hle : ε * (n : ℚ) ^ 2 ≤ (d : ℚ) := Nat.le_ceil _
      rw [h0, Nat.cast_zero] at hle
      have : 0 < ε * (n : ℚ) ^ 2 := by positivity
      linarith)
    have hdn : d ≤ n ^ 2 := by
      rw [hd_def]
      exact Nat.ceil_le.mpr (by push_cast; nlinarith)
    have hdist : ∀ H : Matrix n, Simple H → ¬ Contains F H Set.univ → d ≤ edits G H := by
      intro H hH hfree
      exact Nat.ceil_le.mpr (hfar H hH hfree).le
    have hr : (d ^ b * n.choose t : ℚ) ≤ (K * n ^ (2 * b) * rejects F G t : ℚ) := by
      exact_mod_cast hrem n htn G hG d hd1 hdn hdist
    have hε_ub : ε ≤ (d : ℚ) / (n : ℚ) ^ 2 := by
      rw [le_div_iff₀ hn2_pos]; exact Nat.le_ceil _
    have hpow : ε ^ b ≤ (d : ℚ) ^ b / (n : ℚ) ^ (2 * b) := by
      calc ε ^ b ≤ ((d : ℚ) / (n : ℚ) ^ 2) ^ b := pow_le_pow_left₀ hε0.le hε_ub b
        _ = (d : ℚ) ^ b / (n : ℚ) ^ (2 * b) := by rw [div_pow, ← pow_mul]
    calc ε ^ b * (n.choose t : ℚ)
        ≤ (d : ℚ) ^ b / (n : ℚ) ^ (2 * b) * (n.choose t : ℚ) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = ((d : ℚ) ^ b * (n.choose t : ℚ)) / (n : ℚ) ^ (2 * b) := by ring
      _ ≤ ((K : ℚ) * (n : ℚ) ^ (2 * b) * (rejects F G t : ℚ)) / (n : ℚ) ^ (2 * b) := by
            exact div_le_div_of_nonneg_right hr (by positivity)
      _ = (K : ℚ) * (rejects F G t : ℚ) := by field_simp

private lemma sampling_iff_removal {F : Patterns} (hF : F ≠ []) (hpos : ∀ H ∈ F, 1 ≤ H.1) :
    PolynomialSampling F ↔ PolyRemoval F :=
  (sampling_iff_density hF hpos).trans (density_iff_removal hF hpos)

/-! ### Part 4: Unconditional proofs for trivial families -/

private lemma polySampling_nil : PolynomialSampling [] := by
  refine ⟨1, 1, le_rfl, le_rfl, ?_⟩
  intro ε hε0 _ n h1n G hG hfar
  exfalso
  have h := hfar G hG (by rintro ⟨H, hH, _⟩; cases hH)
  have he0 : edits G G = 0 := by
    unfold edits; rw [Nat.card_eq_zero]; left; exact ⟨fun ⟨_, _, hne⟩ => hne rfl⟩
  rw [he0, Nat.cast_zero] at h
  have : 0 < ε * (n : ℚ) ^ 2 := by positivity
  linarith

private lemma polySampling_of_order_le_one {F : Patterns}
    (hsimp : ∀ H ∈ F, Simple H.2) (hle : ∃ H ∈ F, H.1 ≤ 1) :
    PolynomialSampling F := by
  obtain ⟨H, hH, hH1⟩ := hle
  refine ⟨1, 1, le_rfl, le_rfl, ?_⟩
  intro ε hε0 hε1 n h1n G hG _
  have hm_pos : 1 ≤ min n ⌈(1 : ℚ) / ε ^ 1⌉₊ := by
    apply le_min h1n
    exact Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hle : (1 : ℚ) / ε ^ 1 ≤ (⌈(1 : ℚ) / ε ^ 1⌉₊ : ℚ) := Nat.le_ceil _
      rw [h0, Nat.cast_zero] at hle
      have : 0 < (1 : ℚ) / ε ^ 1 := by positivity
      linarith)
  set m := min n ⌈(1 : ℚ) / ε ^ 1⌉₊
  have hr : rejects F G m = n.choose m := by
    classical
    rw [rejects_eq]
    have hall : ∀ S ∈ (univ : Finset (Fin n)).powersetCard m, Contains F G (↑S : Set (Fin n)) := by
      intro S hS
      have hSc : S.card = m := (mem_powersetCard.mp hS).2
      have hSne : S.Nonempty := card_pos.mp (hSc.symm ▸ hm_pos)
      obtain ⟨v, hv⟩ := hSne
      refine ⟨H, hH, fun _ => v, ?_, fun _ => mem_coe.mpr hv, ?_⟩
      · intro i j _
        exact Fin.ext (by omega)
      · intro i j
        have hi : i = j := Fin.ext (by omega)
        subst hi
        rw [(hsimp H hH).1 i, hG.1 v]
    rw [filter_true_of_mem hall, card_powersetCard, card_univ, Fintype.card_fin]
  dsimp only
  change 2 * n.choose m ≤ 3 * rejects F G m
  rw [hr]; omega

private lemma edits_le_sq {n : ℕ} (G H : Matrix n) : edits G H ≤ n ^ 2 := by
  unfold edits
  rw [Nat.card_eq_fintype_card]
  calc Fintype.card {p : Fin n × Fin n // p.1 < p.2 ∧ G p.1 p.2 ≠ H p.1 p.2}
      ≤ Fintype.card (Fin n × Fin n) := Fintype.card_subtype_le _
    _ = n ^ 2 := by simp [sq]

private lemma card_pairs_subset {n : ℕ} (t : ℕ) (S : Finset (Fin n)) (hS : S.card = t) :
    (S.powersetCard 2).card = t.choose 2 := by
  rw [card_powersetCard, hS]

private lemma polyRemoval_of_order_two {F : Patterns}
    (hsimp : ∀ H ∈ F, Simple H.2) (hpos : ∀ H ∈ F, 1 ≤ H.1)
    (h2 : ∃ H ∈ F, H.1 = 2) : PolyRemoval F := by
  obtain ⟨H, hH, hH2⟩ := h2
  have ht2 : 2 ≤ maxOrder F := hH2 ▸ le_maxOrder hH
  set t := maxOrder F
  -- Helper: double counting pairs e of size 2 with a given predicate P(e) contained in t-subsets
  have pair_double_count :
      ∀ (n : ℕ) (hnt : t ≤ n) (G : Matrix n) (P : Finset (Fin n) → Prop)
        [DecidablePred P],
        (∀ e : Finset (Fin n), e.card = 2 → P e → Contains F G (↑e : Set (Fin n))) →
        ((univ.powersetCard 2).filter P).card * n.choose t ≤
          n ^ 2 * rejects F G t := by
    classical
    intro n hnt G P _ hP
    let E : Finset (Finset (Fin n)) := ((univ : Finset (Fin n)).powersetCard 2).filter P
    let R : Finset (Finset (Fin n)) := ((univ : Finset (Fin n)).powersetCard t).filter
      fun S : Finset (Fin n) => Contains F G (↑S : Set (Fin n))
    let D := E.biUnion fun e => (((univ : Finset (Fin n)).powersetCard t).filter fun S : Finset (Fin n) => e ⊆ S).image fun S => (e, S)
    have hD_left : D.card = E.card * (n - 2).choose (t - 2) := by
      rw [card_biUnion]
      · calc ∑ e ∈ E, ((((univ : Finset (Fin n)).powersetCard t).filter fun S : Finset (Fin n) => e ⊆ S).image fun S => (e, S)).card
            = ∑ e ∈ E, (((univ : Finset (Fin n)).powersetCard t).filter fun S : Finset (Fin n) => e ⊆ S).card := by
              refine sum_congr rfl fun e _ => card_image_of_injective _ ?_
              intro x y h; exact (Prod.mk.inj h).2
          _ = ∑ _e ∈ E, (n - 2).choose (t - 2) := by
              refine sum_congr rfl fun e he => ?_
              have hec : e.card = 2 := (mem_powersetCard.mp (mem_filter.mp he).1).2
              simpa [hec] using card_superset_in_powersetCard e t (hec.trans_le ht2)
          _ = E.card * (n - 2).choose (t - 2) := by simp
      · intro e₁ _ e₂ _ hne
        refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
        obtain ⟨_, _, rfl⟩ := mem_image.mp hp₁
        obtain ⟨_, _, h⟩ := mem_image.mp hp₂
        exact hne (Prod.mk.inj h).1.symm
    have hD_sub : D ⊆ R.biUnion fun S : Finset (Fin n) => (Finset.powersetCard 2 S).image fun e => (e, S) := by
      intro p hp
      obtain ⟨e, he, hpe⟩ := mem_biUnion.mp hp
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hpe
      obtain ⟨he2, heP⟩ := mem_filter.mp he
      obtain ⟨hSt, heS⟩ := mem_filter.mp hS
      have hScont : Contains F G (↑S : Set (Fin n)) :=
        contains_mono F G (Finset.coe_subset.mpr heS) (hP e (mem_powersetCard.mp he2).2 heP)
      exact mem_biUnion.mpr ⟨S, mem_filter.mpr ⟨hSt, hScont⟩,
        mem_image.mpr ⟨e, mem_powersetCard.mpr ⟨heS, (mem_powersetCard.mp he2).2⟩, rfl⟩⟩
    have hD_right : D.card ≤ R.card * t.choose 2 := by
      calc D.card ≤ (R.biUnion fun S : Finset (Fin n) => (Finset.powersetCard 2 S).image fun e => (e, S)).card :=
            card_le_card hD_sub
        _ ≤ ∑ S ∈ R, ((Finset.powersetCard 2 S).image fun e => (e, S)).card := card_biUnion_le
        _ ≤ ∑ S ∈ R, (Finset.powersetCard 2 S).card := sum_le_sum fun _ _ => card_image_le
        _ = ∑ _S ∈ R, t.choose 2 := by
            refine sum_congr rfl fun S hS => card_pairs_subset t S (mem_powersetCard.mp (mem_filter.mp hS).1).2
        _ = R.card * t.choose 2 := by simp
    have hbase : E.card * (n - 2).choose (t - 2) ≤ R.card * t.choose 2 := hD_left ▸ hD_right
    have hcm : n.choose 2 * (n - 2).choose (t - 2) = n.choose t * t.choose 2 :=
      (Nat.choose_mul ht2).symm
    have hpos_t2 : 0 < t.choose 2 := Nat.choose_pos ht2
    have hn2 : n.choose 2 ≤ n ^ 2 := Nat.choose_le_pow n 2
    have hmul : E.card * n.choose t * t.choose 2 ≤ n ^ 2 * R.card * t.choose 2 := by
      calc E.card * n.choose t * t.choose 2
          = E.card * (n.choose t * t.choose 2) := by ring
        _ = E.card * (n.choose 2 * (n - 2).choose (t - 2)) := by rw [← hcm]
        _ = n.choose 2 * (E.card * (n - 2).choose (t - 2)) := by ring
        _ ≤ n.choose 2 * (R.card * t.choose 2) := Nat.mul_le_mul_left _ hbase
        _ ≤ n ^ 2 * (R.card * t.choose 2) := Nat.mul_le_mul_right _ hn2
        _ = n ^ 2 * R.card * t.choose 2 := by ring
    rw [rejects_eq]
    exact Nat.le_of_mul_le_mul_right hmul hpos_t2
  -- Split on whether H is K_2 or E_2
  let i0 : Fin H.1 := ⟨0, by omega⟩
  let i1 : Fin H.1 := ⟨1, by omega⟩
  have h01_ne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hH_val : ∀ i j : Fin H.1, i ≠ j → H.2 i j = H.2 i0 i1 := by
    intro i j hij
    have hi : i.val = 0 ∨ i.val = 1 := by omega
    have hj : j.val = 0 ∨ j.val = 1 := by omega
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact absurd (Fin.ext (hi.trans hj.symm)) hij
    · have h1 : i = i0 := Fin.ext (by simpa [i0] using hi)
      have h2 : j = i1 := Fin.ext (by simpa [i1] using hj)
      rw [h1, h2]
    · rw [(hsimp H hH).2 i j]
      have h1 : j = i0 := Fin.ext (by simpa [i0] using hj)
      have h2 : i = i1 := Fin.ext (by simpa [i1] using hi)
      rw [h1, h2]
    · exact absurd (Fin.ext (hi.trans hj.symm)) hij
  refine ⟨1, 1, le_rfl, le_rfl, ?_⟩
  intro n htn G hG d hd1 hdn hdist
  simp only [pow_one, one_mul, mul_one]
  let b := H.2 i0 i1
  let constG : Matrix n := fun i j => if i = j then false else !b
  have hconst_simp : Simple constG := by
    constructor
    · intro i; simp [constG]
    · intro i j; by_cases h : i = j <;> simp [constG, h, eq_comm]
  by_cases hcf : ¬ Contains F constG Set.univ
  · have hd_le : d ≤ edits G constG := hdist constG hconst_simp hcf
    classical
    let P : Finset (Fin n) → Prop := fun e => ∃ u ∈ e, ∃ v ∈ e, u < v ∧ G u v = b
    have hP_cont : ∀ e : Finset (Fin n), e.card = 2 → P e → Contains F G (↑e : Set (Fin n)) := by
      rintro e _ ⟨u, hu, v, hv, huv, hGuv⟩
      let f : Fin H.1 → Fin n := fun i => if i = i0 then u else v
      have hfinj : Function.Injective f := by
        intro x y hxy
        by_cases hx : x = i0 <;> by_cases hy : y = i0
        · exact hx.trans hy.symm
        · simp [f, hx, hy] at hxy; exact absurd hxy huv.ne
        · simp [f, hx, hy] at hxy; exact absurd hxy.symm huv.ne
        · exact Fin.ext (by
            have : x.val ≠ 0 := fun h => hx (Fin.ext h)
            have : y.val ≠ 0 := fun h => hy (Fin.ext h)
            omega)
      refine ⟨H, hH, f, hfinj, ?_, ?_⟩
      · intro i; by_cases hi : i = i0 <;> simp [f, hi, hu, hv]
      · intro x y
        by_cases hxy : x = y
        · subst hxy; rw [(hsimp H hH).1 x, hG.1 (f x)]
        · rw [hH_val x y hxy]
          by_cases hx : x = i0
          · have hy : y ≠ i0 := fun h => hxy (hx.trans h.symm)
            simp [f, hx, hy, hGuv, b]
          · have hy : y = i0 := by
              by_contra hy0
              apply hxy; exact Fin.ext (by
                have : x.val ≠ 0 := fun h => hx (Fin.ext h)
                have : y.val ≠ 0 := fun h => hy0 (Fin.ext h)
                omega)
            simp [f, hx, hy, hG.2 v u, hGuv, b]
    have hed_le : edits G constG ≤ ((univ.powersetCard 2).filter P).card := by
      unfold edits
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine Finset.card_le_card_of_injOn (fun p => ({p.1, p.2} : Finset (Fin n))) ?_ ?_
      · intro p hp
        obtain ⟨hlt, hne⟩ := (mem_filter.mp hp).2
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, card_pair hlt.ne⟩, ?_⟩
        refine ⟨p.1, by simp, p.2, by simp, hlt, ?_⟩
        simp only [constG, if_neg hlt.ne] at hne
        cases hgv : G p.1 p.2 <;> cases hb : b <;> simp_all
      · intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        have hlt₁ := (mem_filter.mp hp₁).2.1
        have hlt₂ := (mem_filter.mp hp₂).2.1
        have h1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ by simp
        have h2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ by simp
        simp only [mem_insert, mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hlt₁.ne
        · exact Prod.ext h1 h2
        · exact absurd (h1 ▸ h2 ▸ hlt₁) (not_lt.mpr hlt₂.le)
        · exact absurd (h1.trans h2.symm) hlt₁.ne
    calc d * n.choose t
        ≤ ((univ.powersetCard 2).filter P).card * n.choose t :=
            Nat.mul_le_mul_right _ (hd_le.trans hed_le)
      _ ≤ n ^ 2 * rejects F G t := pair_double_count n htn G P hP_cont
  · push_neg at hcf
    obtain ⟨H', hH', f', hfinj', _, hpres'⟩ := hcf
    have hH'_const : ∀ i j : Fin H'.1, i ≠ j → H'.2 i j = !b := by
      intro i j hij
      rw [hpres' i j]
      simp [constG, hfinj'.ne hij]
    have hr : rejects F G t = n.choose t := by
      classical
      rw [rejects_eq]
      have hall : ∀ S ∈ (univ : Finset (Fin n)).powersetCard t, Contains F G (↑S : Set (Fin n)) := by
        intro S hS
        have hSc : S.card = t := (mem_powersetCard.mp hS).2
        by_cases hpair : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ G u v = b
        · obtain ⟨u, hu, v, hv, huv, hGuv⟩ := hpair
          let f : Fin H.1 → Fin n := fun i => if i = i0 then u else v
          have hfinj : Function.Injective f := by
            intro x y hxy
            by_cases hx : x = i0 <;> by_cases hy : y = i0
            · exact hx.trans hy.symm
            · simp [f, hx, hy] at hxy; exact absurd hxy huv
            · simp [f, hx, hy] at hxy; exact absurd hxy.symm huv
            · exact Fin.ext (by
                have : x.val ≠ 0 := fun h => hx (Fin.ext h)
                have : y.val ≠ 0 := fun h => hy (Fin.ext h)
                omega)
          refine ⟨H, hH, f, hfinj, fun i => by by_cases hi : i = i0 <;> simp [f, hi, hu, hv], ?_⟩
          intro x y
          by_cases hxy : x = y
          · subst hxy; rw [(hsimp H hH).1 x, hG.1 (f x)]
          · rw [hH_val x y hxy]
            by_cases hx : x = i0
            · have hy : y ≠ i0 := fun h => hxy (hx.trans h.symm)
              simp [f, hx, hy, hGuv, b]
            · have hy : y = i0 := by
                by_contra hy0; apply hxy; exact Fin.ext (by
                  have : x.val ≠ 0 := fun h => hx (Fin.ext h)
                  have : y.val ≠ 0 := fun h => hy0 (Fin.ext h)
                  omega)
              simp [f, hx, hy, hG.2 v u, hGuv, b]
        · push_neg at hpair
          have hlen : H'.1 ≤ S.card := (le_maxOrder hH').trans_eq hSc.symm
          obtain ⟨g, hginj, hgS⟩ : ∃ g : Fin H'.1 → Fin n, Function.Injective g ∧ ∀ i, g i ∈ S := by
            have := Function.Embedding.nonempty_of_card_le
              (show Fintype.card (Fin H'.1) ≤ Fintype.card S by simpa [Fintype.card_coe] using hlen)
            obtain ⟨e⟩ := this
            exact ⟨fun i => (e i).val, fun x y h => e.injective (Subtype.ext h), fun i => (e i).2⟩
          refine ⟨H', hH', g, hginj, hgS, ?_⟩
          intro x y
          by_cases hxy : x = y
          · subst hxy; rw [(hsimp H' hH').1 x, hG.1 (g x)]
          · rw [hH'_const x y hxy]
            have hne := hpair (g x) (hgS x) (g y) (hgS y) (hginj.ne hxy)
            cases hgv : G (g x) (g y) <;> cases hb : b <;> simp_all
      rw [filter_true_of_mem hall, card_powersetCard, card_univ, Fintype.card_fin]
    rw [hr]
    exact Nat.mul_le_mul_right _ hdn

private lemma ramsey_exists : ∀ r s : ℕ, ∃ R : ℕ,
    ∀ (n : ℕ) (G : Matrix n), Simple G → ∀ S : Finset (Fin n), R ≤ S.card →
      (∃ f : Fin r → Fin n, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
        ∀ i j, i ≠ j → G (f i) (f j) = true) ∨
      (∃ f : Fin s → Fin n, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
        ∀ i j, i ≠ j → G (f i) (f j) = false) := by
  intro r s
  induction hsum : r + s generalizing r s with
  | zero =>
    obtain ⟨rfl, rfl⟩ : r = 0 ∧ s = 0 := by omega
    exact ⟨0, fun _ _ _ _ _ => Or.inl ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
  | succ k ih =>
    cases r with
    | zero =>
      exact ⟨0, fun _ _ _ _ _ => Or.inl ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
    | succ r =>
      cases s with
      | zero =>
        exact ⟨0, fun _ _ _ _ _ => Or.inr ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
      | succ s =>
        obtain ⟨R₁, hR₁⟩ := ih r (s + 1) (by omega)
        obtain ⟨R₂, hR₂⟩ := ih (r + 1) s (by omega)
        refine ⟨R₁ + R₂ + 1, ?_⟩
        intro n G hG S hS
        classical
        have hSne : S.Nonempty := card_pos.mp (by omega)
        obtain ⟨v, hv⟩ := hSne
        let S' := S.erase v
        let N := S'.filter fun u => G v u = true
        let M := S'.filter fun u => G v u = false
        have hpart : N.card + M.card = S'.card := by
          have hM : M = S'.filter fun u => ¬ G v u = true := by
            ext u; simp [M]
          rw [hM]
          exact card_filter_add_card_filter_not (s := S') (p := fun u => G v u = true)
        have hS'card : S'.card = S.card - 1 := card_erase_of_mem hv
        have hor : R₁ ≤ N.card ∨ R₂ ≤ M.card := by omega
        rcases hor with hN | hM
        · rcases hR₁ n G hG N hN with ⟨f, hfinj, hfN, hftrue⟩ | hbad
          · left
            refine ⟨Fin.cons v f, ?_, ?_, ?_⟩
            · intro i j hij
              refine Fin.cases ?_ ?_ i hij
              · refine Fin.cases (fun _ => rfl) ?_ j
                intro j' h; simp only [Fin.cons_zero, Fin.cons_succ] at h
                exact absurd (h ▸ (mem_erase.mp (mem_filter.mp (hfN j')).1).1) (by simp)
              · intro i'
                refine Fin.cases ?_ ?_ j
                · intro h; simp only [Fin.cons_zero, Fin.cons_succ] at h
                  exact absurd (h.symm ▸ (mem_erase.mp (mem_filter.mp (hfN i')).1).1) (by simp)
                · intro j' h; simp only [Fin.cons_succ] at h
                  exact congrArg Fin.succ (hfinj h)
            · intro i
              refine Fin.cases hv ?_ i
              intro i'; exact mem_of_mem_erase (mem_filter.mp (hfN i')).1
            · intro i j hij
              refine Fin.cases ?_ ?_ i hij
              · refine Fin.cases (fun h => absurd rfl h) ?_ j
                intro j' _; simp only [Fin.cons_zero, Fin.cons_succ]
                exact (mem_filter.mp (hfN j')).2
              · intro i'
                refine Fin.cases ?_ ?_ j
                · intro _; simp only [Fin.cons_zero, Fin.cons_succ]
                  rw [hG.2]; exact (mem_filter.mp (hfN i')).2
                · intro j' h; simp only [Fin.cons_succ]
                  exact hftrue i' j' (fun he => h (congrArg Fin.succ he))
          · right
            obtain ⟨f, hfinj, hfN, hffalse⟩ := hbad
            exact ⟨f, hfinj, fun i => mem_of_mem_erase (mem_filter.mp (hfN i)).1, hffalse⟩
        · rcases hR₂ n G hG M hM with hgood | ⟨f, hfinj, hfM, hffalse⟩
          · left
            obtain ⟨f, hfinj, hfM, hftrue⟩ := hgood
            exact ⟨f, hfinj, fun i => mem_of_mem_erase (mem_filter.mp (hfM i)).1, hftrue⟩
          · right
            refine ⟨Fin.cons v f, ?_, ?_, ?_⟩
            · intro i j hij
              refine Fin.cases ?_ ?_ i hij
              · refine Fin.cases (fun _ => rfl) ?_ j
                intro j' h; simp only [Fin.cons_zero, Fin.cons_succ] at h
                exact absurd (h ▸ (mem_erase.mp (mem_filter.mp (hfM j')).1).1) (by simp)
              · intro i'
                refine Fin.cases ?_ ?_ j
                · intro h; simp only [Fin.cons_zero, Fin.cons_succ] at h
                  exact absurd (h.symm ▸ (mem_erase.mp (mem_filter.mp (hfM i')).1).1) (by simp)
                · intro j' h; simp only [Fin.cons_succ] at h
                  exact congrArg Fin.succ (hfinj h)
            · intro i
              refine Fin.cases hv ?_ i
              intro i'; exact mem_of_mem_erase (mem_filter.mp (hfM i')).1
            · intro i j hij
              refine Fin.cases ?_ ?_ i hij
              · refine Fin.cases (fun h => absurd rfl h) ?_ j
                intro j' _; simp only [Fin.cons_zero, Fin.cons_succ]
                exact (mem_filter.mp (hfM j')).2
              · intro i'
                refine Fin.cases ?_ ?_ j
                · intro _; simp only [Fin.cons_zero, Fin.cons_succ]
                  rw [hG.2]; exact (mem_filter.mp (hfM i')).2
                · intro j' h; simp only [Fin.cons_succ]
                  exact hffalse i' j' (fun he => h (congrArg Fin.succ he))

private lemma polyRemoval_of_clique_and_indep {F : Patterns}
    (hsimp : ∀ H ∈ F, Simple H.2) (hpos : ∀ H ∈ F, 1 ≤ H.1)
    (hcl : ∃ H ∈ F, ∀ i j, i ≠ j → H.2 i j = true)
    (hind : ∃ H ∈ F, ∀ i j, H.2 i j = false) : PolyRemoval F := by
  obtain ⟨Hc, hHc, hHc_true⟩ := hcl
  obtain ⟨Hi, hHi, hHi_false⟩ := hind
  obtain ⟨R₀, hR₀⟩ := ramsey_exists Hc.1 Hi.1
  set t := maxOrder F
  have ht_pos : 1 ≤ t := maxOrder_pos_of_mem hHc (hpos Hc hHc)
  set R := max t R₀
  have htR : t ≤ R := le_max_left _ _
  have hsize : ∀ H ∈ F, H.1 ≤ t := fun H hH => le_maxOrder hH
  have hR_cont : ∀ (n : ℕ) (G : Matrix n), Simple G → ∀ S : Finset (Fin n), S.card = R →
      Contains F G (↑S : Set (Fin n)) := by
    intro n G hG S hSc
    rcases hR₀ n G hG S ((le_max_right t R₀).trans_eq hSc.symm) with
      ⟨f, hfinj, hfS, hft⟩ | ⟨f, hfinj, hfS, hff⟩
    · refine ⟨Hc, hHc, f, hfinj, hfS, ?_⟩
      intro i j
      by_cases hij : i = j
      · subst hij; rw [(hsimp Hc hHc).1 i, hG.1 (f i)]
      · rw [hHc_true i j hij, hft i j hij]
    · refine ⟨Hi, hHi, f, hfinj, hfS, ?_⟩
      intro i j
      by_cases hij : i = j
      · subst hij; rw [(hsimp Hi hHi).1 i, hG.1 (f i)]
      · rw [hHi_false i j, hff i j hij]
  refine ⟨R.choose t, 1, Nat.choose_pos htR, le_rfl, ?_⟩
  intro n htn G hG d hd1 hdn hdist
  simp only [pow_one, mul_one]
  by_cases hRn : R ≤ n
  · have hrejR : rejects F G R = n.choose R := by
      classical
      rw [rejects_eq]
      rw [filter_true_of_mem fun S hS => hR_cont n G hG S (mem_powersetCard.mp hS).2,
        card_powersetCard, card_univ, Fintype.card_fin]
    have hcov := cover_down F G t R hsize htR
    rw [hrejR] at hcov
    have hposR : 0 < n.choose R := Nat.choose_pos hRn
    have hcancel : n.choose t ≤ R.choose t * rejects F G t := by
      have : n.choose R * n.choose t ≤ n.choose R * (R.choose t * rejects F G t) := by linarith
      exact Nat.le_of_mul_le_mul_left this hposR
    calc d * n.choose t
        ≤ n ^ 2 * n.choose t := Nat.mul_le_mul_right _ hdn
      _ ≤ n ^ 2 * (R.choose t * rejects F G t) := Nat.mul_le_mul_left _ hcancel
      _ = R.choose t * n ^ 2 * rejects F G t := by ring
  · have hnR : n ≤ R := Nat.le_of_not_ge hRn
    have hcontG : Contains F G Set.univ := by
      by_contra hn
      have := hdist G hG hn
      have he0 : edits G G = 0 := by
        unfold edits; rw [Nat.card_eq_zero]; left; exact ⟨fun ⟨_, _, hne⟩ => hne rfl⟩
      omega
    obtain ⟨T, -, hTc, hTcont⟩ := exists_small_witness F G univ t hsize (by simpa using htn) (by simpa using hcontG)
    have hrej1 : 1 ≤ rejects F G t := by
      classical
      rw [rejects_eq]
      exact card_pos.mpr ⟨T, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ T, hTc⟩, hTcont⟩⟩
    have hch : n.choose t ≤ R.choose t := Nat.choose_le_choose t hnR
    calc d * n.choose t
        ≤ n ^ 2 * R.choose t := Nat.mul_le_mul hdn hch
      _ ≤ n ^ 2 * R.choose t * rejects F G t := Nat.le_mul_of_pos_right _ hrej1
      _ = R.choose t * n ^ 2 * rejects F G t := by ring

/-! ### Part 5: Computable wrapper and dispatch -/

private def isCliqueEntry (p : ℕ × List Bool) : Bool :=
  (p.2.length == p.1 * p.1) &&
    (List.range p.1).all fun i =>
      (List.range p.1).all fun j =>
        if i == j then !(p.2[i * p.1 + j]?.getD true)
        else p.2[i * p.1 + j]?.getD false

private def isIndepEntry (p : ℕ × List Bool) : Bool :=
  (p.2.length == p.1 * p.1) && p.2.all (!·)

private def isTrivial (inp : Input) : Bool :=
  inp.isEmpty || inp.any (fun p => decide (p.1 ≤ 2)) ||
    (inp.any isCliqueEntry && inp.any isIndepEntry)

private lemma primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α × β → Bool}
    (hl : Primrec l) (hp : Primrec p) :
    Primrec (fun a => (l a).all (fun b => p (a, b))) := by
  have : (fun a => (l a).all (fun b => p (a, b))) =
      fun a => (l a).foldr (fun b acc => p (a, b) && acc) true := by
    ext a
    induction l a with
    | nil => rfl
    | cons x xs ih => simp [List.all_cons, List.foldr_cons, ih]
  rw [this]
  exact Primrec.list_foldr hl (Primrec.const true)
    (Primrec.to₂ (Primrec.and.comp
      (hp.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)))

private lemma primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {p : α × β → Bool}
    (hl : Primrec l) (hp : Primrec p) :
    Primrec (fun a => (l a).any (fun b => p (a, b))) := by
  have : (fun a => (l a).any (fun b => p (a, b))) =
      fun a => !((l a).all (fun b => !(p (a, b)))) := by
    ext a
    induction l a with
    | nil => rfl
    | cons x xs ih => simp [List.any_cons, List.all_cons, ih]
  rw [this]
  exact Primrec.not.comp (primrec_list_all hl (Primrec.not.comp hp))

private lemma primrec_isIndepEntry : Primrec isIndepEntry := by
  unfold isIndepEntry
  refine Primrec.and.comp ?_ ?_
  · exact Primrec.beq.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.nat_mul.comp Primrec.fst Primrec.fst)
  · exact primrec_list_all Primrec.snd (Primrec.not.comp Primrec.snd)

private lemma primrec_isCliqueEntry : Primrec isCliqueEntry := by
  unfold isCliqueEntry
  have hget : Primrec (fun x : ((ℕ × List Bool) × ℕ) × ℕ =>
      x.1.1.2[x.1.2 * x.1.1.1 + x.2]?) :=
    Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        Primrec.snd)
  have hdiag : Primrec (fun x : ((ℕ × List Bool) × ℕ) × ℕ =>
      !(x.1.1.2[x.1.2 * x.1.1.1 + x.2]?.getD true)) :=
    Primrec.not.comp (Primrec.option_getD.comp hget (Primrec.const true))
  have hoff : Primrec (fun x : ((ℕ × List Bool) × ℕ) × ℕ =>
      x.1.1.2[x.1.2 * x.1.1.1 + x.2]?.getD false) :=
    Primrec.option_getD.comp hget (Primrec.const false)
  have hcond : Primrec (fun x : ((ℕ × List Bool) × ℕ) × ℕ =>
      if x.1.2 == x.2 then !(x.1.1.2[x.1.2 * x.1.1.1 + x.2]?.getD true)
      else x.1.1.2[x.1.2 * x.1.1.1 + x.2]?.getD false) := by
    refine (Primrec.cond (Primrec.beq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) hdiag hoff).of_eq ?_
    intro x
    cases (x.1.2 == x.2) <;> rfl
  have hinner : Primrec (fun y : (ℕ × List Bool) × ℕ =>
      (List.range y.1.1).all fun j =>
        if y.2 == j then !(y.1.2[y.2 * y.1.1 + j]?.getD true)
        else y.1.2[y.2 * y.1.1 + j]?.getD false) :=
    primrec_list_all (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) hcond
  have houter : Primrec (fun p : ℕ × List Bool =>
      (List.range p.1).all fun i =>
        (List.range p.1).all fun j =>
          if i == j then !(p.2[i * p.1 + j]?.getD true)
          else p.2[i * p.1 + j]?.getD false) :=
    primrec_list_all (Primrec.list_range.comp Primrec.fst) hinner
  exact Primrec.and.comp
    (Primrec.beq.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.nat_mul.comp Primrec.fst Primrec.fst))
    houter

private lemma computable_isTrivial : Computable isTrivial := by
  have hprim : Primrec isTrivial := by
    unfold isTrivial
    have h1 : Primrec (fun inp : Input => inp.isEmpty) :=
      Primrec.beq.comp Primrec.list_length (Primrec.const 0) |>.of_eq fun inp => by
        cases inp <;> simp
    have h2 : Primrec (fun inp : Input => inp.any fun p => decide (p.1 ≤ 2)) :=
      primrec_list_any Primrec.id
        (Primrec.nat_le.decide.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 2))
    have h3 : Primrec (fun inp : Input => inp.any isCliqueEntry) :=
      primrec_list_any Primrec.id (primrec_isCliqueEntry.comp Primrec.snd)
    have h4 : Primrec (fun inp : Input => inp.any isIndepEntry) :=
      primrec_list_any Primrec.id (primrec_isIndepEntry.comp Primrec.snd)
    exact Primrec.or.comp (Primrec.or.comp h1 h2) (Primrec.and.comp h3 h4)
  exact hprim.to_comp

private lemma encodeEntry_length (H : (k : ℕ) × Matrix k) :
    ((List.ofFn fun i => List.ofFn (H.2 i)).flatten).length = H.1 * H.1 := by
  simp [List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn]

private lemma encodeEntry_getElem? (H : (k : ℕ) × Matrix k) (i j : Fin H.1) :
    ((List.ofFn fun a => List.ofFn (H.2 a)).flatten)[i.val * H.1 + j.val]? = some (H.2 i j) := by
  have hflat : ∀ (m : ℕ) (f : Fin m → List Bool), (∀ a, (f a).length = H.1) →
      ∀ (a : Fin m) (b : Fin H.1), (List.ofFn f).flatten[a.val * H.1 + b.val]? = (f a)[b.val]? := by
    intro m f hlen
    induction m with
    | zero => intro a; exact a.elim0
    | succ m ih =>
      intro a b
      rw [List.ofFn_succ, List.flatten_cons]
      refine Fin.cases ?_ ?_ a
      · simp only [Fin.val_zero, zero_mul, zero_add]
        rw [List.getElem?_append_left (by rw [hlen 0]; exact b.isLt)]
      · intro a'
        simp only [Fin.val_succ]
        have hidx : (a'.val + 1) * H.1 + b.val = H.1 + (a'.val * H.1 + b.val) := by ring
        rw [hidx, List.getElem?_append_right (by rw [hlen 0]; omega)]
        rw [hlen 0, Nat.add_sub_cancel_left]
        exact ih (fun x => f x.succ) (fun x => hlen x.succ) a' b
  rw [hflat H.1 (fun a => List.ofFn (H.2 a)) (fun _ => by simp) i j]
  simp

private lemma isCliqueEntry_iff {H : (k : ℕ) × Matrix k} (hH : Simple H.2) :
    isCliqueEntry (H.1, (List.ofFn fun i => List.ofFn (H.2 i)).flatten) = true ↔
      ∀ i j : Fin H.1, i ≠ j → H.2 i j = true := by
  simp only [isCliqueEntry, encodeEntry_length, beq_self_eq_true, Bool.true_and,
    List.all_eq_true, List.mem_range]
  constructor
  · intro h i j hij
    have := h i.val i.isLt j.val j.isLt
    rw [encodeEntry_getElem? H i j] at this
    have hne : (i.val == j.val) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; exact hij (Fin.ext heq)
    simpa [hne] using this
  · intro h i hi j hj
    rw [encodeEntry_getElem? H ⟨i, hi⟩ ⟨j, hj⟩]
    by_cases hij : i = j
    · subst hij; simp [hH.1 ⟨i, hi⟩]
    · have hne : (i == j) = false := beq_eq_false_iff_ne.mpr hij
      simp [hne, h ⟨i, hi⟩ ⟨j, hj⟩ (fun he => hij (congrArg Fin.val he))]

private lemma isIndepEntry_iff {H : (k : ℕ) × Matrix k} (hH : Simple H.2) :
    isIndepEntry (H.1, (List.ofFn fun i => List.ofFn (H.2 i)).flatten) = true ↔
      ∀ i j : Fin H.1, H.2 i j = false := by
  simp only [isIndepEntry, encodeEntry_length, beq_self_eq_true, Bool.true_and,
    List.all_eq_true, Bool.not_eq_true']
  constructor
  · intro h i j
    have hmem : H.2 i j ∈ (List.ofFn fun a => List.ofFn (H.2 a)).flatten := by
      exact List.mem_flatten.mpr ⟨List.ofFn (H.2 i), List.mem_ofFn.mpr ⟨i, rfl⟩,
        List.mem_ofFn.mpr ⟨j, rfl⟩⟩
    exact h _ hmem
  · intro h x hx
    obtain ⟨row, hrow, hxrow⟩ := List.mem_flatten.mp hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hxrow
    exact h i j

private lemma isTrivial_true_implies {F : Patterns} (hsimp : ∀ H ∈ F, Simple H.2)
    (htriv : isTrivial (encodeList F) = true) : PolynomialSampling F := by
  simp only [isTrivial, Bool.or_eq_true, Bool.and_eq_true, encodeList, List.isEmpty_iff,
    List.map_eq_nil_iff, List.any_eq_true, List.mem_map, decide_eq_true_eq] at htriv
  rcases htriv with (hnil | ⟨_, ⟨H, hH, rfl⟩, hle⟩) | ⟨⟨_, ⟨Hc, hHc, rfl⟩, hcl⟩, ⟨_, ⟨Hi, hHi, rfl⟩, hind⟩⟩
  · subst hnil; exact polySampling_nil
  · by_cases hle1 : ∃ K ∈ F, K.1 ≤ 1
    · exact polySampling_of_order_le_one hsimp hle1
    · push_neg at hle1
      have hpos : ∀ K ∈ F, 1 ≤ K.1 := fun K hK => by have := hle1 K hK; omega
      have h2 : H.1 = 2 := by have := hle1 H hH; omega
      exact (sampling_iff_removal (List.ne_nil_of_mem hH) hpos).mpr
        (polyRemoval_of_order_two hsimp hpos ⟨H, hH, h2⟩)
  · by_cases hle1 : ∃ H ∈ F, H.1 ≤ 1
    · exact polySampling_of_order_le_one hsimp hle1
    · push_neg at hle1
      have hpos : ∀ H ∈ F, 1 ≤ H.1 := fun H hH => by have := hle1 H hH; omega
      have hcl' := (isCliqueEntry_iff (hsimp Hc hHc)).mp hcl
      have hind' := (isIndepEntry_iff (hsimp Hi hHi)).mp hind
      exact (sampling_iff_removal (List.ne_nil_of_mem hHc) hpos).mpr
        (polyRemoval_of_clique_and_indep hsimp hpos ⟨Hc, hHc, hcl'⟩ ⟨Hi, hHi, hind'⟩)

private lemma isTrivial_false_implies {F : Patterns} (hsimp : ∀ H ∈ F, Simple H.2)
    (htriv : isTrivial (encodeList F) = false) :
    F ≠ [] ∧ (∀ H ∈ F, 3 ≤ H.1) ∧
    ¬ ((∃ H ∈ F, ∀ i j, i ≠ j → H.2 i j = true) ∧ (∃ H ∈ F, ∀ i j, H.2 i j = false)) := by
  simp only [isTrivial, Bool.or_eq_false_iff, Bool.and_eq_false_iff, encodeList,
    List.isEmpty_eq_false_iff, ne_eq, List.map_eq_nil_iff, List.any_eq_false, List.mem_map,
    decide_eq_false_iff_not, not_le] at htriv
  obtain ⟨⟨hFne, hgt2⟩, hramsey⟩ := htriv
  refine ⟨hFne, ?_, ?_⟩
  · intro H hH
    have := hgt2 _ ⟨H, hH, rfl⟩
    simp only [decide_eq_true_eq] at this
    omega
  · rintro ⟨⟨Hc, hHc, hct⟩, ⟨Hi, hHi, hif⟩⟩
    rcases hramsey with h1 | h2
    · exact h1 _ ⟨Hc, hHc, rfl⟩ ((isCliqueEntry_iff (hsimp Hc hHc)).mpr hct)
    · exact h2 _ ⟨Hi, hHi, rfl⟩ ((isIndepEntry_iff (hsimp Hi hHi)).mpr hif)

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_g_classify_polytestable_hereditary.main := by
  rintro ⟨c₁, hc₁, h1⟩ ⟨c₂, hc₂, h2⟩
  let classifier : Input → Bool :=
    fun inp => if isTrivial inp then true else if inp.length == 1 then c₁ inp else c₂ inp
  have hcomp_single : Computable (fun inp : Input => inp.length == 1) :=
    (Primrec.beq.comp Primrec.list_length (Primrec.const 1)).to_comp
  have hcomp : Computable classifier :=
    (Computable.cond computable_isTrivial (Computable.const true)
      (Computable.cond hcomp_single hc₁ hc₂)).of_eq fun inp => by
        dsimp only [classifier]
        cases isTrivial inp <;> cases (inp.length == 1) <;> rfl
  refine ⟨classifier, hcomp, ?_⟩
  intro F hsimp
  by_cases htriv : isTrivial (encodeList F) = true
  · have hval : classifier (encodeList F) = true := by simp [classifier, htriv]
    rw [hval]
    exact ⟨fun _ => isTrivial_true_implies hsimp htriv, fun _ => rfl⟩
  · have htriv_f : isTrivial (encodeList F) = false := Bool.eq_false_iff.mpr htriv
    obtain ⟨hFne, hge3, hnotram⟩ := isTrivial_false_implies hsimp htriv_f
    have hpos : ∀ H ∈ F, 1 ≤ H.1 := fun H hH => by have := hge3 H hH; omega
    have hiff_rem : PolynomialSampling F ↔ PolyRemoval F := sampling_iff_removal hFne hpos
    by_cases hlen : F.length = 1
    · obtain ⟨⟨k, H⟩, rfl⟩ := List.length_eq_one_iff.mp hlen
      have hk3 : 3 ≤ k := hge3 ⟨k, H⟩ (List.mem_cons_self ..)
      have hHs : Simple H := hsimp ⟨k, H⟩ (List.mem_cons_self ..)
      have hval : classifier (encodeList [⟨k, H⟩]) = c₁ (encodeList [⟨k, H⟩]) := by
        dsimp only [classifier]
        rw [htriv_f]
        simp [encodeList]
      rw [hval, hiff_rem]
      unfold PolyRemoval
      rw [maxOrder_singleton]
      exact h1 k H hk3 hHs
    · have hge2 : 2 ≤ F.length := by
        have hpos_len : 0 < F.length := List.length_pos_of_ne_nil hFne
        omega
      have hlen_f : ((encodeList F).length == 1) = false := by
        rw [encodeList, List.length_map, beq_eq_false_iff_ne]; exact hlen
      have hval : classifier (encodeList F) = c₂ (encodeList F) := by
        dsimp only [classifier]
        rw [htriv_f, hlen_f]
        rfl
      rw [hval, hiff_rem]
      exact h2 F hge2 (fun H hH => ⟨hsimp H hH, hge3 H hH⟩) hnotram

end OMA.R_g_classify_polytestable_hereditary_R1
