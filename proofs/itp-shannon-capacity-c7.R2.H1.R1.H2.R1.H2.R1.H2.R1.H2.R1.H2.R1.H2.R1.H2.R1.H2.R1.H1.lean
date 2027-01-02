import OMAReductions.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Proof of itp-shannon-capacity-c7.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Weighted Turan inequality for coordinate projections into strong powers of C_7
-- via the linear-shift proof of the Motzkin-Straus inequality.

namespace OMA.P_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators

section WeightedTuran

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma weighted_turan_ind (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ k : ℕ, ∀ W : V → ℝ, (∀ v, 0 ≤ W v) →
      (Finset.univ.filter (fun v => W v ≠ 0)).card = k →
      (∑ v : V, W v) ^ 2 ≤ (G.indepNum : ℝ) *
        ∑ u : V, ∑ v : V, if u = v ∨ G.Adj u v then W u * W v else 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro W hW hk
    set supp : Finset V := Finset.univ.filter (fun v => W v ≠ 0)
    let c : V → V → ℝ := fun u v => if u = v ∨ G.Adj u v then 1 else 0
    have hQ_eq : ∀ f : V → ℝ,
        (∑ u : V, ∑ v : V, if u = v ∨ G.Adj u v then f u * f v else 0) =
          ∑ u : V, ∑ v : V, c u v * f u * f v := by
      intro f
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases h : u = v ∨ G.Adj u v <;> simp [c, h]
    by_cases hind : G.IsIndepSet (supp : Set V)
    · have hcard : (supp.card : ℝ) ≤ (G.indepNum : ℝ) := by
        exact_mod_cast hind.card_le_indepNum
      have hsum_supp : ∑ v : V, W v = ∑ v ∈ supp, W v := by
        symm
        refine Finset.sum_subset (Finset.subset_univ supp) ?_
        intro v _ hv
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hv
        exact hv
      have hcs : (∑ v ∈ supp, W v) ^ 2 ≤ (supp.card : ℝ) * ∑ v ∈ supp, W v ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      have hsq_nonneg : 0 ≤ ∑ v ∈ supp, W v ^ 2 :=
        Finset.sum_nonneg fun v _ => sq_nonneg (W v)
      have hdiag : ∑ v ∈ supp, W v ^ 2 ≤
          ∑ u : V, ∑ v : V, if u = v ∨ G.Adj u v then W u * W v else 0 := by
        have h1 : ∑ v ∈ supp, W v ^ 2 = ∑ u : V, W u * W u := by
          trans ∑ v ∈ supp, W v * W v
          · exact Finset.sum_congr rfl fun v _ => sq (W v)
          · refine Finset.sum_subset (Finset.subset_univ supp) ?_
            intro v _ hv
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hv
            simp [hv]
        rw [h1]
        refine Finset.sum_le_sum fun u _ => ?_
        have hsingle : W u * W u = ∑ v : V, if u = v then W u * W v else 0 := by
          simp
        rw [hsingle]
        refine Finset.sum_le_sum fun v _ => ?_
        by_cases huv : u = v
        · simp [huv]
        · by_cases hadj : G.Adj u v
          · simp [huv, hadj, mul_nonneg (hW u) (hW v)]
          · simp [huv, hadj]
      rw [hsum_supp]
      calc (∑ v ∈ supp, W v) ^ 2
          ≤ (supp.card : ℝ) * ∑ v ∈ supp, W v ^ 2 := hcs
        _ ≤ (G.indepNum : ℝ) *
            ∑ u : V, ∑ v : V, if u = v ∨ G.Adj u v then W u * W v else 0 :=
          mul_le_mul hcard hdiag hsq_nonneg (Nat.cast_nonneg _)
    · simp only [SimpleGraph.IsIndepSet, Set.Pairwise, Finset.mem_coe, not_forall,
        not_not] at hind
      obtain ⟨a, ha, b, hb, hab, hadj⟩ := hind
      have ha_ne : W a ≠ 0 := (Finset.mem_filter.mp ha).2
      have hb_ne : W b ≠ 0 := (Finset.mem_filter.mp hb).2
      have hc_symm : ∀ u v, c u v = c v u := by
        intro u v
        simp only [c, eq_comm, G.adj_comm]
      have hcaa : c a a = 1 := by simp [c]
      have hcbb : c b b = 1 := by simp [c]
      have hcab : c a b = 1 := by simp [c, hadj]
      have hcba : c b a = 1 := by simp [c, hadj.symm]
      let δ : V → ℝ := fun x => (if x = a then 1 else 0) - (if x = b then 1 else 0)
      let L : ℝ := ∑ x : V, (c a x - c b x) * W x
      have hsum_delta : ∀ t : ℝ, ∑ x : V, (W x + t * δ x) = ∑ x : V, W x := by
        intro t
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have hdz : ∑ x : V, δ x = 0 := by
          simp [δ, Finset.sum_sub_distrib]
        rw [hdz, mul_zero, add_zero]
      have hQ_shift : ∀ t : ℝ,
          (∑ u : V, ∑ v : V, c u v * (W u + t * δ u) * (W v + t * δ v)) =
            (∑ u : V, ∑ v : V, c u v * W u * W v) + 2 * t * L := by
        intro t
        have hexp : ∀ u v : V,
            c u v * (W u + t * δ u) * (W v + t * δ v) =
              c u v * W u * W v +
              t * (c u v * δ u * W v + c u v * W u * δ v) +
              t ^ 2 * (c u v * δ u * δ v) := fun u v => by ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
        have hquad : ∑ u : V, ∑ v : V, c u v * δ u * δ v = 0 := by
          have hinner : ∀ u : V, ∑ v : V, c u v * δ u * δ v = (c u a - c u b) * δ u := by
            intro u
            have h1 : ∀ v : V, c u v * δ u * δ v =
                (if v = a then c u v * δ u else 0) - (if v = b then c u v * δ u else 0) := by
              intro v
              dsimp only [δ]
              split_ifs <;> ring
            simp_rw [h1]
            simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            ring
          simp_rw [hinner]
          have houter : ∀ u : V, (c u a - c u b) * δ u =
              (if u = a then c u a - c u b else 0) - (if u = b then c u a - c u b else 0) := by
            intro u
            dsimp only [δ]
            split_ifs <;> ring
          simp_rw [houter]
          simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hcaa, hcab, hcba, hcbb]
          ring
        have hlin1 : ∑ u : V, ∑ v : V, c u v * δ u * W v = L := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          have h1 : ∀ u : V, c u v * δ u * W v =
              (if u = a then c u v * W v else 0) - (if u = b then c u v * W v else 0) := by
            intro u
            dsimp only [δ]
            split_ifs <;> ring
          simp_rw [h1]
          simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
        have hlin2 : ∑ u : V, ∑ v : V, c u v * W u * δ v = L := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have h1 : ∀ v : V, c u v * W u * δ v =
              (if v = a then c u v * W u else 0) - (if v = b then c u v * W u else 0) := by
            intro v
            dsimp only [δ]
            split_ifs <;> ring
          simp_rw [h1]
          simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [hc_symm u a, hc_symm u b]
          ring
        rw [hlin1, hlin2, hquad]
        ring
      by_cases hL : L ≤ 0
      · let W' : V → ℝ := fun x => W x + W b * δ x
        have hW' : ∀ x, 0 ≤ W' x := by
          intro x
          by_cases hxa : x = a
          · rw [hxa]
            simp only [W', δ, hab, ↓reduceIte]
            linarith [hW a, hW b]
          · by_cases hxb : x = b
            · rw [hxb]
              simp only [W', δ, hab.symm, ↓reduceIte]
              linarith
            · simp only [W', δ, hxa, hxb, ↓reduceIte]
              linarith [hW x]
        have hsub : Finset.univ.filter (fun v => W' v ≠ 0) ⊆ supp.erase b := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hxb : x ≠ b := by
            intro h
            subst h
            apply hx
            simp only [W', δ, hab.symm, ↓reduceIte]
            ring
          refine Finset.mem_erase.mpr ⟨hxb, ?_⟩
          by_cases hxa : x = a
          · subst hxa; exact ha
          · simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
            simpa only [W', δ, hxa, hxb, ↓reduceIte, sub_self, mul_zero, add_zero] using hx
        have hlt : (Finset.univ.filter (fun v => W' v ≠ 0)).card < k := by
          rw [← hk]
          exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hb)
        have hih := ih _ hlt W' hW' rfl
        rw [hsum_delta (W b)] at hih
        rw [hQ_eq W'] at hih
        rw [hQ_eq W]
        have hQle : (∑ u : V, ∑ v : V, c u v * W' u * W' v) ≤
            ∑ u : V, ∑ v : V, c u v * W u * W v := by
          dsimp only [W']
          rw [hQ_shift (W b)]
          have : 2 * W b * L ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [hW b]) hL
          linarith
        exact hih.trans (mul_le_mul_of_nonneg_left hQle (Nat.cast_nonneg _))
      · have hL' : 0 ≤ L := le_of_not_ge hL
        let W' : V → ℝ := fun x => W x + (-W a) * δ x
        have hW' : ∀ x, 0 ≤ W' x := by
          intro x
          by_cases hxa : x = a
          · rw [hxa]
            simp only [W', δ, hab, ↓reduceIte]
            linarith
          · by_cases hxb : x = b
            · rw [hxb]
              simp only [W', δ, hab.symm, ↓reduceIte]
              linarith [hW a, hW b]
            · simp only [W', δ, hxa, hxb, ↓reduceIte]
              linarith [hW x]
        have hsub : Finset.univ.filter (fun v => W' v ≠ 0) ⊆ supp.erase a := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hxa : x ≠ a := by
            intro h
            subst h
            apply hx
            simp only [W', δ, hab, ↓reduceIte]
            ring
          refine Finset.mem_erase.mpr ⟨hxa, ?_⟩
          by_cases hxb : x = b
          · subst hxb; exact hb
          · simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
            simpa only [W', δ, hxa, hxb, ↓reduceIte, sub_self, mul_zero, add_zero] using hx
        have hlt : (Finset.univ.filter (fun v => W' v ≠ 0)).card < k := by
          rw [← hk]
          exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem ha)
        have hih := ih _ hlt W' hW' rfl
        rw [hsum_delta (-W a)] at hih
        rw [hQ_eq W'] at hih
        rw [hQ_eq W]
        have hQle : (∑ u : V, ∑ v : V, c u v * W' u * W' v) ≤
            ∑ u : V, ∑ v : V, c u v * W u * W v := by
          dsimp only [W']
          rw [hQ_shift (-W a)]
          have : 2 * (-W a) * L ≤ 0 := by nlinarith [hW a, hL']
          linarith
        exact hih.trans (mul_le_mul_of_nonneg_left hQle (Nat.cast_nonneg _))

end WeightedTuran

end OMA.P_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators

theorem OMA.solution : OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n S r I w hw
  classical
  let G := strongPow (cycleGraph 7) r
  let π : S → (Fin r → Fin 7) := fun x i => x.val (I i)
  let W : (Fin r → Fin 7) → ℝ := fun u => ∑ x : S, if π x = u then w x else 0
  have hW : ∀ u, 0 ≤ W u := fun u =>
    Finset.sum_nonneg fun x _ => by split_ifs; exact hw x; exact le_rfl
  have hsum : ∑ u : Fin r → Fin 7, W u = ∑ x : S, w x := by
    dsimp only [W]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp
  have hpair :
      (∑ u : Fin r → Fin 7, ∑ v : Fin r → Fin 7,
        if u = v ∨ G.Adj u v then W u * W v else 0) =
      ∑ x : S, ∑ y : S,
        if ∀ i, x.val (I i) = y.val (I i) ∨ (cycleGraph 7).Adj (x.val (I i)) (y.val (I i))
        then w x * w y else 0 := by
    have hiff : ∀ u v : Fin r → Fin 7,
        (u = v ∨ G.Adj u v) ↔ ∀ i, u i = v i ∨ (cycleGraph 7).Adj (u i) (v i) := by
      intro u v
      constructor
      · rintro (rfl | ⟨_, h⟩) i
        · exact Or.inl rfl
        · exact h i
      · intro h
        by_cases huv : u = v
        · exact Or.inl huv
        · exact Or.inr ⟨huv, h⟩
    have h1 : ∀ u v : Fin r → Fin 7,
        (if u = v ∨ G.Adj u v then W u * W v else 0) =
          ∑ x : S, ∑ y : S,
            if π x = u ∧ π y = v ∧ (u = v ∨ G.Adj u v) then w x * w y else 0 := by
      intro u v
      by_cases huv : u = v ∨ G.Adj u v
      · simp only [huv, and_true, ↓reduceIte]
        dsimp only [W]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hx : π x = u <;> by_cases hy : π y = v <;> simp [hx, hy]
      · simp [huv]
    simp_rw [h1]
    calc ∑ u : Fin r → Fin 7, ∑ v : Fin r → Fin 7, ∑ x : S, ∑ y : S,
            (if π x = u ∧ π y = v ∧ (u = v ∨ G.Adj u v) then w x * w y else 0)
        = ∑ u : Fin r → Fin 7, ∑ x : S, ∑ v : Fin r → Fin 7, ∑ y : S,
            (if π x = u ∧ π y = v ∧ (u = v ∨ G.Adj u v) then w x * w y else 0) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ x : S, ∑ u : Fin r → Fin 7, ∑ v : Fin r → Fin 7, ∑ y : S,
            (if π x = u ∧ π y = v ∧ (u = v ∨ G.Adj u v) then w x * w y else 0) :=
          Finset.sum_comm
      _ = ∑ x : S, ∑ u : Fin r → Fin 7, ∑ y : S, ∑ v : Fin r → Fin 7,
            (if π x = u ∧ π y = v ∧ (u = v ∨ G.Adj u v) then w x * w y else 0) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ x : S, ∑ y : S, ∑ u : Fin r → Fin 7, ∑ v : Fin r → Fin 7,
            (if π x = u ∧ π y = v ∧ (u = v ∨ G.Adj u v) then w x * w y else 0) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x : S, ∑ y : S,
            if ∀ i, x.val (I i) = y.val (I i) ∨ (cycleGraph 7).Adj (x.val (I i)) (y.val (I i))
            then w x * w y else 0 := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          have hinner : ∀ u : Fin r → Fin 7,
              (∑ v : Fin r → Fin 7,
                if π x = u ∧ π y = v ∧ (u = v ∨ G.Adj u v) then w x * w y else 0) =
              if π x = u ∧ (u = π y ∨ G.Adj u (π y)) then w x * w y else 0 := by
            intro u
            rw [Finset.sum_eq_single (π y)]
            · by_cases h1 : π x = u <;> by_cases h2 : u = π y ∨ G.Adj u (π y) <;> simp [h1, h2]
            · intro v _ hv
              simp [Ne.symm hv]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hinner]
          rw [Finset.sum_eq_single (π x)]
          · simp only [true_and, hiff (π x) (π y), π]
          · intro u _ hu
            simp [Ne.symm hu]
          · intro h; exact absurd (Finset.mem_univ _) h
  have hmain := OMA.P_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.weighted_turan_ind G _ W hW rfl
  rw [hsum, hpair] at hmain
  exact hmain
